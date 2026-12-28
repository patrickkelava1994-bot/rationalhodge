#!/usr/bin/env python3
"""Numerically test the Jacobian scalar PF operator on matched quartic periods.

This is the follow-up to kalmar_matched_cycle_check.py.  It evaluates the two
quartic periods on the same local homology cycles and checks the reported
Jacobian scalar operator

    A2(x) P''(x) + A1(x) P'(x) + A0(x) P(x) = 0

using five-point centered finite differences at several step sizes.  The
quartic periods are evaluated directly from w^2 = F(x,y); they are not
reconstructed from the Jacobian periods.

The expected signature for a correct ODE is fourth-order convergence of the
normalized finite-difference residual as h is halved, until the numerical
quadrature/root-finding floor is reached.  This is numerical corroboration,
not a formal proof of the PF equation.

Place this script beside kalmar_matched_cycle_check.py, and provide the
kalmar_picard_fuchs_report JSON containing picard_fuchs.A2/A1/A0 arrays.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
from pathlib import Path
from typing import Any

import mpmath as mp
import sympy as sp


def load_matched_module(path: Path):
    if not path.exists():
        raise FileNotFoundError(
            f"Missing {path}. Keep kalmar_quartic_pf_operator_check.py beside "
            "kalmar_matched_cycle_check.py."
        )
    spec = importlib.util.spec_from_file_location("kalmar_matched_cycle_check", path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load matched-cycle module: {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def poly_from_report(values: list[str], name: str) -> sp.Expr:
    if not isinstance(values, list) or not values:
        raise ValueError(f"Report is missing picard_fuchs.{name}_coeffs_high_to_low")
    coeffs = [sp.Rational(v) for v in values]
    return sp.Poly.from_list(coeffs, gens=sp.Symbol("x"), domain=sp.QQ).as_expr()


def period_at(matched, xval: mp.mpf, dps: int) -> list[mp.mpc]:
    # run_one reconstructs the quartic and computes the two quartic periods
    # directly, while also checking their corresponding Jacobian paths.
    row = matched.run_one(mp.nstr(xval, dps), matched.exact_model()[1],
                          matched.exact_model()[2], matched.exact_model()[3],
                          dps, mp.mpf("1e-20"))
    return [mp.mpmathify(cycle["quartic_closed_cycle_period"])
            for cycle in row["cycles"]]


def five_point_derivatives(fm2, fm1, f0, fp1, fp2, h):
    first = (fm2 - 8*fm1 + 8*fp1 - fp2) / (12*h)
    second = (-fp2 + 16*fp1 - 30*f0 + 16*fm1 - fm2) / (12*h*h)
    return first, second


def normalized_residual(A2, A1, A0, P, P1, P2):
    t2, t1, t0 = A2*P2, A1*P1, A0*P
    scale = abs(t2) + abs(t1) + abs(t0)
    return abs(t2+t1+t0) / max(scale, mp.mpf("1e-80")), (t2, t1, t0)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--report", type=Path, required=True,
                    help="exact PF JSON report (must contain A2/A1/A0 coefficients)")
    ap.add_argument("--matched-script", type=Path,
                    default=Path(__file__).with_name("kalmar_matched_cycle_check.py"))
    ap.add_argument("--x0", default="0.05")
    ap.add_argument("--h-values", nargs="+",
                    default=["0.002", "0.001", "0.0005"])
    ap.add_argument("--dps", type=int, default=70)
    ap.add_argument("--json-out", type=Path,
                    default=Path("kalmar_quartic_pf_operator_report.json"))
    args = ap.parse_args()

    if args.dps < 50:
        raise SystemExit("Use at least --dps 50 for a meaningful high-precision test")

    mp.mp.dps = args.dps
    report = json.loads(args.report.read_text(encoding="utf-8"))
    pf = report.get("picard_fuchs", {})
    x = sp.Symbol("x")
    A2_expr = poly_from_report(pf.get("A2_coeffs_high_to_low"), "A2")
    A1_expr = poly_from_report(pf.get("A1_coeffs_high_to_low"), "A1")
    A0_expr = poly_from_report(pf.get("A0_coeffs_high_to_low"), "A0")
    A2_fn = sp.lambdify(x, A2_expr, "mpmath")
    A1_fn = sp.lambdify(x, A1_expr, "mpmath")
    A0_fn = sp.lambdify(x, A0_expr, "mpmath")

    matched = load_matched_module(args.matched_script)
    _, a_expr, I_expr, J_expr = matched.exact_model()
    rep_I = sp.sympify(report["jacobian_invariants"]["I_x"])
    rep_J = sp.sympify(report["jacobian_invariants"]["J_x"])
    if sp.simplify(rep_I-I_expr) != 0 or sp.simplify(rep_J-J_expr) != 0:
        raise SystemExit("PF report I/J do not match the reconstructed quartic")

    x0 = mp.mpf(args.x0)
    rows: list[dict[str, Any]] = []
    cache: dict[str, list[mp.mpc]] = {}

    def get_periods(xv: mp.mpf) -> list[mp.mpc]:
        key = mp.nstr(xv, args.dps)
        if key not in cache:
            cache[key] = period_at(matched, xv, args.dps)
        return cache[key]

    print("KALMAR QUARTIC PERIOD vs JACOBIAN PF OPERATOR")
    print("  report I/J exact match: PASS")
    print("  quartic periods: evaluated directly on the two matched cycles")
    print("  derivative: five-point centered stencil (O(h^4))")
    print("  x0:", args.x0, "precision:", args.dps)

    for h_text in args.h_values:
        h = mp.mpf(h_text)
        pm2, pm1 = get_periods(x0-2*h), get_periods(x0-h)
        p0 = get_periods(x0)
        pp1, pp2 = get_periods(x0+h), get_periods(x0+2*h)
        A2v, A1v, A0v = A2_fn(x0), A1_fn(x0), A0_fn(x0)
        cycle_rows = []
        for idx, label in enumerate(("right_conjugate_pair", "upper_cross_pair")):
            P1, P2 = five_point_derivatives(
                pm2[idx], pm1[idx], p0[idx], pp1[idx], pp2[idx], h
            )
            residual, terms = normalized_residual(
                A2v, A1v, A0v, p0[idx], P1, P2
            )
            cycle_rows.append({
                "cycle": label,
                "period": mp.nstr(p0[idx], 30),
                "normalized_ode_residual": mp.nstr(residual, 12),
                "term_magnitudes": [mp.nstr(abs(t), 12) for t in terms],
            })
        rows.append({"h": h_text, "cycles": cycle_rows})
        print(f"  h={h_text}: " + "  ".join(
            f"{r['cycle']}={r['normalized_ode_residual']}" for r in cycle_rows
        ))

    convergence = {}
    for cycle_idx, label in enumerate(("right_conjugate_pair", "upper_cross_pair")):
        vals = [mp.mpf(row["cycles"][cycle_idx]["normalized_ode_residual"])
                for row in rows]
        ratios = [vals[i]/vals[i+1] if vals[i+1] != 0 else mp.inf
                  for i in range(len(vals)-1)]
        convergence[label] = {
            "residuals": [mp.nstr(v, 12) for v in vals],
            "coarse_to_fine_ratios": [mp.nstr(v, 8) for v in ratios],
            "expected_ratio_for_clean_fourth_order_halving": "approximately 16",
        }

    result = {
        "schema": "kalmar-quartic-period-pf-operator-check/v1",
        "report_IJ_exact_match": True,
        "method": "direct quartic cycle quadrature plus five-point centered finite differences",
        "x0": args.x0,
        "precision_digits": args.dps,
        "h_values": args.h_values,
        "cycles": ["right_conjugate_pair", "upper_cross_pair"],
        "rows": rows,
        "convergence_diagnostics": convergence,
        "interpretation": (
            "Numerical check of the reported Jacobian scalar PF operator on the "
            "two directly integrated quartic periods. Decreasing residuals with "
            "approximately fourth-order finite-difference convergence support "
            "the constant-factor bridge. This is not a formal proof."
        ),
    }
    args.json_out.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print("JSON report ->", args.json_out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
