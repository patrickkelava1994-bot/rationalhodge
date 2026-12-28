#!/usr/bin/env python3
"""Matched-cycle period audit for the Kalmár quartic and its Jacobian.

At each selected regular real x-value, the script reconstructs the exact
Kalmár quartic and its Jacobian invariants. It chooses one quartic branch
point alpha and maps two independent quartic cycles to the corresponding
adjacent-root cycles of the Jacobian cubic using

    U = 9 D/(y-alpha) + 3 C,
    V = 27 D w/(y-alpha)^2.

It then independently quadratures both sides and checks

    integral_C(dy/w) = -3 integral_E(dU/V).

The square-root sheet is continued along each mapped path; it is not reset
to the principal branch at every point. This matters because the image path
crosses the principal square-root branch cut in the cubic coordinate.

Dependencies: sympy, mpmath. This is numerical evidence, not a formal proof
of the Picard-Fuchs derivation or global monodromy/descent.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import mpmath as mp
import sympy as sp

x, y = sp.symbols("x y")

KPHI = [
    [1, 2, 10, 50, 250],
    [1, 6, 38, 230, 1350],
    [3, 22, 158, 1062, 6830],
    [9, 78, 622, 4558, 31598],
    [27, 270, 2358, 18622, 137766],
]

CYCLE_SPECS = [
    {
        "name": "right_conjugate_pair",
        "quartic_root_indices": [2, 3],
        "jacobian_root_indices": [2, 1],
        "description": "right lower to right upper quartic roots; largest to middle cubic roots",
    },
    {
        "name": "upper_cross_pair",
        "quartic_root_indices": [1, 3],
        "jacobian_root_indices": [0, 1],
        "description": "upper-left to upper-right quartic roots; smallest to middle cubic roots",
    },
]


def exact_model():
    F_expr = sp.expand(sum(KPHI[i][j] * x**i * y**j
                           for i in range(5) for j in range(5)))
    F = sp.Poly(F_expr, x, y, domain="QQ")
    py = sp.Poly(F_expr, y, domain=sp.QQ.frac_field(x))
    a = [sp.cancel(py.nth(k)) for k in range(5)]  # low-to-high in y
    a0, a1, a2, a3, a4 = a
    I = sp.expand(12*a0*a4 - 3*a1*a3 + a2**2)
    J = sp.expand(72*a0*a2*a4 + 9*a1*a2*a3 - 27*a0*a3**2
                  - 27*a1**2*a4 - 2*a2**3)
    return F, a, I, J


def as_mp(expr: sp.Expr, xv: sp.Rational, dps: int) -> mp.mpf:
    return mp.mpf(str(sp.N(expr.subs(x, xv), dps + 12)))


def relerr(a: mp.mpc | mp.mpf, b: mp.mpc | mp.mpf) -> mp.mpf:
    return abs(a - b) / max(abs(a), abs(b), mp.mpf("1e-80"))


def continue_sqrt_to_real_midpoint(U_anchor: mp.mpc, V_anchor: mp.mpc,
                                   u_mid: mp.mpf, Ival: mp.mpf,
                                   Jval: mp.mpf, steps: int = 1000) -> mp.mpc:
    """Continue sqrt(W(U)) from an interior mapped point to real u_mid.

    The straight continuation path lies in the lower half-plane except for
    its endpoint, so it avoids all three real cubic branch points.
    """
    previous = V_anchor
    for k in range(1, steps + 1):
        z = U_anchor + (mp.mpc(u_mid, 0) - U_anchor) * k / steps
        radical = z**3 - 27*Ival*z - 27*Jval
        root = mp.sqrt(radical)
        if abs(-root - previous) < abs(root - previous):
            root = -root
        previous = root
    return previous


def run_cycle(spec: dict[str, Any], roots: list[mp.mpc], alpha: mp.mpc,
              aa: list[mp.mpf], Ival: mp.mpf, Jval: mp.mpf,
              dps: int, tol: mp.mpf) -> dict[str, Any]:
    a0, a1, a2, a3, a4 = aa

    def Fnum(z: mp.mpc) -> mp.mpc:
        return sum(aa[k] * z**k for k in range(5))

    C = a2 + 3*a3*alpha + 6*a4*alpha**2
    D = a1 + 2*a2*alpha + 3*a3*alpha**2 + 4*a4*alpha**3

    def Umap(z: mp.mpc) -> mp.mpc:
        return 9*D/(z-alpha) + 3*C

    i0, i1 = spec["quartic_root_indices"]
    z0, z1 = roots[i0], roots[i1]

    def ytheta(theta: mp.mpf) -> mp.mpc:
        return z0 + (z1-z0)*mp.sin(theta)**2

    def dytheta(theta: mp.mpf) -> mp.mpc:
        return (z1-z0)*mp.sin(2*theta)

    sample_thetas = [mp.pi*k/40 for k in range(1, 20)]
    min_re_F = mp.inf
    max_im_U = -mp.inf
    map_residuals = []
    diff_residuals = []
    previous_continued = None

    # Check that the selected quartic sheet is continuous and its U-image
    # stays in the lower half-plane. Continue sqrt(W(U)) along that image.
    for th in sample_thetas:
        z = ytheta(th)
        fz = Fnum(z)
        uz = Umap(z)
        min_re_F = min(min_re_F, mp.re(fz))
        max_im_U = max(max_im_U, mp.im(uz))
        if mp.re(fz) <= 0:
            raise RuntimeError(f"{spec['name']}: quartic path crosses principal sqrt cut")
        wz = mp.sqrt(fz)
        vz_map = 27*D*wz/(z-alpha)**2
        cubic = uz**3 - 27*Ival*uz - 27*Jval
        map_residuals.append(relerr(vz_map**2, cubic))

        radical_root = mp.sqrt(cubic)
        if previous_continued is None:
            continued = radical_root
            if abs(-continued-vz_map) < abs(continued-vz_map):
                continued = -continued
        else:
            continued = radical_root
            if abs(-continued-previous_continued) < abs(continued-previous_continued):
                continued = -continued
        if relerr(vz_map, continued) > tol:
            raise RuntimeError(f"{spec['name']}: V-map is not continuous on cubic sheet")
        previous_continued = continued

        du_dy = -9*D/(z-alpha)**2
        diff_residuals.append(relerr(du_dy/vz_map, -1/(3*wz)))

    if max_im_U >= 0:
        raise RuntimeError(f"{spec['name']}: U-image did not stay in lower half-plane")

    # Quartic closed-cycle period: twice the branch path integral.
    def q_integrand(theta: mp.mpf) -> mp.mpc:
        z = ytheta(theta)
        return dytheta(theta) / mp.sqrt(Fnum(z))

    q_cycle = 2*mp.quad(q_integrand, [0, mp.pi/4, mp.pi/2])

    # The endpoint images must be the specified adjacent cubic 2-torsion roots.
    u0c, u1c = Umap(z0), Umap(z1)
    cubic_roots = mp.polyroots([1, 0, -27*Ival, -27*Jval],
                               maxsteps=1400, error=False)
    cubic_roots = sorted(cubic_roots, key=lambda z: mp.re(z))
    root_scale = max([mp.mpf(1)] + [abs(q) for q in cubic_roots])
    root_tol = mp.power(10, -max(18, dps//2))*root_scale
    if max(abs(mp.im(q)) for q in cubic_roots) > root_tol:
        raise RuntimeError("Jacobian cubic roots are not all real")
    cubic_roots = [mp.re(q) for q in cubic_roots]
    actual_indices = [
        min(range(3), key=lambda k: abs(cubic_roots[k] - u0c)),
        min(range(3), key=lambda k: abs(cubic_roots[k] - u1c)),
    ]
    expected_indices = spec["jacobian_root_indices"]
    endpoint_error = max(abs(cubic_roots[actual_indices[0]]-u0c),
                         abs(cubic_roots[actual_indices[1]]-u1c))
    if actual_indices != expected_indices:
        raise RuntimeError(
            f"{spec['name']}: endpoint images map to cubic roots {actual_indices}, "
            f"expected {expected_indices}")
    if endpoint_error > tol*root_scale:
        raise RuntimeError(f"{spec['name']}: endpoint 2-torsion match failed")

    u0, u1 = mp.re(u0c), mp.re(u1c)
    u_mid = (u0+u1)/2

    def Wnum(u: mp.mpf) -> mp.mpf:
        return u**3 - 27*Ival*u - 27*Jval

    expected_sign = -1 if expected_indices == [2, 1] else 1
    if expected_sign*Wnum(u_mid) <= 0:
        raise RuntimeError(f"{spec['name']}: cubic interval has unexpected sign")

    # Fix the actual sheet on the real cubic interval by analytic continuation
    # through the lower half-plane from the mapped quartic path.
    theta_anchor = mp.pi/4
    z_anchor = ytheta(theta_anchor)
    U_anchor = Umap(z_anchor)
    w_anchor = mp.sqrt(Fnum(z_anchor))
    V_anchor = 27*D*w_anchor/(z_anchor-alpha)**2
    continued_mid = continue_sqrt_to_real_midpoint(
        U_anchor, V_anchor, u_mid, Ival, Jval)
    sheet_sign = continued_mid/mp.sqrt(Wnum(u_mid))
    if min(abs(sheet_sign-1), abs(sheet_sign+1)) > tol:
        raise RuntimeError(f"{spec['name']}: could not resolve the cubic sheet sign")

    def utheta(theta: mp.mpf) -> mp.mpf:
        return u0+(u1-u0)*mp.sin(theta)**2

    def dutheta(theta: mp.mpf) -> mp.mpf:
        return (u1-u0)*mp.sin(2*theta)

    def jac_integrand(theta: mp.mpf) -> mp.mpc:
        uu = utheta(theta)
        return dutheta(theta)/mp.sqrt(Wnum(uu))

    jac_principal_cycle = 2*mp.quad(jac_integrand, [0, mp.pi/4, mp.pi/2])
    jac_mapped_cycle = jac_principal_cycle/sheet_sign

    period_error = relerr(q_cycle, -3*jac_mapped_cycle)
    map_error = max(map_residuals)
    differential_error = max(diff_residuals)
    if max(period_error, map_error, differential_error) > tol:
        raise RuntimeError(
            f"{spec['name']} failed at tolerance: period={mp.nstr(period_error,6)}, "
            f"map={mp.nstr(map_error,6)}, diff={mp.nstr(differential_error,6)}")

    return {
        "cycle": spec["name"],
        "quartic_root_indices": [i0, i1],
        "jacobian_root_indices": actual_indices,
        "quartic_closed_cycle_period": mp.nstr(q_cycle, 30),
        "matched_jacobian_closed_cycle_period": mp.nstr(jac_mapped_cycle, 30),
        "jacobian_sheet_sign_relative_to_principal": mp.nstr(sheet_sign, 12),
        "period_identity_relative_error": mp.nstr(period_error, 8),
        "max_cubic_map_relative_error": mp.nstr(map_error, 8),
        "max_differential_identity_relative_error": mp.nstr(differential_error, 8),
        "endpoint_2torsion_absolute_error": mp.nstr(endpoint_error, 8),
        "sampled_min_Re_F": mp.nstr(min_re_F, 12),
        "sampled_max_Im_U_image": mp.nstr(max_im_U, 12),
        "status": "PASS",
    }


def run_one(x_text: str, a_expr: list[sp.Expr], I_expr: sp.Expr,
            J_expr: sp.Expr, dps: int, tol: mp.mpf) -> dict[str, Any]:
    mp.mp.dps = dps
    xv = sp.Rational(x_text)
    aa = [as_mp(c, xv, dps) for c in a_expr]
    Ival, Jval = as_mp(I_expr, xv, dps), as_mp(J_expr, xv, dps)

    roots = mp.polyroots([aa[4], aa[3], aa[2], aa[1], aa[0]],
                         maxsteps=1400, error=False)
    roots = sorted(roots, key=lambda z: (mp.re(z), mp.im(z)))
    if len(roots) != 4:
        raise RuntimeError(f"expected four quartic roots at x={x_text}")
    root_scale = max([mp.mpf(1)] + [abs(r) for r in roots])
    root_tol = mp.power(10, -max(18, dps//2))*root_scale
    if abs(roots[1]-mp.conj(roots[0])) > root_tol:
        raise RuntimeError("left quartic roots do not form the expected conjugate pair")
    if abs(roots[3]-mp.conj(roots[2])) > root_tol:
        raise RuntimeError("right quartic roots do not form the expected conjugate pair")

    alpha = roots[0]  # lower-left branch point; its image is the origin O.
    cycles = [run_cycle(spec, roots, alpha, aa, Ival, Jval, dps, tol)
              for spec in CYCLE_SPECS]
    max_period_error = max(mp.mpf(c["period_identity_relative_error"]) for c in cycles)
    return {
        "x": x_text,
        "quartic_roots": [[mp.nstr(mp.re(r), 18), mp.nstr(mp.im(r), 18)]
                           for r in roots],
        "base_root_alpha": [mp.nstr(mp.re(alpha), 18), mp.nstr(mp.im(alpha), 18)],
        "cycles": cycles,
        "max_period_identity_relative_error": mp.nstr(max_period_error, 8),
        "status": "PASS",
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--x-values", nargs="+",
                    default=["0.01", "0.02", "0.05", "0.10", "0.20", "0.30"],
                    help="regular real base values (default: 0.01 0.02 0.05 0.10 0.20 0.30)")
    ap.add_argument("--dps", type=int, default=60)
    ap.add_argument("--tol", default="1e-25")
    ap.add_argument("--report", type=Path, default=None,
                    help="optional exact PF JSON report; I,J are checked against it")
    ap.add_argument("--json-out", type=Path,
                    default=Path("kalmar_matched_cycle_report.json"))
    args = ap.parse_args()

    if args.dps < 40:
        raise SystemExit("Use at least --dps 40 for this high-precision comparison")
    mp.mp.dps = args.dps
    tol = mp.mpf(args.tol)
    _, a_expr, I_expr, J_expr = exact_model()

    report_match = None
    if args.report is not None:
        rep = json.loads(args.report.read_text())
        rep_I = sp.sympify(rep["jacobian_invariants"]["I_x"])
        rep_J = sp.sympify(rep["jacobian_invariants"]["J_x"])
        diff_I = sp.simplify(rep_I-I_expr)
        diff_J = sp.simplify(rep_J-J_expr)
        report_match = {"I_exact_match": diff_I == 0, "J_exact_match": diff_J == 0}
        if diff_I != 0 or diff_J != 0:
            raise SystemExit("PF report I/J do not match reconstructed Kalmár quartic")

    print("KALMAR MATCHED-CYCLE PERIOD CHECK")
    print("  cycles: two adjacent-cycle classes forming a rank-two H1 basis")
    print("  root map: U=9D/(y-alpha)+3C, V=27Dw/(y-alpha)^2")
    print("  target differential: dU/V = -(1/3) dy/w")
    print("  precision:", args.dps, "digits; tolerance:", args.tol)
    if report_match is not None:
        print("  PF report I/J exact match: PASS")

    rows = []
    for xv in args.x_values:
        row = run_one(xv, a_expr, I_expr, J_expr, args.dps, tol)
        rows.append(row)
        print(f"  x={xv}: ", end="")
        for cyc in row["cycles"]:
            print(f"{cyc['cycle']}={cyc['period_identity_relative_error']}  ", end="")
        print("PASS")

    result = {
        "schema": "kalmar-matched-cycle-period-check/v2",
        "method": "two independent quartic branch cycles mapped to adjacent Jacobian cubic arcs; "
                  "both periods are independently quadrature-checked with the transported square-root sheets",
        "report_invariant_match": report_match,
        "precision_digits": args.dps,
        "relative_tolerance": args.tol,
        "points": rows,
        "overall_status": "PASS",
        "scope": "High-precision numerical verification of a rank-two matched cycle basis "
                 "at the listed regular fibers. It does not by itself prove the exact "
                 "Picard-Fuchs derivation, global monodromy, or descent over Q(x).",
    }
    args.json_out.write_text(json.dumps(result, indent=2)+"\n")
    print("OVERALL: PASS")
    print("JSON report ->", args.json_out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
