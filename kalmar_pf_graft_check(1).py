#!/usr/bin/env python3
"""Numeric graft check for the Kalmar K3 Picard-Fuchs certificate.

Reads kalmar_picard_fuchs_report.json (exact A2/A1/A0 and the two exact
series at x=0), recomputes the branch polynomial, and checks that a TRUE
fiber period  I(x) = 2 * integral dy/sqrt(F(x,y))  along a fixed branch-cut
segment is a constant linear combination of the two series solutions —
solving the combination from two x-values and predicting a third.

This is NUMERIC EVIDENCE (mpmath, high precision), not a proof.
"""
from __future__ import annotations

import json
import math
import sys
from functools import lru_cache
from pathlib import Path

import mpmath as mp
import sympy as sp

x, y = sp.symbols("x y")


@lru_cache(maxsize=None)
def phi(n: int) -> int:
    return sum(1 for a in range(1, n + 1) if math.gcd(a, n) == 1)


@lru_cache(maxsize=None)
def kalmar_phi(n: int) -> int:
    if n == 1:
        return 1
    return sum(phi(d) * kalmar_phi(n // d)
               for d in range(2, n + 1) if n % d == 0)


def branch_expr() -> sp.Expr:
    return sp.expand(sum(kalmar_phi((2 ** i) * (3 ** j)) * x ** i * y ** j
                         for i in range(5) for j in range(5)))


def main() -> int:
    report_path = Path(sys.argv[1] if len(sys.argv) > 1
                       else "kalmar_picard_fuchs_report.json")
    rep = json.loads(report_path.read_text())

    mp.mp.dps = 50
    Fxy = branch_expr()
    ak = [sp.expand(Fxy.coeff(y, k)) for k in range(5)]  # a0..a4 in y
    ak_f = [sp.lambdify(x, sp.nsimplify(a), "mpmath") for a in ak]

    def fiber_roots(xv):
        cfs = [ak_f[k](mp.mpf(xv)) for k in range(4, -1, -1)]  # a4..a0
        return mp.polyroots(cfs, maxsteps=400, error=False)

    def segment_period(xv, r1, r2):
        def integrand(t):
            yy = (r1 + r2) / 2 + (r2 - r1) * (t - mp.mpf("0.5"))
            val = sum(ak_f[k](mp.mpf(xv)) * yy ** k for k in range(5))
            return 1 / mp.sqrt(val)
        return 2 * mp.quad(integrand, [0, 1])

    # track one branch-cut segment continuously from x=0 upward
    def tracked(xv_target, prev_pair):
        steps = 40
        pair = prev_pair
        val = None
        for k in range(1, steps + 1):
            xv = mp.mpf(xv_target) * k / steps
            roots = fiber_roots(mp.nstr(xv, 25))
            if pair is None:
                best = None
                for i in range(4):
                    for j in range(i + 1, 4):
                        d = abs(roots[i] - roots[j])
                        if best is None or d < best[0]:
                            best = (d, (roots[i], roots[j]))
                pair = best[1]
            else:
                pair = tuple(sorted(roots,
                                    key=lambda r: min(abs(r - p) for p in pair))[:2])
            val = segment_period(mp.nstr(xv, 25), pair[0], pair[1])
        return val, pair

    pts = ["0.02", "0.05", "0.10"]
    vals = []
    pair = None
    for ptv in pts:
        val, pair = tracked(ptv, pair)
        vals.append(val)
        print(f"I_true({ptv}) = {mp.nstr(val, 30)}")

    # exact series evaluations
    S = []
    for key in ("solution_1", "solution_2"):
        coeffs = [mp.mpf(rep["series_at_0"][key][n]) for n in range(20)]
        vals_at = []
        for ptv in pts:
            xm = mp.mpf(ptv)
            total = mp.mpf(0)
            for n, c in enumerate(coeffs):
                total += c * xm ** n
            vals_at.append(total)
        S.append(vals_at)

    # check the three true periods lie in the span: solve from two, predict 3rd
    a11, a12, a21, a22 = S[0][0], S[1][0], S[0][1], S[1][1]
    det = a11 * a22 - a12 * a21
    if abs(det) < mp.mpf("1e-8"):
        print("degenerate solve; span check inconclusive")
        return 1
    C1 = (vals[0] * a22 - vals[1] * a12) / det
    C2 = (vals[1] * a11 - vals[0] * a21) / det
    pred = C1 * S[0][2] + C2 * S[1][2]
    rel_err = abs(pred - vals[2]) / abs(vals[2])
    print("C1 =", mp.nstr(C1, 20))
    print("C2 =", mp.nstr(C2, 20))
    print("predicted I_true(0.10) =", mp.nstr(pred, 30))
    print("actual    I_true(0.10) =", mp.nstr(vals[2], 30))
    print("relative error at third point:", mp.nstr(rel_err, 6))
    verdict = "GRAFT CONFIRMED" if rel_err < mp.mpf("1e-12") else "GRAFT FAILED"
    print(verdict)
    return 0 if rel_err < mp.mpf("1e-12") else 1


if __name__ == "__main__":
    raise SystemExit(main())
