#!/usr/bin/env python3
"""Self-test of the Jacobian Gauss-Manin connection inside its own model.

Computes branch-tracked periods of dU/V and U dU/V on the Weierstrass fiber
V^2 = U^3 + A(x) U + B(x)  (A = -27 I(x), B = -27 J(x)), central-differences
them in x, and checks BOTH connection rows from the report:

    (period of dU/V)'   = a1 * (per dU/V) + b1 * (per U dU/V)
    (period of UdU/V)'  = a2 * (per dU/V) + b2 * (per U dU/V)

Cycles: the two ADJACENT-root segments [e1,e2] and [e2,e3] (the roots are
real at the working point).  The earlier version used [e1,e3], which passes
through the branch point e2 -- not a valid cycle; that failure was a harness
bug, not a connection failure.

Usage:
    python3 kalmar_pf_jacobian_selftest.py                       # defaults
    python3 kalmar_pf_jacobian_selftest.py --report PATH.json   # explicit data
    python3 kalmar_pf_jacobian_selftest.py --x0 0.05 --h 1e-5 --dps 40 --msteps 160
"""
from __future__ import annotations

import argparse
import json
import math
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


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--report", type=Path,
                    default=Path("kalmar_picard_fuchs_report.json"),
                    help="JSON report from kalmar_picard_fuchs.py")
    ap.add_argument("--x0", type=str, default="0.05",
                    help="base point (must have 3 real cubic roots and be "
                         "away from singular fibers)")
    ap.add_argument("--h", type=str, default="1e-5",
                    help="central-difference step in x")
    ap.add_argument("--dps", type=int, default=40)
    ap.add_argument("--msteps", type=int, default=160,
                    help="quadrature steps per half-segment")
    ap.add_argument("--tol", type=str, default="1e-8")
    args = ap.parse_args()

    mp.mp.dps = args.dps
    rep = json.loads(args.report.read_text())
    a1 = sp.sympify(rep["gm_connection"][0][0])
    b1 = sp.sympify(rep["gm_connection"][0][1])
    a2 = sp.sympify(rep["gm_connection"][1][0])
    b2 = sp.sympify(rep["gm_connection"][1][1])

    I_inv = sp.sympify(rep["jacobian_invariants"]["I_x"])
    J_inv = sp.sympify(rep["jacobian_invariants"]["J_x"])
    A = sp.expand(-27 * I_inv)
    B = sp.expand(-27 * J_inv)
    Al = sp.lambdify(x, A, "mpmath")
    Bl = sp.lambdify(x, B, "mpmath")

    def wroots(xv):
        return sorted(mp.polyroots([mp.mpf(1), mp.mpf(0), Al(xv), Bl(xv)],
                                   maxsteps=400, error=False))

    x0 = mp.mpf(args.x0)
    h = mp.mpf(args.h)
    e1, e2, e3 = wroots(x0)
    print("cubic roots at x0:", [mp.nstr(e, 12) for e in (e1, e2, e3)])
    # sanity: distinct real roots (needed for the adjacent-real-segment cycles)
    if not (mp.im(e1) == 0 and mp.im(e2) == 0 and mp.im(e3) == 0
            and e1 < e2 < e3):
        print("WARNING: roots not real/distinct; cycles need re-anchoring "
              "for this x0")

    def per(xv, ra, rb, power):
        """2 * branch-tracked integral of U^power dU/V over adjacent-root
        segment cycle [ra, rb] (real path, W < 0 in between)."""
        rr = wroots(xv)
        ra2 = min(rr, key=lambda z: abs(z - ra))
        rb2 = min([z for z in rr if z is not ra2], key=lambda z: abs(z - rb))

        def Wval(uu):
            return uu ** 3 + Al(xv) * uu + Bl(xv)

        mid = (ra2 + rb2) / 2
        s_mid = mp.sqrt(Wval(mid))  # W(mid) < 0 => pure imaginary; sign fixed

        def walk(p_from, p_to, s_start):
            acc = mp.mpf(0)
            s_cur = s_start
            for k in range(args.msteps):
                aa = p_from + (p_to - p_from) * k / args.msteps
                bb = p_from + (p_to - p_from) * (k + 1) / args.msteps

                def integrand(t):
                    uu = aa + (bb - aa) * t
                    s = mp.sqrt(Wval(uu))
                    if mp.re(s * mp.conj(s_cur)) < 0:
                        s = -s
                    return uu ** power / s
                acc += mp.quad(integrand, [0, 1]) * (bb - aa)
                s_new = mp.sqrt(Wval(bb))
                if mp.re(s_new * mp.conj(s_cur)) < 0:
                    s_new = -s_new
                s_cur = s_new
            return acc

        seg1 = walk(mid, ra2, s_mid)   # mid -> ra
        seg2 = walk(mid, rb2, s_mid)   # mid -> rb
        return 2 * (-seg1 + seg2)

    # two independent cycles on ADJACENT root pairs
    CYC = ((e1, e2), (e2, e3))

    def periods_at(xv):
        out = []
        for (ra, rb) in CYC:
            out.append(per(xv, ra, rb, 0))
        for (ra, rb) in CYC:
            out.append(per(xv, ra, rb, 1))
        return out

    P0v = periods_at(x0)
    Ppv = periods_at(x0 + h)
    Pmv = periods_at(x0 - h)
    names = ["int_[e1,e2] dU/V", "int_[e2,e3] dU/V",
             "int_[e1,e2] U dU/V", "int_[e2,e3] U dU/V"]
    for nm, v in zip(names, P0v):
        print(f"{nm:>20} = {mp.nstr(v, 18)}")
    d1s = [(pp - pm) / (2 * h) for pp, pm in zip(Ppv, Pmv)]

    def ev(e, xv):
        return mp.mpc(sp.N(e.subs(x, mp.mpf(mp.nstr(xv, 40))), 35))
    a1v, b1v = ev(a1, x0), ev(b1, x0)
    a2v, b2v = ev(a2, x0), ev(b2, x0)

    tol = mp.mpf(args.tol)
    ok = True
    for i in range(2):
        pred = a1v * P0v[i] + b1v * P0v[i + 2]
        err = abs(pred - d1s[i]) / (abs(d1s[i]) + mp.mpf("1e-30"))
        ok &= err < tol
        print(f"row1 cycle{i + 1}: rel err = {float(mp.re(mp.mpc(err))):.3e}")
    for i in range(2):
        pred = a2v * P0v[i] + b2v * P0v[i + 2]
        err = abs(pred - d1s[i + 2]) / (abs(d1s[i + 2]) + mp.mpf("1e-30"))
        ok &= err < tol
        print(f"row2 cycle{i + 1}: rel err = {float(mp.re(mp.mpc(err))):.3e}")
    print("JACOBIAN CONNECTION SELF-TEST:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
