#!/usr/bin/env python3
"""Self-test of the Jacobian Gauss-Manin connection inside its own model.

Computes branch-tracked periods of dU/V and U dU/V on the Weierstrass fiber
V^2 = U^3 + A(x) U + B(x)  (A = -27 I(x), B = -27 J(x)), central-differences
them in x, and checks BOTH connection rows from the report:

    (period of dU/V)'   = a1 * (per dU/V) + b1 * (per U dU/V)
    (period of UdU/V)'  = a2 * (per dU/V) + b2 * (per U dU/V)

If this passes, the connection and scalar PF operator are correct as a
JACOBIAN certificate, and the remaining gap to quartic-fiber periods is
exactly the differential correspondence (which involves sqrt(a4) -- the
no-section fact).  If it fails, the GD reduction or elimination has a bug.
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


def main() -> int:
    mp.mp.dps = 40
    rep = json.loads(Path(sys.argv[1] if len(sys.argv) > 1
                          else "kalmar_picard_fuchs_report.json").read_text())
    a1 = sp.sympify(rep["gm_connection"][0][0])
    b1 = sp.sympify(rep["gm_connection"][0][1])
    a2 = sp.sympify(rep["gm_connection"][1][0])
    b2 = sp.sympify(rep["gm_connection"][1][1])

    # Jacobian invariants from the report (exact strings)
    I_inv = sp.sympify(rep["jacobian_invariants"]["I_x"])
    J_inv = sp.sympify(rep["jacobian_invariants"]["J_x"])
    A = sp.expand(-27 * I_inv)
    B = sp.expand(-27 * J_inv)
    U = sp.Symbol("U")
    Wexpr = sp.expand(U ** 3 + A * U + B)
    Al = sp.lambdify(x, A, "mpmath")
    Bl = sp.lambdify(x, B, "mpmath")

    def wroots(xv):
        return mp.polyroots([mp.mpf(1), mp.mpf(0), Al(xv), Bl(xv)],
                            maxsteps=400, error=False)

    x0 = mp.mpf("0.05")
    h = mp.mpf("1e-5")
    r0 = wroots(x0)
    # two independent cycles on the cubic: (r0, r1) and (r0, r2) segments
    e1, e2, e3 = r0[0], r0[1], r0[2]
    print("cubic roots:", [mp.nstr(e, 12) for e in (e1, e2, e3)])

    def per(xv, ra, rb, power):
        """2 * branch-tracked integral of U^power dU/V over the (ra, rb) cycle."""
        rr = wroots(xv)
        # match roots to ra, rb by continuity
        order = sorted(range(3), key=lambda i: abs(rr[i] - ra))
        ra2 = rr[order[0]]
        rest = [rr[i] for i in range(3) if rr[i] != ra2]
        rb2 = min(rest, key=lambda z: abs(z - rb))

        def Wval(uu):
            return uu ** 3 + Al(xv) * uu + Bl(xv)

        mid = (ra2 + rb2) / 2
        s_mid = mp.sqrt(Wval(mid))

        def walk(p_from, p_to, s_start):
            acc = mp.mpf(0)
            s_cur = s_start
            M = 160
            for k in range(M):
                aa = p_from + (p_to - p_from) * k / M
                bb = p_from + (p_to - p_from) * (k + 1) / M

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

    # cycle gamma1 = (e1,e2), gamma2 = (e1,e3); forms: power 0 and 1
    def periods_at(xv):
        return (per(xv, e1, e2, 0), per(xv, e1, e3, 0),
                per(xv, e1, e2, 1), per(xv, e1, e3, 1))

    P0v = periods_at(x0)
    Ppv = periods_at(x0 + h)
    Pmv = periods_at(x0 - h)
    names = ["int_g1 dU/V", "int_g2 dU/V", "int_g1 U dU/V", "int_g2 U dU/V"]
    for nm, v in zip(names, P0v):
        print(f"{nm:>14} = {mp.nstr(v, 18)}")
    d1s = [(pp - pm) / (2 * h) for pp, pm in zip(Ppv, Pmv)]

    def ev(e, xv):
        return mp.mpc(sp.N(e.subs(x, mp.mpf(mp.nstr(xv, 40))), 35))
    a1v, b1v = ev(a1, x0), ev(b1, x0)
    a2v, b2v = ev(a2, x0), ev(b2, x0)

    # Row 1: (dU/V-periods)' = a1*(dU/V-periods) + b1*(UdU/V-periods)
    #  per cycle: [int_g1 dU/V]' ?= a1 * int_g1 dU/V + b1 * int_g1 U dU/V
    r1_pred = [a1v * P0v[i] + b1v * P0v[i + 2] for i in range(2)]
    r2_pred = [a2v * P0v[i] + b2v * P0v[i + 2] for i in range(2)]
    for i in range(2):
        err1 = abs(r1_pred[i] - d1s[i]) / (abs(d1s[i]) + 1e-30)
        print(f"row1 cycle{i+1}: rel err = {float(mp.re(mp.mpc(err1))):.3e}")
    for i in range(2):
        err2 = abs(r2_pred[i] - d1s[i + 2]) / (abs(d1s[i + 2]) + 1e-30)
        print(f"row2 cycle{i+1}: rel err = {float(mp.re(mp.mpc(err2))):.3e}")
    ok = all(abs(r1_pred[i] - d1s[i]) / (abs(d1s[i]) + 1e-30) < 1e-7 for i in range(2)) \
        and all(abs(r2_pred[i] - d1s[i + 2]) / (abs(d1s[i + 2]) + 1e-30) < 1e-7 for i in range(2))
    print("JACOBIAN CONNECTION SELF-TEST:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
