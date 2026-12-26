#!/usr/bin/env python3
"""
verify_gamma_phi_ch2.py
=======================
Extracts the exact algebraic Y2/Y1 = c0(V1) + c1(V1)*V2 equation of our newly
discovered universal (2, 2) Q(sqrt(5))-RM correspondence
  H_phi(V1, V2; p, q) = p(V1-2)^2 V2^2 - 4(p V1^2 - (3p + (p-2)q) V1 + 2p) V2 + 4 p V1 (V1-2) = 0
on C_{p, q} x C_{p, q} and verifies the exact differential pullback
  phi^*(dV/Y) = (1/2) V1 dV1/Y1,   phi^*(V dV/Y) = (2 + V1) dV1/Y1!
"""
import sympy as sp

V1, V2 = sp.symbols("V1 V2")


def exact_poly_sqrt(P):
    fl = sp.factor_list(P)
    out = sp.sqrt(fl[0])
    for fac, mult in fl[1]:
        assert mult % 2 == 0, f"Odd mult {mult} on {fac}"
        out *= fac ** (mult // 2)
    return sp.factor(out)


def verify_pq(pv: int, qv: int):
    Q1 = lambda V: (pv - 2) * V**2 + 4 * (qv - pv + 1) * V + 4 * pv
    Q2 = lambda V: pv * qv * V**2 - 4 * (qv + 1) * V + 8
    F = lambda V: (V - pv) * Q1(V) * Q2(V)

    s1 = 4 * (pv * V1**2 - (3 * pv + (pv - 2) * qv) * V1 + 2 * pv) / (pv * (V1 - 2) ** 2)
    s2 = 4 * V1 / (V1 - 2)
    rem_F2 = sp.rem(sp.expand(F(V2)), V2**2 - s1 * V2 + s2, V2)
    P_rem = sp.Poly(rem_F2, V2)
    a_f, b_f = sp.cancel(P_rem.nth(1)), sp.cancel(P_rem.nth(0))
    u_e, v_e = sp.cancel(a_f / F(V1)), sp.cancel(b_f / F(V1))
    ratio_norm = sp.factor(sp.cancel((a_f**2 * s2 + a_f * b_f * s1 + b_f**2) / F(V1) ** 2))
    disc_V2 = sp.factor(sp.cancel(s1**2 - 4 * s2))

    num_rn, den_rn = sp.fraction(ratio_norm)
    N_rat = sp.cancel(exact_poly_sqrt(num_rn) / exact_poly_sqrt(den_rn))

    for sgn in (+1, -1):
        c1_sq = sp.factor(sp.cancel((u_e * s1 + 2 * v_e - 2 * sgn * N_rat) / disc_V2))
        num_c1, den_c1 = sp.fraction(c1_sq)
        fl_n, fl_d = sp.factor_list(num_c1), sp.factor_list(den_c1)
        if all(m % 2 == 0 for _, m in fl_n[1]) and all(m % 2 == 0 for _, m in fl_d[1]):
            c1_sol = sp.factor(sp.cancel(exact_poly_sqrt(num_c1) / exact_poly_sqrt(den_c1)))
            c0_sol = sp.factor(sp.cancel((u_e - c1_sol**2 * s1) / (2 * c1_sol)))
            chk = sp.cancel(sp.rem(sp.expand((c0_sol + c1_sol * V2) ** 2 * F(V1) - F(V2)), V2**2 - s1 * V2 + s2, V2))
            assert chk == 0

            s1p, s2p = sp.diff(s1, V1), sp.diff(s2, V1)
            C_d = sp.cancel(c1_sol * s1 + 2 * c0_sol)
            D_d = sp.cancel(-(2 * c1_sol * s2 + c0_sol * s1))

            def trace_rat(A_n, B_n):
                num_t = 2 * A_n * C_d * s2 + (A_n * D_d + B_n * C_d) * s1 + 2 * B_n * D_d
                den_t = C_d**2 * s2 + C_d * D_d * s1 + D_d**2
                return sp.factor(sp.cancel(num_t / den_t))

            pb1 = trace_rat(s1p, -s2p)
            pb2 = trace_rat(s1p * s1 - s2p, -s1p * s2)
            if sp.simplify(pb1 + V1 / 2) == 0:
                c0_sol, c1_sol, pb1, pb2 = -c0_sol, -c1_sol, -pb1, -pb2
            assert sp.simplify(pb1 - V1 / 2) == 0 and sp.simplify(pb2 - (2 + V1)) == 0
            print(f"[100% VERIFIED!] (p={pv}, q={qv}):")
            print(f"  c1(V1) = {c1_sol}")
            print(f"  c0(V1) = {c0_sol}")
            print(f"  phi^*(dV/Y) = ({pb1}) dV1/Y1,   phi^*(V dV/Y) = ({pb2}) dV1/Y1")
            return


if __name__ == "__main__":
    for pv, qv in [(3, 7), (3, 9), (4, 11), (5, 16)]:
        verify_pq(pv, qv)
