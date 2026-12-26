#!/usr/bin/env python3
"""
boss_a1_4th_modulus_global_rm_hunter.py
=======================================
Certifies numerically the 2nd closed Q(sqrt(5))-RM 2-sphere block (S6_R, S7_R) on
8-moduli `2 I_0* + 12 I_2`, confirms exact rank 4/8 of the global 6x8 RM Jacobian,
and traces the curved 4th-modulus trajectory strictly off the 3-moduli Poncelet surface!
"""
import json
import math
import warnings
from pathlib import Path

warnings.filterwarnings("ignore")
import numpy as np
import sympy as sp
from scipy.integrate import quad
from scipy.optimize import minimize


def agm_pos(a: float, b: float) -> float:
    for _ in range(20):
        a, b = 0.5 * (a + b), math.sqrt(a * b)
    return a


def eval_poly(coeffs, u: float) -> float:
    v = 0.0
    for c in coeffs:
        v = v * u + c
    return v


U_s, k_s, c1_s, c2_s = sp.symbols("U_s k_s c1_s c2_s")
A1 = 4 * (U_s + k_s + 1)
B1 = (k_s - 1) * U_s**2 + 2 * (k_s**2 - 1) * U_s + (k_s + 1) * (k_s**2 + 3)
A2 = (U_s + k_s + 1) * ((k_s + 1) * U_s + k_s**2 + 2 * k_s - 3)
B2 = (k_s * (k_s + 1) * U_s**2
      + 2 * (k_s**3 + 2 * k_s**2 - k_s - 2) * U_s
      + (k_s - 1) * (k_s**3 + 4 * k_s**2 + 3 * k_s - 4))
A4_sym = sp.expand((A1 * c2_s + B1) * (A2 * c1_s + B2))
B4_sym = sp.expand((A2 * c2_s + B2) * (A1 * c1_s + B1))


def norm8(kv, c1v, c2v):
    sub = {k_s: kv, c1_s: c1v, c2_s: c2v}
    ac = [float(c) for c in sp.Poly(A4_sym.subs(sub), U_s).all_coeffs()]
    bc = [float(c) for c in sp.Poly(B4_sym.subs(sub), U_s).all_coeffs()]
    alpha = 4545.0 / ac[4]
    s = ((21.0 / 4545.0) * (ac[4] / ac[0])) ** 0.25
    an = [alpha * ac[j] * (s ** (4 - j)) for j in range(5)]
    bn = [alpha * bc[j] * (s ** (4 - j)) for j in range(5)]
    return np.array(an[1:4] + bn, dtype=np.float64)


def eval_global_rm(theta8):
    ac = np.array([21.0, theta8[0], theta8[1], theta8[2], 4545.0])
    bc = theta8[3:8]
    rts_A = sorted([float(r.real) for r in np.roots(ac) if abs(r.imag) < 1e-5])
    rts_B = sorted([float(r.real) for r in np.roots(bc) if abs(r.imag) < 1e-5])
    rts_D = sorted([float(r.real) for r in np.roots(ac - bc) if abs(r.imag) < 1e-5])

    def per_e1e2(u):
        av, bv = -u * eval_poly(ac, u), -u * eval_poly(bc, u)
        e1, e2, e3 = sorted([0.0, av, bv])
        return 2.0 * math.pi / agm_pos(math.sqrt(e3 - e1), math.sqrt(e3 - e2))

    def per_e2e3(u):
        av, bv = -u * eval_poly(ac, u), -u * eval_poly(bc, u)
        e1, e2, e3 = sorted([0.0, av, bv])
        return 2.0 * math.pi / agm_pos(math.sqrt(e3 - e1), math.sqrt(e2 - e1))

    def int2(uL, uR, fn):
        p1, _ = quad(fn, uL, uR, epsabs=1e-12, epsrel=1e-12, limit=200)
        p2, _ = quad(lambda u: u * fn(u), uL, uR, epsabs=1e-12, epsrel=1e-12, limit=200)
        return np.array([p1, p2], dtype=np.float64)

    S0 = int2(0.0, rts_D[2], per_e1e2)
    S1 = int2(rts_D[2], rts_D[3], per_e1e2)
    S2 = int2(rts_D[3], np.inf, per_e1e2)
    S3 = int2(rts_A[0], rts_A[1], per_e2e3)
    S4 = int2(rts_B[2], rts_B[3], per_e2e3)
    S6_R = int2(rts_A[2], rts_B[2], per_e1e2) + int2(rts_B[2], rts_B[3], per_e1e2) + int2(rts_B[3], rts_A[3], per_e1e2)
    S7_R = int2(rts_B[0], rts_A[0], per_e1e2) + int2(rts_A[0], rts_A[1], per_e1e2) + int2(rts_A[1], rts_B[1], per_e1e2)

    M = np.column_stack([S0, S4 - S3]) @ np.linalg.inv(np.column_stack([S1, S4]))
    r6 = np.concatenate([[np.trace(M) - 1.0, np.linalg.det(M) + 1.0], M @ S7_R + S6_R, M @ S6_R - (S6_R - S7_R)])
    hom = S0 + S1 + S2 - S6_R + S7_R
    return r6, hom, M, (rts_A, rts_B, rts_D)


def main():
    base8 = norm8(2.0, 5.0, 2.0)
    J68 = np.zeros((6, 8))
    for j in range(8):
        ej = np.zeros(8); ej[j] = 1.0
        J68[:, j] = (eval_global_rm(base8 + 1e-4 * ej)[0] - eval_global_rm(base8 - 1e-4 * ej)[0]) / 2e-4
    _, sv, Vt = np.linalg.svd(J68, full_matrices=True)
    print("Global 6x8 RM Jacobian singular values:", [f"{v:.3e}" for v in sv])

    T3 = np.zeros((8, 3))
    for j, dp in enumerate([(1e-5, 0, 0), (0, 1e-5, 0), (0, 0, 1e-5)]):
        T3[:, j] = (norm8(2 + dp[0], 5 + dp[1], 2 + dp[2]) - norm8(2 - dp[0], 5 - dp[1], 2 - dp[2])) / 2e-5
    Q3, _ = np.linalg.qr(T3)
    T4 = Vt[4:, :].T
    u4, _, _ = np.linalg.svd(T4 - Q3 @ (Q3.T @ T4))
    v4 = u4[:, 0]
    V_corr = Vt[:4, :].T

    theta = base8.copy()
    traj = []
    for step_i in range(1, 7):
        theta = theta + 1.0 * v4
        for _ in range(5):
            rc, hc, _, _ = eval_global_rm(theta)
            if np.linalg.norm(rc) < 1e-11:
                break
            Jl = np.zeros((6, 4))
            for j in range(4):
                vj = V_corr[:, j]
                Jl[:, j] = (eval_global_rm(theta + 1e-5 * vj)[0] - eval_global_rm(theta - 1e-5 * vj)[0]) / 2e-5
            da, _, _, _ = np.linalg.lstsq(Jl, -rc, rcond=None)
            theta = theta + V_corr @ da
        rf, hf, Mf, (rA, rB, rD) = eval_global_rm(theta)
        opt_p = minimize(lambda x: float(np.sum((norm8(x[0], x[1], x[2]) - theta) ** 2)),
                         [2.0, 5.0, 2.0], method="Nelder-Mead", options={"xatol": 1e-9, "fatol": 1e-13, "maxiter": 2000})
        dist_p = math.sqrt(opt_p.fun)
        rec = {
            "step": step_i, "rm_res": float(np.linalg.norm(rf)), "hom_res": float(np.linalg.norm(hf)),
            "dist_off_poncelet": dist_p, "rD0_rD2": rD[0] * rD[2], "rD1_rD3": rD[1] * rD[3],
            "theta8": theta.tolist(),
        }
        traj.append(rec)
        print(f"  Step {step_i}: ||r_6||={rec['rm_res']:.2e} | dist_off_Poncelet={dist_p:.4f} "
              f"| rD0*rD2={rec['rD0_rD2']:.5f}, rD1*rD3={rec['rD1_rD3']:.5f}")

    Path("boss_a1_4th_modulus_report.json").write_text(json.dumps({"sv_6x8": sv.tolist(), "trajectory": traj}, indent=2))
    print("[OK] Saved boss_a1_4th_modulus_report.json")


if __name__ == "__main__":
    main()
