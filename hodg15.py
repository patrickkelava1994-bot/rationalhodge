#!/usr/bin/env python3
"""multi_hodge_lab.py — Live multi-hypothesis laboratory across Wannerer, Wall 2, and Wall 3."""
import numpy as np

print("=== 1. WANNERER CONJ 1.8 ON U_{2,m} (+) B_2 (EUCLIDEAN vs NON-PTOLEMY) ===")
rng = np.random.default_rng(42)
for m in (3, 4, 5, 6, 7):
    min_euc = float("inf")
    for _ in range(100):
        ang = np.sort(rng.uniform(0, np.pi, size=m))
        S = np.abs(np.sin(ang[:, None] - ang[None, :]))
        w = 10.0 ** rng.uniform(-1, 1, size=m)
        A = S @ w
        Sig = 0.5 * (w @ S @ w)
        M = 2.0 * np.outer(A, A) - Sig * S
        min_euc = min(min_euc, float(np.min(np.linalg.eigvalsh(M))))
    eigs_S = np.linalg.eigvalsh(S)
    n_pos = int(np.sum(eigs_S > 1e-10))
    print(f"  m={m}: #pos_eigs(S_m)={n_pos} (Lorentzian (1,{m-1})) | min_eig(2AA^T - Sig*S)={min_euc:+.4e}")

S_bad = np.array([[0,1,1,5],[1,0,5,1],[1,5,0,1],[5,1,1,0]], float)
w_bad = np.ones(4)
A_bad = S_bad @ w_bad
Sig_bad = 0.5 * (w_bad @ S_bad @ w_bad)
x_bad = np.array([1,-1,-1,1], float)
Q_bad = 2.0 * (A_bad @ x_bad)**2 - Sig_bad * (x_bad @ S_bad @ x_bad)
print(f"  Non-Ptolemy m=4 counterexample: Q_red(1,-1,-1,1) = {Q_bad:.1f} (< 0!)")

print("\n=== 2. WALL 3 NON-SPLIT PRYM(C_tilde / C) HOLOMORPHIC 1-FORM ORDERS ===")
forms = [
    ("eta_1 = (x-b1) dx/(yw)          [om^-1]", (0, 1, 0, 0, 1, 1, 1)),
    ("eta_2 = x(x-b1) dx/(yw)         [om^-1]", (0, 1, 0, 0, 2, 1, 1)),
    ("eta_3 = (x-a1)g_3 dx/(y^2 w)    [om^+1]", (1, 1, 0, 1, 4, 2, 1)),
    ("eta_4 = x(x-a1)g_3 dx/(y^2 w)   [om^+1]", (1, 1, 0, 1, 5, 2, 1)),
]
for name, (ma1, mb1, ma2, mb2, dp, py, pw) in forms:
    ords = (6*ma1 + 5 - 2*py - 3*pw, 6*mb1 + 5 - 4*py - 3*pw, 3*ma2 + 2 - py, 3*mb2 + 2 - 2*py, -dp - 2 + 3*py + pw)
    print(f"  {name} -> (a1, b1, a2/3, b2/3, inf) = {ords}")
