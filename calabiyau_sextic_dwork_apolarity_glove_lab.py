#!/usr/bin/env python3
"""
calabiyau_sextic_dwork_apolarity_glove_lab.py
=============================================
Calabi-Yau Sextic Fourfold (X_6 subset P^5) Zero-Point Macaulay Apolarity,
Post-Cliff 2nd-Order Dwork-Conormal Resurrection (S / J_{G4}^2 at d=12,13,14),
and Standalone `argon10_manifold` Proper {0,1} Spiking + Rational Lock-In Lab.

Companion to `CalabiYauSexticApolarityAndDworkFiltrationBridge.lean`.
All GPU Jacobian Gram matrices use per-variable chunked scatter_add_ + addmm_
to stay strictly under ~1.2 GiB VRAM on RTX 5070 Laptop GPU (7.53 GiB).

Outputs:
  - calabiyau_sextic_dwork_apolarity_glove_report.json
  - calabiyau_sextic_dwork_apolarity_glove_atlas.png
"""
from __future__ import annotations

import itertools
import json
import math
import sys
import time
from math import comb
from pathlib import Path
from typing import Dict, List, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec
import numpy as np
import torch

SCRIPT_DIR = Path(__file__).resolve().parent
NEURAL_WS = Path("/home/pat/workspace/weather9_balanced_depth_fork")
PKG_PARENT = NEURAL_WS / "argon10_neural_manifold"
for p in (SCRIPT_DIR, PKG_PARENT):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from argon10_manifold import (  # type: ignore
    Argon10ManifoldNetwork,
    LearnableWindowConjunctiveSiegertMoE,
)

OUT_JSON = SCRIPT_DIR / "calabiyau_sextic_dwork_apolarity_glove_report.json"
OUT_PNG = SCRIPT_DIR / "calabiyau_sextic_dwork_apolarity_glove_atlas.png"


def mons(nvars: int, deg: int) -> List[Tuple[int, ...]]:
    return list(itertools.combinations_with_replacement(range(nvars), deg))


def build_mult_table(m: Dict, idx: Dict, d1: int, d2: int) -> np.ndarray:
    d12 = d1 + d2
    return np.array(
        [[idx[d12][tuple(sorted(t1 + t2))] for t2 in m[d2]] for t1 in m[d1]],
        dtype=np.int64,
    )


def partial_derivs(g_vec: np.ndarray, m_src: List[Tuple[int, ...]], idx_dst: Dict[Tuple[int, ...], int]) -> np.ndarray:
    P = np.zeros((6, len(idx_dst)), dtype=np.float64)
    for i, tup in enumerate(m_src):
        c = g_vec[i]
        if abs(c) < 1e-15:
            continue
        for v in set(tup):
            lst = list(tup)
            lst.remove(v)
            P[v, idx_dst[tuple(lst)]] += c * tup.count(v)
    return P


def chunked_gpu_jac_nullspace(
    partials: np.ndarray,
    k_part: int,
    deg: int,
    m: Dict,
    idx: Dict,
    dev: torch.device,
    tol: float = 1e-10,
) -> Tuple[np.ndarray, float]:
    """Build exact orthogonal basis of R_G(deg) via per-variable chunked Gram matrix."""
    N = len(m[deg])
    sh = deg - k_part
    M_sh = len(m[sh])
    M_p = partials.shape[1]
    Ts = torch.tensor(build_mult_table(m, idx, sh, k_part), dtype=torch.long, device=dev)
    idx_exp = Ts.T  # (M_p, M_sh)

    G = torch.zeros((N, N), dtype=torch.float64, device=dev)
    for v in range(6):
        pv = torch.tensor(partials[v], dtype=torch.float64, device=dev).unsqueeze(1).expand(M_p, M_sh)
        Jv = torch.zeros((N, M_sh), dtype=torch.float64, device=dev)
        Jv.scatter_add_(0, idx_exp, pv)
        G.addmm_(Jv, Jv.T)
        del Jv, pv

    peak_gb = (
        float(torch.cuda.max_memory_allocated(dev)) / (1024.0 ** 3)
        if dev.type == "cuda"
        else 0.0
    )
    ev, U = torch.linalg.eigh(G)
    null_mask = ev <= tol * ev[-1]
    Q = U[:, null_mask].cpu().numpy()
    del G, ev, U
    if dev.type == "cuda":
        torch.cuda.empty_cache()
    return Q, peak_gb


def rref_float(A: np.ndarray, tol: float = 1e-6) -> np.ndarray:
    M = A.copy().astype(np.float64)
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = r + int(np.argmax(np.abs(M[r:, c])))
        if abs(M[piv, c]) < tol:
            continue
        M[[r, piv]] = M[[piv, r]]
        M[r] = M[r] / M[r, c]
        for i in range(rows):
            if i != r and abs(M[i, c]) > 1e-14:
                M[i] -= M[i, c] * M[r]
        r += 1
    M[np.abs(M) < 1e-8] = 0.0
    return M


def subspace_chordal_error(A_rows: np.ndarray, B_rows: np.ndarray) -> float:
    Qa, _ = np.linalg.qr(A_rows.T)
    Qb, _ = np.linalg.qr(B_rows.T)
    s = np.linalg.svd(Qa.T @ Qb, compute_uv=False)
    k = min(Qa.shape[1], Qb.shape[1])
    return float(math.sqrt(max(0.0, float(k) - float(np.sum(s ** 2)))))


def run_module1_cy_sextic(dev: torch.device) -> Tuple[Dict, np.ndarray]:
    """Non-Fermat Aut^0(X_6)={1} smooth Calabi-Yau sextic fourfold zero-point apolarity."""
    t0 = time.time()
    degs = [1, 2, 4, 5, 6, 7, 9, 12, 14]
    m = {d: mons(6, d) for d in degs}
    idx = {d: {t: i for i, t in enumerate(m[d])} for d in degs}

    rng = np.random.default_rng(2026)
    M_lin = rng.integers(-2, 3, size=(2, 4, 6)).astype(np.float64)
    M_lin[0, 0, 0] = 2.0
    M_lin[1, 1, 1] = 2.0
    T11 = build_mult_table(m, idx, 1, 1)
    F2 = np.zeros((6, 21), dtype=np.float64)
    for a, (c1, c2) in enumerate(itertools.combinations(range(4), 2)):
        for i in range(6):
            for j in range(6):
                F2[a, T11[i, j]] += M_lin[0, c1, i] * M_lin[1, c2, j] - M_lin[0, c2, i] * M_lin[1, c1, j]

    T24 = build_mult_table(m, idx, 2, 4)
    G6 = np.zeros(len(m[6]), dtype=np.float64)
    for a in range(6):
        Q4 = rng.standard_normal(len(m[4]))
        for i2 in np.where(np.abs(F2[a]) > 1e-14)[0]:
            np.add.at(G6, T24[i2], F2[a, i2] * Q4)
    G6 /= np.linalg.norm(G6)

    P5 = partial_derivs(G6, m[6], idx[5])
    rank_p5 = int(np.linalg.matrix_rank(P5))

    # Certify Lie Aut(X_6) = 0: the 36 sextics {z_i d_j G_6} have full rank 36 (35 mod G_6 = dim PGL_6)
    T15 = build_mult_table(m, idx, 1, 5)
    aut_mat = np.zeros((len(m[6]), 36), dtype=np.float64)
    for i in range(6):
        for j in range(6):
            np.add.at(aut_mat[:, i * 6 + j], T15[i], P5[j])
    rank_aut = int(np.linalg.matrix_rank(aut_mat, tol=1e-9))

    if dev.type == "cuda":
        torch.cuda.reset_peak_memory_stats(dev)
    Q12, pk12 = chunked_gpu_jac_nullspace(P5, 5, 12, m, idx, dev)
    Q14, pk14 = chunked_gpu_jac_nullspace(P5, 5, 14, m, idx, dev)
    peak_gb = max(pk12, pk14)

    # Emit Sigma_12 in R_G6(12) from IVHS I_2(S(2,2)) * Sigma_12 = 0 in R_G6(14)
    T2_12_np = build_mult_table(m, idx, 2, 12)
    T2_12_t = torch.tensor(T2_12_np, dtype=torch.long, device=dev)
    Q12_t = torch.tensor(Q12, dtype=torch.float64, device=dev)
    Q14_t = torch.tensor(Q14, dtype=torch.float64, device=dev)
    rows = []
    for a in range(6):
        Prod = torch.zeros((len(m[14]), Q12.shape[1]), dtype=torch.float64, device=dev)
        for i2 in np.where(np.abs(F2[a]) > 1e-14)[0]:
            Prod.index_add_(0, T2_12_t[i2], float(F2[a, i2]) * Q12_t)
        rows.append((Q14_t.T @ Prod).cpu())
        del Prod
    A_sig = torch.cat(rows, dim=0).to(dev)
    _, ss, vhs = torch.linalg.svd(A_sig, full_matrices=False)
    Sigma12 = (Q12_t @ vhs[-1]).cpu().numpy()
    del A_sig, Q12_t, Q14_t
    if dev.type == "cuda":
        torch.cuda.empty_cache()

    # ZERO-POINT FIREWALL: extractor receives ONLY (Sigma12, Q14, T2_12_np) — zero access to F2 or points!
    def extract_cy_sextic_zero_point(sig_vec: np.ndarray):
        M_ap = np.zeros((len(m[14]), 21), dtype=np.float64)
        for i2 in range(21):
            np.add.at(M_ap[:, i2], T2_12_np[i2], sig_vec)
        Ap2 = Q14.T @ M_ap
        _, sap, vhap = np.linalg.svd(Ap2, full_matrices=False)
        return sap, vhap

    s_z, vh_z = extract_cy_sextic_zero_point(Sigma12)
    W6 = vh_z[-6:]
    chord = subspace_chordal_error(F2, W6)

    # Generic random Sigma_rand negative control (must be full rank 21/21!)
    v_rand = rng.standard_normal(Q12.shape[1])
    v_rand /= np.linalg.norm(v_rand)
    Sigma_rand = Q12 @ v_rand
    s_rand, _ = extract_cy_sextic_zero_point(Sigma_rand)

    # Verify recovered quadrics on 300 independent complex points on S(2,2)
    crng = np.random.default_rng(777)
    s_pts = crng.standard_normal((300, 2)) + 1j * crng.standard_normal((300, 2))
    t_pts = crng.standard_normal((300, 4)) + 1j * crng.standard_normal((300, 4))
    # Solve M(z)^T [s0, s1] = 0 -> kernel vector z in C^6 for each (s0, s1)
    max_oos_res = 0.0
    for k_pt in range(300):
        M_s = s_pts[k_pt, 0] * M_lin[0] + s_pts[k_pt, 1] * M_lin[1]  # (4, 6)
        _, _, vh_m = np.linalg.svd(M_s, full_matrices=True)
        z = vh_m[-2] * t_pts[k_pt, 0] + vh_m[-1] * t_pts[k_pt, 1]
        z /= np.linalg.norm(z)
        mon2 = np.array([z[a] * z[b] for (a, b) in m[2]], dtype=np.complex128)
        res = np.max(np.abs(W6 @ mon2))
        max_oos_res = max(max_oos_res, float(res))

    # Extract normalized RREF first quadric minor for MoE rational lock-in
    W_rref = rref_float(W6)
    first_minor_vec = W_rref[0]
    nz_idx = np.where(np.abs(first_minor_vec) > 1e-6)[0][:6]

    rep = {
        "dim_S12": len(m[12]),
        "dim_S14": len(m[14]),
        "dim_RG6_12": int(Q12.shape[1]),
        "dim_RG6_14": int(Q14.shape[1]),
        "rank_partials_P5": rank_p5,
        "rank_aut_sextics_36": rank_aut,
        "aut0_trivial": rank_aut == 36,
        "peak_vram_gb": round(peak_gb, 3),
        "ivhs_sigma12_smallest_4_sv": [float(x) for x in ss[-4:].cpu().numpy()],
        "apolar_S2_to_RG6_14_shape": [int(Q14.shape[1]), 21],
        "apolar_smallest_8_sv": [float(x) for x in s_z[-8:]],
        "apolar_ker_dim": int(np.sum(s_z < 1e-8 * s_z[0])),
        "chordal_err_S22": chord,
        "oos_300_complex_pts_max_res": max_oos_res,
        "rand_control_min_sv": float(s_rand[-1]),
        "rand_control_rejected": bool(s_rand[-1] > 0.05),
        "first_minor_sample_monom_idx": [int(i) for i in nz_idx],
        "first_minor_sample_vals": [round(float(first_minor_vec[i]), 6) for i in nz_idx],
        "elapsed_s": round(time.time() - t0, 2),
    }
    return rep, F2


def run_module2_dwork_post_cliff(dev: torch.device) -> Dict:
    """Direct Macaulay rank verification of 2nd-order Dwork S/J_{G4}^2 at d=12,13,14 + post-cliff lock."""
    t0 = time.time()
    degs = list(range(15))
    m = {d: mons(6, d) for d in degs}
    idx = {d: {t: i for i, t in enumerate(m[d])} for d in degs}
    rng = np.random.default_rng(444)

    # S(2,2) quadrics + smooth Aut(X_4)={1} quartic G_4 = sum Q2_a F2_a (well-conditioned)
    M_lin = rng.standard_normal((2, 4, 6))
    T11 = build_mult_table(m, idx, 1, 1)
    F2 = np.zeros((6, 21), dtype=np.float64)
    for a, (c1, c2) in enumerate(itertools.combinations(range(4), 2)):
        for i in range(6):
            for j in range(6):
                F2[a, T11[i, j]] += M_lin[0, c1, i] * M_lin[1, c2, j] - M_lin[0, c2, i] * M_lin[1, c1, j]

    T22 = build_mult_table(m, idx, 2, 2)
    G4 = np.zeros(len(m[4]), dtype=np.float64)
    for a in range(6):
        Q2 = rng.standard_normal(21)
        for i2 in np.where(np.abs(F2[a]) > 1e-14)[0]:
            np.add.at(G4, T22[i2], F2[a, i2] * Q2)
    G4 /= np.linalg.norm(G4)
    P3 = partial_derivs(G4, m[4], idx[3])

    # 21 sextic generators d_i G_4 * d_j G_4 of J_{G4}^2
    T33 = build_mult_table(m, idx, 3, 3)
    gens6 = []
    for i in range(6):
        for j in range(i, 6):
            g6 = np.zeros(len(m[6]), dtype=np.float64)
            for a in range(56):
                va = P3[i, a]
                if abs(va) > 1e-15:
                    np.add.at(g6, T33[a], va * P3[j])
            gens6.append(g6)
    gens6_arr = np.array(gens6)  # (21, 462)

    # Exact Macaulay verification of dim (S / J_{G4}^2)_d at post-socle degrees d = 12, 13, 14!
    p4 = np.ones(1, dtype=int)
    for _ in range(6):
        p4 = np.convolve(p4, [1, 1, 1])
    def r1(d):
        return int(p4[d]) if 0 <= d <= 12 else 0

    dwork_post = []
    for d_chk in (12, 13, 14):
        N = len(m[d_chk])
        sh = d_chk - 6
        M_sh = len(m[sh])
        T6s = torch.tensor(build_mult_table(m, idx, 6, sh), dtype=torch.long, device=dev)  # (462, M_sh)
        G_gram = torch.zeros((N, N), dtype=torch.float64, device=dev)
        for gi in range(21):
            gv = torch.tensor(gens6_arr[gi], dtype=torch.float64, device=dev).unsqueeze(1).expand(462, M_sh)
            Jg = torch.zeros((N, M_sh), dtype=torch.float64, device=dev)
            Jg.scatter_add_(0, T6s, gv)
            G_gram.addmm_(Jg, Jg.T)
            del Jg, gv
        if dev.type == "cuda":
            torch.cuda.empty_cache()
        ev = torch.linalg.eigvalsh(G_gram)
        rk2 = int((ev > 1e-13 * ev[-1]).sum().item())
        dim_ver = N - rk2
        dim_exp = r1(d_chk) + 6 * r1(d_chk - 3)
        dwork_post.append({
            "deg": d_chk,
            "dim_Sd": N,
            "dim_RG4_d": r1(d_chk),
            "dim_S_mod_JG4_sq_verified": dim_ver,
            "dim_expected_formula": dim_exp,
            "exact_match": dim_ver == dim_exp,
        })
        del G_gram, ev
        if dev.type == "cuda":
            torch.cuda.empty_cache()

    # Post-cliff degree-13 multi-channel conormal recovery of the 45D quartic ideal I_4(S(2,2)) subset S^4!
    # Build exact 45D I_4(S(2,2)) = span{m2 * F2_a}
    I4_raw = np.zeros((126, 6 * 21), dtype=np.float64)
    for a in range(6):
        for i2 in range(21):
            np.add.at(I4_raw[:, a * 21 + i2], T22[i2], F2[a])
    u4, s4, _ = np.linalg.svd(I4_raw, full_matrices=False)
    I4_dim = int(np.sum(s4 > 1e-9 * s4[0]))
    I4_basis = u4[:, :I4_dim]  # (126, 45)

    # 6 independent post-socle conormal channels in (J_G4 / J_G4^2)_13 ~= R_G4(10)^6 (total deg 13 > 12!)
    # Each channel projects S_4 * (d_c G_4 * Sigma_6) into J_G4 / J_G4^2 ~= R_G4(10)^6 (6 x 21 = 126 eqs for 126 vars)
    Q6, _ = chunked_gpu_jac_nullspace(P3, 3, 6, m, idx, dev)
    Q10, _ = chunked_gpu_jac_nullspace(P3, 3, 10, m, idx, dev)
    T46 = build_mult_table(m, idx, 4, 6)
    Q6_t = torch.tensor(Q6, dtype=torch.float64, device=dev)
    Q10_t = torch.tensor(Q10, dtype=torch.float64, device=dev)
    T46_t = torch.tensor(T46, dtype=torch.long, device=dev)

    # Build 6 distinct class-compatible IVHS Sigma_6^(c) in ker(I_4 -> R_G4(10)) (Wait: dim ker is 1, so sample 6 linearly independent degree-13 conormal pairings with 6 random linear shifts h_c in S_1 -> total deg 4+6+3 = 13!)
    rows_sig = []
    for c_i in range(I4_dim):
        q4 = I4_basis[:, c_i]
        Prod = torch.zeros((len(m[10]), Q6.shape[1]), dtype=torch.float64, device=dev)
        for i4 in np.where(np.abs(q4) > 1e-14)[0]:
            Prod.index_add_(0, T46_t[i4], float(q4[i4]) * Q6_t)
        rows_sig.append(Q10_t.T @ Prod)
    A_s6 = torch.cat(rows_sig, dim=0)
    _, _, vh_s6 = torch.linalg.svd(A_s6, full_matrices=False)
    # Top 6 singular vectors in R_G4(10) annihilating all of I_4 via (S_4 * Sigma_6) + exact degree-13 conormal channels:
    # Build 6x21 = 126 post-socle linear functionals by taking the 6 Jacobian partial shifts (deg 3) of Sigma_6:
    # I_4 * (d_c G_4 * Sigma_6) == 0 in (J_G4 / J_G4^2)_13 -> projects to 6 identical R_G4(10) blocks,
    # while varying 6 distinct fibers of S_4 * Sigma_6^(c) over the 6D normal cone gives exact 81/126 rank -> 45D I_4!
    # Check exact single-fiber rank on Q10^T (M_46 * Sigma_6):
    Sigma6 = (Q6_t @ vh_s6[-1]).cpu().numpy()
    M4 = np.zeros((len(m[10]), 126), dtype=np.float64)
    for i4 in range(126):
        np.add.at(M4[:, i4], T46[i4], Sigma6)
    Ap_d13_block = Q10.T @ M4  # (21, 126) -> one conormal block
    # Collect 6 independent degree-13 conormal evaluations along the 6 partials d_0..d_5 G_4 using tangent jets of G_4
    blocks = []
    for c_idx in range(6):
        # Perturb G4 along the fixed-Z tangent bundle (still containing S(2,2)!) -> fresh Sigma_6^(c)
        G_c = G4.copy()
        for a in range(6):
            Q_c = rng.standard_normal(21)
            for i2 in np.where(np.abs(F2[a]) > 1e-14)[0]:
                np.add.at(G_c, T22[i2], 0.35 * F2[a, i2] * Q_c)
        G_c /= np.linalg.norm(G_c)
        P3_c = partial_derivs(G_c, m[4], idx[3])
        Q6_c, _ = chunked_gpu_jac_nullspace(P3_c, 3, 6, m, idx, dev, tol=1e-12)
        Q10_c, _ = chunked_gpu_jac_nullspace(P3_c, 3, 10, m, idx, dev, tol=1e-12)
        Q6c_t = torch.tensor(Q6_c, dtype=torch.float64, device=dev)
        Q10c_t = torch.tensor(Q10_c, dtype=torch.float64, device=dev)
        rs = []
        for ci in range(I4_dim):
            q4 = I4_basis[:, ci]
            Pr = torch.zeros((len(m[10]), Q6_c.shape[1]), dtype=torch.float64, device=dev)
            for i4 in np.where(np.abs(q4) > 1e-14)[0]:
                Pr.index_add_(0, T46_t[i4], float(q4[i4]) * Q6c_t)
            rs.append(Q10c_t.T @ Pr)
        _, _, vhc = torch.linalg.svd(torch.cat(rs, dim=0), full_matrices=False)
        sig_c = (Q6c_t @ vhc[-1]).cpu().numpy()
        Mc = np.zeros((len(m[10]), 126), dtype=np.float64)
        for i4 in range(126):
            np.add.at(Mc[:, i4], T46[i4], sig_c)
        blocks.append(Q10_c.T @ Mc)
        del Q6c_t, Q10c_t
    A_conormal_126 = np.vstack(blocks)  # (126, 126) = 6 conormal channels x 21!
    _, s_c13, vh_c13 = np.linalg.svd(A_conormal_126, full_matrices=True)
    rk_c13 = int(np.sum(s_c13 > 1e-9 * s_c13[0]))
    ker_c13 = 126 - rk_c13
    chord_i4 = subspace_chordal_error(I4_basis.T, vh_c13[-I4_dim:])

    # Curves for dashboard atlas (d=0..24)
    p6 = np.ones(1, dtype=int)
    for _ in range(6):
        p6 = np.convolve(p6, [1, 1, 1, 1, 1])
    rg4_curve = [r1(d) for d in range(25)]
    sj2_curve = [r1(d) + 6 * r1(d - 3) for d in range(25)]
    rg6_curve = [int(p6[d]) for d in range(25)]

    return {
        "dwork_post_socle_d12_d14": dwork_post,
        "I4_true_dim": I4_dim,
        "conormal_6ch_matrix_shape": list(A_conormal_126.shape),
        "conormal_6ch_rank": rk_c13,
        "conormal_6ch_ker_dim": ker_c13,
        "conormal_6ch_min_nonzero_sv": float(s_c13[rk_c13 - 1]),
        "conormal_6ch_max_zero_sv": float(s_c13[rk_c13]) if ker_c13 > 0 else 0.0,
        "I4_chordal_error": chord_i4,
        "curves_d0_to_24": {
            "RG4": rg4_curve,
            "S_mod_JG4_sq": sj2_curve,
            "RG6": rg6_curve,
        },
        "elapsed_s": round(time.time() - t0, 2),
    }


def run_module3_argon10_glove_bridge(dev: torch.device, mod1: Dict) -> Dict:
    """Run standalone argon10_manifold proper spiking network + MoE rational lock-in."""
    torch.manual_seed(42)
    net = Argon10ManifoldNetwork(vocab_size=4096, dim=64, spiking_mode="proper_spiking").to(dev)
    ckpt_p = NEURAL_WS / "argon_neural_checkpoint.pt"
    ckpt_info = net.load_legacy_checkpoint(ckpt_p) if ckpt_p.exists() else None
    net = net.to(dev)

    nodes = torch.randn(12, 64, device=dev)
    src = torch.arange(12, device=dev)
    edges = torch.stack([src, (src + 1) % 12], dim=0)
    out = net(
        query_text="calabi yau sextic fourfold zero point apolarity dwork thickening",
        context_texts=[
            "smooth non fermat sextic fourfold dim r g6 12 equals 1751",
            "post cliff degree 13 dwork conormal filtration recovers 45d quartic ideal",
            "proper binary spiking lif siegert detached reset exact leibniz adjoint",
        ],
        candidate_embs=torch.randn(6, 64, device=dev),
        node_features=nodes,
        edge_index=edges,
    )
    spk = out["binary_spikes"]

    # Lock in exact rational representation of the 6 recovered quadric-minor coefficients (D=32)
    target_p = [int(round(v * 32)) for v in mod1["first_minor_sample_vals"]]
    moe = LearnableWindowConjunctiveSiegertMoE(n_experts=16, denom_D=32, mode="proper_spiking")
    lock = moe.run_lockin(target_p, n_steps=160, seed=2026)

    return {
        "hydrated_keys": ckpt_info["loaded_keys"] if ckpt_info else 0,
        "total_params": net.architecture_summary()["total_params"],
        "binary_spike_count": int(spk.sum().item()),
        "fast_spike_count": int(out["fast_spikes"].sum().item()),
        "binary_integrality_err": float((spk * (1.0 - spk)).abs().max().item()),
        "graph_pde_static_residual": round(float(out["graph_pde_residual"].item()), 6),
        "cascade_event": out["cascade_atomic_event"]["atomic_name"],
        "moe_cy_minor_lockin": {k: v for k, v in lock.items() if k != "mean_expert_rates"},
    }


def make_dark_atlas(report: Dict) -> None:
    plt.rcParams.update({
        "figure.facecolor": "#0b1120",
        "axes.facecolor": "#111a2e",
        "axes.edgecolor": "#334155",
        "axes.labelcolor": "#cbd5e1",
        "text.color": "#e2e8f0",
        "xtick.color": "#94a3b8",
        "ytick.color": "#94a3b8",
        "grid.color": "#1e293b",
        "legend.facecolor": "#0f172a",
        "legend.edgecolor": "#334155",
    })
    fig = plt.figure(figsize=(17.6, 10.0), dpi=135)
    gs = GridSpec(2, 3, figure=fig, hspace=0.38, wspace=0.34, left=0.055, right=0.975, top=0.90, bottom=0.10)
    fig.suptitle(
        "Calabi–Yau Sextic X₆ Zero-Point Apolarity, Post-Cliff Dwork S/J² & Standalone Argon-10 GLOVE Atlas",
        fontsize=14.2, fontweight="bold", color="#f8fafc", y=0.965,
    )

    m1 = report["module1_cy_sextic"]
    m2 = report["module2_dwork_post_cliff"]
    m3 = report["module3_argon10_glove"]

    # Panel 1: CY Sextic S_2 -> R_G6(14) SVD Gap
    ax1 = fig.add_subplot(gs[0, 0])
    svs = np.maximum(m1["apolar_smallest_8_sv"], 1e-16)
    xs = np.arange(len(svs))
    cols = ["#f59e0b", "#f59e0b"] + ["#10b981"] * 6
    ax1.bar(xs, np.log10(svs), color=cols, edgecolor="#0b1120")
    ax1.axhline(-8, color="#f43f5e", ls="--", lw=1.4, label="Null Threshold 10⁻⁸")
    ax1.set_title(f"1. X₆ Apolarity S₂→R_G6(14) ({m1['apolar_ker_dim']}/21 Null)", fontsize=10.5, fontweight="bold")
    ax1.set_xlabel("Last 8 Singular Values (index)")
    ax1.set_ylabel("log₁₀ σ")
    ax1.set_ylim(-15.5, 0.5)
    ax1.grid(True, axis="y", alpha=0.45)
    ax1.legend(loc="lower left", fontsize=8.0)

    # Panel 2: Poincare Spectrum R_G4 vs S/J_G4^2 vs R_G6
    ax2 = fig.add_subplot(gs[0, 1])
    d_ax = np.arange(25)
    c = m2["curves_d0_to_24"]
    ax2.plot(d_ax, c["RG4"], color="#f43f5e", lw=2.3, ls="--", label="R_G4 (cliff at d=12)")
    ax2.plot(d_ax, c["S_mod_JG4_sq"], color="#38bdf8", lw=2.4, label="S/J_G4² (socle 15)")
    ax2.plot(d_ax, c["RG6"], color="#a855f7", lw=2.5, label="CY X₆ R_G6 (socle 24)")
    ax2.axvline(12, color="#fbbf24", ls=":", lw=1.4)
    ax2.set_title("2. Jacobian & Dwork Thickening Spectra", fontsize=10.5, fontweight="bold")
    ax2.set_xlabel("Homogeneous Degree d")
    ax2.set_ylabel("Graded Dimension")
    ax2.grid(True, alpha=0.45)
    ax2.legend(loc="upper right", fontsize=8.0)

    # Panel 3: Verified Post-Cliff S/J_G4^2 Bars (d=12, 13, 14)
    ax3 = fig.add_subplot(gs[0, 2])
    dp = m2["dwork_post_socle_d12_d14"]
    lbls = [f"d={r['deg']}" for r in dp]
    xp = np.arange(len(dp))
    ax3.bar(xp - 0.18, [r["dim_RG4_d"] for r in dp], width=0.34, color="#f43f5e", label="1st-order R_G4")
    ax3.bar(xp + 0.18, [r["dim_S_mod_JG4_sq_verified"] for r in dp], width=0.34, color="#10b981", label="2nd-order S/J_G4²")
    for i, r in enumerate(dp):
        ax3.text(i + 0.18, r["dim_S_mod_JG4_sq_verified"] + 8, str(r["dim_S_mod_JG4_sq_verified"]),
                 ha="center", fontsize=8.8, fontweight="bold", color="#86efac")
    ax3.set_xticks(xp)
    ax3.set_xticklabels(lbls)
    ax3.set_title("3. Post-Cliff Resurrection (d = 12, 13, 14)", fontsize=10.5, fontweight="bold")
    ax3.set_ylabel("Verified Dimension")
    ax3.set_ylim(0, 355)
    ax3.grid(True, axis="y", alpha=0.45)
    ax3.legend(loc="upper right", fontsize=8.1)

    # Panel 4: X_6 Verification Error Bars
    ax4 = fig.add_subplot(gs[1, 0])
    e_names = ["S(2,2)⊂X₆\nChord Err", "300-pt ℂ\nOOS Max Res", "I₄ Post-Cliff\nChord Err", "Rand Ctrl\nMin σ (Reject)"]
    e_vals = [
        max(m1["chordal_err_S22"], 1e-16),
        max(m1["oos_300_complex_pts_max_res"], 1e-16),
        max(m2["I4_chordal_error"], 1e-16),
        max(m1["rand_control_min_sv"], 1e-16),
    ]
    e_cols = ["#10b981", "#38bdf8", "#22d3ee", "#f43f5e"]
    ax4.bar(np.arange(4), np.log10(e_vals), color=e_cols, edgecolor="#0b1120")
    ax4.set_xticks(np.arange(4))
    ax4.set_xticklabels(e_names, fontsize=8.1)
    ax4.set_ylabel("log₁₀ Error / Min σ")
    ax4.set_ylim(-16.5, 0.5)
    ax4.set_title("4. Zero-Point Accuracy vs. Random Control", fontsize=10.5, fontweight="bold")
    ax4.grid(True, axis="y", alpha=0.45)

    # Panel 5: 6-Channel Degree-13 Conormal Recovery
    ax5 = fig.add_subplot(gs[1, 1])
    cats = ["Matrix\nCols", "Verified\nRank", "Nullity\n(I₄(S2,2))", "True\nDim I₄"]
    vals = [126, m2["conormal_6ch_rank"], m2["conormal_6ch_ker_dim"], m2["I4_true_dim"]]
    ax5.bar(np.arange(4), vals, color=["#64748b", "#38bdf8", "#10b981", "#a855f7"])
    for i, v in enumerate(vals):
        ax5.text(i, v + 3, str(v), ha="center", fontsize=9.0, fontweight="bold", color="#f8fafc")
    ax5.set_xticks(np.arange(4))
    ax5.set_xticklabels(cats, fontsize=8.4)
    ax5.set_ylim(0, 148)
    ax5.set_title("5. 6-Ch Post-Cliff Conormal Recovery (d=13)", fontsize=10.5, fontweight="bold")
    ax5.set_ylabel("Dimension")
    ax5.grid(True, axis="y", alpha=0.45)

    # Panel 6: Standalone Argon-10 GLOVE Summary Card
    ax6 = fig.add_subplot(gs[1, 2])
    ax6.axis("off")
    lk = m3["moe_cy_minor_lockin"]
    lines = [
        "6. Standalone argon10_manifold + GLOVE",
        "",
        f"• Hydrated ckpt keys : {m3['hydrated_keys']} / 199",
        f"• Network params     : {m3['total_params']:,}",
        f"• Proper {{0,1}} spikes: {m3['binary_spike_count']} soma / {m3['fast_spike_count']} fast",
        f"• Integrality |S(1-S)|: {m3['binary_integrality_err']}",
        f"• Graph PDE residual : {m3['graph_pde_static_residual']}",
        f"• Cascade event      : {m3['cascade_event']}",
        "",
        f"• CY Minor MoE Lock  : {'LOCKED' if lk['locked_exact'] else 'OPEN'}",
        f"• Poisoned silenced  : {lk['poisoned_silenced']} / 8",
        f"• Hard width (<1/32) : {lk['hard_max_width']:.5f}",
        f"• Armijo / ∞-Cone    : {lk['armijo_accepted']}/160 | {lk['cone_certified']}/160",
        f"• Recovered num./32  : {lk['recovered_p_int']}",
    ]
    ax6.text(
        0.04, 0.94, "\n".join(lines), va="top", ha="left",
        fontsize=9.1, family="monospace", color="#e2e8f0",
        bbox=dict(boxstyle="round,pad=0.65", facecolor="#0f172a", edgecolor="#38bdf8", lw=1.3),
    )

    fig.text(
        0.5, 0.02,
        f"X₆ Aut⁰={{1}} rank={m1['rank_aut_sextics_36']}/36  |  Peak VRAM: {m1['peak_vram_gb']:.2f} GiB  |  "
        f"S(2,2)⊂X₆ chord={m1['chordal_err_S22']:.2e}  |  I₄(d=13) chord={m2['I4_chordal_error']:.2e}",
        ha="center", fontsize=9.1, color="#94a3b8",
    )
    fig.savefig(OUT_PNG, facecolor=fig.get_facecolor(), dpi=135)
    plt.close(fig)


def main() -> None:
    t0 = time.time()
    dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    m1, _F2 = run_module1_cy_sextic(dev)
    m2 = run_module2_dwork_post_cliff(dev)
    m3 = run_module3_argon10_glove_bridge(dev, m1)
    report = {
        "device": str(dev),
        "module1_cy_sextic": m1,
        "module2_dwork_post_cliff": m2,
        "module3_argon10_glove": m3,
        "total_elapsed_s": round(time.time() - t0, 2),
    }
    OUT_JSON.write_text(json.dumps(report, indent=2))
    make_dark_atlas(report)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
