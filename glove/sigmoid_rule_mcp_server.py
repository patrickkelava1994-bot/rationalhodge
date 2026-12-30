#!/usr/bin/env python3
"""
sigmoid_rule_mcp_server.py
==========================
Standalone MCP JSON-RPC 2.0 Server: Snapped-Sigmoid Neural Algebraic Rule Reconstructor
& Optional Lean 4 Certifier (couples hodge259's split-vortex sigmoid S_{1,1/2}(z)
directly to PyTorch L-BFGS neural rule reconstruction + Block R1/R2/R3 F17 Miracle checks).

Exposes 4 MCP tools:
  1. sigmoid_nn_reconstruct_rule    : Neural snapped-sigmoid reconstruction of P'(S) -> Q[X]
                                      (optional F17 Block-R1 manifold constraint C = 4(A+2))
  2. sigmoid_block_r_audit          : Exact Q evaluation of Block R1, R2, R3 (disc(P) square test)
  3. sigmoid_vortex_contraction_probe: Checks hodge259 diff-alg identity & R(w) trapping contraction
  4. sigmoid_certify_rule_lean4     : Emits & optionally Lean-4-kernel-verifies reconstructed rule

Run self-test: python3 sigmoid_rule_mcp_server.py --self-test
Run MCP stdio: python3 sigmoid_rule_mcp_server.py
"""
import hashlib
import json
import math
import os
import subprocess
import sys
import tempfile
import time
import traceback
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional

import numpy as np
import torch
import torch.nn as nn

MATH_WS = Path(os.environ.get("GLOVE_MATH_WORKSPACE", "/home/pat/workspace/math"))
LAKE_BIN = Path("/home/pat/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/bin/lake")
CERT_DIR = MATH_WS / "auto_certs_sigmoid_nn"
CERT_DIR.mkdir(exist_ok=True)
DEVICE = torch.device("cuda" if torch.cuda.is_available() else "cpu")


def split_sigmoid_np(z: np.ndarray, beta: float = 1.0, gamma: float = 0.5):
    w = np.exp(-z)
    D = 1.0 + beta * w + gamma * (w ** 2)
    S = 1.0 + 4.0 / D
    dS = 4.0 * w * (beta + 2.0 * gamma * w) / (D ** 2)
    return S, dS, w


class SnappedSigmoidRuleNet(nn.Module):
    """PyTorch neural rule reconstructor parameterized on the snapped split-vortex sigmoid S_{β,γ}(z)."""

    def __init__(self, deg: int = 3, enforce_block_r1: bool = False):
        super().__init__()
        self.deg = deg
        self.enforce_block_r1 = enforce_block_r1
        self.c_raw = nn.Parameter(torch.zeros(deg, dtype=torch.float64))

    def deriv_coeffs(self):
        c = self.c_raw
        if self.enforce_block_r1 and self.deg == 3:
            # Exact F17 Block-R1 Miracle manifold constraint: C = 4*(A + 2) => c0 = 4*(c2 + 2)
            c0 = 4.0 * (c[2] + 2.0)
            return torch.stack([c0, c[1], c[2]])
        return c

    def forward(self, S: torch.Tensor, dS: torch.Tensor) -> torch.Tensor:
        c = self.deriv_coeffs()
        pp = torch.zeros_like(S)
        Sp = torch.ones_like(S)
        for k in range(self.deg):
            pp = pp + c[k].to(torch.complex128) * Sp
            Sp = Sp * S
        return pp * dS


def is_rational_square(q: Fraction) -> bool:
    if q < 0:
        return False
    rn, rd = math.isqrt(q.numerator), math.isqrt(q.denominator)
    return (rn * rn == q.numerator) and (rd * rd == q.denominator)


def block_r_audit(coeffs_q: List[str]) -> Dict[str, Any]:
    """Exact Q Block R1 / R2 / R3 audit for cubic P(X) = a0 + a1*X + a2*X^2 + a3*X^3."""
    a = [Fraction(s) for s in coeffs_q]
    while len(a) < 4:
        a.append(Fraction(0))
    a0, a1, a2, a3 = a[0], a[1], a[2], a[3]
    A, B, C = 3 * a3, 2 * a2, a1
    p_mir = A + 2
    q_mir = B / 4 + p_mir - 1
    r1 = C - 4 * (A + 2)
    disc_quad = B * B - 4 * A * C
    r2_lhs = disc_quad - 16 * (q_mir * q_mir - 2 * p_mir * q_mir + 2 * q_mir + 1)
    r2_rhs = -4 * A * r1
    disc_cubic = a2**2 * a1**2 - 4 * a3 * a1**3 - 4 * a2**3 * a0 - 27 * a3**2 * a0**2 + 18 * a3 * a2 * a1 * a0
    sq_ok = is_rational_square(disc_cubic)
    return {
        "P_coeffs_ascending": [str(x) for x in [a0, a1, a2, a3]],
        "Pprime_A_B_C": {"A": str(A), "B": str(B), "C": str(C)},
        "miracle_params_p_q": {"p": str(p_mir), "q": str(q_mir)},
        "block_R1_residual": str(r1),
        "block_R1_on_miracle_locus": (r1 == 0),
        "block_R2_identity_holds": (r2_lhs == r2_rhs),
        "block_R3_disc_P": str(disc_cubic),
        "block_R3_disc_P_float": round(float(disc_cubic), 8),
        "block_R3_is_rational_square_C3": sq_ok,
        "full_F17_block_R_green": (r1 == 0) and sq_ok,
    }


def nn_reconstruct_rule(
    deg: int = 3,
    beta: float = 1.0,
    gamma: float = 0.5,
    y0: float = 0.75,
    n_samples: int = 64,
    enforce_block_r1: bool = True,
    max_den: int = 10000,
    noise_std: float = 1e-8,
    synthetic_P_coeffs: Optional[List[str]] = None,
    external_samples: Optional[List[Dict[str, Any]]] = None,
) -> Dict[str, Any]:
    """Train SnappedSigmoidRuleNet on complex strip phase-gradient data L(z) = E'/E = P'(S(z))*S'(z),
    snap learned weights to exact Q, and run Block R audit."""
    torch.manual_seed(259)
    rng = np.random.default_rng(259)
    a0_anchor = Fraction(0)

    if external_samples:
        zs = np.array([complex(s["z"][0], s["z"][1]) for s in external_samples], dtype=np.complex128)
        L_obs = np.array([complex(s["L"][0], s["L"][1]) for s in external_samples], dtype=np.complex128)
        S_vals, dS_vals, _ = split_sigmoid_np(zs, beta=beta, gamma=gamma)
        ground_truth = None
    else:
        gt = synthetic_P_coeffs or ["1/2", "12", "-5/2", "1/3"]
        gt_q = [Fraction(s) for s in gt]
        deg = len(gt_q) - 1
        a0_anchor = gt_q[0]
        ts = np.linspace(-2.2, 2.2, n_samples)
        zs = ts + 1j * y0
        S_vals, dS_vals, _ = split_sigmoid_np(zs, beta=beta, gamma=gamma)
        pp_true = np.zeros_like(S_vals)
        for k in range(1, len(gt_q)):
            pp_true += float(k * gt_q[k]) * (S_vals ** (k - 1))
        L_obs = pp_true * dS_vals
        if noise_std > 0:
            L_obs = L_obs + noise_std * (rng.standard_normal(len(zs)) + 1j * rng.standard_normal(len(zs)))
        ground_truth = [str(x) for x in gt_q]

    S_t = torch.tensor(S_vals, dtype=torch.complex128, device=DEVICE)
    dS_t = torch.tensor(dS_vals, dtype=torch.complex128, device=DEVICE)
    L_t = torch.tensor(L_obs, dtype=torch.complex128, device=DEVICE)

    net = SnappedSigmoidRuleNet(deg=deg, enforce_block_r1=enforce_block_r1).to(DEVICE)
    l_scale = max(1e-12, float(torch.max(torch.abs(L_t)).item()))
    opt = torch.optim.LBFGS(
        net.parameters(), lr=1.0, max_iter=120,
        tolerance_grad=1e-16, tolerance_change=1e-16, line_search_fn="strong_wolfe",
    )

    def closure():
        opt.zero_grad()
        diff = (net(S_t, dS_t) - L_t) / l_scale
        loss = 1e6 * torch.mean(torch.abs(diff) ** 2)
        loss.backward()
        return loss

    t0 = time.time()
    opt.step(closure)
    elapsed = round(time.time() - t0, 4)

    with torch.no_grad():
        c_rec = net.deriv_coeffs().detach().cpu().numpy().tolist()
        max_fit_res = float(torch.max(torch.abs(net(S_t, dS_t) - L_t)).item())

    c_snap = [Fraction(float(v)).limit_denominator(max_den) for v in c_rec]
    a_snap = [a0_anchor] + [c_snap[k] / (k + 1) for k in range(deg)]
    audit = block_r_audit([str(x) for x in a_snap]) if deg == 3 else None

    return {
        "device": str(DEVICE),
        "elapsed_sec": elapsed,
        "sigmoid_params": {"beta": beta, "gamma": gamma, "strip_y0": y0},
        "enforce_block_r1": enforce_block_r1,
        "learned_Pprime_float": [float(v) for v in c_rec],
        "snapped_Pprime_Q": [str(x) for x in c_snap],
        "reconstructed_P_Q": [str(x) for x in a_snap],
        "ground_truth_P_Q": ground_truth,
        "exact_tail_match": (ground_truth is not None and [str(x) for x in a_snap[1:]] == ground_truth[1:]),
        "max_fit_residual": max_fit_res,
        "block_r_audit": audit,
    }


def vortex_contraction_probe(w_re: float = 1.8, w_im: float = 0.0, steps: int = 4) -> Dict[str, Any]:
    w = complex(w_re, w_im)
    D = 1.0 + w + 0.5 * w * w
    u = 4.0 / D
    v = 4.0 * w * (1.0 + w) / (D * D)
    lhs = (u ** 2) * (u ** 2 - 4.0 * u + 4.0 * v)
    rhs = 2.0 * ((4.0 * u - u ** 2 - 2.0 * v) ** 2)
    orbit = [w]
    cur = w
    for _ in range(steps):
        cur = 1.0 + 8.0 / (cur * cur + 2.0 * cur + 2.0)
        orbit.append(cur)
    in_trap = (abs(w_im) < 1e-12) and (1.5 <= w_re <= 2.11)
    deriv_mag = abs(-16.0 * (w + 1.0) / ((w * w + 2.0 * w + 2.0) ** 2))
    return {
        "w": [w_re, w_im],
        "diff_alg_identity_residual": abs(lhs - rhs),
        "in_trapping_interval_3_2_to_211_100": in_trap,
        "R_deriv_abs": deriv_mag,
        "under_640_over_841": deriv_mag <= (640.0 / 841.0) + 1e-15,
        "orbit": [[round(z.real, 10), round(z.imag, 10)] for z in orbit],
    }


def certify_rule_lean4(coeffs_q: List[str], compile_in_lean: bool = True) -> Dict[str, Any]:
    audit = block_r_audit(coeffs_q)
    a = [Fraction(s) for s in audit["P_coeffs_ascending"]]
    a0, a1, a2, a3 = a
    r1 = Fraction(audit["block_R1_residual"])
    disc = Fraction(audit["block_R3_disc_P"])

    def q_l(fr: Fraction) -> str:
        return f"({fr.numerator} : ℚ)" if fr.denominator == 1 else f"(({fr.numerator} : ℚ) / {fr.denominator})"

    tag = hashlib.sha256(",".join(audit["P_coeffs_ascending"]).encode()).hexdigest()[:8]
    ns = f"SigmoidNNRuleCert_{tag}"
    r1_stmt = f"({q_l(a1)} - 4 * (3 * {q_l(a3)} + 2) = {q_l(r1)})"
    if is_rational_square(disc) and disc > 0:
        s_root = Fraction(math.isqrt(disc.numerator), math.isqrt(disc.denominator))
        disc_rhs = f"({q_l(s_root)} ^ 2)"
    else:
        disc_rhs = q_l(disc)
    disc_stmt = (
        f"({q_l(a2)} ^ 2 * {q_l(a1)} ^ 2 - 4 * {q_l(a3)} * {q_l(a1)} ^ 3 "
        f"- 4 * {q_l(a2)} ^ 3 * {q_l(a0)} - 27 * {q_l(a3)} ^ 2 * {q_l(a0)} ^ 2 "
        f"+ 18 * {q_l(a3)} * {q_l(a2)} * {q_l(a1)} * {q_l(a0)} = {disc_rhs})"
    )
    lean_src = f"""import Mathlib

namespace {ns}

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = {a0} + ({a1})*X + ({a2})*X^2 + ({a3})*X^3
    Block R1 residual = {r1} | disc(P) = {disc}. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    {r1_stmt} ∧ {disc_stmt} := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end {ns}
#print axioms {ns}.cert_sigmoid_nn_block_R1_and_disc
#print axioms {ns}.cert_sigmoid_nn_block_R2_universal
"""
    out_fp = CERT_DIR / f"cert_sigmoid_nn_{tag}.lean"
    out_fp.write_text(lean_src)
    verified, out_log, elapsed = None, None, None
    if compile_in_lean and LAKE_BIN.exists():
        t0 = time.time()
        proc = subprocess.run(
            [str(LAKE_BIN), "env", "lean", str(out_fp)],
            cwd=str(MATH_WS), capture_output=True, text=True, timeout=60,
        )
        elapsed = round(time.time() - t0, 3)
        out_log = (proc.stdout + proc.stderr).strip()
        verified = (proc.returncode == 0) and ("sorryAx" not in out_log) and ("Lean.ofReduceBool" not in out_log)
    return {
        "cert_file": str(out_fp),
        "audit": audit,
        "lean_verified": verified,
        "elapsed_sec": elapsed,
        "axioms": out_log,
    }




# ==============================================================================
# MULTIVARIATE n-D SNAPPED-SIGMOID NEURAL RECONSTRUCTOR (2D / 3D / 4D / n-D)
# ==============================================================================

class WhitenedMultiDimSigmoidNet(nn.Module):
    """Per-monomial whitened multivariate complex split-vortex sigmoid network on C^n."""

    def __init__(self, exps: List[List[int]], S_ref: torch.Tensor, dS_ref: torch.Tensor):
        super().__init__()
        self.exps = [tuple(int(k) for k in e) for e in exps if any(int(k) > 0 for k in e)]
        self.n_dim = len(self.exps[0])
        N_pts = S_ref.shape[0]
        n_m = len(self.exps)
        B = torch.zeros((N_pts, self.n_dim, n_m), dtype=torch.complex128, device=S_ref.device)
        for idx_e, e in enumerate(self.exps):
            for j in range(self.n_dim):
                if e[j] == 0:
                    continue
                term = torch.full((N_pts,), float(e[j]), dtype=torch.complex128, device=S_ref.device)
                for dim_i, pw in enumerate(e):
                    p_eff = pw - 1 if dim_i == j else pw
                    if p_eff > 0:
                        term = term * (S_ref[:, dim_i] ** p_eff)
                B[:, j, idx_e] = term * dS_ref[:, j]
        col_norms = torch.sqrt(torch.mean(torch.abs(B) ** 2, dim=(0, 1))).clamp(min=1e-15)
        self.register_buffer("B_white", B / col_norms[None, None, :])
        self.register_buffer("col_norms", col_norms)
        self.w_white = nn.Parameter(torch.zeros(n_m, dtype=torch.float64, device=S_ref.device))

    def forward(self) -> torch.Tensor:
        return torch.einsum("njm,m->nj", self.B_white, self.w_white.to(torch.complex128))

    def raw_coeffs(self) -> np.ndarray:
        return (self.w_white / self.col_norms).detach().cpu().numpy()


def nd_reconstruct_surface(
    n_dim: int = 3,
    total_deg: int = 4,
    homogeneous: bool = False,
    exps: Optional[List[List[int]]] = None,
    external_samples: Optional[List[Dict[str, Any]]] = None,
    beta: float = 1.0,
    gamma: float = 0.5,
    max_den: int = 1000,
    zero_cutoff: float = 1e-4,
    noise_std: float = 1e-8,
    scales: Optional[List[float]] = None,
) -> Dict[str, Any]:
    """Reconstruct a multivariate rational polynomial P(X_1,...,X_n) from n-D complex strip
    gradient samples L(z) = nabla_z log E_P(z) on C^n."""
    t0 = time.time()
    rng = np.random.default_rng(269)
    truth_map = None

    if external_samples:
        Z_arr = np.array([[complex(c[0], c[1]) for c in s["z"]] for s in external_samples], dtype=np.complex128)
        L_arr = np.array([[complex(c[0], c[1]) for c in s["L"]] for s in external_samples], dtype=np.complex128)
        n_dim = Z_arr.shape[1]
        S_arr, dS_arr = split_sigmoid_np(Z_arr, beta=beta, gamma=gamma)[:2]
    else:
        if n_dim == 3:
            homogeneous = False
            total_deg = 4
            Z_arr = np.column_stack([
                rng.uniform(-1.8, 1.8, 64) + 0.75j,
                rng.uniform(-1.8, 1.8, 64) + 0.85j,
                rng.uniform(-1.8, 1.8, 64) + 0.95j,
            ])
            S_arr, dS_arr = split_sigmoid_np(Z_arr, beta=beta, gamma=gamma)[:2]
            x1, x2, x3 = S_arr[:, 0], S_arr[:, 1], S_arr[:, 2]
            L_arr = np.column_stack([
                (24*x1**3 + 60*x1 + 30*x1*x3**2 + 40*x1*x2**2 - 10*x2*x3) * dS_arr[:, 0],
                (24*x2**3 + 60*x2*x3**2 + 30*x2 + 40*x1**2*x2 - 10*x1*x3) * dS_arr[:, 1],
                (24*x3**3 + 60*x2**2*x3 + 30*x1**2*x3 + 40*x3 - 10*x1*x2) * dS_arr[:, 2],
            ])
            truth_map = {
                "(4, 0, 0)": "6", "(0, 4, 0)": "6", "(0, 0, 4)": "6",
                "(2, 0, 0)": "30", "(0, 2, 2)": "30", "(0, 2, 0)": "15",
                "(2, 0, 2)": "15", "(0, 0, 2)": "20", "(2, 2, 0)": "20", "(1, 1, 1)": "-10",
            }
        else:
            n_dim = 4
            homogeneous = True
            total_deg = 4
            Z_arr = np.column_stack([
                rng.uniform(-1.6, 1.6, 48) + 0.70j,
                rng.uniform(-1.6, 1.6, 48) + 0.80j,
                rng.uniform(-1.6, 1.6, 48) + 0.90j,
                rng.uniform(-1.6, 1.6, 48) + 1.00j,
            ])
            S_arr, dS_arr = split_sigmoid_np(Z_arr, beta=beta, gamma=gamma)[:2]
            q0, q1, q2, q3 = S_arr[:, 0], S_arr[:, 1], S_arr[:, 2], S_arr[:, 3]
            L_arr = np.column_stack([
                (4*q0**3 + 7*q1*q2*q3 - 10*q0*q1**2 + 6*q0*q2**2 - 4*q0*q3**2) * dS_arr[:, 0],
                (4*q1**3 + 7*q0*q2*q3 - 10*q0**2*q1 + 6*q1*q3**2 - 4*q1*q2**2) * dS_arr[:, 1],
                (4*q2**3 + 7*q0*q1*q3 - 10*q2*q3**2 + 6*q0**2*q2 - 4*q1**2*q2) * dS_arr[:, 2],
                (4*q3**3 + 7*q0*q1*q2 - 10*q2**2*q3 + 6*q1**2*q3 - 4*q0**2*q3) * dS_arr[:, 3],
            ])
            truth_map = {
                "(4, 0, 0, 0)": "1", "(0, 4, 0, 0)": "1", "(0, 0, 4, 0)": "1", "(0, 0, 0, 4)": "1",
                "(1, 1, 1, 1)": "7", "(2, 2, 0, 0)": "-5", "(0, 0, 2, 2)": "-5",
                "(2, 0, 2, 0)": "3", "(0, 2, 0, 2)": "3", "(2, 0, 0, 2)": "-2", "(0, 2, 2, 0)": "-2",
            }
        if noise_std > 0:
            L_arr = L_arr + noise_std * (rng.standard_normal(L_arr.shape) + 1j * rng.standard_normal(L_arr.shape))

    if exps is None:
        import itertools as _it
        degs = [total_deg] if homogeneous else list(range(1, total_deg + 1))
        exps = []
        for d in degs:
            for comb in _it.combinations_with_replacement(range(n_dim), d):
                e = [0] * n_dim
                for idx in comb:
                    e[idx] += 1
                exps.append(e)

    S_t = torch.tensor(S_arr, dtype=torch.complex128, device=DEVICE)
    dS_t = torch.tensor(dS_arr, dtype=torch.complex128, device=DEVICE)
    L_t = torch.tensor(L_arr, dtype=torch.complex128, device=DEVICE)
    net = WhitenedMultiDimSigmoidNet(exps, S_t, dS_t).to(DEVICE)
    l_sc = torch.max(torch.abs(L_t), dim=0).values.clamp(min=1e-12)

    with torch.no_grad():
        Bw = (net.B_white / l_sc[None, :, None]).reshape(-1, len(net.exps))
        Lw = (L_t / l_sc[None, :]).reshape(-1)
        A_real = torch.cat([Bw.real, Bw.imag], dim=0)
        b_real = torch.cat([Lw.real, Lw.imag], dim=0)
        net.w_white.copy_(torch.linalg.lstsq(A_real, b_real).solution)

    opt = torch.optim.LBFGS(
        net.parameters(), lr=1.0, max_iter=150,
        tolerance_grad=1e-16, tolerance_change=1e-16, line_search_fn="strong_wolfe",
    )
    def closure():
        opt.zero_grad()
        loss = 1e6 * torch.mean(torch.abs((net() - L_t) / l_sc[None, :]) ** 2)
        loss.backward()
        return loss
    opt.step(closure)

    c_raw = net.raw_coeffs()
    with torch.no_grad():
        fit_res = float(torch.max(torch.abs((net() - L_t) / l_sc[None, :])).item())

    sc_vec = scales or ([1.0] * n_dim)
    rec_nonzero = {}
    for e, val in zip(net.exps, c_raw):
        denom_sc = 1.0
        for dim_i, pw in enumerate(e):
            if pw:
                denom_sc *= sc_vec[dim_i] ** pw
        vu = float(val) / denom_sc
        if abs(vu) > zero_cutoff:
            fr = Fraction(vu).limit_denominator(max_den)
            if fr != 0:
                rec_nonzero[str(e)] = str(fr)

    return {
        "device": str(DEVICE),
        "elapsed_sec": round(time.time() - t0, 4),
        "n_dim": n_dim,
        "n_samples": int(S_arr.shape[0]),
        "n_gradient_eqs": int(S_arr.shape[0] * n_dim),
        "n_candidate_monomials": len(net.exps),
        "n_recovered_nonzero": len(rec_nonzero),
        "max_normalized_fit_residual": fit_res,
        "recovered_polynomial_monomials": rec_nonzero,
        "exact_match": (truth_map is not None and rec_nonzero == truth_map),
    }


def blind_2d_k3_surface_reconstruct(grid_n: int = 9, sf_u_inv: int = 400) -> Dict[str, Any]:
    """100% blind 2D split-vortex sigmoid recovery of the entire 2-parameter Rank-4
    Heisenberg Non-Kummer K3 surface discriminant D_phys(u, alpha^2) from ODE Wronskian integration."""
    gl_x, gl_w = np.polynomial.legendre.leggauss(6)
    gl_t, gl_wt = 0.5 * (gl_x + 1.0), 0.5 * gl_w
    sf_u = 1.0 / float(sf_u_inv)

    def abel_wlog(uk, sv):
        s2 = sv * sv; s3 = s2 * sv; s4 = s2 * s2
        p4i = (1.0 - 8.0*(sv - 4.0)*uk) * (1.0 - 4.0*(sv - 4.0)*uk) * (1.0 - 8.0*(sv + 4.0)*uk + 16.0*((sv - 4.0)**2)*(uk**2))
        p3i = (
            (uk**4)*(5888*s4 - 94208*s3 + 565248*s2 - 1507328*sv + 1507328)
            + (uk**3)*(-4256*s3 + 32640*s2 - 56832*sv - 22528)
            + (uk**2)*(1104*s2 - 2944*sv - 5888)
            + uk*(8 - 122*sv) + 5
        )
        wlog_k = -p3i / (uk * p4i)
        app_d = (-8.0*(sv - 4.0)) / (1.0 - 8.0*(sv - 4.0)*uk)
        return (-0.4)*(5.0/uk + wlog_k - app_d)

    def int_V(u_tgt, sv):
        h = 1e-4
        u_pts = np.linspace(0.0 + 0j, u_tgt, 9)
        lr = 0j; dlr = 0j
        for j in range(8):
            ua, ub = u_pts[j], u_pts[j+1]; du = ub - ua
            for tk, wk in zip(gl_t, gl_wt):
                uk = ua + tk * du
                f0 = abel_wlog(uk, sv)
                df = (-abel_wlog(uk, sv + 2*h) + 8*abel_wlog(uk, sv + h) - 8*abel_wlog(uk, sv - h) + abel_wlog(uk, sv - 2*h)) / (12.0 * h)
                lr += f0 * (wk * du); dlr += df * (wk * du)
        V = np.exp(lr)
        return V, V * abel_wlog(u_tgt, sv), V * dlr

    t1g = np.linspace(-2.0, 2.0, grid_n)
    t2g = np.linspace(-1.8, 1.8, grid_n)
    Z = np.array([[t1 + 0.75j, t2 + 0.85j] for t1 in t1g for t2 in t2g], dtype=np.complex128)
    S, dS = split_sigmoid_np(Z)[:2]
    ext = []
    for k in range(len(Z)):
        _, dV_du, dV_ds = int_V(sf_u * S[k, 0], S[k, 1])
        L0 = dV_du * (sf_u * dS[k, 0])
        L1 = dV_ds * dS[k, 1]
        ext.append({
            "z": [[float(Z[k, 0].real), float(Z[k, 0].imag)], [float(Z[k, 1].real), float(Z[k, 1].imag)]],
            "L": [[float(L0.real), float(L0.imag)], [float(L1.real), float(L1.imag)]],
        })
    exps_2d = [[i, j] for i in range(4) for j in range(4) if (i, j) != (0, 0)]
    res = nd_reconstruct_surface(
        n_dim=2, exps=exps_2d, external_samples=ext, scales=[sf_u, 1.0], max_den=1000, zero_cutoff=1e-4,
    )
    truth = {
        "(1, 0)": "-16", "(1, 1)": "-12", "(2, 0)": "-256", "(2, 1)": "-128", "(2, 2)": "48",
        "(3, 0)": "4096", "(3, 1)": "-3072", "(3, 2)": "768", "(3, 3)": "-64",
    }
    res["exact_all_9_monomials_blind_match"] = (res["recovered_polynomial_monomials"] == truth)
    res["ground_truth_surface"] = "D_phys(u, s) = 1 - (12s+16)u + (48s^2-128s-256)u^2 + (-64s^3+768s^2-3072s+4096)u^3"
    return res




def blind_2d_pg2_o3_wall_reconstruct(grid_n: int = 8) -> Dict[str, Any]:
    """100% blind 2D split-vortex sigmoid recovery of the 2-moduli p_g = 2 O(3) elliptic surface
    S(c, 1, d0) wall-crossing locus Delta_wall(c, d0) = c^6 + 27*c^3*d0 - 54*c^3 purely from
    numerical Weierstrass root-collision gradients on C^2."""
    def wall_from_roots(cv, d0v):
        rts = np.roots([27.0, 4.0 * cv**3 + 54.0 * d0v, 8.0 * cv**3 + 27.0 * d0v**2])
        return (729.0 / 16.0) * ((rts[0] - rts[1]) ** 2)

    sf_c = 0.25
    h = 1e-5
    t1g = np.linspace(-1.6, 1.6, grid_n)
    t2g = np.linspace(-1.6, 1.6, grid_n)
    Z = np.array([[t1 + 0.75j, t2 + 0.85j] for t1 in t1g for t2 in t2g], dtype=np.complex128)
    S, dS = split_sigmoid_np(Z)[:2]
    ext = []
    for k in range(len(Z)):
        cv, d0v = sf_c * S[k, 0], S[k, 1]
        d_dc = (-wall_from_roots(cv + 2*h, d0v) + 8*wall_from_roots(cv + h, d0v)
                - 8*wall_from_roots(cv - h, d0v) + wall_from_roots(cv - 2*h, d0v)) / (12.0 * h)
        d_dd0 = (-wall_from_roots(cv, d0v + 2*h) + 8*wall_from_roots(cv, d0v + h)
                 - 8*wall_from_roots(cv, d0v - h) + wall_from_roots(cv, d0v - 2*h)) / (12.0 * h)
        L0, L1 = d_dc * (sf_c * dS[k, 0]), d_dd0 * dS[k, 1]
        ext.append({
            "z": [[float(Z[k, 0].real), float(Z[k, 0].imag)], [float(Z[k, 1].real), float(Z[k, 1].imag)]],
            "L": [[float(L0.real), float(L0.imag)], [float(L1.real), float(L1.imag)]],
        })
    exps = [[i, j] for i in range(7) for j in range(3) if (i, j) != (0, 0)]
    res = nd_reconstruct_surface(
        n_dim=2, exps=exps, external_samples=ext, scales=[sf_c, 1.0], max_den=1000, zero_cutoff=1e-4,
    )
    truth = {"(3, 0)": "-54", "(3, 1)": "27", "(6, 0)": "1"}
    res["exact_blind_pg2_wall_match"] = (res["recovered_polynomial_monomials"] == truth)
    res["wall_equation"] = "c^6 + 27*c^3*d0 - 54*c^3 = c^3*(c^3 + 27*d0 - 54)"
    return res




# ==============================================================================
# TOOL 8: CEGIS + GROEBNER STANDARD-MONOMIAL QUOTIENT DEFLATION ENGINE
# TOOL 9: LTS v11 DEPENDENCY, REDUCTION & DEAD-END GRAPH ROUTER
# ==============================================================================

CEGIS_REG_PATH = MATH_WS / "cegis_ideal_registry.json"
GRAPH_V11_PATH = MATH_WS / "cert_hypergraph_v11_report.json"


def _load_cegis_registry() -> Dict[str, Any]:
    if CEGIS_REG_PATH.is_file():
        try:
            return json.loads(CEGIS_REG_PATH.read_text(encoding="utf-8"))
        except Exception:
            pass
    return {"targets": {}}


def _save_cegis_registry(reg: Dict[str, Any]):
    CEGIS_REG_PATH.write_text(json.dumps(reg, indent=2), encoding="utf-8")


def cegis_groebner_deflate_step(
    target: str = "pg2_wall2_section_4d",
    var_names: Optional[List[str]] = None,
    max_deg: int = 3,
    reset_ideal: bool = False,
    external_X_train: Optional[List[List[List[float]]]] = None,
    external_X_val: Optional[List[List[List[float]]]] = None,
    max_den: int = 500,
) -> Dict[str, Any]:
    """Run ONE closed-loop CEGIS + Groebner standard-monomial quotient deflation step.
    Persists discovered laws per target in `cegis_ideal_registry.json` so every call
    hunts a genuinely NEW relation orthogonal to the reduced Groebner basis of known laws."""
    import itertools as _it
    import sympy as _sp

    t0 = time.time()
    reg = _load_cegis_registry()
    if reset_ideal or target not in reg["targets"]:
        reg["targets"][target] = {"known_laws": [], "groebner_basis": [], "steps": 0}

    rng = np.random.default_rng(274 + int(reg["targets"][target]["steps"]))
    if external_X_train is not None and external_X_val is not None:
        X_tr = np.array([[complex(c[0], c[1]) for c in row] for row in external_X_train], dtype=np.complex128)
        X_va = np.array([[complex(c[0], c[1]) for c in row] for row in external_X_val], dtype=np.complex128)
        vnames = var_names or [f"x{i}" for i in range(X_tr.shape[1])]
    elif target == "f17_wall_3d":
        vnames = ["A", "B", "C"]
        def _gen(zs):
            u = split_sigmoid_np(zs)[0]
            B = 0.5 * (u - 3.0 / u)
            A = -0.5 * (u + 3.0 / u) - 2.0
            C = 4.0 * A + 8.0
            return np.column_stack([A, B, C])
        X_tr = _gen(rng.uniform(-2.0, 2.0, 48) + 0.75j)
        X_va = _gen(rng.uniform(-2.0, 2.0, 24) + 0.90j)
    elif target == "twisted_cubic_4d":
        vnames = ["x", "y", "z", "w"]
        def _gen(zs):
            t = split_sigmoid_np(zs)[0]
            x = t; y = t**2 - 1.0; z = x + 2.0 * y - 3.0; w = t**3 + t
            return np.column_stack([x, y, z, w])
        X_tr = _gen(rng.uniform(-1.8, 1.8, 60) + 0.75j)
        X_va = _gen(rng.uniform(-1.8, 1.8, 25) + 0.92j)
    else:
        target = "pg2_wall2_section_4d"
        vnames = ["k", "w", "x1", "y1"]
        def _gen2(z1, z2):
            kv = split_sigmoid_np(z1)[0]
            wv = split_sigmoid_np(z2)[0]
            return np.column_stack([kv, wv, kv**2, wv + 2.0 + kv**3])
        X_tr = _gen2(rng.uniform(-1.8, 1.8, 60) + 0.75j, rng.uniform(-1.8, 1.8, 60) + 0.85j)
        X_va = _gen2(rng.uniform(-1.8, 1.8, 25) + 0.90j, rng.uniform(-1.8, 1.8, 25) + 0.95j)

    n_vars = len(vnames)
    syms = _sp.symbols(" ".join(vnames))
    if n_vars == 1:
        syms = (syms,)
    sym_map = {nm: s for nm, s in zip(vnames, syms)}

    known_strs = list(reg["targets"][target]["known_laws"])
    known_polys = [_sp.sympify(s, locals=sym_map) for s in known_strs]
    gb = _sp.groebner(known_polys, *syms, order="grevlex") if known_polys else None
    leading_monoms = [_sp.Poly(g, *syms).LM(order="grevlex") for g in gb] if gb is not None else []

    def _std_monoms(deg: int):
        out = []
        for d in range(deg + 1):
            for comb in _it.combinations_with_replacement(range(n_vars), d):
                e = [0] * n_vars
                for idx in comb:
                    e[idx] += 1
                et = tuple(e)
                if not any(all(et[j] >= lm[j] for j in range(n_vars)) for lm in leading_monoms):
                    out.append(et)
        return out

    def _eval_V(X_pts, exps):
        V = np.ones((X_pts.shape[0], len(exps)), dtype=np.complex128)
        for idx, e in enumerate(exps):
            col = np.ones(X_pts.shape[0], dtype=np.complex128)
            for j, pw in enumerate(e):
                if pw:
                    col = col * (X_pts[:, j] ** pw)
            V[:, idx] = col
        return V

    reg["targets"][target]["steps"] += 1
    for d in range(1, max_deg + 1):
        exps = _std_monoms(d)
        if len(exps) <= 1:
            continue
        V_tr = _eval_V(X_tr, exps)
        A_real = np.vstack([V_tr.real, V_tr.imag])
        cn = np.linalg.norm(A_real, axis=0)
        cn = np.where(cn < 1e-14, 1.0, cn)
        _, sv, Vt = np.linalg.svd(A_real / cn[None, :], full_matrices=False)
        rel_sv = float(sv[-1] / max(sv[0], 1e-15))
        if rel_sv > 1e-8:
            continue

        null_m = sv <= max(1e-8, 100.0 * sv[-1]) * sv[0]
        R = (Vt[null_m, :] / cn[None, :])[:, ::-1].copy()
        row = 0
        for col in range(R.shape[1]):
            if row >= R.shape[0]:
                break
            piv = row + int(np.argmax(np.abs(R[row:, col])))
            if abs(R[piv, col]) < 1e-8:
                continue
            R[[row, piv]] = R[[piv, row]]
            R[row] /= R[row, col]
            for r2 in range(R.shape[0]):
                if r2 != row and abs(R[r2, col]) > 1e-12:
                    R[r2] -= R[r2, col] * R[row]
            row += 1

        for ri in range(R.shape[0] - 1, -1, -1):
            vec = R[ri, ::-1]
            nz = np.abs(vec) > 1e-5 * np.max(np.abs(vec))
            if not np.any(nz):
                continue
            vn = vec / vec[np.where(nz)[0][-1]]
            frs = [Fraction(float(x)).limit_denominator(max_den) if abs(x) > 1e-5 else Fraction(0) for x in vn]
            lcm_d = 1
            for f in frs:
                lcm_d = _sp.ilcm(lcm_d, f.denominator)
            ints = [int(f * lcm_d) for f in frs]
            g_cd = 0
            for iv in ints:
                if iv:
                    g_cd = math.gcd(g_cd, abs(iv))
            if g_cd > 1:
                ints = [iv // g_cd for iv in ints]
            expr = _sp.Integer(0)
            for iv, e in zip(ints, exps):
                if iv:
                    term = _sp.Integer(iv)
                    for sym, pw in zip(syms, e):
                        if pw:
                            term *= sym ** pw
                    expr += term
            vres = float(np.max(np.abs(_eval_V(X_va, exps) @ np.array(ints, dtype=np.float64))))
            is_nov = (gb is None) or (_sp.expand(gb.reduce(expr)[1]) != 0)
            if vres < 1e-6 and is_nov:
                known_polys.append(_sp.expand(expr))
                gb_new = _sp.groebner(known_polys, *syms, order="grevlex")
                reg["targets"][target]["known_laws"] = [str(p) for p in known_polys]
                reg["targets"][target]["groebner_basis"] = [str(g_el) for g_el in gb_new]
                _save_cegis_registry(reg)
                return {
                    "status": "NOVEL_LAW_DISCOVERED",
                    "target": target,
                    "vars": vnames,
                    "law": str(expr),
                    "degree": d,
                    "n_standard_monoms": len(exps),
                    "n_deflated_out": math.comb(n_vars + d, d) - len(exps),
                    "min_rel_sv": rel_sv,
                    "val_max_residual": vres,
                    "known_laws": reg["targets"][target]["known_laws"],
                    "groebner_basis": reg["targets"][target]["groebner_basis"],
                    "elapsed_sec": round(time.time() - t0, 4),
                }

    _save_cegis_registry(reg)
    return {
        "status": "IDEAL_COMPLETE_UP_TO_MAX_DEG",
        "target": target,
        "vars": vnames,
        "max_deg": max_deg,
        "known_laws": reg["targets"][target]["known_laws"],
        "groebner_basis": reg["targets"][target]["groebner_basis"],
        "elapsed_sec": round(time.time() - t0, 4),
    }


def graph_next_frontier_query(refresh: bool = False, top_k: int = 4) -> Dict[str, Any]:
    """Query the LTS v11 dependency, reduction, and dead-end obstruction graph."""
    if refresh or not GRAPH_V11_PATH.is_file():
        eng11 = MATH_WS / "cert_graph_engine11.py"
        if eng11.is_file():
            subprocess.run(["python3", str(eng11)], cwd=str(MATH_WS), capture_output=True, text=True, timeout=60)
    if not GRAPH_V11_PATH.is_file():
        return {"error": "cert_hypergraph_v11_report.json not found; run cert_graph_engine11.py first"}
    rep = json.loads(GRAPH_V11_PATH.read_text(encoding="utf-8"))
    return {
        "version": rep.get("version"),
        "counts": rep.get("counts"),
        "next_frontier_ranked": rep.get("next_frontier_ranked", [])[:top_k],
        "certified_dead_ends": rep.get("certified_dead_ends", []),
        "html_graph_path": str(MATH_WS / "cert_hypergraph_v11_graph.html"),
    }




# ==============================================================================
# TOOL 10: SIEGERT LOGISTIC-GAUGE BLIND RECOVERY ON REAL AESZ CALABI-YAU DATA
# ==============================================================================

def siegert_real_aesz_blind_recover(
    operator_id: str = "ALL",
    tau_r: float = 1.25,
    gamma: float = 0.5,
    n_pts: int = 48,
) -> Dict[str, Any]:
    """100% blind Siegert logistic-gauge soma recovery of real published AESZ Calabi-Yau
    threefold Picard-Fuchs discriminants Delta(t) via 6-pt Gauss-Legendre Abel-Wronskian
    integration and whitened PyTorch L-BFGS with relative-weight noise thresholding."""
    import sympy as _sp
    t_s, Th = _sp.symbols("t Th")

    ops = {
        "AESZ_1_Quintic_X5": Th**4 - 3125*t_s*(Th + _sp.Rational(1,5))*(Th + _sp.Rational(2,5))*(Th + _sp.Rational(3,5))*(Th + _sp.Rational(4,5)),
        "AESZ_3_X33_P5": Th**4 - 729*t_s*(Th + _sp.Rational(1,3))**2*(Th + _sp.Rational(2,3))**2,
        "AESZ_15_deg33_P2xP2": Th**4 - 3*t_s*(3*Th + 1)*(3*Th + 2)*(7*Th**2 + 7*Th + 2) - 72*t_s**2*(3*Th + 5)*(3*Th + 4)*(3*Th + 2)*(3*Th + 1),
        "AESZ_Mirror_X122_Qsqrt5": Th**4 - 4*t_s*(2*Th + 1)**2*(11*Th**2 + 11*Th + 3) - 16*t_s**2*(2*Th + 1)**2*(2*Th + 3)**2,
    }
    targets = list(ops.keys()) if operator_id == "ALL" else [k for k in ops if operator_id.lower() in k.lower()]
    if not targets:
        return {"error": f"Unknown operator_id={operator_id}; choose from ALL or {list(ops.keys())}"}

    gl_x, gl_w = np.polynomial.legendre.leggauss(6)
    gl_t, gl_wt = 0.5 * (gl_x + 1.0), 0.5 * gl_w
    zs = np.linspace(-2.0, 2.0, n_pts) + 0.75j
    w_z = np.exp(-zs)
    D_z = 1.0 + tau_r * w_z + gamma * (w_z ** 2)
    S_arr = 1.0 + 4.0 / D_z
    dS_arr = 4.0 * w_z * (tau_r + 2.0 * gamma * w_z) / (D_z ** 2)

    S_t = torch.tensor(S_arr, dtype=torch.complex128, device=DEVICE)
    dS_t = torch.tensor(dS_arr, dtype=torch.complex128, device=DEVICE)
    B = torch.stack([float(k) * (S_t ** (k - 1)) * dS_t for k in range(1, 4)], dim=1)
    cn = torch.sqrt(torch.mean(torch.abs(B) ** 2, dim=0)).clamp(min=1e-15)
    B_white = B / cn[None, :]

    t0 = time.time()
    out = {}
    all_exact = True
    for name in targets:
        op = ops[name]
        P_th = _sp.Poly(_sp.expand(op), Th)
        c_th = [P_th.coeff_monomial(Th**k) for k in range(5)]
        p3 = _sp.expand(t_s**3 * (c_th[3] + 6*c_th[4]))
        p4 = _sp.expand(t_s**4 * c_th[4])
        Delta = _sp.simplify(p4 / t_s**4)

        p3_fn = _sp.lambdify(t_s, p3, "numpy")
        p4_fn = _sp.lambdify(t_s, p4, "numpy")
        D_poly = _sp.Poly(Delta, t_s)
        deg_d = D_poly.degree()
        rts = np.roots([float(D_poly.coeff_monomial(t_s**k)) for k in range(deg_d, -1, -1)])
        r_min = float(np.min(np.abs(rts)))
        sf = 1.0 / float(max(200, int(math.ceil(25.0 / r_min))))

        def _dlog(tk):
            return ((-p3_fn(tk) / p4_fn(tk)) + 6.0 / tk) / (-2.0)

        t_vals = sf * S_arr
        L_arr = np.zeros(n_pts, dtype=np.complex128)
        for idx, tk in enumerate(t_vals):
            panels = np.linspace(0.0 + 0j, tk, 9)
            lr = 0j
            for j in range(8):
                ta, tb = panels[j], panels[j+1]; dt = tb - ta
                lr += sum(_dlog(ta + gt * dt) * (gw * dt) for gt, gw in zip(gl_t, gl_wt))
            L_arr[idx] = np.exp(lr) * _dlog(tk) * (sf * dS_arr[idx])

        L_t = torch.tensor(L_arr, dtype=torch.complex128, device=DEVICE)
        l_sc = torch.max(torch.abs(L_t)).clamp(min=1e-12)
        w_param = nn.Parameter(torch.zeros(3, dtype=torch.float64, device=DEVICE))
        with torch.no_grad():
            A_r = torch.cat([(B_white / l_sc).real, (B_white / l_sc).imag], dim=0)
            b_r = torch.cat([(L_t / l_sc).real, (L_t / l_sc).imag], dim=0)
            w_param.copy_(torch.linalg.lstsq(A_r, b_r).solution)
        opt = torch.optim.LBFGS([w_param], lr=1.0, max_iter=120, tolerance_grad=1e-16, tolerance_change=1e-16, line_search_fn="strong_wolfe")
        def _closure():
            opt.zero_grad()
            pred = B_white @ w_param.to(torch.complex128)
            loss = 1e6 * torch.mean(torch.abs((pred - L_t) / l_sc) ** 2)
            loss.backward()
            return loss
        opt.step(_closure)

        with torch.no_grad():
            pred = B_white @ w_param.to(torch.complex128)
            fit_res = float(torch.max(torch.abs((pred - L_t) / l_sc)).item())
            w_wh = w_param.detach().cpu().numpy()
            c_raw = (w_param / cn).detach().cpu().numpy()

        w_max = float(np.max(np.abs(w_wh)))
        snapped = [Fraction(1)]
        for k in range(1, 4):
            if abs(w_wh[k - 1]) < 1e-10 * w_max:
                snapped.append(Fraction(0))
            else:
                snapped.append(Fraction(float(c_raw[k - 1]) / (sf ** k)).limit_denominator(1000))
        rec_poly = sum(_sp.Rational(fr.numerator, fr.denominator) * t_s**k for k, fr in enumerate(snapped))
        ex = (_sp.expand(rec_poly - Delta) == 0)
        all_exact = all_exact and ex
        out[name] = {
            "sf": f"1/{int(round(1/sf))}",
            "fit_residual": fit_res,
            "recovered_Delta": str(_sp.expand(rec_poly)),
            "factored_Delta": str(_sp.factor(rec_poly)),
            "exact_match": ex,
        }

    return {
        "device": str(DEVICE),
        "siegert_gauge": {"tau_r": tau_r, "gamma": gamma},
        "all_exact": all_exact,
        "elapsed_sec": round(time.time() - t0, 4),
        "results": out,
    }


TOOLS_MANIFEST = [
    {
        "name": "sigmoid_nn_reconstruct_rule",
        "description": (
            "Train PyTorch SnappedSigmoidRuleNet on the hodge259 split-vortex sigmoid S_{β,γ}(z) "
            "to reconstruct exact rational polynomial rules P(X) from complex strip phase-gradient "
            "samples, optionally enforcing the exact F17 Block-R1 Miracle manifold C = 4(A + 2)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "deg": {"type": "integer", "default": 3},
                "beta": {"type": "number", "default": 1.0},
                "gamma": {"type": "number", "default": 0.5},
                "y0": {"type": "number", "default": 0.75},
                "n_samples": {"type": "integer", "default": 64},
                "enforce_block_r1": {"type": "boolean", "default": True},
                "max_den": {"type": "integer", "default": 10000},
                "noise_std": {"type": "number", "default": 1e-8},
                "synthetic_P_coeffs": {"type": "array", "items": {"type": "string"}},
                "external_samples": {"type": "array", "description": "Optional [{z:[re,im], L:[re,im]}]"},
            },
        },
    },
    {
        "name": "sigmoid_block_r_audit",
        "description": "Exact rational Block R1 (F17 Miracle residual), R2, and R3 (disc(P) square / C3 RM check).",
        "inputSchema": {
            "type": "object",
            "properties": {"coeffs_q": {"type": "array", "items": {"type": "string"}}},
            "required": ["coeffs_q"],
        },
    },
    {
        "name": "sigmoid_vortex_contraction_probe",
        "description": "Verify hodge259 diff-alg identity and R(w) = 1 + 8/(w^2+2w+2) trapping contraction (640/841 < 1).",
        "inputSchema": {
            "type": "object",
            "properties": {
                "w_re": {"type": "number", "default": 1.8},
                "w_im": {"type": "number", "default": 0.0},
                "steps": {"type": "integer", "default": 4},
            },
        },
    },
    {
        "name": "sigmoid_certify_rule_lean4",
        "description": "Emit and optionally Lean-4-kernel-verify a zero-sorry certificate for a reconstructed rule.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "coeffs_q": {"type": "array", "items": {"type": "string"}},
                "compile_in_lean": {"type": "boolean", "default": True},
            },
            "required": ["coeffs_q"],
        },
    },
    {
        "name": "sigmoid_nd_reconstruct_surface",
        "description": (
            "Multivariate n-D (2D/3D/4D/n-D) whitened PyTorch split-vortex sigmoid neural "
            "reconstructor on C^n: recovers exact rational multivariate polynomials from n-D "
            "complex strip gradient samples L(z) = nabla_z log E_P(z)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "n_dim": {"type": "integer", "default": 3},
                "total_deg": {"type": "integer", "default": 4},
                "homogeneous": {"type": "boolean", "default": False},
                "exps": {"type": "array"},
                "external_samples": {"type": "array"},
                "noise_std": {"type": "number", "default": 1e-8},
                "scales": {"type": "array", "items": {"type": "number"}},
            },
        },
    },
    {
        "name": "sigmoid_2d_blind_k3_surface",
        "description": (
            "100% blind 2D split-vortex sigmoid recovery of the entire universal 2-parameter "
            "Rank-4 Heisenberg Non-Kummer K3 discriminant surface D_phys(u, alpha^2) directly "
            "from 2D Abel-Wronskian period-ODE integration on C^2."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "grid_n": {"type": "integer", "default": 9},
                "sf_u_inv": {"type": "integer", "default": 400},
            },
        },
    },
    {
        "name": "sigmoid_2d_blind_pg2_o3_wall",
        "description": (
            "100% blind 2D split-vortex sigmoid recovery of the 2-moduli p_g = 2 O(3) elliptic "
            "surface S(c, 1, d0) wall-crossing locus (10 I_1 -> 5 I_2) purely from numerical "
            "root-collision gradients on C^2."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {"grid_n": {"type": "integer", "default": 8}},
        },
    },
    {
        "name": "sigmoid_cegis_groebner_deflate",
        "description": (
            "Closed-loop CEGIS + Groebner standard-monomial quotient deflation engine: "
            "persists discovered polynomial ideals per target, deflates all redundant multiples, "
            "and extracts genuinely NOVEL algebraic laws validated out-of-sample."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "target": {"type": "string", "default": "pg2_wall2_section_4d"},
                "var_names": {"type": "array", "items": {"type": "string"}},
                "max_deg": {"type": "integer", "default": 3},
                "reset_ideal": {"type": "boolean", "default": False},
                "external_X_train": {"type": "array"},
                "external_X_val": {"type": "array"},
            },
        },
    },
    {
        "name": "graph_next_frontier",
        "description": (
            "Query the LTS-style v11 Hodge dependency, reduction, and dead-end obstruction graph "
            "across all hodge2..hodge273+ Lean 4 modules to prioritize highest-fan-out open targets."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "refresh": {"type": "boolean", "default": False},
                "top_k": {"type": "integer", "default": 4},
            },
        },
    },
    {
        "name": "siegert_real_aesz_blind_recover",
        "description": (
            "100% blind Argon-10/hodge117 Siegert logistic-gauge complex soma recovery of real "
            "published AESZ Calabi-Yau threefold Picard-Fuchs discriminants (AESZ #1 Quintic, "
            "AESZ #3 X_{3,3}, AESZ #15 (3,3) in P^2xP^2, AESZ Mirror X(1,2,2))."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "operator_id": {"type": "string", "default": "ALL"},
                "tau_r": {"type": "number", "default": 1.25},
                "gamma": {"type": "number", "default": 0.5},
                "n_pts": {"type": "integer", "default": 48},
            },
        },
    },
]


def dispatch(name: str, args: Dict[str, Any]) -> Dict[str, Any]:
    if name == "sigmoid_nn_reconstruct_rule":
        return nn_reconstruct_rule(**{k: v for k, v in args.items() if k in (
            "deg", "beta", "gamma", "y0", "n_samples", "enforce_block_r1", "max_den",
            "noise_std", "synthetic_P_coeffs", "external_samples")})
    if name == "sigmoid_block_r_audit":
        return block_r_audit(args["coeffs_q"])
    if name == "sigmoid_vortex_contraction_probe":
        return vortex_contraction_probe(float(args.get("w_re", 1.8)), float(args.get("w_im", 0.0)), int(args.get("steps", 4)))
    if name == "sigmoid_certify_rule_lean4":
        return certify_rule_lean4(args["coeffs_q"], bool(args.get("compile_in_lean", True)))
    if name == "sigmoid_nd_reconstruct_surface":
        return nd_reconstruct_surface(**{k: v for k, v in args.items() if k in (
            "n_dim", "total_deg", "homogeneous", "exps", "external_samples",
            "beta", "gamma", "max_den", "zero_cutoff", "noise_std", "scales")})
    if name == "sigmoid_2d_blind_k3_surface":
        return blind_2d_k3_surface_reconstruct(int(args.get("grid_n", 9)), int(args.get("sf_u_inv", 400)))
    if name == "sigmoid_2d_blind_pg2_o3_wall":
        return blind_2d_pg2_o3_wall_reconstruct(int(args.get("grid_n", 8)))
    if name == "sigmoid_cegis_groebner_deflate":
        return cegis_groebner_deflate_step(**{k: v for k, v in args.items() if k in (
            "target", "var_names", "max_deg", "reset_ideal", "external_X_train", "external_X_val", "max_den")})
    if name == "graph_next_frontier":
        return graph_next_frontier_query(bool(args.get("refresh", False)), int(args.get("top_k", 4)))
    if name == "siegert_real_aesz_blind_recover":
        return siegert_real_aesz_blind_recover(
            str(args.get("operator_id", "ALL")),
            float(args.get("tau_r", 1.25)),
            float(args.get("gamma", 0.5)),
            int(args.get("n_pts", 48)),
        )
    raise ValueError(f"Unknown tool: {name}")


def handle_msg(msg: Dict[str, Any]) -> Optional[Dict[str, Any]]:
    m, rid, params = msg.get("method", ""), msg.get("id", None), msg.get("params") or {}
    if rid is None:
        return None
    try:
        if m == "initialize":
            res = {"protocolVersion": params.get("protocolVersion", "2024-11-05"),
                   "capabilities": {"tools": {"listChanged": False}},
                   "serverInfo": {"name": "sigmoid_rule_nn", "version": "2.3.0"}}
        elif m == "ping":
            res = {}
        elif m == "tools/list":
            res = {"tools": TOOLS_MANIFEST}
        elif m == "tools/call":
            out = dispatch(params.get("name", ""), params.get("arguments") or {})
            res = {"content": [{"type": "text", "text": json.dumps(out, indent=2)}], "isError": False}
        else:
            return {"jsonrpc": "2.0", "id": rid, "error": {"code": -32601, "message": f"Method not found: {m}"}}
        return {"jsonrpc": "2.0", "id": rid, "result": res}
    except Exception as exc:
        return {"jsonrpc": "2.0", "id": rid, "error": {"code": -32603, "message": f"{exc}\n{traceback.format_exc()}"}}


def serve_stdio():
    while True:
        line = sys.stdin.buffer.readline()
        if not line:
            break
        s = line.strip()
        if not s:
            continue
        framed = False
        if s.lower().startswith(b"content-length:"):
            framed = True
            ln = int(s.split(b":", 1)[1].strip())
            while True:
                h = sys.stdin.buffer.readline()
                if not h or h in (b"\r\n", b"\n"):
                    break
            msg = json.loads(sys.stdin.buffer.read(ln).decode("utf-8"))
        else:
            msg = json.loads(s.decode("utf-8"))
        resp = handle_msg(msg)
        if resp is not None:
            raw = json.dumps(resp).encode("utf-8")
            if framed:
                sys.stdout.buffer.write(f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii") + raw)
            else:
                sys.stdout.buffer.write(raw + b"\n")
            sys.stdout.buffer.flush()


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        r1 = nn_reconstruct_rule(enforce_block_r1=True)
        r2 = vortex_contraction_probe(1.8, 0.0, 4)
        r3 = certify_rule_lean4(r1["reconstructed_P_Q"], compile_in_lean=True)
        print("=== SIGMOID-NN RULE RECONSTRUCTOR MCP SELF-TEST ===")
        print("  [1] NN Reconstructed P(X) :", r1["reconstructed_P_Q"], "| exact =", r1["exact_tail_match"], "| R1 =", r1["block_r_audit"]["block_R1_residual"])
        print("  [2] hodge259 Contraction  : diff-alg res =", f"{r2['diff_alg_identity_residual']:.2e}", "| |R'(1.8)| =", round(r2["R_deriv_abs"], 6), "<= 640/841:", r2["under_640_over_841"])
        print("  [3] Lean 4 Cert Verified  :", r3["lean_verified"], f"({r3['elapsed_sec']}s) ->", r3["cert_file"])
        if r3["axioms"]:
            print("      Axioms:", r3["axioms"])
    else:
        serve_stdio()
