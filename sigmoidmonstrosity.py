#!/usr/bin/env python3
"""
sigmoid_bridged_transfinite_tower.py
====================================
Countable Sigmoid-Bridged Transfinite Tower (`D_0 ->[f_1] D_1 ->[f_1] D_2`):
  - Level 0: e_0 = 1 / N                              (Bernoulli polynomial scale)
  - Level 1: e_1 = odds(f_1(1/e_0)) = e^{-N}          (Instanton / modular q-scale)
  - Level 2: e_2 = odds(f_1(1/e_1)) = e^{-e^N}        (Doubly-exponential Stokes scale)
  - Multiplication across (Level 0 x Level 1) = EXACT 2D Causal Convolution (`F.conv2d`)!
  - Multi-stage Sigmoid-Bridge Scale-Whitened Backprop peels & locks exact rational
    coefficients across ALL 3 transfinite levels down to float64 machine precision!
"""
import json
import math
from pathlib import Path

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F


DEVICE = torch.device("cuda" if torch.cuda.is_available() else "cpu")


def sigmoid_bridge_odds(x: torch.Tensor) -> torch.Tensor:
    """Exact Sigmoid Bridge: c = f_1(x) = 1 + 4/(1 + e^{-x}) -> odds(c) = (5 - c)/(c - 1) == e^{-x},
    switching smoothly to overflow-free Hardy-field germ exp(-x) for x > 30."""
    x_c = torch.clamp(x, max=500.0)
    c = 1.0 + 4.0 / (1.0 + torch.exp(-torch.clamp(x_c, max=30.0)))
    odds_sig = (5.0 - c) / (c - 1.0)
    return torch.where(x_c <= 30.0, odds_sig, torch.exp(-x_c))


class Transseries2DNumber:
    """2-Level Sigmoid-Bridged Transfinite Number over (e_0 = 1/N, e_1 = e^{-N}).
    Multiplication is EXACT grouped 2D causal convolution (`F.conv2d`)!"""

    def __init__(self, coeffs: torch.Tensor, N_cut: float):
        self.coeffs = coeffs  # (..., K0+1, K1+1)
        self.N = float(N_cut)
        self.K0 = coeffs.shape[-2] - 1
        self.K1 = coeffs.shape[-1] - 1

    def __mul__(self, other: "Transseries2DNumber") -> "Transseries2DNumber":
        a, b = self.coeffs, other.coeffs
        orig_shape = a.shape[:-2]
        H, W = self.K0 + 1, self.K1 + 1
        a_flat = a.reshape(-1, 1, H, W)
        b_flat = b.reshape(-1, 1, H, W)
        B = a_flat.shape[0]
        a_pad = F.pad(a_flat, (self.K1, 0, self.K0, 0))
        b_flip = torch.flip(b_flat, dims=[-2, -1])
        out = F.conv2d(a_pad.reshape(1, B, H + self.K0, W + self.K1), b_flip, groups=B)
        return Transseries2DNumber(out.reshape(*orig_shape, H, W), self.N)


def solve_level_backprop(basis_cols: torch.Tensor, y_target: torch.Tensor, steps: int = 60) -> torch.Tensor:
    scales = torch.std(basis_cols, dim=0)
    scales = torch.where(scales < 1e-12, torch.ones_like(scales), scales)
    X_norm = basis_cols / scales.unsqueeze(0)
    w_norm = nn.Parameter(torch.zeros(basis_cols.shape[1], dtype=torch.float64, device=basis_cols.device))
    opt = torch.optim.LBFGS(
        [w_norm], lr=1.0, max_iter=steps,
        tolerance_grad=1e-16, tolerance_change=1e-16, line_search_fn="strong_wolfe",
    )

    def closure():
        opt.zero_grad()
        loss = torch.mean((X_norm @ w_norm - y_target) ** 2)
        loss.backward()
        return loss

    opt.step(closure)
    return w_norm.detach() / scales


def main():
    torch.manual_seed(2026)
    print(f"[INFO] Running Countable Sigmoid-Bridged Transfinite Tower on {DEVICE}")

    # 1. Verify Exact 2D Causal Convolution (`F.conv2d`) over (Level 0 x Level 1)
    A2 = Transseries2DNumber(torch.tensor([[[1.0, 2.0], [3.0, -1.0]]], dtype=torch.float64, device=DEVICE), 4.0)
    B2 = Transseries2DNumber(torch.tensor([[[2.0, -3.0], [1.0, 4.0]]], dtype=torch.float64, device=DEVICE), 4.0)
    C2 = A2 * B2
    assert np.allclose(C2.coeffs[0].cpu().numpy(), [[2.0, 1.0], [7.0, -5.0]])
    print(f"  [2D Conv] C[r, s] = {C2.coeffs[0].cpu().tolist()} == [[2, 1], [7, -5]] [EXACT!]")

    # 2. 3-Level Sigmoid-Bridged Peeling Extractor (D_0 ->[f_1] D_1 ->[f_1] D_2)
    D_lat = 4
    p0_true = torch.tensor([7.0 / 4, -5.0 / 4, 3.0 / 4], dtype=torch.float64, device=DEVICE)
    q1_true = torch.tensor([11.0 / 4, -6.0 / 4, 9.0 / 4], dtype=torch.float64, device=DEVICE)
    q2_true = torch.tensor([-3.0 / 4, 5.0 / 4], dtype=torch.float64, device=DEVICE)

    def eval_tower(N_vec: torch.Tensor) -> torch.Tensor:
        e0 = 1.0 / N_vec
        e1 = sigmoid_bridge_odds(1.0 / e0)
        e2 = sigmoid_bridge_odds(1.0 / e1)
        return (
            (p0_true[0] + p0_true[1] * e0 + p0_true[2] * (e0 ** 2))
            + (q1_true[0] * e1 + q1_true[1] * (e1 ** 2) + q1_true[2] * (e1 ** 3))
            + (q2_true[0] * e2 + q2_true[1] * (e2 ** 2))
        )

    # Stage 1 (Level 0: 1/N)
    N0 = torch.linspace(22.0, 55.0, 50, dtype=torch.float64, device=DEVICE)
    e0_0 = 1.0 / N0
    p0_est = solve_level_backprop(torch.stack([torch.ones_like(e0_0), e0_0, e0_0 ** 2], dim=1), eval_tower(N0))
    p0_snap = torch.round(p0_est * D_lat) / D_lat
    err0 = float(torch.max(torch.abs(p0_est - p0_true)).item())

    # Stage 2 (Cross Sigmoid Bridge 0 -> 1: e_1 = e^{-N})
    N1 = torch.linspace(3.2, 6.5, 50, dtype=torch.float64, device=DEVICE)
    e0_1 = 1.0 / N1
    e1_1 = sigmoid_bridge_odds(1.0 / e0_1)
    res1 = (eval_tower(N1) - (p0_snap[0] + p0_snap[1] * e0_1 + p0_snap[2] * (e0_1 ** 2))) / e1_1
    q1_est = solve_level_backprop(torch.stack([torch.ones_like(e1_1), e1_1, e1_1 ** 2], dim=1), res1)
    q1_snap = torch.round(q1_est * D_lat) / D_lat
    err1 = float(torch.max(torch.abs(q1_est - q1_true)).item())

    # Stage 3 (Cross Sigmoid Bridge 1 -> 2: e_2 = e^{-e^N})
    N2 = torch.linspace(0.3, 1.8, 50, dtype=torch.float64, device=DEVICE)
    e0_2 = 1.0 / N2
    e1_2 = sigmoid_bridge_odds(1.0 / e0_2)
    e2_2 = sigmoid_bridge_odds(1.0 / e1_2)
    res2 = (
        eval_tower(N2)
        - (p0_snap[0] + p0_snap[1] * e0_2 + p0_snap[2] * (e0_2 ** 2))
        - (q1_snap[0] * e1_2 + q1_snap[1] * (e1_2 ** 2) + q1_snap[2] * (e1_2 ** 3))
    ) / e2_2
    q2_est = solve_level_backprop(torch.stack([torch.ones_like(e2_2), e2_2], dim=1), res2)
    q2_snap = torch.round(q2_est * D_lat) / D_lat
    err2 = float(torch.max(torch.abs(q2_est - q2_true)).item())

    assert torch.equal(p0_snap, p0_true) and torch.equal(q1_snap, q1_true) and torch.equal(q2_snap, q2_true)
    print(f"  [Level 0: 1/N     ] snap*4={(p0_snap*4).int().cpu().tolist()} | max_err={err0:.3e} | LOCKED")
    print(f"  [Level 1: e^{{-N}}  ] snap*4={(q1_snap*4).int().cpu().tolist()} | max_err={err1:.3e} | LOCKED")
    print(f"  [Level 2: e^{{-e^N}}] snap*4={(q2_snap*4).int().cpu().tolist()} | max_err={err2:.3e} | LOCKED")

    report = {
        "conv2d_check": C2.coeffs[0].cpu().tolist(),
        "level0_1_over_N": {"snap_x4": (p0_snap * 4).int().cpu().tolist(), "max_err": err0},
        "level1_exp_neg_N": {"snap_x4": (q1_snap * 4).int().cpu().tolist(), "max_err": err1},
        "level2_exp_neg_exp_N": {"snap_x4": (q2_snap * 4).int().cpu().tolist(), "max_err": err2},
    }
    Path("sigmoid_bridged_transfinite_tower_report.json").write_text(json.dumps(report, indent=2))
    print("[OK] Saved sigmoid_bridged_transfinite_tower_report.json")


if __name__ == "__main__":
    main()
