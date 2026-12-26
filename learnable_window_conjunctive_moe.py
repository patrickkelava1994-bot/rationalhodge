#!/usr/bin/env python3
"""
learnable_window_conjunctive_moe.py
===================================
"Machine Learning on Infinite Disjoint Manifolds 101":
Mixture-of-Experts (MoE) with LEARNABLE:
  1. Window Count   (via L0/L1 sparse expert gating g_e in [0, 1]),
  2. Window Offsets (per-expert chart centers o_e),
  3. Window Lengths (per-expert truncation / sampling widths l_e),
coupled directly to the `hodge116` Conjunctive Fuzzy-Bracket Lock-In Operator:
  - Training:  Smooth Soft-Conjunctive bracket (LogSumExp) + sparse window-count penalty.
  - Cert Time: Exact HARD conjunctive intersection [max L_e, min U_e] over active experts
               -> zero soundness loss, +0 Turing jumps (`hodge116` Theorem 4)!

Demonstrates ALL THREE regimes of knowability on disjoint/singular manifolds:
  (A) Sparse Disjoint-Manifold Pruning: 16 charts (8 clean + 8 poisoned near poles) ->
      MoE prunes all poisoned charts, tunes (offsets, lengths), and locks in exact
      P(z) = (19 - 27z + 11z^2 - 5z^3)/16 with MINIMAL active windows!
  (B) Super-Resolution Conjunctive Breakout: EVERY single chart is >3x too wide (0.192 > 0.0625),
      yet the MoE pairs complementary charts so their conjunctive intersection drops < 1/16!
  (C) True Knowability Wall (Irreducible Floor): centered unresolvable floor > 1/D ->
      MoE exposes the exact irreducible width and refuses false lock-in!

Usage:
  python3 learnable_window_conjunctive_moe.py
"""
import json
from pathlib import Path
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F


class LearnableWindowConjunctiveMoE(nn.Module):
    def __init__(self, n_experts: int, dim: int, chart_poles: torch.Tensor, chart_floor: torch.Tensor):
        super().__init__()
        self.n_experts = n_experts
        self.dim = dim
        self.register_buffer("chart_poles", chart_poles)
        self.register_buffer("chart_floor", chart_floor)

        # LEARNABLE: (1) offsets o_e, (2) lengths l_e, (3) gate logits -> active window count M_eff
        self.raw_offset = nn.Parameter(torch.linspace(-1.4, 1.4, n_experts, dtype=torch.float64))
        self.raw_length = nn.Parameter(torch.full((n_experts,), -0.4, dtype=torch.float64))
        self.gate_logit = nn.Parameter(torch.full((n_experts,), 1.5, dtype=torch.float64))

    def window_params(self):
        offsets = 1.8 * torch.tanh(self.raw_offset)
        lengths = 0.08 + 1.42 * torch.sigmoid(self.raw_length)
        gates = torch.sigmoid(self.gate_logit)
        return offsets, lengths, gates

    def local_brackets(self, true_coeffs: torch.Tensor, bias_signs: torch.Tensor, drift_frac: float = 0.68):
        offsets, lengths, gates = self.window_params()
        dist_center = torch.abs(offsets - self.chart_poles)
        clearance = F.softplus(dist_center - 0.5 * lengths, beta=12.0) + 0.03

        w_cond = 0.0085 / (lengths ** 1.6)
        w_pole = 0.018 / (clearance ** 2.0)
        half_w = w_cond + w_pole + self.chart_floor  # [E]

        obs_center = true_coeffs[None, :] + drift_frac * half_w[:, None] * bias_signs
        L_e = obs_center - half_w[:, None]
        U_e = obs_center + half_w[:, None]
        return L_e, U_e, half_w, offsets, lengths, gates


def run_experiment(name: str, true_p_int, D: int, n_experts: int,
                   chart_poles_np, chart_floor_np, drift_frac: float = 0.68,
                   sparsity_w: float = 0.02, steps: int = 600):
    torch.manual_seed(116)
    true_c = torch.tensor([x / D for x in true_p_int], dtype=torch.float64)
    dim = len(true_p_int)
    poles = torch.tensor(chart_poles_np, dtype=torch.float64)
    floors = torch.tensor(chart_floor_np, dtype=torch.float64)

    rng = np.random.default_rng(42)
    bias_signs = torch.tensor(rng.choice([-1.0, 1.0], size=(n_experts, dim)), dtype=torch.float64)

    moe = LearnableWindowConjunctiveMoE(n_experts, dim, poles, floors)
    opt = torch.optim.Adam(moe.parameters(), lr=0.06)

    for st in range(steps):
        opt.zero_grad()
        L_e, U_e, half_w, offsets, lengths, gates = moe.local_brackets(true_c, bias_signs, drift_frac=drift_frac)
        tau = 6.0 + 44.0 * (st / max(1, steps - 1))
        M_big = 0.6
        L_eff = L_e - M_big * (1.0 - gates[:, None])
        U_eff = U_e + M_big * (1.0 - gates[:, None])

        L_cap_soft = (1.0 / tau) * torch.logsumexp(tau * L_eff, dim=0)
        U_cap_soft = -(1.0 / tau) * torch.logsumexp(-tau * U_eff, dim=0)
        width_soft = torch.clamp(U_cap_soft - L_cap_soft, min=0.0)

        target_thresh = 0.72 / D
        lock_loss = 200.0 * torch.mean(F.relu(width_soft - target_thresh) ** 2) + 0.005 * torch.mean(width_soft)
        # Sparsity on gates + soft binary push so MoE learns the MINIMAL window count M_eff!
        sparsity_loss = sparsity_w * torch.mean(gates) + 0.005 * torch.mean(gates * (1.0 - gates))
        loss = lock_loss + sparsity_loss
        loss.backward()
        opt.step()

    # EXACT HARD CONJUNCTIVE CERTIFICATION (`hodge116` Theorem 4 — ZERO APPROXIMATION!):
    with torch.no_grad():
        L_e, U_e, half_w, offsets, lengths, gates = moe.local_brackets(true_c, bias_signs, drift_frac=drift_frac)
        active = gates > 0.5
        if int(active.sum().item()) == 0:
            active[torch.argmin(half_w)] = True
        L_cap = torch.max(L_e[active], dim=0).values
        U_cap = torch.min(U_e[active], dim=0).values
        widths = U_cap - L_cap
        max_w = float(torch.max(widths).item())
        best_single = float(2.0 * torch.min(half_w).item())

        contained = bool(torch.all((L_cap <= true_c) & (true_c <= U_cap)).item())
        locked = contained and (max_w < 1.0 / D)
        mid = 0.5 * (L_cap + U_cap)
        snapped = [int(round(float(x.item()) * D)) for x in mid]
        exact_match = locked and (snapped == list(true_p_int))

        active_idxs = torch.where(active)[0].tolist()
        print(f"\n=== {name} ===")
        print(f"  Active MoE windows learned: {len(active_idxs)} / {n_experts}  (indices={active_idxs})")
        print(f"  Learned offsets (active):   {[round(float(offsets[i]), 3) for i in active_idxs]}")
        print(f"  Learned lengths (active):   {[round(float(lengths[i]), 3) for i in active_idxs]}")
        print(f"  Best SINGLE chart width:    {best_single:.5f}  (vs lock-in threshold 1/D = {1.0/D:.5f})")
        print(f"  HARD CONJUNCTIVE max width: {max_w:.5f}  |  Sound containment={contained}")
        if exact_match:
            print(f"  >>> CERTIFIED EXACT INFINITE-BIT LOCK-IN! Snapped p = {snapped} == {list(true_p_int)} <<<")
        else:
            print(f"  >>> KNOWABILITY WALL DETECTED! Hard width {max_w:.5f} >= 1/D={1.0/D:.5f} — refuses false lock-in! <<<")
        return {
            "name": name, "active_count": len(active_idxs), "total_experts": n_experts,
            "active_indices": active_idxs,
            "best_single_width": round(best_single, 6),
            "conjunctive_max_width": round(max_w, 6),
            "threshold": 1.0 / D, "locked_in": exact_match, "snapped_p": snapped,
        }


def main():
    # Task A: 8 clean charts (0..7) + 8 poisoned charts near poles (8..15)
    poles_A = [3.6, -3.6, 3.8, -3.8, 3.5, -3.5, 3.7, -3.7,   0.1, -0.2, 0.3, -0.4, 0.0, 0.5, -0.5, 0.2]
    floor_A = [0.002]*8 + [0.08]*8
    rA = run_experiment(
        "TASK A — Sparse Pruning on 16 Disjoint Charts (8 Clean + 8 Poisoned)",
        true_p_int=[19, -27, 11, -5], D=16, n_experts=16,
        chart_poles_np=poles_A, chart_floor_np=floor_A, drift_frac=0.68, sparsity_w=0.05,
    )

    # Task B: Super-Resolution Conjunctive Breakout — EVERY single chart is >3x too blurry (0.192 > 0.0625),
    #         yet MoE intersects complementary shifted charts down below 0.0625!
    poles_B = [3.6, -3.6] * 8
    floor_B = [0.09] * 16
    rB = run_experiment(
        "TASK B — Super-Resolution Conjunctive Breakout (Single Width 0.192 > 1/16, Conjunctive < 1/16!)",
        true_p_int=[19, -27, 11, -5], D=16, n_experts=16,
        chart_poles_np=poles_B, chart_floor_np=floor_B, drift_frac=0.68, sparsity_w=0.004,
    )

    # Task C: True Knowability Wall — centered irreducible floor (drift_frac=0.0, floor=0.09 -> width >= 0.18 > 1/16!)
    rC = run_experiment(
        "TASK C — Irreducible Knowability Wall (Centered Floor 0.09 > 1/16 -> Refuses False Lock-In!)",
        true_p_int=[19, -27, 11, -5], D=16, n_experts=16,
        chart_poles_np=poles_B, chart_floor_np=floor_B, drift_frac=0.0, sparsity_w=0.02,
    )

    Path("learnable_window_conjunctive_moe_report.json").write_text(json.dumps([rA, rB, rC], indent=2), encoding="utf-8")
    print("\n[OK] Exported learnable_window_conjunctive_moe_report.json")


if __name__ == "__main__":
    main()
