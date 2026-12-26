#!/usr/bin/env python3
"""
interlaced_bossfight_feedback_loop.py
=====================================
Cyclic 3-Boss Interlaced Soft-MoE Feedback Loop (Boss A1 <-> Boss B2 <-> Boss C):
  - Boss A1 (Track A): Q(sqrt(5))-RM witness M_A (A^2 - A - I = 0)
  - Boss B2 (Track B): X_27^3 Wall #3 Q(sqrt(-3)) Fricke CM (B^2 + 3I = 0)
  - Boss C  (Track C): Commutation [A, B] = 0 -> Q(i, sqrt(-15)) subset Q(zeta_60)
                       matching `hodge130`'s order-4 subfield coset H_{60,4} = {1,17,49,53}!
"""
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

DEVICE = torch.device("cuda" if torch.cuda.is_available() else "cpu")


def spectral_entropy_and_rank(mat: torch.Tensor):
    s = torch.linalg.svdvals(mat)
    p = (s ** 2) / (torch.sum(s ** 2) + 1e-12)
    H = -torch.sum(p * torch.log(p + 1e-12))
    return H, torch.exp(H)


class InterlacedBossfightFeedbackLoop(nn.Module):
    def __init__(self, init_A: np.ndarray, init_B: np.ndarray):
        super().__init__()
        I2 = np.eye(2, dtype=np.float64)
        self.register_buffer("base_A", torch.tensor(np.kron(init_A, I2), dtype=torch.float64))
        self.register_buffer("base_B", torch.tensor(init_B, dtype=torch.float64))
        self.register_buffer("I4", torch.eye(4, dtype=torch.float64))
        self.delta_A = nn.Parameter(torch.zeros((4, 4), dtype=torch.float64))
        self.delta_B = nn.Parameter(torch.zeros((4, 4), dtype=torch.float64))
        self.experts = nn.ModuleList([nn.Linear(16, 16, bias=False, dtype=torch.float64) for _ in range(3)])
        for ex in self.experts:
            nn.init.eye_(ex.weight)
            ex.weight.data *= 0.05
        self.router = nn.Linear(16, 3, dtype=torch.float64)

    def moe_feedback(self, X: torch.Tensor) -> torch.Tensor:
        flat = X.reshape(1, 16)
        gates = F.softmax(self.router(flat), dim=-1)
        return sum(gates[0, k] * self.experts[k](flat) for k in range(3)).reshape(4, 4)

    def forward(self):
        A_raw = self.base_A + self.delta_A
        B_state = self.base_B + self.delta_B + 0.15 * self.moe_feedback(A_raw)
        A_state = A_raw + 0.10 * self.moe_feedback(0.5 * (A_raw + B_state))
        return A_state, B_state


def main():
    torch.manual_seed(2026)
    rep = json.loads(Path("bossfight_moe_feedback_report.json").read_text())
    M_A_4th = np.array(rep["boss_a1_ambient_audit"]["candidate_4th_dir_M"], dtype=np.float64)
    T27_4x4 = np.array(rep["boss_b2_vieta_entropy"]["T27_sample_4x4"], dtype=np.float64)
    OP_CM3 = np.kron(np.eye(2), np.array([[0.0, -3.0], [1.0, 0.0]]))
    B_init = 0.25 * T27_4x4 + 0.75 * OP_CM3

    loop = InterlacedBossfightFeedbackLoop(M_A_4th, B_init).to(DEVICE)
    opt = torch.optim.Adam(loop.parameters(), lr=0.04)

    for _ in range(240):
        opt.zero_grad()
        A_s, B_s = loop()
        loss_RM5 = torch.mean((A_s @ A_s - A_s - loop.I4) ** 2)
        loss_CM3 = torch.mean((B_s @ B_s + 3.0 * loop.I4) ** 2)
        loss_comm = torch.mean((A_s @ B_s - B_s @ A_s) ** 2)
        H_joint, r_eff = spectral_entropy_and_rank(torch.cat([A_s, B_s], dim=1))
        (10.0 * loss_RM5 + 10.0 * loss_CM3 + 15.0 * loss_comm + 0.02 * H_joint).backward()
        opt.step()

    with torch.no_grad():
        A_f, B_f = loop()
        rm_res = float(torch.max(torch.abs(A_f @ A_f - A_f - loop.I4)).item())
        cm_res = float(torch.max(torch.abs(B_f @ B_f + 3.0 * loop.I4)).item())
        co_res = float(torch.max(torch.abs(A_f @ B_f - B_f @ A_f)).item())
        H_f, r_f = spectral_entropy_and_rank(torch.cat([A_f, B_f], dim=1))

    print(f"[INFO] Interlaced 3-Boss Feedback Loop on {DEVICE}:")
    print(f"  Boss A1 ||A^2 - A - I||_inf = {rm_res:.3e}")
    print(f"  Boss B2 ||B^2 + 3I||_inf    = {cm_res:.3e}")
    print(f"  Boss C  ||[A, B]||_inf      = {co_res:.3e}")
    print(f"  Joint H_spec = {float(H_f):.4f} | r_eff = {float(r_f):.4f}")
    Path("interlaced_bossfight_report.json").write_text(json.dumps({
        "rm5_res": rm_res, "cm3_res": cm_res, "comm_res": co_res,
        "H_spec": float(H_f), "r_eff": float(r_f),
    }, indent=2))


if __name__ == "__main__":
    main()
