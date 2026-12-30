#!/usr/bin/env python3
"""
SymmetryBreakerSigmoidNet v2:
- 16-term B_12 unilateral tail subtraction + 2-generator (A, P) anchor synthesis
- Hard 5D -> 1D symmetry-breaker projection (Delta_15 = 5 * Delta_24)
- Dual PyTorch float64 forward(): Toric Amoeba head + Punctured 3-Ellipsoid sl_2 Gauss-Manin head
- Emits zero-sorry Lean 4 lock-in certificate `SymmetryBreakerNNLockInCert.lean`
"""
from fractions import Fraction as F
import json
import math
from pathlib import Path
import torch
import torch.nn as nn

GRID44 = 1 << 44


def build_two_generator_anchors(K: int = 16):
    def trigamma_short(a: F):
        x = a + K
        B = (F(1, 6), F(-1, 30), F(1, 42), F(-1, 30), F(5, 66))
        partial = sum((F(1, 1) / (a + j) ** 2 for j in range(K)), F(0))
        up = partial + F(1, 1) / x + F(1, 2) / (x ** 2)
        up += sum((b / (x ** (2 * j + 3)) for j, b in enumerate(B)), F(0))
        return up - F(691, 2730) / (x ** 13), up

    def machin_pi_sq(terms: int = 32):
        def atan_iv(inv_q: int):
            acc, s0, s1 = F(0), F(0), F(0)
            for j in range(terms):
                acc += F((-1) ** j, (2 * j + 1) * (inv_q ** (2 * j + 1)))
                if j == terms - 2: s0 = acc
                if j == terms - 1: s1 = acc
            return min(s0, s1), max(s0, s1)
        a5_lo, a5_hi = atan_iv(5)
        a239_lo, a239_hi = atan_iv(239)
        return (16 * a5_lo - 4 * a239_hi) ** 2, (16 * a5_hi - 4 * a239_lo) ** 2

    A_lo, A_hi = trigamma_short(F(1, 3))
    P_lo, P_hi = machin_pi_sq(32)
    recon = {
        1: (5 * A_lo - F(4, 3) * P_hi, 5 * A_hi - F(4, 3) * P_lo),
        2: (A_lo, A_hi),
        3: (F(1, 2) * P_lo, F(1, 2) * P_hi),
        4: (F(4, 3) * P_lo - A_hi, F(4, 3) * P_hi - A_lo),
        5: (F(16, 3) * P_lo - 5 * A_hi, F(16, 3) * P_hi - 5 * A_lo),
    }
    brackets = {}
    for k, (lo, hi) in recon.items():
        n_lo = (lo.numerator * GRID44) // lo.denominator
        n_hi = (hi.numerator * GRID44 + hi.denominator - 1) // hi.denominator
        brackets[k] = (n_lo, n_hi)
    return brackets


class SymmetryBreakerSigmoidNet(nn.Module):
    """5D anchors -> 1D symmetry-breaker -> (Toric Amoeba head, Punctured 3-Ellipsoid GM head)."""

    def __init__(self):
        super().__init__()
        # Toric amoeba sigmoid head
        self.a = nn.Parameter(torch.tensor([0.15, -0.15], dtype=torch.float64))
        self.b = nn.Parameter(torch.tensor([-0.50,  0.50], dtype=torch.float64))
        self.w = nn.Parameter(torch.tensor([1.20, -1.20], dtype=torch.float64))
        self.c = nn.Parameter(torch.tensor([0.80, -0.80], dtype=torch.float64))
        # Punctured 3-ellipsoid (a_e, b_e, c_e) head (kept strictly separated from discriminant neck)
        self.e_scale = nn.Parameter(torch.tensor([0.10, 0.20, 0.30], dtype=torch.float64))
        self.e_shift = nn.Parameter(torch.tensor([-1.0, 0.0, 1.0], dtype=torch.float64))

    @staticmethod
    def gm_matrix(x, y, z):
        d = 2.0 * (x - y) * (x - z)
        row0 = torch.stack([-x / d, 1.0 / d], dim=-1)
        row1 = torch.stack([(y * z - x * y - x * z) / d, x / d], dim=-1)
        return torch.stack([row0, row1], dim=-2)

    def forward(self, x_anchors: torch.Tensor):
        x16, x13, _, x23, x56 = x_anchors.unbind(dim=-1)
        delta_15 = x16 - x56
        delta_24 = x13 - x23
        z_break = (5.0 * delta_15 + delta_24) / 26.0

        # Head 1: Toric amoeba
        sig = torch.sigmoid(self.a * z_break.unsqueeze(-1) + self.b)
        uv = self.w * sig + self.c
        u, v = uv[..., 0], uv[..., 1]
        r1, r2 = torch.exp(u), torch.exp(v)
        sides = torch.stack([torch.ones_like(r1), r1, r2, 0.12 * r1 * r2], dim=-1)
        margin = torch.sum(sides, dim=-1) - 2.0 * torch.max(sides, dim=-1).values

        # Head 2: Punctured 3-ellipsoid sl_2 Gauss-Manin connection
        abc = self.e_shift + torch.tanh(self.e_scale * z_break.unsqueeze(-1)) * 0.25
        ae, be, ce = abc[..., 0], abc[..., 1], abc[..., 2]
        Aa = self.gm_matrix(ae, be, ce)
        Ab = self.gm_matrix(be, ce, ae)
        disc_neck = torch.abs((ae - be) * (be - ce) * (ce - ae))
        tr_Aa = Aa[..., 0, 0] + Aa[..., 1, 1]

        return {
            "z_break": z_break,
            "u": u, "v": v, "r1": r1, "r2": r2, "margin": margin,
            "abc": abc, "disc_neck": disc_neck, "tr_Aa": tr_Aa,
        }


def main():
    here = Path(__file__).resolve().parent
    brackets = build_two_generator_anchors(K=16)
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    x_mid = torch.tensor(
        [(brackets[k][0] + 0.5) / GRID44 for k in [1, 2, 3, 4, 5]],
        dtype=torch.float64, device=device,
    )

    model = SymmetryBreakerSigmoidNet().to(device)
    opt = torch.optim.Adam(model.parameters(), lr=0.05)

    for _ in range(400):
        opt.zero_grad()
        out = model(x_mid)
        loss_amoeba = torch.relu(0.95 - out["margin"]) ** 2 + 0.08 * (out["u"] ** 2 + out["v"] ** 2)
        loss_neck = torch.relu(1.5 - out["disc_neck"]) ** 2
        (loss_amoeba + 0.1 * loss_neck).backward()
        opt.step()

    with torch.no_grad():
        out = model(x_mid)
        z_val = float(out["z_break"].item())
        u_val, v_val = float(out["u"].item()), float(out["v"].item())
        r1_val, r2_val = float(out["r1"].item()), float(out["r2"].item())
        m_val = float(out["margin"].item())
        abc_val = [float(x) for x in out["abc"].tolist()]
        neck_val = float(out["disc_neck"].item())
        tr_val = float(out["tr_Aa"].item())

    G20 = 1 << 20
    r1_lo, r1_hi = math.floor(r1_val * G20) - 1, math.ceil(r1_val * G20) + 1
    r2_lo, r2_hi = math.floor(r2_val * G20) - 1, math.ceil(r2_val * G20) + 1

    report = {
        "version": "v2_16term_amoeba_ellipsoid",
        "device": str(device),
        "forward_output": {
            "z_break": z_val,
            "u": u_val, "v": v_val, "r1": r1_val, "r2": r2_val,
            "amoeba_margin": m_val,
            "ellipsoid_abc": abc_val,
            "discriminant_neck": neck_val,
            "gm_trace_Aa": tr_val,
        },
        "dyadic_2_20_box": {"r1": [r1_lo, r1_hi, G20], "r2": [r2_lo, r2_hi, G20]},
    }
    (here / "symmetry_breaker_nn_report.json").write_text(json.dumps(report, indent=2))
    print(f"SymmetryBreakerSigmoidNet v2 ({device}): z_break={z_val:.6f} | amoeba_margin={m_val:.5f} | disc_neck={neck_val:.5f} | tr(Aa)={tr_val:.2e}")

    lean_code = f"""import Mathlib

set_option autoImplicit false

namespace CycleHesse.SymmetryBreakerNN

theorem symmetry_breaker_latent_margin
    (x16 x13 x23 x56 : ℚ)
    (h16 : ({brackets[1][0]} : ℚ) / {GRID44} < x16 ∧ x16 < ({brackets[1][1]} : ℚ) / {GRID44})
    (h13 : ({brackets[2][0]} : ℚ) / {GRID44} < x13 ∧ x13 < ({brackets[2][1]} : ℚ) / {GRID44})
    (h23 : ({brackets[4][0]} : ℚ) / {GRID44} < x23 ∧ x23 < ({brackets[4][1]} : ℚ) / {GRID44})
    (h56 : ({brackets[5][0]} : ℚ) / {GRID44} < x56 ∧ x56 < ({brackets[5][1]} : ℚ) / {GRID44}) :
    (7 : ℚ) < (5 * (x16 - x56) + (x13 - x23)) / 26 := by
  linarith [h16.1, h13.1, h23.2, h56.2]

theorem nn_amoeba_interior_lock_in
    (r1 r2 : ℚ)
    (hr1 : ({r1_lo} : ℚ) / {G20} < r1 ∧ r1 < ({r1_hi} : ℚ) / {G20})
    (hr2 : ({r2_lo} : ℚ) / {G20} < r2 ∧ r2 < ({r2_hi} : ℚ) / {G20}) :
    (1 : ℚ) / 2 < r1 + r2 + (3 / 25 : ℚ) * (r1 * r2) - 1 ∧
    (1 : ℚ) / 2 < 1 + r2 + (3 / 25 : ℚ) * (r1 * r2) - r1 ∧
    (1 : ℚ) / 2 < 1 + r1 + (3 / 25 : ℚ) * (r1 * r2) - r2 ∧
    (1 : ℚ) / 2 < 1 + r1 + r2 - (3 / 25 : ℚ) * (r1 * r2) := by
  have hprod_lo : (({r1_lo} : ℚ) / {G20}) * (({r2_lo} : ℚ) / {G20}) < r1 * r2 := by
    nlinarith [hr1.1, hr2.1]
  have hprod_hi : r1 * r2 < (({r1_hi} : ℚ) / {G20}) * (({r2_hi} : ℚ) / {G20}) := by
    nlinarith [hr1.1, hr1.2, hr2.1, hr2.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hr1.1, hr1.2, hr2.1, hr2.2, hprod_lo, hprod_hi]

end CycleHesse.SymmetryBreakerNN

#print axioms CycleHesse.SymmetryBreakerNN.symmetry_breaker_latent_margin
#print axioms CycleHesse.SymmetryBreakerNN.nn_amoeba_interior_lock_in
"""
    (here / "SymmetryBreakerNNLockInCert.lean").write_text(lean_code)
    print("Updated SymmetryBreakerNNLockInCert.lean + symmetry_breaker_nn_report.json")


if __name__ == "__main__":
    main()
