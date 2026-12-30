"""
Programmable Siegert-Pade-Gabor Activation Bank, Cone-Guarded Plasticity
Controller, and Argon-10 Hodge Rung / Blind-Cone Router.

Designed for the Master-PyTorch <-> Zero-Oracle Dual-WASM architecture:
  - ``SiegertPadeGaborActivationBank`` learns a differentiable mixture of
    linear, Fourcaud-Brunel Siegert rate, rational Pade, and periodic Gabor
    bases and exports a quantized 256-entry Q16.16 lookup table (``act_lut``)
    for flashing directly into Layer-1 WASM memory (``0x1000..0x13FF``).
  - ``ConeGuardedPlasticityController`` allows learnable preconditioning /
    local plasticity on gradients ``g_true`` while enforcing the strict
    descent-cone guard ``<g_mod, g_true> >= c_cone * ||g_true||^2``. Any
    violation (e.g., sign-flip cheat or NaN/Inf) trips ``trigger_sanity_reset``.
  - ``Argon10HodgeRungRouter`` predicts discrete Hodge algebraic rung
    (0 = Rung-1 Plane P^2, 1 = Rung-2 Non-CI Scroll S(2,2), 2 = Non-Algebraic)
    plus an auxiliary binary blind-cone classification head.
"""

from __future__ import annotations

from typing import Any, Dict, List, Optional

import torch
import torch.nn as nn
import torch.nn.functional as F

from .siegert import ExactCertifiedSiegertRateFn


class SiegertPadeGaborActivationBank(nn.Module):
    """Differentiable Siegert + Rational Pade + Periodic Gabor activation basis."""

    def __init__(
        self,
        init_a: tuple[float, float, float, float] = (0.35, 0.45, 0.18, 0.12),
    ) -> None:
        super().__init__()
        # Linear, Siegert, Pade, Gabor mixture weights
        self.a_lin = nn.Parameter(torch.tensor(init_a[0], dtype=torch.float32))
        self.a_sieg = nn.Parameter(torch.tensor(init_a[1], dtype=torch.float32))
        self.a_pade = nn.Parameter(torch.tensor(init_a[2], dtype=torch.float32))
        self.a_gabor = nn.Parameter(torch.tensor(init_a[3], dtype=torch.float32))

        # Certified Siegert parameters (mapped through softplus/exp for positivity)
        self.raw_gamma = nn.Parameter(torch.tensor(0.1, dtype=torch.float32))
        self.v_th = nn.Parameter(torch.tensor(0.55, dtype=torch.float32))
        self.raw_gap = nn.Parameter(torch.tensor(0.65, dtype=torch.float32))
        self.raw_tm = nn.Parameter(torch.tensor(-3.2, dtype=torch.float32))
        self.raw_ts = nn.Parameter(torch.tensor(-4.8, dtype=torch.float32))
        self.raw_tr = nn.Parameter(torch.tensor(-3.5, dtype=torch.float32))

        # Rational Pade numerator/denominator parameters: (p0 + p1*u + p2*u^2) / (1 + (q1*u + q2*u^2)^2)
        self.p0 = nn.Parameter(torch.tensor(0.0, dtype=torch.float32))
        self.p1 = nn.Parameter(torch.tensor(1.0, dtype=torch.float32))
        self.p2 = nn.Parameter(torch.tensor(0.08, dtype=torch.float32))
        self.q1 = nn.Parameter(torch.tensor(0.45, dtype=torch.float32))
        self.q2 = nn.Parameter(torch.tensor(0.12, dtype=torch.float32))

        # Periodic Gabor parameters: sin(omega * u + phase)
        self.omega = nn.Parameter(torch.tensor(1.25, dtype=torch.float32))
        self.phase = nn.Parameter(torch.tensor(0.0, dtype=torch.float32))

    def _siegert_branch(self, u: torch.Tensor) -> torch.Tensor:
        g = F.softplus(self.raw_gamma) + 0.08
        vth = self.v_th
        vres = vth - (F.softplus(self.raw_gap) + 0.15)
        tm = F.softplus(self.raw_tm) + 0.015
        ts = F.softplus(self.raw_ts) + 0.002
        tr = F.softplus(self.raw_tr) + 0.008
        return ExactCertifiedSiegertRateFn.apply(u, g, vth, vres, tm, ts, tr)

    def forward(self, u: torch.Tensor) -> torch.Tensor:
        sieg = self._siegert_branch(u)
        u2 = u * u
        pade = (self.p0 + self.p1 * u + self.p2 * u2) / (1.0 + (self.q1 * u + self.q2 * u2) ** 2)
        gabor = torch.sin(self.omega * u + self.phase)
        return self.a_lin * u + self.a_sieg * sieg + self.a_pade * pade + self.a_gabor * gabor

    @torch.no_grad()
    def export_q16_lut(
        self,
        u_min: float = -4.0,
        u_max: float = 4.0,
        num_entries: int = 256,
    ) -> List[int]:
        """Quantize ``self(u)`` on ``[u_min, u_max]`` into Q16.16 signed 32-bit integers."""
        if num_entries <= 1:
            raise ValueError("num_entries must be > 1")
        dev = self.a_lin.device
        dt = self.a_lin.dtype
        grid = torch.linspace(u_min, u_max, num_entries, device=dev, dtype=dt)
        vals = self.forward(grid)
        q16 = torch.clamp(torch.round(vals * 65536.0), min=-float(1 << 30), max=float(1 << 30))
        return [int(x) for x in q16.to(torch.int64).cpu().tolist()]


class ConeGuardedPlasticityController(nn.Module):
    """
    Learnable preconditioner / local plasticity operator ``P_theta`` guarded by
    the strict descent cone ``<g_mod, g_true> >= c_cone * ||g_true||^2``.
    """

    def __init__(self, dim: int = 32, init_scale: float = 0.05, mu_skew: float = 0.05) -> None:
        super().__init__()
        self.dim = int(dim)
        self.mu_skew = float(mu_skew)
        self.B_factor = nn.Parameter(torch.randn(self.dim, self.dim) * init_scale)
        self.Skew_raw = nn.Parameter(torch.randn(self.dim, self.dim) * init_scale)

    def preconditioner_matrix(self) -> torch.Tensor:
        eye = torch.eye(self.dim, device=self.B_factor.device, dtype=self.B_factor.dtype)
        spd = self.B_factor.t() @ self.B_factor
        skew = self.Skew_raw - self.Skew_raw.t()
        return eye + spd + self.mu_skew * skew

    def apply_with_cone_guard(
        self,
        g_true: torch.Tensor,
        c_cone: float = 0.15,
        unsafe_override: Optional[torch.Tensor] = None,
    ) -> Dict[str, Any]:
        """Apply ``P_theta`` (or optional ``unsafe_override``) and enforce strict descent cone."""
        flat_g = g_true.reshape(-1)
        if flat_g.numel() != self.dim:
            raise ValueError(f"Expected gradient of length {self.dim}, got {flat_g.numel()}")

        if unsafe_override is not None:
            g_mod_flat = unsafe_override.reshape(-1)
        else:
            P = self.preconditioner_matrix().to(device=flat_g.device, dtype=flat_g.dtype)
            g_mod_flat = P @ flat_g

        g_norm_sq = float(torch.dot(flat_g, flat_g).detach().item())
        gm_norm = float(torch.linalg.norm(g_mod_flat.detach()).item())
        finite_ok = bool(torch.isfinite(g_mod_flat).all().item()) and bool(torch.isfinite(flat_g).all().item())

        if not finite_ok:
            return {
                "g_mod": g_mod_flat.reshape_as(g_true),
                "cone_ok": False,
                "cos_sim": 0.0,
                "trigger_sanity_reset": True,
            }

        inner = float(torch.dot(g_mod_flat, flat_g).detach().item())
        if g_norm_sq == 0.0:
            cone_ok = True
            cos_sim = 1.0
        else:
            cone_ok = inner >= float(c_cone) * g_norm_sq
            denom = (g_norm_sq ** 0.5) * max(gm_norm, 1e-12)
            cos_sim = inner / denom

        return {
            "g_mod": g_mod_flat.reshape_as(g_true),
            "cone_ok": cone_ok,
            "cos_sim": float(cos_sim),
            "trigger_sanity_reset": not cone_ok,
        }


class Argon10HodgeRungRouter(nn.Module):
    """
    Rung router classifying Hodge inputs into:
      - ``0``: Rung-1 Plane ``P^2``
      - ``1``: Rung-2 Non-CI Scroll ``S(2,2)``
      - ``2``: Non-Algebraic / Stall
    plus a binary blind-cone head (Algebraic ``m=8`` vs Random Non-Algebraic).
    """

    def __init__(
        self,
        in_dim: int = 32,
        hidden_dim: int = 64,
        use_spg_activation: bool = True,
    ) -> None:
        super().__init__()
        self.in_dim = int(in_dim)
        self.hidden_dim = int(hidden_dim)
        self.use_spg_activation = bool(use_spg_activation)

        self.lift = nn.Linear(self.in_dim, self.hidden_dim)
        if self.use_spg_activation:
            self.act: nn.Module = SiegertPadeGaborActivationBank()
        else:
            self.act = nn.ReLU()
        self.proj = nn.Linear(self.hidden_dim, self.hidden_dim)
        self.norm = nn.LayerNorm(self.hidden_dim)
        self.rung_head = nn.Linear(self.hidden_dim, 3)
        self.blind_cone_head = nn.Linear(self.hidden_dim, 2)

    def forward(self, x: torch.Tensor) -> Dict[str, torch.Tensor]:
        h = self.act(self.lift(x))
        h = self.norm(h + self.proj(h))
        return {
            "hidden": h,
            "rung_logits": self.rung_head(h),
            "blind_cone_logits": self.blind_cone_head(h),
        }
