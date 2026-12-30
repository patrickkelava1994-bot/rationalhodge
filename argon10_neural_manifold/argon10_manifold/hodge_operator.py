"""
Three-Block ``64 + 64 + 13 = 141`` Hexeract Hodge-Variation Operator Surrogate.

Maps the fixed rational quotient basis ``R_6 ~= Q^141`` losslessly into three 64D
``Q_6`` hypercube resolvent blocks (``axis_fwht`` exact mode), applies blockwise
linear/spin-style mixing, and reads out ``R_10 ~= Q^21`` via a bias-free linear map.

Claim boundary (Audit §4-§5): This network is purely a structured numerical surrogate /
preconditioner ``A_theta``. It never chooses the quotient basis or modifies the exact
rational matrix ``M_Delta in Q^{21 x 141}``, which remains the sole mathematical truth.
"""

from __future__ import annotations

from typing import Tuple

import torch
import torch.nn as nn

from .topology_pde import CompactifiedHypercubeResolventCoupling


class ThreeBlockHexeractHodgeOperatorSurrogate(nn.Module):
    """Lossless ``R^141 <-> R^64 (+) R^64 (+) R^13`` operator learner for ``M_Delta : R_6 -> R_10``."""

    def __init__(self, in_dim: int = 141, out_dim: int = 21, initial_eta: float = 0.08) -> None:
        super().__init__()
        if in_dim != 141 or out_dim != 21:
            raise ValueError("Quartic fourfold Hodge variation requires in_dim=141 and out_dim=21.")
        self.in_dim = in_dim
        self.out_dim = out_dim

        # Three exact axis-anisotropic FWHT Q_6 resolvent blocks (zero bias -> strictly linear!)
        self.block0 = CompactifiedHypercubeResolventCoupling(
            channels=64, hypercube_dim=6, initial_eta=initial_eta, resolvent_mode="axis_fwht"
        )
        self.block1 = CompactifiedHypercubeResolventCoupling(
            channels=64, hypercube_dim=6, initial_eta=initial_eta, resolvent_mode="axis_fwht"
        )
        self.block2 = CompactifiedHypercubeResolventCoupling(
            channels=64, hypercube_dim=6, initial_eta=initial_eta, resolvent_mode="axis_fwht"
        )
        self.mix_0 = nn.Linear(64, 64, bias=False)
        self.mix_1 = nn.Linear(64, 64, bias=False)
        self.mix_2 = nn.Linear(13, 13, bias=False)
        self.readout = nn.Linear(141, 21, bias=False)

        with torch.no_grad():
            self.mix_0.weight.copy_(torch.eye(64))
            self.mix_1.weight.copy_(torch.eye(64))
            self.mix_2.weight.copy_(torch.eye(13))

    @staticmethod
    def split_141_to_blocks(x: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        """Bijectively split ``(..., 141)`` into ``((..., 64), (..., 64), (..., 64))`` (last 51 slots zero-padded)."""
        if x.shape[-1] != 141:
            raise ValueError(f"Expected last dim 141, got {x.shape[-1]}")
        b0 = x[..., :64]
        b1 = x[..., 64:128]
        pad = torch.zeros((*x.shape[:-1], 51), device=x.device, dtype=x.dtype)
        b2 = torch.cat([x[..., 128:141], pad], dim=-1)
        return b0, b1, b2

    @staticmethod
    def merge_blocks_to_141(b0: torch.Tensor, b1: torch.Tensor, b2: torch.Tensor) -> torch.Tensor:
        """Inverse of ``split_141_to_blocks``, recovering all 141 coordinates losslessly."""
        return torch.cat([b0, b1, b2[..., :13]], dim=-1)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        b0, b1, b2 = self.split_141_to_blocks(x)
        r0, _ = self.block0(b0)
        r1, _ = self.block1(b1)
        r2, _ = self.block2(b2)
        h = self.merge_blocks_to_141(self.mix_0(r0), self.mix_1(r1), self.mix_2(r2[..., :13]))
        return self.readout(h)

    def effective_operator_matrix(self) -> torch.Tensor:
        """Extract the exact linear operator matrix ``A_theta`` of shape ``(21, 141)`` represented by ``self``."""
        p = self.readout.weight
        eye = torch.eye(self.in_dim, device=p.device, dtype=p.dtype)
        return self.forward(eye).t()
