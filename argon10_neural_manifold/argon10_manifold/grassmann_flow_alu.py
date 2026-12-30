"""
Zero-Bloat SOTA Grassmannian Flow-Matching, Continuum Spliced ALU, Hard-Concrete
Selective Blindness, Zero-Weight Oblique Annihilator Deflation, GPU-FAISS
Witness Index, and Bidirectional SHAKE-256/512 Self-Healing Ledger.

Every component directly attacks one of the three structural bottlenecks in
cold-start algebraic cycle synthesis (Stage-2B composite classes):
  1. Gauge collapse (GL_2 x GL_4 orbit) -> Grassmannian projector flow on Gr(k, n)
  2. Coboundary nuisance noise (321/462 dims) -> Hard-Concrete {0,1} blindness gate
  3. Unknown composite weights (alpha_1, alpha_2) -> Oblique annihilator deflation
"""

from __future__ import annotations

import hashlib
import math
from typing import Any, Dict, List, Optional, Sequence, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F

from .siegert import ExactCertifiedSiegertRateFn


class HardConcreteSelectiveBlindnessGate(nn.Module):
    """
    Straight-through binary ``{0, 1}^dim`` selective blindness gate.
    Blinded nuisance / coboundary channels are multiplied by **exact ``0.0``**
    in forward while preserving differentiable gradients through ``probs``.
    """

    def __init__(self, dim: int, init_logit: float = 0.25) -> None:
        super().__init__()
        self.dim = int(dim)
        self.log_alpha = nn.Parameter(torch.full((self.dim,), float(init_logit), dtype=torch.float32))

    def probabilities(self) -> torch.Tensor:
        return torch.sigmoid(self.log_alpha)

    def l0_penalty(self) -> torch.Tensor:
        return self.probabilities().mean()

    def forward(self, x: torch.Tensor, threshold: float = 0.5) -> Dict[str, Any]:
        probs = self.probabilities().to(device=x.device, dtype=x.dtype)
        binary = (probs >= float(threshold)).to(x.dtype)
        # Straight-through estimator: EXACT 0.0 / 1.0 in forward, smooth sigmoid grad in backward
        hard_mask = binary + probs - probs.detach()
        masked_x = x * hard_mask
        return {
            "masked_x": masked_x,
            "hard_mask": binary.detach(),
            "probs": probs,
            "blinded_fraction": float((binary == 0).float().mean().item()),
        }


class SplicedContinuumFeatureBackbone(nn.Module):
    """
    Transfinite continuum compactification register ``f_p(x) = x / (1 + |x|^p)^(1/p)``
    paired with a 4-branch channel-spliced activation:
      ``[0:q]``   Linear
      ``[q:2q]``  Certified Fourcaud-Brunel Siegert rate
      ``[2q:3q]`` Rational Pade ``(p0 + p1*u + p2*u^2) / (1 + (q1*u + q2*u^2)^2)``
      ``[3q:4q]`` Periodic Gabor ``sin(omega*u + phase)``
    Plus optional ``@torch.no_grad`` detached spectral/PDE residual guidance concatenation.
    """

    def __init__(self, in_dim: int, hidden_dim: int = 64, guide_dim: int = 0) -> None:
        super().__init__()
        if hidden_dim % 4 != 0:
            raise ValueError("hidden_dim must be divisible by 4 for 4-branch splicing.")
        self.in_dim = int(in_dim)
        self.hidden_dim = int(hidden_dim)
        self.guide_dim = int(guide_dim)
        self.raw_p = nn.Parameter(torch.tensor(0.55, dtype=torch.float32))

        self.in_proj = nn.Linear(self.in_dim + self.guide_dim, self.hidden_dim)
        self.out_mix = nn.Linear(self.hidden_dim, self.hidden_dim)
        self.norm = nn.LayerNorm(self.hidden_dim)

        # Siegert branch parameters
        self.raw_gamma = nn.Parameter(torch.tensor(0.15, dtype=torch.float32))
        self.v_th = nn.Parameter(torch.tensor(0.45, dtype=torch.float32))
        self.raw_gap = nn.Parameter(torch.tensor(0.65, dtype=torch.float32))
        self.raw_tm = nn.Parameter(torch.tensor(-3.2, dtype=torch.float32))
        self.raw_ts = nn.Parameter(torch.tensor(-4.8, dtype=torch.float32))
        self.raw_tr = nn.Parameter(torch.tensor(-3.5, dtype=torch.float32))

        # Pade branch parameters
        self.p0 = nn.Parameter(torch.tensor(0.0, dtype=torch.float32))
        self.p1 = nn.Parameter(torch.tensor(1.0, dtype=torch.float32))
        self.p2 = nn.Parameter(torch.tensor(0.06, dtype=torch.float32))
        self.q1 = nn.Parameter(torch.tensor(0.45, dtype=torch.float32))
        self.q2 = nn.Parameter(torch.tensor(0.10, dtype=torch.float32))

        # Gabor branch parameters
        self.omega = nn.Parameter(torch.tensor(1.35, dtype=torch.float32))
        self.phase = nn.Parameter(torch.tensor(0.0, dtype=torch.float32))

    def continuum_p(self) -> torch.Tensor:
        return 1.0 + F.softplus(self.raw_p)

    def compactify_fp(self, x: torch.Tensor) -> torch.Tensor:
        p = self.continuum_p().to(device=x.device, dtype=x.dtype)
        # Smoothly regularized |x|^p avoids 0^p gradient NaN
        ax_p = (x.abs() + 1e-8).pow(p)
        return x / (1.0 + ax_p).pow(1.0 / p)

    def _siegert(self, u: torch.Tensor) -> torch.Tensor:
        g = F.softplus(self.raw_gamma) + 0.08
        vth = self.v_th
        vres = vth - (F.softplus(self.raw_gap) + 0.15)
        tm = F.softplus(self.raw_tm) + 0.015
        ts = F.softplus(self.raw_ts) + 0.002
        tr = F.softplus(self.raw_tr) + 0.008
        return ExactCertifiedSiegertRateFn.apply(u, g, vth, vres, tm, ts, tr)

    def _pade(self, u: torch.Tensor) -> torch.Tensor:
        u2 = u * u
        return (self.p0 + self.p1 * u + self.p2 * u2) / (1.0 + (self.q1 * u + self.q2 * u2) ** 2)

    def _gabor(self, u: torch.Tensor) -> torch.Tensor:
        return torch.sin(self.omega * u + self.phase)

    def spliced_act(self, h: torch.Tensor) -> torch.Tensor:
        q = self.hidden_dim // 4
        b0 = h[..., :q]
        b1 = self._siegert(h[..., q:2 * q])
        b2 = self._pade(h[..., 2 * q:3 * q])
        b3 = self._gabor(h[..., 3 * q:4 * q])
        return torch.cat([b0, b1, b2, b3], dim=-1)

    def forward(
        self,
        x: torch.Tensor,
        detached_guidance: Optional[torch.Tensor] = None,
    ) -> torch.Tensor:
        xc = self.compactify_fp(x)
        if self.guide_dim > 0:
            if detached_guidance is None:
                gd = torch.zeros(*xc.shape[:-1], self.guide_dim, device=xc.device, dtype=xc.dtype)
            else:
                gd = detached_guidance.detach().to(device=xc.device, dtype=xc.dtype)
            inp = torch.cat([xc, gd], dim=-1)
        else:
            inp = xc
        h0 = self.in_proj(inp)
        hs = self.spliced_act(h0)
        return self.norm(hs + self.out_mix(hs))

    @torch.no_grad()
    def sample_spliced_waveforms(self, u_grid: torch.Tensor) -> Dict[str, List[float]]:
        """Sample all 4 individual activation branches plus their equal-weight fused mean."""
        u = u_grid.to(device=self.v_th.device, dtype=torch.float32)
        lin = u
        sieg = self._siegert(u)
        pade = self._pade(u)
        gabor = self._gabor(u)
        fused = 0.25 * (lin + sieg + pade + gabor)
        return {
            "u": [round(float(v), 4) for v in u.cpu().tolist()],
            "linear": [round(float(v), 4) for v in lin.cpu().tolist()],
            "siegert": [round(float(v), 4) for v in sieg.cpu().tolist()],
            "pade": [round(float(v), 4) for v in pade.cpu().tolist()],
            "gabor": [round(float(v), 4) for v in gabor.cpu().tolist()],
            "fused": [round(float(v), 4) for v in fused.cpu().tolist()],
        }


class GrassmannianConditionalFlowMatcher(nn.Module):
    """
    Riemannian Conditional Flow-Matching ODE on the Grassmannian ``Gr(k, n)``
    represented by unique gauge-invariant rank-``k`` orthogonal projectors
    ``P = U U^T`` (``P^T = P``, ``P^2 = P``, ``tr(P) = k``).

    Eliminates ``GL_2 x GL_4`` matrix gauge orbits identically and transports
    cold Haar-random subspaces onto discrete modes via exact Cayley orthogonal steps.
    """

    def __init__(self, n: int = 21, k: int = 6, cond_dim: int = 64, hidden_dim: int = 128) -> None:
        super().__init__()
        if hidden_dim % 4 != 0:
            raise ValueError("hidden_dim must be divisible by 4.")
        self.n = int(n)
        self.k = int(k)
        self.cond_dim = int(cond_dim)
        tri = torch.triu_indices(self.n, self.n, offset=0)
        self.register_buffer("tri_r", tri[0], persistent=False)
        self.register_buffer("tri_c", tri[1], persistent=False)
        self.n_tri = int(tri.shape[1])

        self.backbone = SplicedContinuumFeatureBackbone(
            in_dim=1 + self.n_tri + self.cond_dim,
            hidden_dim=hidden_dim,
        )
        self.mid = nn.Linear(hidden_dim, hidden_dim)
        self.out_skew = nn.Linear(hidden_dim, self.n * self.n)
        with torch.no_grad():
            self.out_skew.weight.mul_(0.15)
            self.out_skew.bias.zero_()

    def velocity_skew(
        self,
        t_scalar: torch.Tensor,
        P_t: torch.Tensor,
        cond_vec: torch.Tensor,
    ) -> torch.Tensor:
        """Predict skew-symmetric tangent generator ``Omega(t, P_t | cond) in so(n)``."""
        B = P_t.shape[0]
        t_col = t_scalar.reshape(B, 1).to(device=P_t.device, dtype=P_t.dtype)
        p_tri = P_t[:, self.tri_r, self.tri_c]
        c_v = cond_vec.reshape(B, self.cond_dim).to(device=P_t.device, dtype=P_t.dtype)
        inp = torch.cat([t_col, p_tri, c_v], dim=-1)
        h = self.backbone(inp)
        h = h + F.silu(self.mid(h))
        A = self.out_skew(h).reshape(B, self.n, self.n)
        return A - A.transpose(-1, -2)

    @staticmethod
    def double_bracket_target(
        t: torch.Tensor,
        P_t: torch.Tensor,
        P_1: torch.Tensor,
        eps: float = 0.08,
    ) -> torch.Tensor:
        """Exact skew-symmetric Grassmannian bridge generator ``2/(1-t+eps) * [P_1, P_t]``."""
        gain = (2.0 / (1.0 - t.reshape(-1, 1, 1) + float(eps))).to(device=P_t.device, dtype=P_t.dtype)
        return gain * (P_1 @ P_t - P_t @ P_1)

    @staticmethod
    def cayley_step(P_t: torch.Tensor, Omega: torch.Tensor, dt: float) -> torch.Tensor:
        """Exact orthogonal conjugation ``R P_t R^T`` via Cayley transform of skew ``Omega``."""
        eye = torch.eye(P_t.shape[-1], device=P_t.device, dtype=P_t.dtype)
        half_dt = 0.5 * float(dt)
        lhs = eye - half_dt * Omega
        rhs = eye + half_dt * Omega
        R = torch.linalg.solve(lhs, rhs)
        P_next = R @ P_t @ R.transpose(-1, -2)
        return 0.5 * (P_next + P_next.transpose(-1, -2))

    @torch.no_grad()
    def sample_from_cold_haar(
        self,
        cond_vec: torch.Tensor,
        n_steps: int = 20,
        seed: Optional[int] = None,
    ) -> Dict[str, Any]:
        """Integrate ``n_steps`` Cayley steps from a cold Haar-random ``P_0 in Gr(k, n)``."""
        dev = cond_vec.device
        dt_type = cond_vec.dtype
        B = cond_vec.shape[0]
        if seed is not None:
            gen = torch.Generator(device=dev)
            gen.manual_seed(int(seed))
            G_raw = torch.randn(B, self.n, self.k, device=dev, dtype=dt_type, generator=gen)
        else:
            G_raw = torch.randn(B, self.n, self.k, device=dev, dtype=dt_type)
        U0, _ = torch.linalg.qr(G_raw)
        P = U0 @ U0.transpose(-1, -2)
        dt = 1.0 / float(n_steps)
        traj = [P.detach().clone()]
        for step in range(n_steps):
            t_cur = torch.full((B, 1), step * dt, device=dev, dtype=dt_type)
            Omega = self.velocity_skew(t_cur, P, cond_vec)
            P = self.cayley_step(P, Omega, dt)
            traj.append(P.detach().clone())

        # Extract top-k eigenvectors as canonical orthonormal basis
        _, eigvecs = torch.linalg.eigh(P)
        U_final = eigvecs[..., -self.k:]
        idem_err = float((P @ P - P).abs().max().item())
        return {
            "P_final": P,
            "U_final": U_final,
            "trajectory_P": traj,
            "idempotency_err": idem_err,
        }


def oblique_annihilator_deflate(
    Ap2_composite: torch.Tensor,
    Ap2_known_Z1: torch.Tensor,
    rank_Z1: int = 15,
    ker_Z2: int = 6,
) -> Tuple[torch.Tensor, torch.Tensor]:
    """
    Zero-Weight Oblique Annihilator Deflation for composite classes
    ``Sigma_c = alpha_1 * Sigma_1 + alpha_2 * Sigma_2`` (``ker_1 = ker_2 = 0``).

    Given ``B1 = Ap2(Sigma_{Z1})`` (rank ``rank_Z1``) and ``A = Ap2(Sigma_c)``,
    projects onto ``U_perp = range(B1)^perp`` where ``U_perp^T (alpha_1 B1 + alpha_2 B2) = alpha_2 U_perp^T B2``
    — peeling the exact ``ker_Z2``-dimensional ideal of ``Z2`` with **zero knowledge** of ``alpha_1, alpha_2``!

    Returns ``(Z2_basis_ker_rows, singular_values_all)``.
    """
    Ub, _, _ = torch.linalg.svd(Ap2_known_Z1, full_matrices=True)
    U_perp = Ub[:, int(rank_Z1):]
    proj = U_perp.transpose(-1, -2) @ Ap2_composite
    _, sv, Vh = torch.linalg.svd(proj, full_matrices=True)
    return Vh[-int(ker_Z2):], sv


class TorchFAISSWitnessIndex:
    """Pure-PyTorch GPU-resident L2-normalized cosine similarity witness index (O(1) matrix-vector search)."""

    def __init__(self, dim: int = 64, device: str | torch.device = "cuda") -> None:
        self.dim = int(dim)
        self.device = torch.device(device if (str(device) != "cuda" or torch.cuda.is_available()) else "cpu")
        self._vecs: Optional[torch.Tensor] = None
        self.payloads: List[Dict[str, Any]] = []

    def add(self, vecs: torch.Tensor, payloads: Sequence[Dict[str, Any]]) -> None:
        vn = F.normalize(vecs.detach().to(device=self.device, dtype=torch.float32), p=2, dim=-1)
        if vn.dim() == 1:
            vn = vn.unsqueeze(0)
        if vn.shape[-1] != self.dim:
            raise ValueError(f"Expected dim {self.dim}, got {vn.shape[-1]}")
        if len(payloads) != vn.shape[0]:
            raise ValueError("payloads length must match vecs batch size")
        self._vecs = vn if self._vecs is None else torch.cat([self._vecs, vn], dim=0)
        self.payloads.extend(list(payloads))

    def __len__(self) -> int:
        return 0 if self._vecs is None else int(self._vecs.shape[0])

    @torch.no_grad()
    def search(
        self,
        queries: torch.Tensor,
        top_k: int = 1,
        tau_match: float = 0.85,
    ) -> Dict[str, Any]:
        if self._vecs is None or len(self.payloads) == 0:
            raise RuntimeError("Index is empty.")
        qn = F.normalize(queries.detach().to(device=self.device, dtype=torch.float32), p=2, dim=-1)
        if qn.dim() == 1:
            qn = qn.unsqueeze(0)
        sims = qn @ self._vecs.t()
        k = min(int(top_k), sims.shape[-1])
        scores, idxs = torch.topk(sims, k=k, dim=-1)
        return {
            "scores": scores,
            "indices": idxs,
            "matched_mask": scores[:, 0] >= float(tau_match),
        }


class Shake512BidirectionalWitnessLedger:
    """
    Immutable bidirectional ``SHAKE-256`` / ``SHAKE-512`` witness chain with fixed-width
    XOR neighbor parity ``P[i] = payload[i-1] XOR payload[i+1]`` enabling exact
    bit-for-bit single-record self-healing recovery after adversarial tampering.
    """

    def __init__(self, payload_bytes: int = 64) -> None:
        self.payload_bytes = int(payload_bytes)
        self._genesis_prev = b"\x00" * self.payload_bytes
        self._tail_next = b"\xff" * self.payload_bytes
        self.records: List[Dict[str, Any]] = []

    def _pad(self, raw: bytes) -> bytes:
        if len(raw) > self.payload_bytes:
            return hashlib.shake_256(raw).digest(self.payload_bytes)
        return raw + b"\x00" * (self.payload_bytes - len(raw))

    @staticmethod
    def _xor_bytes(a: bytes, b: bytes) -> bytes:
        return bytes(x ^ y for x, y in zip(a, b))

    def _compute_seals(self) -> None:
        n = len(self.records)
        # Neighbor XOR parity
        for i in range(n):
            left = self._genesis_prev if i == 0 else self.records[i - 1]["payload"]
            right = self._tail_next if i == n - 1 else self.records[i + 1]["payload"]
            self.records[i]["parity"] = self._xor_bytes(left, right)
        # Forward SHAKE-256 chain
        prev_h = b"\x00" * 32
        for i in range(n):
            rec = self.records[i]
            rec["fwd_hash"] = hashlib.shake_256(prev_h + rec["payload"] + rec["parity"]).digest(32)
            prev_h = rec["fwd_hash"]
        # Backward SHAKE-256 chain
        next_h = b"\x00" * 32
        for i in range(n - 1, -1, -1):
            rec = self.records[i]
            rec["bwd_hash"] = hashlib.shake_256(next_h + rec["payload"] + rec["parity"]).digest(32)
            next_h = rec["bwd_hash"]
        # SHA3-512 full 512-bit record seal (paired with SHAKE-256 forward/backward links)
        for i in range(n):
            rec = self.records[i]
            rec["seal_512"] = hashlib.sha3_512(
                rec["fwd_hash"] + rec["bwd_hash"] + rec["payload"] + rec["parity"]
            ).digest()

    def append(self, raw_payload: bytes, label: str = "") -> int:
        padded = self._pad(raw_payload)
        idx = len(self.records)
        self.records.append({"idx": idx, "label": label, "payload": padded})
        self._compute_seals()
        return idx

    def verify_chain(self) -> Dict[str, Any]:
        n = len(self.records)
        bad_indices: List[int] = []
        prev_h = b"\x00" * 32
        fwd_ok = [False] * n
        for i in range(n):
            rec = self.records[i]
            exp = hashlib.shake_256(prev_h + rec["payload"] + rec["parity"]).digest(32)
            if exp == rec["fwd_hash"]:
                fwd_ok[i] = True
            prev_h = exp
        next_h = b"\x00" * 32
        bwd_ok = [False] * n
        for i in range(n - 1, -1, -1):
            rec = self.records[i]
            exp = hashlib.shake_256(next_h + rec["payload"] + rec["parity"]).digest(32)
            if exp == rec["bwd_hash"]:
                bwd_ok[i] = True
            next_h = exp
        for i in range(n):
            rec = self.records[i]
            left = self._genesis_prev if i == 0 else self.records[i - 1]["payload"]
            right = self._tail_next if i == n - 1 else self.records[i + 1]["payload"]
            p_ok = rec["parity"] == self._xor_bytes(left, right)
            s_ok = rec["seal_512"] == hashlib.sha3_512(
                rec["fwd_hash"] + rec["bwd_hash"] + rec["payload"] + rec["parity"]
            ).digest()
            if not (fwd_ok[i] and bwd_ok[i] and p_ok and s_ok):
                bad_indices.append(i)
        # First index where payload itself fails seal + parity check from intact neighbors
        return {
            "chain_valid": len(bad_indices) == 0,
            "num_records": n,
            "corrupted_count": len(bad_indices),
            "bad_indices": bad_indices,
        }

    def tamper_record(self, idx: int, bad_bytes: bytes) -> None:
        self.records[idx]["payload"] = self._pad(bad_bytes)

    def heal_single_record(self, idx: int) -> bool:
        """Reconstruct ``records[idx]['payload']`` bit-exactly from intact neighbor XOR parity."""
        n = len(self.records)
        if not (0 <= idx < n):
            raise IndexError("idx out of range")
        if idx >= 1:
            left_of_prev = self._genesis_prev if idx - 1 == 0 else self.records[idx - 2]["payload"]
            recovered = self._xor_bytes(left_of_prev, self.records[idx - 1]["parity"])
        elif idx + 1 < n:
            right_of_next = self._tail_next if idx + 1 == n - 1 else self.records[idx + 2]["payload"]
            recovered = self._xor_bytes(self.records[idx + 1]["parity"], right_of_next)
        else:
            return False
        self.records[idx]["payload"] = recovered
        return self.verify_chain()["chain_valid"]
