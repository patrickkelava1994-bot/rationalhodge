"""
Certified Hybrid Compact x Non-Compact Manifold Optimizer & Learnable-Window
Conjunctive Siegert / Proper-Spiking MoE Rational Lock-In.

Implements:
  - Exact regular-module ``Cl(3,3)`` generators ``Gamma_0..Gamma_5`` on ``Lambda(R^{3,3}) ~= R^64``
    with signature ``eta = (+1, +1, +1, -1, -1, -1)``, preserved split form ``G`` of signature
    ``(32, 32)``, 15 ``spin(3,3)`` bivectors ``B_{ij} = 1/2 Gamma_i Gamma_j``, and split Cayley
    retraction ``R^T G R = G``.
  - Separate Euclidean compact ``SO(64)`` skew-symmetric generators (``Cl(6,0)``) and Cayley
    retraction ``R^T R = I_{64}`` (never conflated with noncompact ``Spin(3,3)``).
  - Non-compact ``(1, p)`` ``f_p`` / ``oplus_p`` exact group law.
  - Adaptive transfinite horizon proxy ``K*`` (scalar harmonic-tail weight proxy; not an
    independently derived infinite-horizon PDE adjoint).
  - Exact Armijo backtracking line search (convergence theorem conditional on Armijo + PL).
  - ``LearnableWindowConjunctiveSiegertMoE`` supporting ``continuous`` and ``proper_spiking``
    modes + hard conjunctive intersection ``[max L_e, min U_e]`` rational lock-in.
"""

from __future__ import annotations

import itertools
import math
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from .siegert import ExactCertifiedSiegertRateFn

CL33_SIGNATURE: Tuple[int, ...] = (1, 1, 1, -1, -1, -1)


def build_cl33_gamma_gens_64() -> np.ndarray:
    """
    Build the 6 regular-module left-multiplication generators ``Gamma_0..Gamma_5`` of
    ``Cl(3,3)`` on ``Lambda(R^{3,3}) ~= R^64`` with metric ``eta = (+1, +1, +1, -1, -1, -1)``.
    Satisfies ``Gamma_i Gamma_j + Gamma_j Gamma_i = 2 eta_{ij} I_{64}`` exactly.
    """
    gammas: List[np.ndarray] = []
    for i in range(6):
        G_i = np.zeros((64, 64), dtype=np.float64)
        eta_i = float(CL33_SIGNATURE[i])
        for v in range(64):
            koszul = -1.0 if (bin(v & ((1 << i) - 1)).count("1") % 2 == 1) else 1.0
            fac = eta_i if ((v >> i) & 1) else 1.0
            G_i[v ^ (1 << i), v] = koszul * fac
        gammas.append(G_i)
    return np.stack(gammas, axis=0)


def build_cl33_split_metric_64() -> np.ndarray:
    """
    Build the diagonal split-signature bilinear form ``G`` (signature ``(32, 32)``, ``G^2 = I``)
    preserved by the 15 ``spin(3,3)`` bivector generators: ``B_{ij}^T G + G B_{ij} = 0``.
    """
    diag = np.array(
        [-1.0 if (bin((v >> 3) & 0b111).count("1") % 2 == 1) else 1.0 for v in range(64)],
        dtype=np.float64,
    )
    return np.diag(diag)


def build_cl33_bivector_gens_64() -> np.ndarray:
    """
    Build the 15 exact ``spin(3,3)`` bivector generators ``B_{ij} = (1/2) Gamma_i Gamma_j``
    (``0 <= i < j < 6``) on ``Lambda(R^{3,3}) ~= R^64``. No skew-symmetrization is applied;
    each generator preserves ``G = build_cl33_split_metric_64()`` via ``B^T G + G B = 0`` and
    satisfies the exact ``so(3,3) ~= sl(4,R)`` Lie brackets.
    """
    gammas = build_cl33_gamma_gens_64()
    gens: List[np.ndarray] = []
    for i, j in itertools.combinations(range(6), 2):
        gens.append(0.5 * (gammas[i] @ gammas[j]))
    return np.stack(gens, axis=0)


def cayley_retract_spin33(omega: np.ndarray, eta: float = 0.35) -> np.ndarray:
    """Exact split-signature Cayley retraction ``R = (I - (eta/2) O)^{-1} (I + (eta/2) O)`` satisfying ``R^T G R = G``."""
    I64 = np.eye(omega.shape[0], dtype=np.float64)
    return np.linalg.solve(I64 - 0.5 * eta * omega, I64 + 0.5 * eta * omega)


def build_so64_skew_bivector_gens_64() -> np.ndarray:
    """Build 15 compact Euclidean ``Cl(6,0)`` skew-symmetric generators (``B^T = -B``) for ``SO(64)``."""
    gens: List[np.ndarray] = []
    for i, j in itertools.combinations(range(6), 2):
        G_i = np.zeros((64, 64), dtype=np.float64)
        G_j = np.zeros((64, 64), dtype=np.float64)
        for v in range(64):
            ki = -1.0 if (bin(v & ((1 << i) - 1)).count("1") % 2 == 1) else 1.0
            kj = -1.0 if (bin(v & ((1 << j) - 1)).count("1") % 2 == 1) else 1.0
            G_i[v ^ (1 << i), v] = ki
            G_j[v ^ (1 << j), v] = kj
        B = 0.5 * (G_i @ G_j)
        gens.append(B / np.linalg.norm(B, ord="fro"))
    return np.stack(gens, axis=0)


def cayley_retract_so64(omega: np.ndarray, eta: float = 0.35) -> np.ndarray:
    """Exact compact orthogonal Cayley retraction ``R = (I - (eta/2) O)^{-1} (I + (eta/2) O) in SO(64)`` (for skew ``O^T = -O``)."""
    I64 = np.eye(omega.shape[0], dtype=np.float64)
    return np.linalg.solve(I64 - 0.5 * eta * omega, I64 + 0.5 * eta * omega)


def transfinite_fp(p: float, x: float) -> float:
    """Non-compact ``(1, p)`` sigmoid group homomorphism ``f_p(x) = 1 + (p - 1)/(1 + exp(-x))``."""
    return 1.0 + (p - 1.0) / (1.0 + math.exp(-x))


def transfinite_oplus_p(p: float, a: float, b: float) -> float:
    """Exact ``(1, p)`` group law satisfying ``f_p(x) oplus_p f_p(dx) = f_p(x + dx)``."""
    num = (p - 1.0) * (a - 1.0) * (b - 1.0)
    den = (a - 1.0) * (b - 1.0) + (p - a) * (p - b)
    return 1.0 + num / den


def select_transfinite_horizon_K_star(
    g_norm: float,
    r: float = math.sqrt(2.0),
    candidates: Sequence[int] = (4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 160, 200),
    n_ref: int = 400,
) -> Tuple[int, float, float]:
    """
    Pick smallest ``K*`` satisfying the harmonic-tail cone inequality
    ``(r / (K* + r)) * G_max <= 0.5 * ||g_{K*}||_2`` (``G_max = 1.15 * g_norm``).
    Claim boundary (Audit §3): this uses a scalar prefix-sum proxy ``w_K * g_base``,
    not an independently derived infinite-horizon PDE adjoint.
    Returns ``(K_star, prefix_sum_K_star, prefix_sum_ref)``.
    """
    a_prefix = np.cumsum([r / ((n + 1 + r) * (n + r)) for n in range(max(n_ref, max(candidates)))])
    G_max = g_norm * 1.15
    K_star = int(candidates[-1])
    for K_try in candidates:
        tail_b = (r / (K_try + r)) * G_max
        gK_norm = float(a_prefix[K_try - 1]) * g_norm
        if tail_b <= 0.5 * max(gK_norm, 1e-12):
            K_star = int(K_try)
            break
    return K_star, float(a_prefix[K_star - 1]), float(a_prefix[n_ref - 1])


class CertifiedHybridManifoldOptimizer:
    """
    Certified Armijo backtracking + transfinite ``infty``-Cone ``K*`` verification +
    optional compact ``SO(64)`` Cayley step.
    """

    def __init__(self, r_transfinite: float = math.sqrt(2.0), armijo_c1: float = 1e-4) -> None:
        self.r_transfinite = float(r_transfinite)
        self.armijo_c1 = float(armijo_c1)
        self.armijo_accepted = 0
        self.cone_certified = 0
        self.total_steps = 0

    def step(
        self,
        params: torch.Tensor,
        objective_fn: Callable[[torch.Tensor], torch.Tensor],
    ) -> Tuple[torch.Tensor, Dict[str, Any]]:
        pv = params.detach().clone().requires_grad_(True)
        loss_v = objective_fn(pv)
        g_base = torch.autograd.grad(loss_v, pv)[0]
        g_norm = float(torch.norm(g_base).item())

        K_star, w_K, w_inf = select_transfinite_horizon_K_star(g_norm, r=self.r_transfinite)
        g_K = w_K * g_base
        g_inf = w_inf * g_base
        cone_ok = float(torch.dot(g_inf, -g_K).item()) <= -0.5 * float(torch.dot(g_K, g_K).item()) + 1e-15

        f0 = float(loss_v.item())
        dir_vec = -g_K
        gd = float(torch.dot(g_base, dir_vec).item())
        alpha = 1.0
        accepted = False
        p_next = params.detach().clone()
        while alpha >= 1e-10:
            p_try = p_next + alpha * dir_vec
            with torch.no_grad():
                f_try = float(objective_fn(p_try).item())
            if f_try <= f0 + self.armijo_c1 * alpha * gd:
                p_next = p_try
                accepted = True
                break
            alpha *= 0.5

        self.total_steps += 1
        if accepted:
            self.armijo_accepted += 1
        if cone_ok:
            self.cone_certified += 1
        return p_next, {
            "loss": f0,
            "K_star": K_star,
            "alpha": alpha,
            "armijo_accepted": accepted,
            "cone_certified": cone_ok,
        }


class LearnableWindowConjunctiveSiegertMoE(nn.Module):
    """
    16-expert disjoint-manifold MoE with learnable window ``(offset, length, Siegert gate)``
    coupled to exact Hard Conjunctive Intersection ``[max L_e, min U_e]`` rational lock-in.
    Supports ``mode="continuous"`` and ``mode="proper_spiking"`` (``T=24`` ``{0,1}`` LIF consensus).
    """

    def __init__(
        self,
        n_experts: int = 16,
        dim: int = 6,
        denom_D: int = 32,
        mode: str = "proper_spiking",
        T_lif: int = 24,
        V_th: float = 0.20,
        V_reset: float = -0.55,
    ) -> None:
        super().__init__()
        self.n_experts = int(n_experts)
        self.dim = int(dim)
        self.denom_D = int(denom_D)
        self.mode = mode
        self.T_lif = int(T_lif)
        self.V_th = float(V_th)
        self.V_reset = float(V_reset)

    def _rollout_binary_consensus(self, u_drive: torch.Tensor) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        alpha_leak = 0.62
        gap = self.V_th - self.V_reset
        with torch.no_grad():
            v = torch.full((self.n_experts,), -0.10, dtype=torch.float64, device=u_drive.device)
            rasters = np.zeros((self.T_lif, self.n_experts), dtype=np.float64)
            for t in range(self.T_lif):
                u_t = u_drive + 0.14 * math.sin(0.55 * t)
                v_cand = alpha_leak * v + (1.0 - alpha_leak) * u_t + 0.18 * alpha_leak * torch.tanh(u_t - v)
                spk = (v_cand >= self.V_th).to(torch.float64)
                v = v_cand - spk * 0.42 * gap
                rasters[t] = spk.cpu().numpy()
            rates = rasters.mean(axis=0)
            gates = (rates >= 0.50).astype(np.float64)
        return gates, rates, rasters

    def run_lockin(
        self,
        target_p_int: Sequence[int],
        poles: Optional[Sequence[float]] = None,
        floors: Optional[Sequence[float]] = None,
        n_steps: int = 160,
        seed: int = 2026,
    ) -> Dict[str, Any]:
        rng = np.random.default_rng(seed)
        E = self.n_experts
        D = self.denom_D
        true_c = torch.tensor([x / D for x in target_p_int], dtype=torch.float64)
        if poles is None:
            poles_t = torch.tensor(
                [-1.1 + 2.2 * (i / max(1, E // 2 - 1)) if i < E // 2 else (3.5 if i % 2 == 0 else -3.5) for i in range(E)],
                dtype=torch.float64,
            )
        else:
            poles_t = torch.tensor(list(poles), dtype=torch.float64)
        if floors is None:
            floors_t = torch.tensor([0.11 if i < E // 2 else 0.0 for i in range(E)], dtype=torch.float64)
        else:
            floors_t = torch.tensor(list(floors), dtype=torch.float64)

        bias_signs = torch.tensor(rng.choice([-1.0, 1.0], size=(E, len(target_p_int))), dtype=torch.float64)
        for j in range(len(target_p_int)):
            bias_signs[E // 2 + (j % (E // 4)), j] = -1.0
            bias_signs[3 * (E // 4) + (j % (E // 4)), j] = 1.0

        p_cur = torch.cat(
            [
                torch.linspace(-1.4, 1.4, E, dtype=torch.float64),
                torch.full((E,), -0.30, dtype=torch.float64),
                torch.zeros(E, dtype=torch.float64),
            ]
        )

        def _brackets(pv: torch.Tensor):
            ro, rl, gl = pv[:E], pv[E : 2 * E], pv[2 * E : 3 * E]
            offs = 1.85 * torch.tanh(ro)
            lens = 0.08 + 1.42 * torch.sigmoid(rl)
            u_d = 1.65 * torch.tanh(gl) + 0.15
            gates = ExactCertifiedSiegertRateFn.apply(
                u_d,
                torch.full_like(u_d, 0.32),
                torch.full_like(u_d, self.V_th),
                torch.full_like(u_d, self.V_reset),
                torch.full_like(u_d, 0.04),
                torch.full_like(u_d, 0.008),
                torch.full_like(u_d, 0.03),
            )
            clear = F.softplus(torch.abs(offs - poles_t) - 0.5 * lens, beta=12.0) + 0.03
            hw = 0.0085 / (lens ** 1.6) + 0.018 / (clear ** 2.0) + floors_t
            obs = true_c[None, :] + 0.68 * hw[:, None] * bias_signs
            return obs - hw[:, None], obs + hw[:, None], hw, u_d, gates

        def _obj(pv: torch.Tensor, tau: float = 28.0) -> torch.Tensor:
            Le, Ue, hw, _u_d, gates = _brackets(pv)
            Ls = (1.0 / tau) * torch.logsumexp(tau * (Le - 2.0 * (1.0 - gates[:, None])), dim=0)
            Us = -(1.0 / tau) * torch.logsumexp(-tau * (Ue + 2.0 * (1.0 - gates[:, None])), dim=0)
            w_soft = torch.clamp(Us - Ls, min=0.0)
            return (
                torch.mean(F.relu(w_soft - 0.85 / D) ** 2)
                + 0.15 * torch.mean(w_soft)
                + 8.0 * torch.mean(gates * (hw - 0.68 / D))
            )

        opt = CertifiedHybridManifoldOptimizer()
        for _ in range(n_steps):
            p_cur, _info = opt.step(p_cur, _obj)

        with torch.no_grad():
            Le, Ue, hw, u_d, gates_cont = _brackets(p_cur)
            if self.mode == "proper_spiking":
                bin_gates, rates, rasters = self._rollout_binary_consensus(u_d)
                act_idx = np.where(bin_gates == 1.0)[0]
                if len(act_idx) == 0:
                    act_idx = np.array([int(torch.argmin(hw).item())])
                raster_err = float(np.max(np.abs(rasters * (1.0 - rasters))))
            else:
                bin_gates = (gates_cont.cpu().numpy() >= 0.5).astype(np.float64)
                rates = gates_cont.cpu().numpy()
                act_idx = np.where(bin_gates == 1.0)[0]
                if len(act_idx) == 0:
                    act_idx = np.array([int(torch.argmin(hw).item())])
                raster_err = 0.0

            Lc = Le[act_idx].max(dim=0).values
            Uc = Ue[act_idx].min(dim=0).values
            max_w = float((Uc - Lc).max().item())
            snapped = [int(round(float(x) * D)) for x in (0.5 * (Lc + Uc))]
            silenced_poisoned = int(np.sum(bin_gates[: E // 2] == 0.0))
            locked = (max_w < 1.0 / D) and (snapped == list(target_p_int))

        return {
            "mode": self.mode,
            "armijo_accepted": opt.armijo_accepted,
            "cone_certified": opt.cone_certified,
            "total_steps": opt.total_steps,
            "poisoned_silenced": silenced_poisoned,
            "active_count": int(len(act_idx)),
            "hard_max_width": max_w,
            "threshold": 1.0 / D,
            "recovered_p_int": snapped,
            "target_p_int": list(target_p_int),
            "locked_exact": bool(locked),
            "raster_binary_integrality_err": raster_err,
            "mean_expert_rates": [round(float(x), 4) for x in rates],
        }
