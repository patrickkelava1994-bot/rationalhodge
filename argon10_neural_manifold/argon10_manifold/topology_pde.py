"""
Higher-Topology Operators:
  1. ``IncidenceResolventDiscoveryModule``: Rota-Fubini / Mobius poset chain resolvent
  2. ``CompactifiedHypercubeResolventCoupling``: 6D Clifford Hexeract ``Q_6`` (64V/192E, FWHT)
  3. ``DualPDEHexeractAutoregressiveController``: Outer 6D PDE + Line-Integral Gauge Bound
     + Inner-Circle S^1 Periodic PDE 3-step autoregressor
  4. ``StandaloneMultiGraphPDEZoo``: 4-PDE Graph Solver (Poisson-Helmholtz, 6D Hexeract,
     Biharmonic Cahn-Hilliard, Hyperbolic Eikonal Hamilton-Jacobi)
"""

from __future__ import annotations

import math
from typing import Any, Dict, List, Optional, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F

PDE_FORMULAS_CATALOG: Dict[str, Dict[str, str]] = {
    "STATIC_POISSON_HELMHOLTZ": {
        "name": "Screened Advection-Helmholtz-Poisson",
        "equation": "(-D Lap_G + kappa I) Phi + div_G(v Phi) - gamma tanh(beta Phi) = S",
        "role": "Steady-state elliptic equilibrium potential balancing diffusion, screening, and directed drift.",
    },
    "HEXERACT_ADVECTION_6D": {
        "name": "6D Hexeract Advection-Diffusion",
        "equation": "dPhi/dt = D_hex Lap_6D(Phi) + gamma_hex tanh(Phi)",
        "role": "Propagates query charge across the 64-vertex, 192-edge compactified hypercube Q_6.",
    },
    "BIHARMONIC_CAHN_HILLIARD": {
        "name": "Biharmonic Cahn-Hilliard Phase Separation",
        "equation": "-mu Lap_G^2(Phi) + D_ch Lap_G(Phi^3 - tau Phi) + S = 0",
        "role": "4th-order surface tension PDE separating coherent manifolds from background noise.",
    },
    "EIKONAL_HAMILTON_JACOBI": {
        "name": "Hyperbolic Eikonal Wavefront",
        "equation": "||grad_G^+(T)||_2 = 1 / c(v, q),   Phi_eik = exp(-lambda T)",
        "role": "Minimum-time geodesic wavefront arrival from source nodes to frontier targets.",
    },
}


def compute_riemannian_gaussian_curvature_2d(field_2d: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
    """Graph-surface Gaussian curvature ``K = (h_uu h_vv - h_uv^2) / (1 + h_u^2 + h_v^2)^2``."""
    h_surf = torch.log1p(field_2d ** 2)
    if h_surf.shape[-2] >= 3 and h_surf.shape[-1] >= 3:
        h_u = torch.gradient(h_surf, dim=-2)[0]
        h_v = torch.gradient(h_surf, dim=-1)[0]
        h_uu = torch.gradient(h_u, dim=-2)[0]
        h_vv = torch.gradient(h_v, dim=-1)[0]
        h_uv = torch.gradient(h_u, dim=-1)[0]
        det_g = 1.0 + (h_u ** 2) + (h_v ** 2)
        gauss_K = (h_uu * h_vv - (h_uv ** 2)) / (det_g ** 2)
    else:
        det_g = torch.ones_like(h_surf)
        gauss_K = torch.zeros_like(h_surf)
    return gauss_K, det_g


class IncidenceResolventDiscoveryModule(nn.Module):
    """
    Rota-Fubini / Mobius incidence-algebraic resolvent over causal posets:
        ``A_z = (I - z H)^{-1} = sum_{j=0}^J z^j H^j``
    ``z > 0`` amplifies multi-hop causal chains; ``z < 0`` cancels composite echoes.
    """

    def __init__(
        self,
        channels: int = 64,
        max_chain_order: int = 4,
        init_z_range: Tuple[float, float] = (-0.8, 0.8),
    ) -> None:
        super().__init__()
        self.channels = int(channels)
        self.max_chain_order = int(max_chain_order)
        self.q_proj = nn.Linear(self.channels, self.channels, bias=False)
        self.k_proj = nn.Linear(self.channels, self.channels, bias=False)
        self.raw_z_param = nn.Parameter(torch.linspace(init_z_range[0], init_z_range[1], self.channels))
        self.discovery_proj = nn.Linear(self.channels + 2, self.channels)
        self.norm = nn.LayerNorm(self.channels)

    def forward(self, z_seq: torch.Tensor) -> Dict[str, torch.Tensor]:
        B, T, D = z_seq.shape
        device, dtype = z_seq.device, z_seq.dtype
        q, k = self.q_proj(z_seq), self.k_proj(z_seq)
        raw_scores = torch.matmul(k, q.transpose(-2, -1)) / math.sqrt(float(D))
        causal_mask = torch.tril(torch.ones(T, T, device=device, dtype=dtype), diagonal=-1)
        H_kernel = F.softplus(raw_scores) * causal_mask
        H_kernel = H_kernel / (H_kernel.sum(dim=-1, keepdim=True) + 1.5)

        z_param = torch.tanh(self.raw_z_param).view(1, 1, D)
        accum_chain = z_seq.clone()
        curr_hop = z_seq
        z_power = torch.ones_like(z_param)
        hop1_mag = torch.zeros(B, T, 1, device=device, dtype=dtype)
        multihop_mag = torch.zeros(B, T, 1, device=device, dtype=dtype)

        for j in range(1, self.max_chain_order + 1):
            curr_hop = torch.matmul(H_kernel, curr_hop)
            z_power = z_power * z_param
            accum_chain = accum_chain + z_power * curr_hop
            if j == 1:
                hop1_mag = curr_hop.abs().mean(dim=-1, keepdim=True)
            else:
                multihop_mag = multihop_mag + curr_hop.abs().mean(dim=-1, keepdim=True)

        synergy_q = 1.0 + multihop_mag / (hop1_mag + 1e-4)
        gauss_K, _ = compute_riemannian_gaussian_curvature_2d(accum_chain)
        mean_K = gauss_K.mean(dim=-1, keepdim=True)
        enriched = self.norm(
            z_seq + self.discovery_proj(torch.cat([accum_chain, synergy_q, mean_K], dim=-1))
        )
        return {
            "resolved_sequence": enriched,
            "z_chain_parameters": z_param.squeeze(),
            "synergy_quotient": synergy_q,
            "gaussian_curvature_K": mean_K,
        }


def fast_walsh_hadamard(x: torch.Tensor) -> torch.Tensor:
    """Orthonormal Fast Walsh-Hadamard Transform along the last dimension (power-of-2)."""
    n = x.shape[-1]
    out = x
    h = 1
    while h < n:
        y = out.view(*x.shape[:-1], n // (2 * h), 2, h)
        a = y[..., 0, :]
        b = y[..., 1, :]
        out = torch.cat([a + b, a - b], dim=-1).view(*x.shape)
        h *= 2
    return out / math.sqrt(float(n))


class CompactifiedHypercubeResolventCoupling(nn.Module):
    """
    6D Clifford Hexeract ``Q_6`` Graph Laplacian & Resolvent Coupling
    (64 vertices, 192 edges: 128 spacetime base + 32 scale fiber + 32 thermal fiber).
    Supports two honest, non-conflated resolvent modes:
      - ``"axis_fwht"``: 6 shared axis conductances ``g_axis`` with exact anisotropic Walsh
        eigenvalues ``lambda_v = 2 * sum_d g_axis[d] * hexBit(v, d)`` diagonalized by FWHT.
      - ``"edge_exact"``: 192 independent trainable edge conductances solved exactly via
        ``torch.linalg.solve(I + eta * L, x.T).T`` (never silently replaced by an FWHT mean).
    """

    def __init__(
        self,
        channels: int = 64,
        hypercube_dim: int = 6,
        initial_eta: float = 0.08,
        resolvent_mode: Optional[str] = None,
        use_fwht_fast_path: Optional[bool] = None,
    ) -> None:
        super().__init__()
        self.channels = int(channels)
        self.hypercube_dim = int(hypercube_dim)
        self.num_vertices = 1 << self.hypercube_dim
        self.num_edges = self.hypercube_dim * (1 << (self.hypercube_dim - 1))
        if resolvent_mode is None:
            if use_fwht_fast_path is None:
                resolvent_mode = "edge_exact"
            else:
                resolvent_mode = "axis_fwht" if use_fwht_fast_path else "edge_exact"
        if resolvent_mode not in ("edge_exact", "axis_fwht"):
            raise ValueError(f"resolvent_mode must be 'edge_exact' or 'axis_fwht', got {resolvent_mode!r}")
        self.resolvent_mode = resolvent_mode
        self.use_fwht_fast_path = resolvent_mode == "axis_fwht"

        edge_u, edge_v, edge_axis = [], [], []
        for u in range(self.num_vertices):
            for d in range(self.hypercube_dim):
                v = u ^ (1 << d)
                if u < v:
                    edge_u.append(u)
                    edge_v.append(v)
                    edge_axis.append(d)

        self.register_buffer("edge_u", torch.tensor(edge_u, dtype=torch.long))
        self.register_buffer("edge_v", torch.tensor(edge_v, dtype=torch.long))
        self.register_buffer("edge_axis", torch.tensor(edge_axis, dtype=torch.long))
        self.register_buffer(
            "hamming_weight",
            torch.tensor([bin(v).count("1") for v in range(self.num_vertices)], dtype=torch.float32),
        )
        # persistent=False keeps legacy 199-key checkpoint state_dict identical!
        self.register_buffer(
            "vertex_bits",
            torch.tensor(
                [[(v >> d) & 1 for d in range(self.hypercube_dim)] for v in range(self.num_vertices)],
                dtype=torch.float32,
            ),
            persistent=False,
        )
        if self.resolvent_mode == "axis_fwht":
            self.raw_axis_conductance = nn.Parameter(torch.zeros(self.hypercube_dim))
        else:
            self.raw_edge_conductance = nn.Parameter(torch.zeros(self.num_edges))
        self.raw_eta = nn.Parameter(torch.tensor(math.log(math.exp(initial_eta) - 1.0)))

        if self.channels != self.num_vertices:
            self.in_proj: Optional[nn.Module] = nn.Linear(self.channels, self.num_vertices, bias=False)
            self.out_proj: Optional[nn.Module] = nn.Linear(self.num_vertices, self.channels, bias=False)
            nn.init.orthogonal_(self.in_proj.weight)
            nn.init.orthogonal_(self.out_proj.weight)
        else:
            self.in_proj = None
            self.out_proj = None

    def _get_conductances(self) -> Tuple[torch.Tensor, Optional[torch.Tensor]]:
        if self.resolvent_mode == "axis_fwht":
            g_axis = F.softplus(self.raw_axis_conductance)
            return g_axis[self.edge_axis], g_axis
        return F.softplus(self.raw_edge_conductance), None

    def is_axis_shared_exact(self, tol: float = 1e-12) -> bool:
        """Return True iff edge conductances are constant within each of the ``hypercube_dim`` axes."""
        if self.resolvent_mode == "axis_fwht":
            return True
        g_edges, _ = self._get_conductances()
        with torch.no_grad():
            for d in range(self.hypercube_dim):
                vals = g_edges[self.edge_axis == d]
                if float((vals.max() - vals.min()).item()) > tol:
                    return False
        return True

    def build_weighted_laplacian(self) -> Tuple[torch.Tensor, torch.Tensor]:
        g_edges, _ = self._get_conductances()
        L = torch.zeros((self.num_vertices, self.num_vertices), device=g_edges.device, dtype=g_edges.dtype)
        L[self.edge_u, self.edge_v] = -g_edges
        L[self.edge_v, self.edge_u] = -g_edges
        L.diagonal().copy_(-L.sum(dim=-1))
        return L, g_edges

    def _apply_exact_axis_fwht(self, x: torch.Tensor, g_axis: torch.Tensor, eta: torch.Tensor) -> torch.Tensor:
        bits = self.vertex_bits.to(device=x.device, dtype=x.dtype)
        eig_vals = 2.0 * torch.mv(bits, g_axis.to(device=x.device, dtype=x.dtype))
        res_diag = 1.0 / (1.0 + eta.to(device=x.device, dtype=x.dtype) * eig_vals)
        return fast_walsh_hadamard(fast_walsh_hadamard(x) * res_diag.unsqueeze(0))

    def forward_exact_axis_fwht(self, h: torch.Tensor, tol: float = 1e-12) -> Tuple[torch.Tensor, torch.Tensor]:
        """Explicit exact anisotropic FWHT resolvent; raises ValueError if edge conductances break axis sharing."""
        if not self.is_axis_shared_exact(tol=tol):
            raise ValueError(
                "FWHT resolvent is not exact for edge-anisotropic conductances; use resolvent_mode='edge_exact'."
            )
        orig_shape = h.shape
        x = h.reshape(-1, self.channels)
        if self.in_proj is not None:
            x = self.in_proj(x)
        g_edges, g_axis = self._get_conductances()
        if g_axis is None:
            g_axis = torch.stack([g_edges[self.edge_axis == d][0] for d in range(self.hypercube_dim)])
        eta = F.softplus(self.raw_eta)
        x_res = self._apply_exact_axis_fwht(x, g_axis, eta)
        if self.out_proj is not None:
            x_res = self.out_proj(x_res)
        return x_res.reshape(orig_shape), g_edges

    def forward(self, h: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
        orig_shape = h.shape
        x = h.reshape(-1, self.channels)
        if self.in_proj is not None:
            x = self.in_proj(x)
        if self.resolvent_mode == "axis_fwht":
            g_edges, g_axis = self._get_conductances()
            assert g_axis is not None
            eta = F.softplus(self.raw_eta)
            x_res = self._apply_exact_axis_fwht(x, g_axis, eta)
        else:
            L, g_edges = self.build_weighted_laplacian()
            eta = F.softplus(self.raw_eta).to(device=x.device, dtype=x.dtype)
            eye = torch.eye(self.num_vertices, device=x.device, dtype=x.dtype)
            x_res = torch.linalg.solve(eye + eta * L.to(device=x.device, dtype=x.dtype), x.t()).t()
        if self.out_proj is not None:
            x_res = self.out_proj(x_res)
        return x_res.reshape(orig_shape), g_edges


class OuterHexeractPDEDomainDeducer(nn.Module):
    """6D Hexeract advection-diffusion-reaction PDE on the 64-vertex hypercube ``Q_6``."""

    def __init__(self, dim: int = 64, num_axes: int = 6) -> None:
        super().__init__()
        if dim != 64 or num_axes != 6:
            raise ValueError("6D Hexeract PDE requires dim=64 and num_axes=6.")
        self.dim = int(dim)
        self.num_axes = int(num_axes)

        nbr_idx = torch.zeros((self.dim, self.num_axes), dtype=torch.long)
        adj = torch.zeros((self.dim, self.dim), dtype=torch.float32)
        for v in range(self.dim):
            for b in range(self.num_axes):
                nb = v ^ (1 << b)
                nbr_idx[v, b] = nb
                adj[v, nb] = 1.0
        self.register_buffer("hexeract_neighbors", nbr_idx)
        self.register_buffer("hexeract_laplacian", adj - float(self.num_axes) * torch.eye(self.dim))

        self.log_diffusion = nn.Parameter(torch.tensor(-1.60))
        self.log_dt = nn.Parameter(torch.tensor(-1.38))
        self.path_velocity_net = nn.Sequential(
            nn.Linear(self.dim * 2, self.dim),
            nn.SiLU(),
            nn.Linear(self.dim, self.dim * self.num_axes),
        )
        self.reaction_source_net = nn.Sequential(nn.Linear(self.dim * 2, self.dim), nn.Tanh())
        with torch.no_grad():
            for p in self.path_velocity_net.parameters():
                p.mul_(0.15)
            for p in self.reaction_source_net.parameters():
                p.mul_(0.15)

    def forward(
        self, phi_0: torch.Tensor, query_vec: torch.Tensor, integration_steps: int = 2
    ) -> Tuple[torch.Tensor, Dict[str, Any]]:
        phi = F.normalize(phi_0.flatten()[: self.dim], p=2, dim=-1)
        q = F.normalize(query_vec.flatten()[: self.dim], p=2, dim=-1)
        d_hex = torch.sigmoid(self.log_diffusion) * 0.45
        dt = torch.sigmoid(self.log_dt) * 0.35
        total_flux = 0.0
        vel_6d = torch.zeros((self.dim, self.num_axes), device=phi.device, dtype=phi.dtype)
        for _ in range(max(1, int(integration_steps))):
            diff_term = d_hex * torch.mv(self.hexeract_laplacian, phi)
            pq = torch.cat([phi, q], dim=-1).unsqueeze(0)
            vel_6d = torch.tanh(self.path_velocity_net(pq)).view(self.dim, self.num_axes)
            flux = torch.sum(vel_6d * (phi[self.hexeract_neighbors] - phi.unsqueeze(-1)), dim=-1) / float(
                self.num_axes
            )
            total_flux += float(torch.norm(flux).detach().cpu().item())
            react_term = 0.30 * self.reaction_source_net(pq).squeeze(0)
            phi = F.normalize(phi + dt * (diff_term + flux + react_term), p=2, dim=-1)
        return phi, {
            "d_hex_diffusion": round(float(d_hex.detach().cpu().item()), 4),
            "dt_step": round(float(dt.detach().cpu().item()), 4),
            "mean_6d_flux_norm": round(total_flux / max(1, integration_steps), 4),
            "dominant_hexeract_axis": int(torch.argmax(vel_6d.abs().mean(dim=0)).detach().cpu().item()),
        }


class LearnedLineIntegralMemoryBound(nn.Module):
    """Pure-tensor learned arc-length / resource line-integral gauge contraction bound."""

    def __init__(self, dim: int = 64, max_steps: int = 6, base_budget: float = 1.25) -> None:
        super().__init__()
        self.dim = int(dim)
        self.max_steps = int(max_steps)
        self.step_psi_logits = nn.Parameter(torch.zeros(self.max_steps))
        self.log_budget = nn.Parameter(torch.tensor(math.log(float(base_budget))))
        self.cost_density_net = nn.Sequential(
            nn.Linear(self.dim + 2, 32), nn.SiLU(), nn.Linear(32, 1), nn.Softplus()
        )
        with torch.no_grad():
            for p in self.cost_density_net.parameters():
                p.mul_(0.20)

    def evaluate_step_and_bound(
        self,
        z_prev: torch.Tensor,
        z_proposed: torch.Tensor,
        step_k: int,
        cumulative_integral: torch.Tensor,
        budget_util_pair: Tuple[float, float] = (0.25, 0.20),
    ) -> Tuple[torch.Tensor, torch.Tensor, Dict[str, float]]:
        zp = F.normalize(z_prev.flatten()[: self.dim], p=2, dim=-1)
        zn = F.normalize(z_proposed.flatten()[: self.dim], p=2, dim=-1)
        dz = zn - zp
        ds_k = torch.norm(dz, p=2) + 1e-6
        u1, u2 = float(budget_util_pair[0]), float(budget_util_pair[1])
        hw_vec = torch.tensor([u1, u2], device=zn.device, dtype=zn.dtype)
        hw_pressure = 1.0 + 1.5 * max(0.0, max(u1, u2) - 0.70)
        psi_w = torch.sigmoid(self.step_psi_logits[min(step_k, self.max_steps - 1)])
        density_k = psi_w * self.cost_density_net(torch.cat([zn, hw_vec], dim=-1).unsqueeze(0)).squeeze() * hw_pressure
        new_cum = cumulative_integral + density_k * ds_k
        b_eff = torch.clamp(torch.exp(self.log_budget), min=0.35, max=3.50) / hw_pressure
        gate = torch.exp(-2.25 * F.relu(new_cum - b_eff))
        return F.normalize(zp + gate * dz, p=2, dim=-1), new_cum, {
            "ds_arc_length": round(float(ds_k.detach().cpu().item()), 4),
            "cumulative_integral": round(float(new_cum.detach().cpu().item()), 4),
            "contraction_gate": round(float(gate.detach().cpu().item()), 4),
        }


class InnerCirclePDEAutoregressor(nn.Module):
    """Periodic 1D angular PDE on a 16-sector inner ring with K-step autoregression."""

    def __init__(self, dim: int = 64, autoregress_steps: int = 3) -> None:
        super().__init__()
        self.dim = int(dim)
        self.autoregress_steps = int(max(1, min(6, autoregress_steps)))
        self.num_sectors = 16
        self.modes_per_sector = self.dim // self.num_sectors
        self.inward_proj = nn.Linear(self.dim, self.dim)
        self.omega_drift = nn.Parameter(torch.full((self.num_sectors, 1), 0.18))
        self.log_nu_disp = nn.Parameter(torch.full((self.num_sectors, 1), -1.80))
        # Name preserved verbatim for exact checkpoint compatibility
        self.interp_extrap_Mix_logits = nn.Parameter(torch.zeros((self.autoregress_steps, 2)))
        self.autoregress_step_cell = nn.GRUCell(self.dim, self.dim)
        self.horizon_logits = nn.Parameter(torch.tensor([0.20, 0.35, 0.45][: self.autoregress_steps]))
        self.register_buffer(
            "empirical_step_yield_ema", torch.full((self.autoregress_steps,), 1.0 / self.autoregress_steps)
        )
        with torch.no_grad():
            self.inward_proj.weight.copy_(0.85 * torch.eye(self.dim) + 0.05 * torch.randn(self.dim, self.dim))
            self.inward_proj.bias.zero_()

    def solve_inner_circle_pde_step(self, psi_in: torch.Tensor, source: torch.Tensor) -> torch.Tensor:
        ring = psi_in.view(self.num_sectors, self.modes_per_sector)
        src = source.view(self.num_sectors, self.modes_per_sector)
        rp, rm = torch.roll(ring, shifts=-1, dims=0), torch.roll(ring, shifts=1, dims=0)
        omega = 0.35 * torch.tanh(self.omega_drift)
        nu = 0.25 * torch.sigmoid(self.log_nu_disp)
        nxt = ring + 0.30 * (-omega * 0.5 * (rp - rm) + nu * (rp - 2.0 * ring + rm) + 0.40 * src)
        return F.normalize(nxt.reshape(-1), p=2, dim=-1)

    def forward_autoregressive_rollout(
        self,
        phi_outer: torch.Tensor,
        query_vec: torch.Tensor,
        inner_anchor_vec: Optional[torch.Tensor],
        line_integral_bound: LearnedLineIntegralMemoryBound,
        budget_util_pair: Tuple[float, float] = (0.25, 0.20),
    ) -> Dict[str, Any]:
        k_steps = self.autoregress_steps
        phi = F.normalize(phi_outer.flatten()[: self.dim], p=2, dim=-1)
        q = F.normalize(query_vec.flatten()[: self.dim], p=2, dim=-1)
        anchor = (
            F.normalize(inner_anchor_vec.flatten()[: self.dim], p=2, dim=-1)
            if inner_anchor_vec is not None
            else F.normalize(0.5 * (phi + q), p=2, dim=-1)
        )
        z_prev2, z_prev1 = phi, F.normalize(self.inward_proj(phi), p=2, dim=-1)
        cum_i = torch.tensor(0.0, device=phi.device, dtype=phi.dtype)
        step_states: List[torch.Tensor] = []
        step_tels: List[Dict[str, Any]] = []

        for k in range(k_steps):
            mix = F.softmax(self.interp_extrap_Mix_logits[k], dim=-1)
            a_s = float(k + 1) / float(k_steps + 1)
            z_interp = F.normalize((1.0 - a_s) * z_prev1 + a_s * anchor, p=2, dim=-1)
            z_extrap = F.normalize(z_prev1 + 0.65 * (z_prev1 - z_prev2) + 0.25 * q, p=2, dim=-1)
            drive = F.normalize(mix[0] * z_interp + mix[1] * z_extrap, p=2, dim=-1)
            pde_st = self.solve_inner_circle_pde_step(z_prev1, drive)
            z_raw = F.normalize(
                self.autoregress_step_cell(drive.unsqueeze(0), pde_st.unsqueeze(0)).squeeze(0), p=2, dim=-1
            )
            z_b, cum_i, li = line_integral_bound.evaluate_step_and_bound(
                z_prev1, z_raw, k, cum_i, budget_util_pair
            )
            step_states.append(z_b)
            step_tels.append({"step": k + 1, **li})
            z_prev2, z_prev1 = z_prev1, z_b

        learned_h = F.softmax(self.horizon_logits[:k_steps], dim=-1)
        emp_h = self.empirical_step_yield_ema[:k_steps] / torch.clamp(
            self.empirical_step_yield_ema[:k_steps].sum(), min=1e-5
        )
        eff_w = 0.60 * learned_h + 0.40 * emp_h
        synth = F.normalize(torch.sum(eff_w.unsqueeze(-1) * torch.stack(step_states, dim=0), dim=0), p=2, dim=-1)
        return {
            "synthesized_target_64d": synth,
            "step_states_64d": step_states,
            "effective_horizon_weights": eff_w,
            "cumulative_line_integral": float(cum_i.detach().cpu().item()),
            "step_telemetries": step_tels,
        }


class DualPDEHexeractAutoregressiveController(nn.Module):
    """Unified Outer 6D Hexeract PDE + Line-Integral Gauge + Inner-Circle 3-step Autoregressor."""

    def __init__(self, dim: int = 64, autoregress_steps: int = 3) -> None:
        super().__init__()
        self.dim = int(dim)
        self.outer_hexeract_pde = OuterHexeractPDEDomainDeducer(dim=self.dim)
        self.line_integral_bound = LearnedLineIntegralMemoryBound(dim=self.dim, max_steps=6)
        self.inner_autoregressor = InnerCirclePDEAutoregressor(dim=self.dim, autoregress_steps=autoregress_steps)

    def forward(
        self,
        current_state_vec: torch.Tensor,
        query_vec: torch.Tensor,
        candidate_vecs: Optional[torch.Tensor] = None,
        integration_steps: int = 2,
    ) -> Dict[str, Any]:
        phi_outer, outer_tel = self.outer_hexeract_pde(current_state_vec, query_vec, integration_steps)
        rollout = self.inner_autoregressor.forward_autoregressive_rollout(
            phi_outer=phi_outer,
            query_vec=query_vec,
            inner_anchor_vec=current_state_vec,
            line_integral_bound=self.line_integral_bound,
        )
        cand_bonus = None
        if candidate_vecs is not None and candidate_vecs.shape[0] > 0:
            c_norm = F.normalize(candidate_vecs, p=2, dim=-1)
            st_mat = torch.stack(rollout["step_states_64d"], dim=0)  # (K, D)
            sims = torch.matmul(c_norm, st_mat.t())  # (M, K)
            cand_bonus = torch.mv(sims, rollout["effective_horizon_weights"])
        return {
            "phi_outer_64d": phi_outer,
            "synthesized_target_64d": rollout["synthesized_target_64d"],
            "candidate_alignment_bonus": cand_bonus,
            "outer_telemetry": outer_tel,
            "cumulative_line_integral": rollout["cumulative_line_integral"],
            "step_telemetries": rollout["step_telemetries"],
        }


class StandaloneMultiGraphPDEZoo(nn.Module):
    """
    Generic 4-PDE Graph Solver Zoo operating on any ``(node_features, edge_index, query_vec)``.
    Device-agnostic (follows ``node_features.device``). Exact 20 tensors matching ``multi_graph_pde_zoo.*``.

    Claim boundary (Audit §3): ``static_residual`` certifies ONLY the static screened
    Poisson-Helmholtz branch. The Hexeract, Cahn-Hilliard-like, and 2-pass Eikonal branches
    are finite-step learned graph-PDE updates/potentials without independent convergence bounds.
    """

    def __init__(self, dim: int = 64) -> None:
        super().__init__()
        self.dim = int(dim)
        self.active_pde_mode: str = "ENSEMBLE_ALL_4"

        self.raw_D_diff = nn.Parameter(torch.tensor(0.15))
        self.raw_kappa_screen = nn.Parameter(torch.tensor(-0.35))
        self.raw_gamma_nl = nn.Parameter(torch.tensor(-0.80))
        self.raw_beta_nl = nn.Parameter(torch.tensor(0.45))
        self.raw_alpha_query = nn.Parameter(torch.tensor(0.65))
        self.raw_alpha_novel = nn.Parameter(torch.tensor(0.35))
        self.raw_alpha_degree = nn.Parameter(torch.tensor(-1.10))
        self.W_adv = nn.Parameter(0.12 * torch.eye(self.dim) + 0.02 * torch.randn(self.dim, self.dim))

        self.raw_D_hex = nn.Parameter(torch.tensor(-0.95))
        self.raw_gamma_hex = nn.Parameter(torch.tensor(-1.20))
        self.hex_axis_weights = nn.Parameter(torch.tensor([0.22, 0.19, 0.17, 0.15, 0.14, 0.13]))

        self.raw_mu_biharmonic = nn.Parameter(torch.tensor(-1.85))
        self.raw_D_cahn = nn.Parameter(torch.tensor(-0.75))
        self.raw_tau_well = nn.Parameter(torch.tensor(0.10))

        self.raw_c0_speed = nn.Parameter(torch.tensor(0.40))
        self.raw_lambda_eik = nn.Parameter(torch.tensor(-0.55))
        self.w_speed_proj = nn.Parameter(0.08 * torch.randn(self.dim))

        self.pde_ensemble_logits = nn.Parameter(torch.tensor([0.45, 0.25, 0.15, 0.15]))
        self.register_buffer("pde_empirical_hit_ema", torch.tensor([0.40, 0.25, 0.18, 0.17]))

        adj_6d = torch.zeros((self.dim, self.dim), dtype=torch.float32)
        for v in range(self.dim):
            for b in range(6):
                adj_6d[v, v ^ (1 << b)] = 1.0
        self.register_buffer("laplacian_6d", adj_6d - 6.0 * torch.eye(self.dim))

    def solve_all_four_graph_pdes(
        self,
        node_features: torch.Tensor,
        edge_index: Optional[torch.Tensor],
        query_vec: torch.Tensor,
        novel_boundary_mask: Optional[torch.Tensor] = None,
        out_degrees: Optional[torch.Tensor] = None,
        num_jacobi_steps: int = 6,
    ) -> Dict[str, Any]:
        dev, dt = node_features.device, node_features.dtype
        H = F.normalize(node_features, p=2, dim=-1)
        N = H.shape[0]
        q = F.normalize(query_vec.to(device=dev, dtype=dt).flatten()[: self.dim], p=2, dim=-1)

        if novel_boundary_mask is None or novel_boundary_mask.shape[0] != N:
            novel_boundary_mask = torch.full((N,), 0.5, device=dev, dtype=dt)
        if out_degrees is None or out_degrees.shape[0] != N:
            out_degrees = torch.ones(N, device=dev, dtype=dt)

        D_th = F.softplus(self.raw_D_diff)
        kappa_th = F.softplus(self.raw_kappa_screen) + 0.05
        gamma_nl = F.softplus(self.raw_gamma_nl)
        beta_nl = F.softplus(self.raw_beta_nl)
        S_src = (
            F.softplus(self.raw_alpha_query) * torch.mv(H, q)
            + F.softplus(self.raw_alpha_novel) * novel_boundary_mask
            + F.softplus(self.raw_alpha_degree) * torch.log1p(out_degrees)
        )

        has_edges = edge_index is not None and edge_index.ndim == 2 and edge_index.shape[1] > 0
        if has_edges:
            src_i = edge_index[0].to(device=dev, dtype=torch.long).clamp(0, N - 1)
            dst_i = edge_index[1].to(device=dev, dtype=torch.long).clamp(0, N - 1)
            deg = torch.zeros(N, device=dev, dtype=dt)
            deg.scatter_add_(0, src_i, torch.ones_like(src_i, dtype=dt))
            deg.scatter_add_(0, dst_i, torch.ones_like(dst_i, dtype=dt))
            d_isqrt = torch.pow(torch.clamp(deg, min=1.0), -0.5)
            norm_w = d_isqrt[src_i] * d_isqrt[dst_i]
            edge_vel = 0.35 * torch.tanh(torch.mv(H[dst_i] - H[src_i], torch.mv(self.W_adv, q)))
        else:
            src_i = dst_i = norm_w = edge_vel = None

        def _lap_adv(phi_v: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
            if not has_edges:
                sim_m = torch.matmul(H, H.t())
                return torch.mv(sim_m, phi_v) / float(max(1, N)) - phi_v, torch.zeros_like(phi_v)
            assert src_i is not None and dst_i is not None and norm_w is not None and edge_vel is not None
            agg = torch.zeros_like(phi_v)
            agg.scatter_add_(0, dst_i, norm_w * phi_v[src_i])
            agg.scatter_add_(0, src_i, norm_w * phi_v[dst_i])
            adv = torch.zeros_like(phi_v)
            adv.scatter_add_(0, dst_i, edge_vel * phi_v[src_i])
            adv.scatter_add_(0, src_i, -edge_vel * phi_v[src_i])
            return 0.5 * agg - phi_v, adv

        denom = kappa_th + D_th
        phi_static = S_src / denom
        for _ in range(max(1, int(num_jacobi_steps))):
            lap_p, adv_p = _lap_adv(phi_static)
            rhs = D_th * (lap_p + phi_static) - adv_p + gamma_nl * torch.tanh(beta_nl * phi_static) + S_src
            phi_static = 0.65 * (rhs / denom) + 0.35 * phi_static
        lap_f, adv_f = _lap_adv(phi_static)
        lhs_f = (-D_th * lap_f + kappa_th * phi_static) + adv_f - gamma_nl * torch.tanh(beta_nl * phi_static)
        static_res = torch.norm(lhs_f - S_src, p=2) / math.sqrt(float(max(1, N)))

        q_hex = F.normalize(
            q + 0.25 * (F.softplus(self.raw_D_hex) * torch.mv(self.laplacian_6d, q) + F.softplus(self.raw_gamma_hex) * torch.tanh(q)),
            p=2,
            dim=-1,
        )
        phi_hex = torch.mv(H, q_hex) + 0.35 * S_src

        phi_ch = torch.tanh(phi_static)
        l1, _ = _lap_adv(phi_ch)
        l2, _ = _lap_adv(l1)
        chem, _ = _lap_adv(phi_ch ** 3 - F.softplus(self.raw_tau_well) * phi_ch)
        phi_bh = phi_ch + 0.25 * (-F.softplus(self.raw_mu_biharmonic) * l2 + F.softplus(self.raw_D_cahn) * chem + 0.40 * S_src)

        c0 = F.softplus(self.raw_c0_speed) + 0.10
        lam = F.softplus(self.raw_lambda_eik) + 0.10
        speed = c0 * F.softplus(torch.mv(H, self.w_speed_proj) + torch.mv(H, q)) + 0.05
        T_eik = 1.0 / speed
        if has_edges and src_i is not None and dst_i is not None:
            for _ in range(2):
                cand_T = T_eik[src_i] + 1.0 / speed[dst_i]
                T_eik = T_eik.scatter_reduce(0, dst_i, cand_T, reduce="amin", include_self=True)
        phi_eik = torch.exp(-lam * T_eik) + 0.25 * S_src

        ens_w = F.softmax(self.pde_ensemble_logits, dim=-1)
        emp_w = self.pde_empirical_hit_ema / torch.clamp(self.pde_empirical_hit_ema.sum(), min=1e-5)
        w_tot = 0.60 * ens_w + 0.40 * emp_w
        phi_ens = w_tot[0] * phi_static + w_tot[1] * phi_hex + w_tot[2] * phi_bh + w_tot[3] * phi_eik

        pots = {
            "STATIC_POISSON_HELMHOLTZ": phi_static,
            "HEXERACT_ADVECTION_6D": phi_hex,
            "BIHARMONIC_CAHN_HILLIARD": phi_bh,
            "EIKONAL_HAMILTON_JACOBI": phi_eik,
        }
        return {
            "active_potential": pots.get(self.active_pde_mode, phi_ens),
            "ensemble_potential": phi_ens,
            "pde_potentials": pots,
            "static_residual": static_res,
            "ensemble_weights": w_tot,
        }
