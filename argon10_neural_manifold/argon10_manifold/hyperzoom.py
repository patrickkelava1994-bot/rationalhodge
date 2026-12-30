"""
Detached Fourier/Mellin Concentric Hyperzoom Guidance Space & Asymmetric 2-Pass
Telescoping Zoom Coordinator (zero gradient leak back into the Main Manifold).
"""

from __future__ import annotations

import math
from typing import Any, Dict, Optional, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F


class InwardLineArrangementBank(nn.Module):
    """Structural bank of chords across the concentric disk computing intersection density."""

    def __init__(self, num_lines: int = 16, num_rings: int = 16) -> None:
        super().__init__()
        self.num_lines = int(num_lines)
        self.num_rings = int(num_rings)
        init_t1 = torch.linspace(0.0, math.pi, self.num_lines)
        init_t2 = init_t1 + math.pi * 0.61803398875
        self.register_buffer("theta1", init_t1)
        self.register_buffer("theta2", init_t2)
        self.register_buffer("line_weights", torch.ones(self.num_lines) / float(self.num_lines))

    def get_chord_distances_to_origin(self) -> torch.Tensor:
        return torch.abs(torch.cos((self.theta2 - self.theta1) * 0.5))

    def compute_ring_intersection_density(self, radii_norm: torch.Tensor) -> torch.Tensor:
        d_l = self.get_chord_distances_to_origin().unsqueeze(0)
        r_k = radii_norm.unsqueeze(1)
        active = torch.sigmoid(25.0 * (r_k - d_l))
        w = F.softmax(self.line_weights, dim=0).unsqueeze(0)
        line_density = torch.sum(active * w, dim=1)
        diff = self.theta1.unsqueeze(1) - self.theta2.unsqueeze(0)
        mean_cross = torch.mean(torch.sigmoid(10.0 * torch.sin(diff)))
        return line_density * (1.0 + 0.5 * mean_cross)


class InwardConcentricLineBufferCell(nn.Module):
    """Concentric log-polar ring sampler with analytical scale-domain Siegert rate."""

    def __init__(
        self,
        num_rings: int = 16,
        num_angles: int = 32,
        num_lines: int = 16,
        r_max: float = 0.90,
        s_max: float = 2.6,
    ) -> None:
        super().__init__()
        self.num_rings = int(num_rings)
        self.num_angles = int(num_angles)
        self.r_max = float(r_max)
        self.s_max = float(s_max)

        s_grid = torch.linspace(0.0, self.s_max, self.num_rings)
        radii = self.r_max * torch.exp(-s_grid)
        self.register_buffer("s_grid", s_grid)
        self.register_buffer("radii", radii)
        self.register_buffer("packing_density", radii[-1] / (radii + 1e-8))
        angles = torch.linspace(0.0, 2.0 * math.pi * (1.0 - 1.0 / self.num_angles), self.num_angles)
        self.register_buffer("angles", angles)

        self.line_bank = InwardLineArrangementBank(num_lines=num_lines, num_rings=num_rings)

    def sample_concentric_rings(
        self, img_2d: torch.Tensor, center_xy: Optional[torch.Tensor] = None
    ) -> Tuple[torch.Tensor, torch.Tensor]:
        B = img_2d.shape[0]
        if center_xy is None:
            center_xy = torch.zeros(B, 2, device=img_2d.device, dtype=img_2d.dtype)
        r_grid = self.radii.view(1, self.num_rings, 1)
        a_grid = self.angles.view(1, 1, self.num_angles)
        dx = r_grid * torch.cos(a_grid)
        dy = r_grid * torch.sin(a_grid)
        cx = center_xy[:, 0].view(B, 1, 1)
        cy = center_xy[:, 1].view(B, 1, 1)
        sample_grid = torch.stack(
            [(cx + dx).clamp(-0.98, 0.98), (cy + dy).clamp(-0.98, 0.98)], dim=-1
        )
        sampled = F.grid_sample(
            img_2d, sample_grid, mode="bilinear", padding_mode="border", align_corners=True
        )
        return sampled.squeeze(1), sample_grid

    @torch.no_grad()
    def evaluate_concentric_guidance_no_grad(
        self, img_2d: torch.Tensor, center_xy: Optional[torch.Tensor] = None
    ) -> Dict[str, torch.Tensor]:
        B = img_2d.shape[0]
        ring_samples, sample_grid = self.sample_concentric_rings(img_2d, center_xy)
        line_density = self.line_bank.compute_ring_intersection_density(self.radii / (self.r_max + 1e-8))
        ring_means = ring_samples.mean(dim=-1)
        ring_stds = ring_samples.std(dim=-1, correction=0) + 1e-5
        ds = float(self.s_max) / max(1, self.num_rings - 1)
        rad_grad = torch.zeros_like(ring_means)
        rad_grad[:, 1:] = (ring_means[:, 1:] - ring_means[:, :-1]) / (ds + 1e-6)

        z_upper = (0.25 - (0.65 * ring_means + 0.35 * rad_grad.abs())) / (ring_stds + 0.08)
        siegert_scale_rate = 1.0 / (0.5 + math.sqrt(math.pi) * torch.sigmoid(1.702 * z_upper) + 1e-6)
        ld_expand = line_density.unsqueeze(0).expand(B, -1)
        scale_synergy_R = ((rad_grad ** 2) * ld_expand) / (ring_means ** 2 + ring_stds ** 2 + 1e-5)
        crest_idx = torch.argmax(ring_means, dim=-1)
        return {
            "ring_samples": ring_samples,
            "sample_grid": sample_grid,
            "ring_means": ring_means,
            "ring_stds": ring_stds,
            "rad_grad": rad_grad,
            "siegert_scale_rate": siegert_scale_rate,
            "scale_synergy_R": scale_synergy_R,
            "line_density": line_density,
            "r_crest": self.radii[crest_idx],
            "inward_drift": rad_grad.mean(dim=-1),
        }


@torch.no_grad()
def sequence_to_dual_fourier_and_phase_space_2d(
    x_seq: torch.Tensor, grid_size: int = 32
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """
    Strictly zero-backprop transform from sequence ``(B, T, D)`` into:
      1. Static 2D Fourier magnitude spectrum ``(B, 1, H, W)``
      2. Dynamic band-filtered inverse-Fourier field ``(B, 1, H, W)``
      3. Dynamic 6D anchor trajectory ``(B, T, 6)``
    """
    B, T, D = x_seq.shape
    device, dtype = x_seq.device, x_seq.dtype
    ch0 = x_seq[:, :, 0]
    ch1 = x_seq[:, :, 1] if D >= 2 else torch.roll(ch0, shifts=1, dims=1)
    c0_n = (ch0 - ch0.mean(dim=1, keepdim=True)) / (ch0.std(dim=1, keepdim=True, correction=0) + 1e-5)
    c1_n = (ch1 - ch1.mean(dim=1, keepdim=True)) / (ch1.std(dim=1, keepdim=True, correction=0) + 1e-5)

    diff_mat = torch.tanh(
        c0_n.unsqueeze(2) * c1_n.unsqueeze(1) - 0.35 * (c0_n.unsqueeze(2) - c1_n.unsqueeze(1)).abs()
    )
    phase_2d = F.interpolate(
        diff_mat.unsqueeze(1), size=(grid_size, grid_size), mode="bilinear", align_corners=False
    )

    vis_uv = torch.fft.fft2(phase_2d)
    vis_mag = torch.log1p(torch.abs(torch.fft.fftshift(vis_uv, dim=(-2, -1))))
    static_fourier_2d = (vis_mag - vis_mag.amin(dim=(-2, -1), keepdim=True)) / (
        vis_mag.amax(dim=(-2, -1), keepdim=True) - vis_mag.amin(dim=(-2, -1), keepdim=True) + 1e-8
    )

    ky = torch.fft.fftfreq(grid_size, d=1.0 / grid_size, device=device).view(1, 1, -1, 1)
    kx = torch.fft.fftfreq(grid_size, d=1.0 / grid_size, device=device).view(1, 1, 1, -1)
    k_rad = torch.sqrt(kx ** 2 + ky ** 2) / (grid_size * 0.5 + 1e-6)
    inv_spatial = torch.fft.ifft2(vis_uv * torch.exp(-0.85 * (k_rad ** 2))).real
    dynamic_inv_2d = (inv_spatial - inv_spatial.amin(dim=(-2, -1), keepdim=True)) / (
        inv_spatial.amax(dim=(-2, -1), keepdim=True) - inv_spatial.amin(dim=(-2, -1), keepdim=True) + 1e-8
    )

    spec_1d = torch.fft.rfft(c1_n, dim=1)
    freq_grid = torch.linspace(0.0, 1.0, spec_1d.shape[1], device=device, dtype=dtype).view(1, -1)
    inv_anchor_t = torch.fft.irfft(spec_1d * torch.exp(-2.2 * (freq_grid ** 2)), n=T, dim=1)

    x_c_t = torch.tanh(0.55 * c0_n)
    y_c_t = torch.tanh(0.55 * c1_n)
    r_amp_t = torch.sqrt(x_c_t ** 2 + y_c_t ** 2 + 1e-6)
    dx_t, dy_t = torch.zeros_like(x_c_t), torch.zeros_like(y_c_t)
    if T > 1:
        dx_t[:, 1:] = x_c_t[:, 1:] - x_c_t[:, :-1]
        dy_t[:, 1:] = y_c_t[:, 1:] - y_c_t[:, :-1]
    phase_vel_t = torch.tanh((x_c_t * dy_t - y_c_t * dx_t) / (r_amp_t ** 2 + 1e-4))
    spec_mag = torch.abs(spec_1d)
    spec_cent = (
        torch.sum(spec_mag * freq_grid, dim=1, keepdim=True)
        / (torch.sum(spec_mag, dim=1, keepdim=True) + 1e-6)
    ).expand(B, T)

    dynamic_anchors_bt = torch.stack(
        [x_c_t, y_c_t, r_amp_t, phase_vel_t, spec_cent, inv_anchor_t], dim=-1
    )
    return static_fourier_2d, dynamic_inv_2d, dynamic_anchors_bt


class ConcentricHyperzoomGuidanceSpace(nn.Module):
    """
    Detached guidance-only Fourier/Mellin Concentric Hyperzoom module
    (strictly ``@torch.no_grad()`` raw manifold extraction -> zero gradient leak).
    """

    def __init__(
        self,
        hidden_dim: int = 64,
        num_rings: int = 16,
        num_angles: int = 32,
        num_lines: int = 16,
        num_mellin_freqs: int = 8,
        initial_gain: float = 0.18,
    ) -> None:
        super().__init__()
        self.hidden_dim = int(hidden_dim)
        self.num_rings = int(num_rings)
        self.num_angles = int(num_angles)
        self.num_mellin_freqs = int(num_mellin_freqs)
        self.role = "guidance_only"

        self.concentric_cell = InwardConcentricLineBufferCell(
            num_rings=self.num_rings, num_angles=self.num_angles, num_lines=int(num_lines)
        )
        cand = torch.tensor(
            [[0.0, 0.0], [-0.30, -0.30], [0.30, -0.30], [-0.30, 0.30], [0.30, 0.30]],
            dtype=torch.float32,
        )
        self.register_buffer("candidate_centers_2d", cand)
        self.register_buffer("mellin_omegas", torch.linspace(0.5, 6.0, self.num_mellin_freqs))

        static_in_dim = self.num_mellin_freqs + 2 * self.num_rings  # 40
        self.static_guidance_proj = nn.Sequential(
            nn.Linear(static_in_dim, self.hidden_dim),
            nn.LayerNorm(self.hidden_dim),
            nn.GELU(),
            nn.Linear(self.hidden_dim, self.hidden_dim),
        )
        dynamic_in_dim = 2 * self.num_rings + 6  # 38
        self.dynamic_guidance_proj = nn.Sequential(
            nn.Linear(dynamic_in_dim, self.hidden_dim),
            nn.LayerNorm(self.hidden_dim),
            nn.GELU(),
            nn.Linear(self.hidden_dim, self.hidden_dim),
        )
        self.gamma_static = nn.Parameter(torch.tensor(float(initial_gain) * 0.55))
        self.gamma_dynamic = nn.Parameter(torch.tensor(float(initial_gain) * 0.85))
        self.last_telemetry: Dict[str, Any] = {}

    @torch.no_grad()
    def _extract_static_and_dynamic_manifolds_no_grad(
        self,
        static_fourier_2d: torch.Tensor,
        dynamic_inv_2d: torch.Tensor,
        explicit_center_xy: Optional[torch.Tensor] = None,
    ) -> Dict[str, torch.Tensor]:
        B = dynamic_inv_2d.shape[0]
        device, dtype = dynamic_inv_2d.device, dynamic_inv_2d.dtype
        if explicit_center_xy is None:
            best_scores = torch.full((B,), -1e9, device=device, dtype=dtype)
            best_centers = torch.zeros(B, 2, device=device, dtype=dtype)
            for c_idx in range(self.candidate_centers_2d.shape[0]):
                c_xy = self.candidate_centers_2d[c_idx].unsqueeze(0).expand(B, 2)
                rings_c, _ = self.concentric_cell.sample_concentric_rings(dynamic_inv_2d, c_xy)
                score = rings_c[:, -4:, :].var(dim=(1, 2)) + 0.5 * (
                    rings_c[:, 1:, :] - rings_c[:, :-1, :]
                ).abs().mean(dim=(1, 2))
                better = score > best_scores
                best_scores = torch.where(better, score, best_scores)
                best_centers = torch.where(better.unsqueeze(-1), c_xy, best_centers)
        else:
            best_centers = explicit_center_xy.to(device=device, dtype=dtype)

        origin_xy = torch.zeros(B, 2, device=device, dtype=dtype)
        static_buf = self.concentric_cell.evaluate_concentric_guidance_no_grad(static_fourier_2d, origin_xy)
        dyn_buf = self.concentric_cell.evaluate_concentric_guidance_no_grad(dynamic_inv_2d, best_centers)

        ring_mean = dyn_buf["ring_means"]
        s_k = self.concentric_cell.s_grid.view(1, self.num_rings, 1)
        om = self.mellin_omegas.view(1, 1, self.num_mellin_freqs)
        ds = float(self.concentric_cell.s_max) / max(1, self.num_rings - 1)
        f_weighted = ring_mean.unsqueeze(-1) * (torch.exp(0.5 * s_k) * ds)
        m_real = torch.sum(f_weighted * torch.cos(om * s_k), dim=1)
        m_imag = torch.sum(f_weighted * torch.sin(om * s_k), dim=1)
        mellin_power = torch.sqrt(m_real ** 2 + m_imag ** 2 + 1e-8)

        ld_b = dyn_buf["line_density"].unsqueeze(0).expand(B, -1)
        return {
            "static_raw": torch.cat([mellin_power, static_buf["ring_means"], ld_b], dim=-1).detach(),
            "dynamic_spatial_raw": torch.cat(
                [dyn_buf["ring_means"], dyn_buf["siegert_scale_rate"]], dim=-1
            ).detach(),
            "mellin_power": mellin_power.detach(),
            "chosen_centers": best_centers.detach(),
            "siegert_scale_rate": dyn_buf["siegert_scale_rate"].detach(),
            "scale_synergy_R": dyn_buf["scale_synergy_R"].detach(),
            "r_crest": dyn_buf["r_crest"].detach(),
        }

    def forward_sequence_guidance(
        self, h_seq: torch.Tensor, x_seq: Optional[torch.Tensor] = None
    ) -> Tuple[torch.Tensor, Dict[str, torch.Tensor]]:
        B, T, _D = h_seq.shape
        src_seq = x_seq if x_seq is not None else h_seq
        with torch.no_grad():
            static_f2d, dyn_inv2d, dyn_anchors_bt = sequence_to_dual_fourier_and_phase_space_2d(
                src_seq.detach(), grid_size=32
            )
            manifolds = self._extract_static_and_dynamic_manifolds_no_grad(static_f2d, dyn_inv2d)
            static_raw_bt = manifolds["static_raw"].unsqueeze(1).expand(B, T, -1).detach()
            dyn_raw_bt = torch.cat(
                [manifolds["dynamic_spatial_raw"].unsqueeze(1).expand(B, T, -1), dyn_anchors_bt], dim=-1
            ).detach()

        g_static = torch.tanh(self.static_guidance_proj(static_raw_bt))
        g_dynamic = torch.tanh(self.dynamic_guidance_proj(dyn_raw_bt))
        gam_s = torch.clamp(self.gamma_static, 0.02, 0.45)
        gam_d = torch.clamp(self.gamma_dynamic, 0.02, 0.45)
        h_guided = h_seq + gam_s * g_static + gam_d * g_dynamic

        self.last_telemetry = {
            "role": "guidance_only_no_backprop",
            "gamma_static": float(gam_s.detach().cpu().item()),
            "gamma_dynamic": float(gam_d.detach().cpu().item()),
            "r_crest": float(manifolds["r_crest"].mean().detach().cpu().item()),
        }
        return h_guided, {
            "static_guidance_seq": g_static,
            "dynamic_guidance_seq": g_dynamic,
            "chosen_centers": manifolds["chosen_centers"],
            "mellin_power": manifolds["mellin_power"],
        }


class AsymmetricTelescopingConcentricZoom(nn.Module):
    """2-pass macro -> micro crosshair telescoping GRU reading only detached Main tensors."""

    def __init__(
        self,
        concentric_space: ConcentricHyperzoomGuidanceSpace,
        dim: int = 64,
        subordinate_reward_scale: float = 0.15,
    ) -> None:
        super().__init__()
        object.__setattr__(self, "concentric_space", concentric_space)
        self.dim = int(dim)
        self.subordinate_reward_scale = float(subordinate_reward_scale)

        cell = concentric_space.concentric_cell
        lb = cell.line_bank
        self.register_buffer("base_s_grid", cell.s_grid.detach().clone())
        self.register_buffer("base_r_max", torch.tensor(float(cell.r_max), dtype=torch.float32))
        self.register_buffer("base_mellin_omegas", concentric_space.mellin_omegas.detach().clone())
        self.register_buffer("base_theta1", lb.theta1.detach().clone())
        self.register_buffer("base_theta2", lb.theta2.detach().clone())
        self.register_buffer("base_line_logits", torch.zeros_like(lb.line_weights))

        self.delta_s_grid = nn.Parameter(torch.zeros_like(self.base_s_grid))
        self.delta_r_max = nn.Parameter(torch.tensor(0.0, dtype=torch.float32))
        self.delta_mellin_omegas = nn.Parameter(torch.zeros_like(self.base_mellin_omegas))
        self.delta_theta1 = nn.Parameter(torch.zeros_like(self.base_theta1))
        self.delta_theta2 = nn.Parameter(torch.zeros_like(self.base_theta2))
        self.delta_line_logits = nn.Parameter(torch.zeros_like(self.base_line_logits))
        self.delta_W_zoom = nn.Parameter(torch.zeros(self.dim, self.dim))

        self.telescope_gru = nn.GRUCell(2 * self.dim, self.dim)
        self.crosshair_offset_head = nn.Sequential(
            nn.Linear(2 * self.dim, self.dim // 2),
            nn.SiLU(),
            nn.Linear(self.dim // 2, 2),
        )
        with torch.no_grad():
            for p in self.crosshair_offset_head.parameters():
                p.mul_(0.1)

        scale = self.subordinate_reward_scale
        for p in self.parameters():
            if p.requires_grad:
                p.register_hook(lambda grad, s=scale: grad * s)
        self.h_zoom_recurrent: Optional[torch.Tensor] = None

    def _sample_differentiable_pass(
        self,
        static_f2d: torch.Tensor,
        dyn_inv2d: torch.Tensor,
        dyn_anchors_last: torch.Tensor,
        center_xy: torch.Tensor,
        aperture_scale: torch.Tensor,
        main_weight_detached: torch.Tensor,
    ) -> Tuple[torch.Tensor, Dict[str, torch.Tensor]]:
        cs = self.concentric_space
        cell = cs.concentric_cell
        B = dyn_inv2d.shape[0]
        s_grid = (self.base_s_grid + 0.15 * torch.tanh(self.delta_s_grid)).clamp(min=0.0)
        r_max = ((self.base_r_max + 0.10 * torch.tanh(self.delta_r_max)) * aperture_scale).clamp(0.18, 0.98)
        radii = r_max * torch.exp(-s_grid)

        theta1 = self.base_theta1 + 0.20 * torch.tanh(self.delta_theta1)
        theta2 = self.base_theta2 + 0.20 * torch.tanh(self.delta_theta2)
        lw = F.softmax(self.base_line_logits + self.delta_line_logits, dim=0)
        d_l = torch.abs(torch.cos((theta2 - theta1) * 0.5)).unsqueeze(0)
        active = torch.sigmoid(25.0 * ((radii / (r_max + 1e-8)).unsqueeze(1) - d_l))
        line_density = torch.sum(active * lw.unsqueeze(0), dim=1) * (
            1.0 + 0.5 * torch.mean(torch.sigmoid(10.0 * torch.sin(theta1.unsqueeze(1) - theta2.unsqueeze(0))))
        )
        mellin_omegas = (self.base_mellin_omegas + 0.35 * torch.tanh(self.delta_mellin_omegas)).clamp(min=0.2)

        r_grid = radii.view(1, cell.num_rings, 1)
        a_grid = cell.angles.view(1, 1, cell.num_angles)
        dx, dy = r_grid * torch.cos(a_grid), r_grid * torch.sin(a_grid)
        grid_zero = torch.stack([dx.expand(B, -1, -1), dy.expand(B, -1, -1)], dim=-1).clamp(-0.98, 0.98)
        static_rm = F.grid_sample(
            static_f2d, grid_zero, mode="bilinear", padding_mode="border", align_corners=True
        ).squeeze(1).mean(dim=-1)

        cx, cy = center_xy[:, 0].view(B, 1, 1), center_xy[:, 1].view(B, 1, 1)
        grid_dyn = torch.stack([(cx + dx).clamp(-0.98, 0.98), (cy + dy).clamp(-0.98, 0.98)], dim=-1)
        dyn_rings = F.grid_sample(
            dyn_inv2d, grid_dyn, mode="bilinear", padding_mode="border", align_corners=True
        ).squeeze(1)
        dyn_rm = dyn_rings.mean(dim=-1)
        dyn_rs = dyn_rings.std(dim=-1, correction=0) + 1e-5

        ds = float(cell.s_max) / max(1, cell.num_rings - 1)
        rad_grad = torch.zeros_like(dyn_rm)
        rad_grad[:, 1:] = (dyn_rm[:, 1:] - dyn_rm[:, :-1]) / (ds + 1e-6)
        z_upper = (0.25 - (0.65 * dyn_rm + 0.35 * rad_grad.abs())) / (dyn_rs + 0.08)
        sieg_sr = 1.0 / (0.5 + math.sqrt(math.pi) * torch.sigmoid(1.702 * z_upper) + 1e-6)

        s_k = s_grid.view(1, cell.num_rings, 1)
        om = mellin_omegas.view(1, 1, cs.num_mellin_freqs)
        fw = dyn_rm.unsqueeze(-1) * (torch.exp(0.5 * s_k) * ds)
        mellin_power = torch.sqrt(
            torch.sum(fw * torch.cos(om * s_k), dim=1) ** 2
            + torch.sum(fw * torch.sin(om * s_k), dim=1) ** 2
            + 1e-8
        )

        static_raw = torch.cat([mellin_power, static_rm, line_density.unsqueeze(0).expand(B, -1)], dim=-1)
        dyn_raw = torch.cat([dyn_rm, sieg_sr, dyn_anchors_last], dim=-1)
        g_raw = torch.clamp(cs.gamma_static, 0.02, 0.35) * torch.tanh(
            cs.static_guidance_proj(static_raw)
        ) + torch.clamp(cs.gamma_dynamic, 0.02, 0.35) * torch.tanh(cs.dynamic_guidance_proj(dyn_raw))

        w_eff = main_weight_detached.detach() + self.delta_W_zoom
        g_proj = torch.tanh(F.linear(g_raw, w_eff))

        crest_idx = torch.argmax(dyn_rm, dim=-1)
        r_crest = radii[crest_idx]
        ring_at_crest = dyn_rings[torch.arange(B, device=dyn_rings.device), crest_idx, :]
        best_ang = cell.angles[torch.argmax(ring_at_crest, dim=-1)]
        crest_xy = torch.stack(
            [
                center_xy[:, 0] + 0.5 * r_crest * torch.cos(best_ang),
                center_xy[:, 1] + 0.5 * r_crest * torch.sin(best_ang),
            ],
            dim=-1,
        ).clamp(-0.65, 0.65)
        return g_proj, {"r_crest": r_crest, "crest_xy": crest_xy}

    def forward_telescoping_zoom(
        self,
        *,
        h_main_detached: torch.Tensor,
        traj_seq_detached: torch.Tensor,
        main_weight_detached: torch.Tensor,
        g_ign: torch.Tensor,
    ) -> Tuple[torch.Tensor, Dict[str, Any]]:
        h_m = h_main_detached.detach()
        seq = traj_seq_detached.detach()
        w_m = main_weight_detached.detach()
        B, dev = h_m.shape[0], h_m.device
        if (
            self.h_zoom_recurrent is None
            or self.h_zoom_recurrent.shape[0] != B
            or self.h_zoom_recurrent.device != dev
        ):
            h_prev = torch.zeros(B, self.dim, device=dev, dtype=h_m.dtype)
        else:
            h_prev = self.h_zoom_recurrent.detach()

        with torch.no_grad():
            static_f2d, dyn_inv2d, dyn_anchors_bt = sequence_to_dual_fourier_and_phase_space_2d(
                seq, grid_size=32
            )
            dyn_last = dyn_anchors_bt[:, -1, :].detach()

        c1 = 0.35 * torch.tanh(self.crosshair_offset_head(torch.cat([h_prev, h_m], dim=-1)))
        g1, p1 = self._sample_differentiable_pass(
            static_f2d, dyn_inv2d, dyn_last, c1, torch.tensor(1.0, device=dev), w_m
        )
        h_mid = self.telescope_gru(torch.cat([g1 * g_ign, h_m * g_ign], dim=-1), h_prev)

        nudge = 0.20 * torch.tanh(self.crosshair_offset_head(torch.cat([h_mid, h_m], dim=-1)))
        c2 = (p1["crest_xy"] + nudge).clamp(-0.75, 0.75)
        ap2 = p1["r_crest"].mean().clamp(0.35, 0.85)
        g2, p2 = self._sample_differentiable_pass(static_f2d, dyn_inv2d, dyn_last, c2, ap2, w_m)
        h_fin = self.telescope_gru(torch.cat([g2 * g_ign, h_m * g_ign], dim=-1), h_mid)
        h_out = g_ign * h_fin + (1.0 - g_ign) * h_prev
        self.h_zoom_recurrent = h_out.detach()
        return h_out, {
            "pass1_center_xy": [round(float(x), 4) for x in c1[0].detach().cpu().tolist()],
            "pass2_center_xy": [round(float(x), 4) for x in c2[0].detach().cpu().tolist()],
            "micro_aperture": round(float(ap2.detach().cpu().item()), 4),
            "pass2_r_crest": round(float(p2["r_crest"].mean().detach().cpu().item()), 4),
        }


class GraphPolarDensityZoomNet(nn.Module):
    """
    Generic graph-to-polar density & Mellin telescoping zoom module.
    Operates on any ``(node_features, edge_index)`` graph (or falls back to latent
    embedding geometry when ``edge_index is None``).
    Exact parameter names/shapes match ``asymmetric_concat_zoom.graph_zoom_net.*``.
    """

    def __init__(
        self,
        dim: int = 64,
        num_rings: int = 16,
        num_angles: int = 32,
        num_mellin_freqs: int = 8,
        subordinate_reward_scale: float = 0.15,
    ) -> None:
        super().__init__()
        self.dim = int(dim)
        self.num_rings = int(num_rings)
        self.num_angles = int(num_angles)
        self.num_mellin_freqs = int(num_mellin_freqs)

        s_grid = torch.linspace(0.0, 2.6, self.num_rings)
        angles = torch.linspace(0.0, 2.0 * math.pi * (1.0 - 1.0 / self.num_angles), self.num_angles)
        self.register_buffer("base_s_grid", s_grid)
        self.register_buffer("angles", angles)
        self.register_buffer("base_mellin_omegas", torch.linspace(0.5, 6.0, self.num_mellin_freqs))

        self.delta_s_grid = nn.Parameter(torch.zeros(self.num_rings))
        self.delta_r_max = nn.Parameter(torch.tensor(0.0, dtype=torch.float32))
        self.delta_mellin_omegas = nn.Parameter(torch.zeros(self.num_mellin_freqs))
        self.delta_W_graph_zoom = nn.Parameter(torch.zeros(self.dim, self.dim))

        # 40 = num_mellin_freqs (8) + ring_means (16) + radial_grads (16)
        self.graph_feature_proj = nn.Sequential(
            nn.Linear(self.num_mellin_freqs + 2 * self.num_rings, self.dim),
            nn.SiLU(),
            nn.Linear(self.dim, self.dim),
        )
        self.crosshair_offset_head = nn.Sequential(
            nn.Linear(2 * self.dim, self.dim // 2),
            nn.SiLU(),
            nn.Linear(self.dim // 2, 2),
        )
        self.telescope_gru = nn.GRUCell(2 * self.dim, self.dim)

        scale = float(subordinate_reward_scale)
        for p in self.parameters():
            if p.requires_grad:
                p.register_hook(lambda grad, s=scale: grad * s)

    @torch.no_grad()
    def _graph_to_polar_density_2d(
        self, node_features: Optional[torch.Tensor], edge_index: Optional[torch.Tensor], grid_size: int = 32
    ) -> torch.Tensor:
        dev = self.base_s_grid.device
        if node_features is None or node_features.shape[0] < 2:
            return torch.zeros(1, 1, grid_size, grid_size, device=dev)
        nf = F.normalize(node_features.detach().to(dev), p=2, dim=-1)
        sim = torch.matmul(nf, nf.t())
        if edge_index is not None and edge_index.ndim == 2 and edge_index.shape[1] > 0:
            src = edge_index[0].to(dev).clamp(0, nf.shape[0] - 1)
            dst = edge_index[1].to(dev).clamp(0, nf.shape[0] - 1)
            adj = torch.zeros_like(sim)
            adj[src, dst] = 1.0
            adj[dst, src] = 1.0
            sim = 0.5 * sim + 0.5 * adj
        img = F.interpolate(sim.unsqueeze(0).unsqueeze(0), size=(grid_size, grid_size), mode="bilinear", align_corners=False)
        return (img - img.amin()) / (img.amax() - img.amin() + 1e-6)

    def forward(
        self,
        h_main_detached: torch.Tensor,
        main_weight_detached: torch.Tensor,
        node_features: Optional[torch.Tensor] = None,
        edge_index: Optional[torch.Tensor] = None,
    ) -> torch.Tensor:
        h_m = h_main_detached.detach()
        w_m = main_weight_detached.detach()
        B, dev = h_m.shape[0], h_m.device
        density = self._graph_to_polar_density_2d(node_features, edge_index, grid_size=32).expand(B, -1, -1, -1)

        s_grid = (self.base_s_grid + 0.15 * torch.tanh(self.delta_s_grid)).clamp(min=0.0)
        r_max = (0.90 + 0.10 * torch.tanh(self.delta_r_max)).clamp(0.18, 0.98)
        radii = r_max * torch.exp(-s_grid)
        r_grid = radii.view(1, self.num_rings, 1)
        a_grid = self.angles.view(1, 1, self.num_angles)
        c_xy = 0.35 * torch.tanh(self.crosshair_offset_head(torch.cat([h_m, h_m], dim=-1)))
        gx = (c_xy[:, 0].view(B, 1, 1) + r_grid * torch.cos(a_grid)).clamp(-0.98, 0.98)
        gy = (c_xy[:, 1].view(B, 1, 1) + r_grid * torch.sin(a_grid)).clamp(-0.98, 0.98)
        rings = F.grid_sample(
            density, torch.stack([gx, gy], dim=-1), mode="bilinear", padding_mode="border", align_corners=True
        ).squeeze(1)
        r_mean = rings.mean(dim=-1)
        r_grad = torch.zeros_like(r_mean)
        r_grad[:, 1:] = r_mean[:, 1:] - r_mean[:, :-1]

        s_k = s_grid.view(1, self.num_rings, 1)
        om = (self.base_mellin_omegas + 0.35 * torch.tanh(self.delta_mellin_omegas)).clamp(min=0.2).view(1, 1, -1)
        fw = r_mean.unsqueeze(-1) * torch.exp(0.5 * s_k)
        mellin = torch.sqrt(
            torch.sum(fw * torch.cos(om * s_k), dim=1) ** 2
            + torch.sum(fw * torch.sin(om * s_k), dim=1) ** 2
            + 1e-8
        )
        feat40 = torch.cat([mellin, r_mean, r_grad], dim=-1)
        g_proj = torch.tanh(F.linear(self.graph_feature_proj(feat40), w_m + self.delta_W_graph_zoom))
        return self.telescope_gru(torch.cat([g_proj, h_m], dim=-1), torch.zeros_like(h_m))


class AsymmetricConcatCoordinator(nn.Module):
    """
    Concatenates ``[h_main.detach() || h_zoom]`` (128D) with directional cosine
    disagreement veto and subordinate authority cap (``max_zoom_authority = 0.20``).
    Exact parameter names/shapes match ``asymmetric_concat_zoom.*`` (48 tensors).
    """

    def __init__(
        self,
        concentric_space: ConcentricHyperzoomGuidanceSpace,
        dim: int = 64,
        max_zoom_authority: float = 0.20,
        subordinate_reward_scale: float = 0.15,
    ) -> None:
        super().__init__()
        self.dim = int(dim)
        self.max_zoom_authority = float(max_zoom_authority)

        self.telescoping_zoom = AsymmetricTelescopingConcentricZoom(
            concentric_space=concentric_space,
            dim=self.dim,
            subordinate_reward_scale=subordinate_reward_scale,
        )
        self.graph_zoom_net = GraphPolarDensityZoomNet(
            dim=self.dim, subordinate_reward_scale=subordinate_reward_scale
        )
        self.zoom_nav_head = nn.Linear(2 * self.dim, 2)
        self.zoom_iter_head = nn.Linear(2 * self.dim, 1)
        self.zoom_link_head = nn.Sequential(
            nn.Linear(3 * self.dim + 6, self.dim // 2),
            nn.SiLU(),
            nn.Linear(self.dim // 2, 1),
        )
        scale = float(subordinate_reward_scale)
        for nm, p in self.named_parameters():
            if "telescoping_zoom" not in nm and "graph_zoom_net" not in nm and p.requires_grad:
                p.register_hook(lambda grad, s=scale: grad * s)

    def forward(
        self,
        *,
        h_main: torch.Tensor,
        traj_seq_detached: torch.Tensor,
        main_weight_detached: torch.Tensor,
        g_ign: torch.Tensor,
        base_nav_logits: torch.Tensor,
        base_pred_iters: torch.Tensor,
        node_features: Optional[torch.Tensor] = None,
        edge_index: Optional[torch.Tensor] = None,
    ) -> Dict[str, Any]:
        h_z_seq, z_info = self.telescoping_zoom.forward_telescoping_zoom(
            h_main_detached=h_main.detach(),
            traj_seq_detached=traj_seq_detached.detach(),
            main_weight_detached=main_weight_detached.detach(),
            g_ign=g_ign.detach(),
        )
        h_z_graph = self.graph_zoom_net(
            h_main_detached=h_main.detach(),
            main_weight_detached=main_weight_detached.detach(),
            node_features=node_features,
            edge_index=edge_index,
        )
        h_zoom = 0.65 * h_z_seq + 0.35 * h_z_graph
        h_concat = torch.cat([h_main.detach(), h_zoom], dim=-1)

        accord = F.cosine_similarity(h_main.detach(), h_zoom, dim=-1, eps=1e-6).clamp(min=0.0)
        eff_auth = self.max_zoom_authority * accord.unsqueeze(-1)

        nav_delta = self.zoom_nav_head(h_concat)
        iter_delta = self.zoom_iter_head(h_concat).squeeze(-1)
        nav_veto = (torch.sum(base_nav_logits.detach() * nav_delta, dim=-1, keepdim=True) > 0.0).float()

        return {
            "h_zoom": h_zoom,
            "accord": accord,
            "nav_logits": base_nav_logits + eff_auth * nav_veto * nav_delta,
            "pred_iters": base_pred_iters + eff_auth.squeeze(-1) * iter_delta,
            "zoom_info": z_info,
        }
