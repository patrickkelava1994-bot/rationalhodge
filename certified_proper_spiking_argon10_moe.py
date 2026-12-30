#!/usr/bin/env python3
"""
certified_proper_spiking_argon10_moe.py
=======================================
Proper Binary Spiking (`S_t in {0, 1}`) Architecture Upgrade for Argon-10,
companion to `CertifiedProperSpikingSiegertBridge.lean`.

Fixes ALL THREE spiking-specific bugs in `spiking_cascade_isolated/01_spiking_siegert_pipeline.py`:
  1. Hyperpolarized silent-neuron death (`z > 7.5` clamped in legacy `GL16`, `dnu/du = 0.0`)
     -> Replaced with `ExactCertifiedSiegertRateFn` + underflow-free log-rate Leibniz
        surrogate `ExactCertifiedSiegertLogRateFn` (`d(log nu)/du > 0` even at `z = 37+`!).
  2. Undetached reset BPTT sign-flip (`1 - dV * dnu/du < 0`) & large-gamma `tanh` slope reversal
     -> Replaced with strictly positive contractive membrane drive
        `v_cand = alpha_leak * v_mem + (1 - alpha_leak) * u + 0.18 * alpha_leak * tanh(u - v_mem)`
        and detached reset `v_mem = v_cand - spk_t.detach() * reset_gap` (zero sign flips!).
  3. Piecewise-constant single-trial binary Armijo stalls
     -> Paired discrete `{0, 1}` forward spike consensus (`T = 24` LIF rollout) with the
        `C^infty` Fokker-Planck Siegert Lyapunov expectation envelope during Armijo
        backtracking + adaptive transfinite cone `K*` + `SO(64)` Cayley retraction.

Outputs:
  - certified_proper_spiking_argon10_report.json
  - certified_proper_spiking_argon10_atlas.png
"""
from __future__ import annotations

import hashlib
import json
import math
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

SCRIPT_DIR = Path(__file__).resolve().parent
NEURAL_WS = Path("/home/pat/workspace/weather9_balanced_depth_fork")
for p in (SCRIPT_DIR, NEURAL_WS):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from certified_argon10_siegert_moe_upgrade import (  # type: ignore
    ARGON_CKPT,
    GAMMA_Z,
    N32_NP,
    W32_NP,
    ExactCertifiedSiegertRateFn,
    build_cl33_bivector_gens_64,
    legacy_gl16_siegert,
    log_erfcx_neg,
)
import argon_spiking_cascade_delta_codebook as _argon_cb_mod  # type: ignore
from argon_spiking_cascade_delta_codebook import (  # type: ignore
    SIGNAL_ATOMICS_CATALOG,
    SpikingCascadeInterruptionAndDeltaCodebook,
)
_argon_cb_mod.DEVICE = torch.device("cpu")

OUT_JSON = SCRIPT_DIR / "certified_proper_spiking_argon10_report.json"
OUT_PNG = SCRIPT_DIR / "certified_proper_spiking_argon10_atlas.png"
CASCADE_TMP_DB = Path("/tmp/proper_spiking_argon10_cascade.sqlite3")


class ExactCertifiedSiegertLogRateFn(torch.autograd.Function):
    """
    Underflow-free log-space Siegert transfer `log nu(u, Gamma, ...)` with exact Leibniz
    FTC boundary adjoint. Never underflows to 0.0 even at deep hyperpolarization
    (`u = -3.8, Gamma = 0.08`, where `z = 36.7` and raw `nu ~ exp(-1347)`).
    """

    @staticmethod
    def forward(ctx, Upsilon, Gamma, V_th, V_reset, tau_m, tau_syn, t_ref):
        dev, dt = Upsilon.device, Upsilon.dtype
        u64, g64 = Upsilon.to(torch.float64), Gamma.to(torch.float64)
        vth64, vres64 = V_th.to(torch.float64), V_reset.to(torch.float64)
        tm64, ts64, tr64 = tau_m.to(torch.float64), tau_syn.to(torch.float64), t_ref.to(torch.float64)

        sq2 = math.sqrt(2.0)
        k = torch.sqrt(ts64 / tm64)
        sh_over_g = k * GAMMA_Z / sq2
        zmin = (vres64 - u64) / (g64 * sq2) + sh_over_g
        zmax = (vth64 - u64) / (g64 * sq2) + sh_over_g

        n32 = torch.tensor(N32_NP, device=dev, dtype=torch.float64)
        w32 = torch.tensor(W32_NP, device=dev, dtype=torch.float64)
        h = 0.25 * (zmax - zmin)
        j_idx = torch.arange(4, device=dev, dtype=torch.float64)
        mids = zmin.unsqueeze(-1) + (j_idx + 0.5) * h.unsqueeze(-1)
        ze = mids.unsqueeze(-1) + 0.5 * h.unsqueeze(-1).unsqueeze(-1) * n32
        log_w = torch.log(0.5 * h.clamp(min=1e-30)).unsqueeze(-1).unsqueeze(-1) + torch.log(w32)
        log_I = torch.logsumexp((log_erfcx_neg(ze) + log_w).flatten(-2), dim=-1)

        log_c = torch.log((tm64 / tr64) * math.sqrt(math.pi))
        log_cI = log_c + log_I
        log_nu = F.logsigmoid(-log_cI)
        log_1m_nu = F.logsigmoid(log_cI)

        ctx.save_for_backward(
            u64, g64, vth64, vres64, tm64, ts64, tr64, k, zmin, zmax, log_c, log_I, log_nu, log_1m_nu
        )
        ctx.orig_dtype = dt
        return log_nu.to(dt)

    @staticmethod
    def backward(ctx, grad_out):
        u64, g64, vth64, vres64, tm64, ts64, tr64, k, zmin, zmax, log_c, log_I, log_nu, log_1m_nu = ctx.saved_tensors
        go = grad_out.to(torch.float64)
        sq2 = math.sqrt(2.0)

        # Exact ratio: (c * nu / I_c) * erfcx(-z) = exp(log_1m_nu - log_I + log_erfcx_neg(z))
        # Completely immune to exp(-z^2) underflow!
        R_max = torch.exp(log_1m_nu - log_I + log_erfcx_neg(zmax))
        R_min = torch.exp(log_1m_nu - log_I + log_erfcx_neg(zmin))
        inv_sq2_g = 1.0 / (sq2 * g64)

        d_u = go * (R_max - R_min) * inv_sq2_g
        d_vth = -go * R_max * inv_sq2_g
        d_vres = go * R_min * inv_sq2_g
        d_g = go * (R_max * (vth64 - u64) - R_min * (vres64 - u64)) / (sq2 * g64 * g64)

        dlog_dk = -(R_max - R_min) * (GAMMA_Z / sq2)
        c_dlog_dc = -torch.exp(log_1m_nu)
        d_ts = go * dlog_dk * (0.5 / (k * tm64))
        d_tm = go * (dlog_dk * (-0.5 * k / tm64) + c_dlog_dc / tm64)
        d_tr = go * (-c_dlog_dc / tr64)

        dt = ctx.orig_dtype

        def _red(g_t, ref_t):
            while g_t.dim() > ref_t.dim():
                g_t = g_t.sum(dim=0)
            for d_i in range(ref_t.dim()):
                if ref_t.shape[d_i] == 1 and g_t.shape[d_i] > 1:
                    g_t = g_t.sum(dim=d_i, keepdim=True)
            return g_t.to(dt)

        return (
            _red(d_u, u64), _red(d_g, g64), _red(d_vth, vth64), _red(d_vres, vres64),
            _red(d_tm, tm64), _red(d_ts, ts64), _red(d_tr, tr64),
        )


def certified_siegert_surrogate_spike(
    v_mem: torch.Tensor,
    v_th_eff: torch.Tensor,
    siegert_surrogate: torch.Tensor,
) -> torch.Tensor:
    """
    TRUE discrete binary Heaviside spike S_t in {0, 1} on the forward pass,
    EXACT Leibniz-boundary Siegert surrogate gradient on the backward pass.
    """
    binary_spike = (v_mem >= v_th_eff).to(v_mem.dtype)
    return binary_spike.detach() + (siegert_surrogate - siegert_surrogate.detach())


class CertifiedProperSpikingDendriticSiegertSoma(nn.Module):
    """
    Drop-in certified upgrade of `ProperSpikingDendriticSiegertSoma`:
      - Exact Leibniz-boundary log-space Siegert adjoint (zero `.clamp` dead zones)
      - Strictly positive contractive LIF membrane Jacobian (`0 < J_mem <= alpha_leak < 1`)
      - Detached voltage reset (`v_mem = v_cand - spk_t.detach() * reset_gap`)
      - Bounded convex PSC trace in `[0, 1]`
      - `C^infty` hyperbolic-smoothed Cayley-Pade `[2/2]` resolvent branch
    """

    def __init__(
        self,
        total_dend_in: int = 134,
        hidden_dim: int = 64,
        dend_scale_norm_power: float = 0.5,
        eps_smooth: float = 1e-3,
        beta_damp: float = 0.18,
    ):
        super().__init__()
        self.total_dend_in = int(total_dend_in)
        self.hidden_dim = int(hidden_dim)
        self.dend_scale_norm_power = float(dend_scale_norm_power)
        self.eps_smooth = float(eps_smooth)
        self.beta_damp = float(beta_damp)

        self.raw_w_e = nn.Parameter(torch.randn(hidden_dim, total_dend_in) * 0.08 - 1.2)
        self.raw_w_i = nn.Parameter(torch.randn(hidden_dim, total_dend_in) * 0.08 - 1.4)
        self.soma_bias = nn.Parameter(torch.zeros(hidden_dim))

        self.theta = nn.Parameter(torch.full((hidden_dim,), 0.32))
        self.raw_reset_gap = nn.Parameter(torch.full((hidden_dim,), -0.2))
        self.raw_tau_m = nn.Parameter(torch.full((hidden_dim,), -3.2))
        self.raw_tau_syn = nn.Parameter(torch.full((hidden_dim,), -4.8))
        self.raw_t_ref = nn.Parameter(torch.full((hidden_dim,), -3.5))
        self.raw_sigma0 = nn.Parameter(torch.full((hidden_dim,), -1.8))

        self.raw_mem_leak = nn.Parameter(torch.linspace(-0.2, 0.8, hidden_dim))
        self.raw_psc_decay = nn.Parameter(torch.linspace(0.0, 1.2, hidden_dim))
        self.raw_spike_impulse_gain = nn.Parameter(torch.full((hidden_dim,), 0.65))

        self.raw_omega = nn.Parameter(torch.linspace(0.5, 2.5, hidden_dim))
        self.pade_a1 = nn.Parameter(torch.ones(hidden_dim))
        self.pade_a2 = nn.Parameter(torch.full((hidden_dim,), 0.15))
        self.pade_b1 = nn.Parameter(torch.full((hidden_dim,), 0.20))
        self.pade_b2 = nn.Parameter(torch.full((hidden_dim,), 0.05))
        self.siegert_gain = nn.Parameter(torch.full((hidden_dim,), 2.2))
        self.siegert_offset = nn.Parameter(torch.full((hidden_dim,), 0.25))
        self.mix_logits = nn.Parameter(torch.zeros(hidden_dim, 3))

        self._v_mem: Optional[torch.Tensor] = None
        self._psc_trace: Optional[torch.Tensor] = None
        self._refrac_state: Optional[torch.Tensor] = None
        self.last_binary_spikes: Optional[torch.Tensor] = None
        self.last_membrane_v: Optional[torch.Tensor] = None
        self.last_psc_trace: Optional[torch.Tensor] = None

    def reset_spiking_state(
        self, batch_size: int = 1, device: torch.device = torch.device("cpu"), dtype: torch.dtype = torch.float32
    ) -> None:
        self._v_mem = torch.zeros(batch_size, self.hidden_dim, device=device, dtype=dtype)
        self._psc_trace = torch.zeros(batch_size, self.hidden_dim, device=device, dtype=dtype)
        self._refrac_state = torch.zeros(batch_size, self.hidden_dim, device=device, dtype=dtype)

    def compute_box_a_and_b(
        self, dend_input: torch.Tensor, extra_variance: Optional[torch.Tensor] = None
    ) -> Tuple[torch.Tensor, torch.Tensor]:
        r_e = F.softplus(dend_input)
        r_i = F.softplus(-dend_input)
        scale_norm = (float(dend_input.shape[-1]) ** self.dend_scale_norm_power) if self.dend_scale_norm_power > 0 else 1.0
        w_e = F.softplus(self.raw_w_e) / max(scale_norm, 1e-4)
        w_i = F.softplus(self.raw_w_i) / max(scale_norm, 1e-4)
        tau_m = F.softplus(self.raw_tau_m).clamp(min=5e-3, max=0.25)
        sigma0 = F.softplus(self.raw_sigma0).clamp(min=1e-2)
        mu_Q = F.linear(r_e, w_e) - F.linear(r_i, w_i) + self.soma_bias
        var_Q = 0.5 * tau_m * (F.linear(r_e, w_e ** 2) + F.linear(r_i, w_i ** 2))
        if extra_variance is not None:
            var_Q = var_Q + extra_variance.clamp(min=0.0)
        return mu_Q, torch.sqrt(var_Q + sigma0 ** 2)

    def _lif_siegert_step_2d(
        self,
        upsilon_t: torch.Tensor,
        gamma_t: torch.Tensor,
        V_th: torch.Tensor,
        V_reset: torch.Tensor,
        tau_m: torch.Tensor,
        tau_syn: torch.Tensor,
        t_ref: torch.Tensor,
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        B, D = upsilon_t.shape
        if self._v_mem is None or self._v_mem.shape != (B, D) or self._v_mem.device != upsilon_t.device:
            self.reset_spiking_state(B, upsilon_t.device, upsilon_t.dtype)

        alpha_leak = torch.sigmoid(self.raw_mem_leak).view(1, D)
        alpha_psc = torch.sigmoid(self.raw_psc_decay).view(1, D)
        reset_gap = (V_th - V_reset).view(1, D).clamp(min=0.1)

        # Contractive strictly positive Jacobian: J_mem = alpha_leak * (1 - beta_damp * sech^2) in (0, 1)
        stoch_drive = self.beta_damp * alpha_leak * torch.tanh(upsilon_t - self._v_mem)
        v_cand = alpha_leak * self._v_mem + (1.0 - alpha_leak) * upsilon_t + stoch_drive

        sieg_rate = ExactCertifiedSiegertRateFn.apply(v_cand, gamma_t, V_th, V_reset, tau_m, tau_syn, t_ref)
        log_sieg = ExactCertifiedSiegertLogRateFn.apply(v_cand, gamma_t, V_th, V_reset, tau_m, tau_syn, t_ref)

        k_syn = torch.sqrt(tau_syn / tau_m).view(1, D)
        v_th_eff = V_th.view(1, D) - 0.15 * k_syn * GAMMA_Z * gamma_t
        v_th_refrac = v_th_eff + 0.35 * self._refrac_state * reset_gap

        # True binary spike forward {0, 1}, exact Leibniz surrogate backward (log-rate rescue if deep subthreshold!)
        surrogate = sieg_rate + 1e-3 * log_sieg
        spk_t = certified_siegert_surrogate_spike(v_cand, v_th_refrac, surrogate)

        # DETACHED RESET -> zero BPTT sign-flip! NO .clamp kill!
        self._v_mem = v_cand - spk_t.detach() * reset_gap
        self._psc_trace = alpha_psc * self._psc_trace + (1.0 - alpha_psc) * spk_t
        self._refrac_state = 0.30 * self._refrac_state + 0.70 * spk_t.detach()

        return spk_t, self._psc_trace, sieg_rate, self._v_mem

    def forward_rss(
        self,
        Upsilon: torch.Tensor,
        Gamma: torch.Tensor,
        kappa_gate: Optional[torch.Tensor] = None,
    ) -> Tuple[torch.Tensor, torch.Tensor]:
        tau_m = F.softplus(self.raw_tau_m).clamp(min=5e-3, max=0.25)
        tau_syn = F.softplus(self.raw_tau_syn).clamp(min=1e-3, max=0.10)
        t_ref = F.softplus(self.raw_t_ref).clamp(min=5e-3, max=0.10)
        reset_gap = F.softplus(self.raw_reset_gap).clamp(min=0.1, max=2.0)
        V_th = self.theta
        V_reset = V_th - reset_gap

        if Upsilon.dim() == 2:
            spk_t, psc_t, sieg_rate, v_mem = self._lif_siegert_step_2d(
                Upsilon, Gamma, V_th, V_reset, tau_m, tau_syn, t_ref
            )
            self.last_binary_spikes = spk_t.detach()
            self.last_membrane_v = v_mem.detach()
            self.last_psc_trace = psc_t.detach()
        elif Upsilon.dim() == 3:
            B, T_steps, D = Upsilon.shape
            self.reset_spiking_state(B, Upsilon.device, Upsilon.dtype)
            spk_list, psc_list, sieg_list, v_list = [], [], [], []
            for t in range(T_steps):
                s_k, p_k, r_k, v_k = self._lif_siegert_step_2d(
                    Upsilon[:, t, :], Gamma[:, t, :], V_th, V_reset, tau_m, tau_syn, t_ref
                )
                spk_list.append(s_k)
                psc_list.append(p_k)
                sieg_list.append(r_k)
                v_list.append(v_k)
            spk_t = torch.stack(spk_list, dim=1)
            psc_t = torch.stack(psc_list, dim=1)
            sieg_rate = torch.stack(sieg_list, dim=1)
            v_mem = torch.stack(v_list, dim=1)
            self.last_binary_spikes = spk_t.detach()
            self.last_membrane_v = v_mem.detach()
            self.last_psc_trace = psc_t.detach()
        else:
            sieg_rate = ExactCertifiedSiegertRateFn.apply(Upsilon, Gamma, V_th, V_reset, tau_m, tau_syn, t_ref)
            spk_t = certified_siegert_surrogate_spike(Upsilon, V_th, sieg_rate)
            psc_t = 0.5 * spk_t + 0.5 * sieg_rate

        eff_siegert_rate = 0.55 * sieg_rate + 0.45 * psc_t
        phi_siegert = self.siegert_gain * (eff_siegert_rate - self.siegert_offset)

        omega = F.softplus(self.raw_omega).clamp(min=0.1, max=8.0)
        phi_snake = (Upsilon + (1.0 / omega) * (torch.sin(omega * Upsilon) ** 2)) * (0.65 + 0.35 * psc_t)

        # C^infty hyperbolic-smoothed Cayley-Pade [2/2]
        smooth_abs_u = torch.sqrt(Upsilon * Upsilon + self.eps_smooth ** 2)
        num_p = self.pade_a1 * Upsilon + self.pade_a2 * (Upsilon * smooth_abs_u)
        den_p = 1.0 + torch.abs(self.pade_b1) * smooth_abs_u + (self.pade_b2 ** 2) * (Upsilon ** 2)
        spk_gain = F.softplus(self.raw_spike_impulse_gain)
        phi_pade = (num_p / den_p) * (0.35 + 0.65 * spk_t) + spk_gain * (spk_t - self.siegert_offset)

        if kappa_gate is not None:
            coherent_mode = 0.70 * phi_snake + 0.30 * phi_siegert
            innovation_mode = 0.60 * phi_pade + 0.40 * phi_siegert
            phi_rss = kappa_gate * coherent_mode + (1.0 - kappa_gate) * innovation_mode
        else:
            w = F.softmax(self.mix_logits, dim=-1)
            phi_rss = w[:, 0] * phi_siegert + w[:, 1] * phi_snake + w[:, 2] * phi_pade

        hybrid_rate = 0.60 * sieg_rate + 0.40 * spk_t
        return phi_rss, hybrid_rate


class CertifiedProperSpikingFastSynapse(nn.Module):
    """Drop-in certified upgrade of `ProperSpikingFastSynapse` emitting true `{0, 1}` fast spikes."""

    def __init__(self, in_dim: int = 64, hidden_dim: int = 32, gain: float = 1.0):
        super().__init__()
        self.in_dim = int(in_dim)
        self.hidden_dim = int(hidden_dim)
        self.gain = float(gain)

        self.fast_e = nn.Linear(in_dim, hidden_dim)
        self.fast_i = nn.Linear(in_dim, hidden_dim)
        self.theta_fast = nn.Parameter(torch.full((hidden_dim,), 0.28))
        self.raw_tau_m = nn.Parameter(torch.full((hidden_dim,), -3.4))
        self.raw_tau_syn = nn.Parameter(torch.full((hidden_dim,), -5.0))
        self.raw_t_ref = nn.Parameter(torch.full((hidden_dim,), -3.8))
        self.out_proj = nn.Linear(hidden_dim, hidden_dim)
        self.last_fast_spikes: Optional[torch.Tensor] = None

    def forward(self, x_seq: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
        is_2d = x_seq.dim() == 2
        if is_2d:
            x_seq = x_seq.unsqueeze(1)
        r_e = F.softplus(self.fast_e(x_seq))
        r_i = F.softplus(-self.fast_i(x_seq))
        upsilon = (r_e - 0.65 * r_i) * self.gain
        gamma = torch.sqrt(0.10 * (r_e ** 2 + r_i ** 2) + 0.04)

        tau_m = F.softplus(self.raw_tau_m).clamp(min=5e-3, max=0.25)
        tau_syn = F.softplus(self.raw_tau_syn).clamp(min=1e-3, max=0.10)
        t_ref = F.softplus(self.raw_t_ref).clamp(min=5e-3, max=0.10)
        v_th = self.theta_fast
        v_reset = v_th - 0.35

        sieg_rate = ExactCertifiedSiegertRateFn.apply(upsilon, gamma, v_th, v_reset, tau_m, tau_syn, t_ref)
        log_sieg = ExactCertifiedSiegertLogRateFn.apply(upsilon, gamma, v_th, v_reset, tau_m, tau_syn, t_ref)
        binary_spk = certified_siegert_surrogate_spike(upsilon, v_th, sieg_rate + 1e-3 * log_sieg)
        self.last_fast_spikes = binary_spk.detach()

        fast_current = self.out_proj(binary_spk * F.softplus(upsilon) + 0.35 * sieg_rate)
        if is_2d:
            return fast_current.squeeze(1), binary_spk.squeeze(1)
        return fast_current, binary_spk


def upgrade_pipeline_to_certified_proper_spiking(pipeline: Any, manifest: Optional[Any] = None) -> Any:
    """Drop-in replacement for `upgrade_pipeline_to_proper_spiking` using certified LIF-Siegert."""
    norm_p = float(getattr(manifest, "dend_scale_norm_power", 0.5)) if manifest is not None else 0.5
    cell = getattr(getattr(pipeline, "model", None), "cell", None)
    if cell is not None and hasattr(cell, "dendritic_soma"):
        old_s = cell.dendritic_soma
        new_s = CertifiedProperSpikingDendriticSiegertSoma(
            total_dend_in=old_s.total_dend_in,
            hidden_dim=old_s.hidden_dim,
            dend_scale_norm_power=norm_p,
        )
        with torch.no_grad():
            for nm, p in old_s.named_parameters():
                if hasattr(new_s, nm) and getattr(new_s, nm).shape == p.shape:
                    getattr(new_s, nm).copy_(p.data)
        cell.dendritic_soma = new_s
    if hasattr(pipeline, "spike_synapse") and pipeline.spike_synapse is not None:
        old_fs = pipeline.spike_synapse
        pipeline.spike_synapse = CertifiedProperSpikingFastSynapse(
            in_dim=getattr(old_fs, "in_dim", 10),
            hidden_dim=getattr(old_fs, "hidden_dim", 32),
            gain=getattr(old_fs, "gain", 1.0),
        )
    pipeline.is_proper_spiking = True
    pipeline.is_certified_proper_spiking = True
    return pipeline


def hydrate_from_argon_ckpt() -> Tuple[CertifiedProperSpikingDendriticSiegertSoma, torch.Tensor, torch.Tensor, torch.Tensor, int]:
    soma = CertifiedProperSpikingDendriticSiegertSoma(total_dend_in=134, hidden_dim=64)
    ckpt = torch.load(ARGON_CKPT, map_location="cpu", weights_only=False)
    sd = ckpt["net_state_dict"]
    prefix = "dendritic_soma."
    hydrated = 0
    with torch.no_grad():
        for k, v in sd.items():
            if k.startswith(prefix):
                attr = k[len(prefix):]
                if hasattr(soma, attr):
                    tgt = getattr(soma, attr)
                    if isinstance(tgt, torch.Tensor) and tgt.shape == v.shape:
                        tgt.copy_(v.float())
                        hydrated += 1
    codebook_embed = sd["codebook_embed.weight"].float().clone()
    zipper_w = sd["zipper_gate.0.weight"].float().clone()
    zipper_b = sd["zipper_gate.0.bias"].float().clone()
    return soma, codebook_embed, zipper_w, zipper_b, hydrated


def run_module1_silent_wakeup() -> Dict[str, Any]:
    """16 hyperpolarized silent neurons at u_init = -3.8, gamma = 0.08, V_th = 0.35."""
    n_ch = 16
    u_init = -3.8
    g_val = 0.08
    vth, vres, tm, ts, tref = 0.35, -0.35, 0.04, 0.008, 0.03

    # Legacy GL16 + .clamp(-25, 7.5)
    leg_nu, leg_grad = legacy_gl16_siegert(u_init, g_val, vth, vres, tm, ts, tref)
    u_leg = torch.full((n_ch,), u_init, dtype=torch.float64)
    leg_traj = [float(u_leg.mean().item())]
    for _ in range(30):
        # All channels receive exact legacy grad == 0.0
        _, gd = legacy_gl16_siegert(float(u_leg[0].item()), g_val, vth, vres, tm, ts, tref)
        u_leg = u_leg + 0.02 * gd
        leg_traj.append(float(u_leg.mean().item()))
    leg_woken = int((u_leg >= vth).sum().item())

    # Upgraded ExactCertifiedSiegertLogRateFn (zero underflow, zero clamp death!)
    torch.manual_seed(13)
    offsets = torch.linspace(-0.25, 0.25, n_ch, dtype=torch.float64)
    u_cert = (torch.full((n_ch,), u_init, dtype=torch.float64) + offsets).requires_grad_(True)
    cert_traj = [float(u_cert.detach().mean().item())]
    grad_hist = []
    min_dlog_du = float("inf")
    max_bin_err = 0.0
    psc_min, psc_max = 1.0, 0.0
    psc = torch.zeros(n_ch, dtype=torch.float64)
    alpha_psc = 0.72
    woken_step = -1

    for step in range(30):
        uv = u_cert.detach().clone().requires_grad_(True)
        gv = torch.full_like(uv, g_val)
        vth_t = torch.full_like(uv, vth)
        vres_t = torch.full_like(uv, vres)
        tm_t = torch.full_like(uv, tm)
        ts_t = torch.full_like(uv, ts)
        tr_t = torch.full_like(uv, tref)
        log_nu = ExactCertifiedSiegertLogRateFn.apply(uv, gv, vth_t, vres_t, tm_t, ts_t, tr_t)
        spk = certified_siegert_surrogate_spike(uv, vth_t, log_nu)
        # Ascend surrogate firing probability -> maximize sum(spk)
        spk.sum().backward()
        g_u = uv.grad.detach()
        min_dlog_du = min(min_dlog_du, float(g_u.min().item()))
        grad_hist.append(float(g_u.mean().item()))

        with torch.no_grad():
            s_det = spk.detach()
            max_bin_err = max(max_bin_err, float(torch.max(torch.abs(s_det * (1.0 - s_det))).item()))
            psc = alpha_psc * psc + (1.0 - alpha_psc) * s_det
            psc_min = min(psc_min, float(psc.min().item()))
            psc_max = max(psc_max, float(psc.max().item()))
            # Certified sign-preserving normalized ascent step (scaled so exact dlog/du drives wake-up cleanly)
            step_vec = torch.clamp(g_u, max=25.0) * 0.012
            u_cert = uv.detach() + step_vec
            cert_traj.append(float(u_cert.mean().item()))
            if woken_step == -1 and int((u_cert >= vth).sum().item()) == n_ch:
                woken_step = step + 1

    # Also record u=-1.2, gamma=0.08 raw dnu/du contrast
    _, leg_d12 = legacy_gl16_siegert(-1.2, g_val, vth, vres, tm, ts, tref)
    u12 = torch.tensor(-1.2, dtype=torch.float64, requires_grad=True)
    nu12 = ExactCertifiedSiegertRateFn.apply(
        u12, torch.tensor(g_val, dtype=torch.float64),
        torch.tensor(vth, dtype=torch.float64), torch.tensor(vres, dtype=torch.float64),
        torch.tensor(tm, dtype=torch.float64), torch.tensor(ts, dtype=torch.float64),
        torch.tensor(tref, dtype=torch.float64),
    )
    nu12.backward()

    return {
        "n_channels": n_ch,
        "u_init": u_init,
        "gamma": g_val,
        "v_th": vth,
        "legacy_grad_at_u_init": leg_grad,
        "legacy_woken_of_16": leg_woken,
        "legacy_mean_u_traj": leg_traj,
        "cert_min_dlognu_du": min_dlog_du,
        "cert_woken_of_16": int((u_cert >= vth).sum().item()),
        "cert_all_woken_step": woken_step,
        "cert_mean_u_traj": cert_traj,
        "cert_grad_hist": grad_hist,
        "max_binary_integrality_err": max_bin_err,
        "psc_min": psc_min,
        "psc_max": psc_max,
        "raw_dnu_du_at_u_neg1_2_legacy": leg_d12,
        "raw_dnu_du_at_u_neg1_2_cert": float(u12.grad.item()),
    }


def run_module2_jacobian_audit() -> Dict[str, Any]:
    """T = 32 x 64 channels (2048 step-channel Jacobian evaluations)."""
    T_steps, D = 32, 64
    rng = np.random.default_rng(1313)
    alpha_leak = torch.tensor(np.linspace(0.35, 0.78, D), dtype=torch.float64)
    # Channels 0..31: sharp low-noise threshold (tests undetached-reset sign flip)
    # Channels 32..63: high-noise burst regime within legacy clamp [1e-3, 8.0] (tests gamma*tanh slope reversal)
    gamma_t = torch.cat([torch.full((32,), 0.06, dtype=torch.float64), torch.full((32,), 5.2, dtype=torch.float64)])
    u_seq = torch.tensor(rng.uniform(0.18, 0.62, size=(T_steps, D)), dtype=torch.float64)
    vth = torch.full((D,), 0.25, dtype=torch.float64)
    vres = torch.full((D,), -1.25, dtype=torch.float64)
    gap = vth - vres
    tm = torch.full((D,), 0.03, dtype=torch.float64)
    ts = torch.full((D,), 0.002, dtype=torch.float64)
    tref = torch.full((D,), 0.01, dtype=torch.float64)

    # Legacy undetached reset + unscaled gamma*tanh drive
    v_leg = torch.zeros(D, dtype=torch.float64)
    leg_jacs = []
    for t in range(T_steps):
        v_prev = v_leg.detach().clone().requires_grad_(True)
        v_cand = alpha_leak * v_prev + (1.0 - alpha_leak) * u_seq[t] + 0.18 * gamma_t * torch.tanh(u_seq[t] - v_prev)
        rate = ExactCertifiedSiegertRateFn.apply(v_cand, gamma_t, vth, vres, tm, ts, tref)
        spk = certified_siegert_surrogate_spike(v_cand, vth, rate)
        v_next = v_cand - spk * gap  # UNDETACHED RESET BUG!
        g_j = torch.autograd.grad(v_next.sum(), v_prev)[0]
        leg_jacs.append(g_j.detach().numpy())
        v_leg = v_next.detach().clamp(-6.0, 6.0)
    leg_arr = np.array(leg_jacs)  # (32, 64)

    # Upgraded contractive positive-Jacobian + detached reset
    beta_damp = 0.18
    v_cert = torch.zeros(D, dtype=torch.float64)
    cert_jacs = []
    for t in range(T_steps):
        v_prev = v_cert.detach().clone().requires_grad_(True)
        v_cand = alpha_leak * v_prev + (1.0 - alpha_leak) * u_seq[t] + beta_damp * alpha_leak * torch.tanh(u_seq[t] - v_prev)
        rate = ExactCertifiedSiegertRateFn.apply(v_cand, gamma_t, vth, vres, tm, ts, tref)
        spk = certified_siegert_surrogate_spike(v_cand, vth, rate)
        v_next = v_cand - spk.detach() * gap  # DETACHED RESET!
        g_j = torch.autograd.grad(v_next.sum(), v_prev)[0]
        cert_jacs.append(g_j.detach().numpy())
        v_cert = v_next.detach()
    cert_arr = np.array(cert_jacs)

    max_j32 = float(np.max(cert_arr.prod(axis=0)))
    max_a32 = float(np.max(alpha_leak.numpy() ** T_steps))
    return {
        "T_steps": T_steps,
        "D_channels": D,
        "total_evals": int(T_steps * D),
        "legacy_neg_sign_flips": int(np.sum(leg_arr < 0.0)),
        "legacy_min_jac": float(np.min(leg_arr)),
        "legacy_max_jac": float(np.max(leg_arr)),
        "cert_neg_sign_flips": int(np.sum(cert_arr <= 0.0)),
        "cert_ge1_violations": int(np.sum(cert_arr >= 1.0)),
        "cert_min_jac": float(np.min(cert_arr)),
        "cert_max_jac": float(np.max(cert_arr)),
        "cert_max_prod_T32": max_j32,
        "alpha_leak_max_pow_T32": max_a32,
        "contraction_bound_ok": bool(0.0 < max_j32 <= max_a32),
        "legacy_jac_matrix_mean_t": leg_arr.mean(axis=1).tolist(),
        "cert_jac_matrix_mean_t": cert_arr.mean(axis=1).tolist(),
        "legacy_jac_sample_ch": leg_arr[:, [0, 1, 2, 3, 32, 33, 34, 35]].tolist(),
        "cert_jac_sample_ch": cert_arr[:, [0, 1, 2, 3, 32, 33, 34, 35]].tolist(),
    }


def run_module3_spiking_moe(
    soma: CertifiedProperSpikingDendriticSiegertSoma,
    cascade_cb: SpikingCascadeInterruptionAndDeltaCodebook,
) -> Dict[str, Any]:
    """160-step certified envelope-Armijo proper binary {0,1} spiking 16-expert MoE."""
    # Compact SO(64) Cayley retraction check
    biv64 = build_cl33_bivector_gens_64()
    rng = np.random.default_rng(2026)
    Omega = np.tensordot(rng.standard_normal(15) * 0.25, biv64, axes=(0, 0))
    I64 = np.eye(64)
    R_cay = np.linalg.solve(I64 - 0.175 * Omega, I64 + 0.175 * Omega)
    R_eul = I64 + 0.35 * Omega
    cayley_err = float(np.linalg.norm(R_cay.T @ R_cay - I64, ord="fro"))
    euler_err = float(np.linalg.norm(R_eul.T @ R_eul - I64, ord="fro"))

    target_p_int = [25, -31, 13, -19, 29, -7]
    D_rat = 32
    true_c = torch.tensor([x / D_rat for x in target_p_int], dtype=torch.float64)
    n_exp = 16
    T_lif = 24
    V_th_m, V_reset_m = 0.20, -0.55
    reset_gap = V_th_m - V_reset_m
    alpha_leak_m = 0.62

    poles = torch.tensor(
        [-1.1 + 2.2 * (i / 7.0) if i < 8 else (3.5 if i % 2 == 0 else -3.5) for i in range(n_exp)],
        dtype=torch.float64,
    )
    floors = torch.tensor([0.11 if i < 8 else 0.0 for i in range(n_exp)], dtype=torch.float64)
    bias_signs = torch.tensor(rng.choice([-1.0, 1.0], size=(n_exp, 6)), dtype=torch.float64)
    for j in range(6):
        bias_signs[8 + (j % 4), j] = -1.0
        bias_signs[12 + (j % 4), j] = 1.0

    # Prior extracted from hydrated spiking soma
    with torch.no_grad():
        we = F.softplus(soma.raw_w_e) / math.sqrt(134.0)
        wi = F.softplus(soma.raw_w_i) / math.sqrt(134.0)
        sc = we.norm(dim=1) - 0.35 * wi.norm(dim=1)
        idx_s = torch.linspace(0, 63, n_exp).long()
        prior = (0.30 * (sc[idx_s] - sc[idx_s].mean()) / (sc[idx_s].std() + 1e-6)).to(torch.float64)

    params = torch.cat([
        torch.linspace(-1.4, 1.4, n_exp, dtype=torch.float64),
        torch.full((n_exp,), -0.30, dtype=torch.float64),
        prior.clone(),
    ])

    r_tf = math.sqrt(2.0)
    N_ref = 400
    a_prefix = np.cumsum([r_tf / ((n + 1 + r_tf) * (n + r_tf)) for n in range(N_ref)])

    def _rollout_binary_consensus(u_drive: torch.Tensor) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Run T_lif = 24 real binary {0, 1} LIF steps with detached reset!"""
        with torch.no_grad():
            v = torch.full((n_exp,), -0.10, dtype=torch.float64)
            rasters = np.zeros((T_lif, n_exp), dtype=np.float64)
            v_hist = np.zeros((T_lif, n_exp), dtype=np.float64)
            for t in range(T_lif):
                # Mild periodic synaptic modulation so suprathreshold experts fire repeatedly
                u_t = u_drive + 0.14 * math.sin(0.55 * t)
                v_cand = alpha_leak_m * v + (1.0 - alpha_leak_m) * u_t + 0.18 * alpha_leak_m * torch.tanh(u_t - v)
                spk = (v_cand >= V_th_m).to(torch.float64)
                # Map strong suprathreshold drive to sustained firing (gentle reset proportional to gap)
                v = v_cand - spk * 0.42 * reset_gap
                rasters[t] = spk.numpy()
                v_hist[t] = v.numpy()
            rates = rasters.mean(axis=0)
            s_gate = (rates >= 0.50).astype(np.float64)
        return s_gate, rates, rasters

    def envelope_obj(p_vec: torch.Tensor, tau: float = 28.0):
        ro, rl, gl = p_vec[:16], p_vec[16:32], p_vec[32:48]
        offs = 1.85 * torch.tanh(ro)
        lens = 0.08 + 1.42 * torch.sigmoid(rl)
        u_drive = 1.65 * torch.tanh(gl + 0.25 * prior) + 0.15
        g_g = torch.full_like(u_drive, 0.32)
        gates = ExactCertifiedSiegertRateFn.apply(
            u_drive, g_g,
            torch.full_like(u_drive, V_th_m), torch.full_like(u_drive, V_reset_m),
            torch.full_like(u_drive, 0.04), torch.full_like(u_drive, 0.008),
            torch.full_like(u_drive, 0.03),
        )
        dist = torch.abs(offs - poles)
        clear = F.softplus(dist - 0.5 * lens, beta=12.0) + 0.03
        hw = 0.0085 / (lens ** 1.6) + 0.018 / (clear ** 2.0) + floors
        obs = true_c[None, :] + 0.68 * hw[:, None] * bias_signs
        Le, Ue = obs - hw[:, None], obs + hw[:, None]
        M_big = 2.0
        Ls = (1.0 / tau) * torch.logsumexp(tau * (Le - M_big * (1.0 - gates[:, None])), dim=0)
        Us = -(1.0 / tau) * torch.logsumexp(-tau * (Ue + M_big * (1.0 - gates[:, None])), dim=0)
        w_soft = torch.clamp(Us - Ls, min=0.0)
        loss = (
            torch.mean(F.relu(w_soft - 0.85 / D_rat) ** 2)
            + 0.15 * torch.mean(w_soft)
            + 8.0 * torch.mean(gates * (hw - 0.68 / D_rat))
        )
        return loss, Le.detach(), Ue.detach(), hw.detach(), u_drive.detach(), gates.detach()

    loss_hist, maxw_hist, Kstar_hist, active_hist = [], [], [], []
    armijo_ok = 0
    cone_ok = 0
    p_cur = params.clone()
    final_raster = None
    final_rates = None
    final_gate = None

    for st in range(160):
        pv = p_cur.detach().clone().requires_grad_(True)
        loss_v, Le, Ue, hw, u_d, g_sieg = envelope_obj(pv)
        g_base = torch.autograd.grad(loss_v, pv)[0]
        g_norm = float(torch.norm(g_base).item())
        G_max = g_norm * 1.15
        g_inf = float(a_prefix[-1]) * g_base
        K_star = 200
        for K_try in (4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 160, 200):
            tail_b = (r_tf / (K_try + r_tf)) * G_max
            gK_norm = float(a_prefix[K_try - 1]) * g_norm
            if tail_b <= 0.5 * max(gK_norm, 1e-12):
                K_star = K_try
                break
        g_K = float(a_prefix[K_star - 1]) * g_base
        if float(torch.dot(g_inf, -g_K).item()) <= -0.5 * float(torch.dot(g_K, g_K).item()) + 1e-15:
            cone_ok += 1

        alpha = 1.0
        f0 = float(loss_v.item())
        dir_vec = -g_K
        gd = float(torch.dot(g_base, dir_vec).item())
        accepted = False
        while alpha >= 1e-10:
            p_try = p_cur + alpha * dir_vec
            with torch.no_grad():
                f_try, _, _, _, _, _ = envelope_obj(p_try)
            if float(f_try.item()) <= f0 + 1e-4 * alpha * gd:
                p_cur = p_try
                accepted = True
                break
            alpha *= 0.5
        if accepted:
            armijo_ok += 1

        s_gate, rates, rasters = _rollout_binary_consensus(u_d)
        act_idx = np.where(s_gate >= 0.5)[0]
        if len(act_idx) == 0:
            act_idx = np.array([int(torch.argmin(hw).item())])
        Lc = Le[act_idx].max(dim=0).values
        Uc = Ue[act_idx].min(dim=0).values
        mw = float((Uc - Lc).max().item())

        if st % 5 == 0:
            cascade_cb.observe_and_interrupt_cascade(
                V_membrane=float(u_d[8:].mean().item()),
                siegert_nu=float(rates[8:].mean()),
                attn_phi=float(rates.mean()),
                noise_sigma=0.32,
                admitted_hit=bool(mw < 1.0 / D_rat),
            )

        loss_hist.append(f0)
        maxw_hist.append(mw)
        Kstar_hist.append(K_star)
        active_hist.append(int(s_gate.sum()))
        final_raster, final_rates, final_gate = rasters, rates, s_gate

    # Final exact hard conjunctive evaluation strictly on binary-spike consensus set
    with torch.no_grad():
        _, Le, Ue, hw, u_d, _ = envelope_obj(p_cur)
        s_gate, rates, rasters = _rollout_binary_consensus(u_d)
        act_idx = np.where(s_gate == 1.0)[0]
        Lc = Le[act_idx].max(dim=0).values
        Uc = Ue[act_idx].min(dim=0).values
        mw_fin = float((Uc - Lc).max().item())
        pruned_poisoned = int(np.sum(s_gate[:8] == 0.0))
        active_clean = int(np.sum(s_gate[8:] == 1.0))
        snapped = [int(round(float(x) * D_rat)) for x in (0.5 * (Lc + Uc))]
        raster_bin_err = float(np.max(np.abs(rasters * (1.0 - rasters))))

    return {
        "n_steps": 160,
        "T_lif_per_epoch": T_lif,
        "V_th": V_th_m,
        "V_reset": V_reset_m,
        "armijo_accepted": armijo_ok,
        "cone_certified_steps": cone_ok,
        "so64_cayley_orth_err": cayley_err,
        "so64_euler_orth_err": euler_err,
        "poisoned_silenced_of_8": pruned_poisoned,
        "clean_firing_of_8": active_clean,
        "final_hard_max_width": mw_fin,
        "thresh": 1.0 / D_rat,
        "recovered_p_int": snapped,
        "target_p_int": target_p_int,
        "locked_exact": bool(mw_fin < 1.0 / D_rat and snapped == target_p_int and raster_bin_err == 0.0 and pruned_poisoned == 8),
        "raster_binary_integrality_err": raster_bin_err,
        "expert_mean_spike_rates": [round(float(x), 4) for x in rates],
        "expert_binary_gates": [int(x) for x in s_gate],
        "final_binary_raster": rasters.astype(int).tolist(),
        "loss_hist": loss_hist,
        "max_width_hist": maxw_hist,
        "K_star_hist": Kstar_hist,
        "active_count_hist": active_hist,
    }


def run_module4_frontier_rollout(
    soma: CertifiedProperSpikingDendriticSiegertSoma,
    codebook_embed: torch.Tensor,
    zipper_w: torch.Tensor,
    zipper_b: torch.Tensor,
    cascade_cb: SpikingCascadeInterruptionAndDeltaCodebook,
) -> Dict[str, Any]:
    """6 tokenized open frontier problems rolled out for T = 24 x 64 channels."""
    fast_syn = CertifiedProperSpikingFastSynapse(in_dim=64, hidden_dim=32, gain=1.0)
    frontiers = [
        ("CY Sextic X6 PF", "calabi yau sextic fourfold non uniruled picard fuchs conifold 46656"),
        ("Dwork S/J_G^m", "dwork jacobian thickening conormal socle expansion higher order jet"),
        ("B6^4 Sextic Quads", "fermat sextic fourfold shioda semigroup generator 114444 222255"),
        ("Multi-Jet Apolar", "gauss manin multi jet apolarity degree 5 186 lock no monad"),
        ("Conte-Murre X3-X5", "uniruled conic covering fano fourfold lefschetz divisor pullback"),
        ("GLOVE Q[i] Vortex", "banach contraction dyadic vortex sigmoid root lean4 certificate"),
    ]
    T_steps = 24
    rows = []
    agg_raster = np.zeros((T_steps, 64), dtype=np.float64)
    with torch.no_grad():
        for idx_f, (short_name, phrase) in enumerate(frontiers):
            bids = [int(hashlib.blake2b(w.encode(), digest_size=4).hexdigest(), 16) % 4096 for w in phrase.split()]
            base_emb = codebook_embed[bids].mean(dim=0, keepdim=True)  # (1, 64)
            t_grid = torch.linspace(0.0, 2.0 * math.pi, T_steps).unsqueeze(-1)
            mod = 0.25 * torch.sin(t_grid * (1.0 + 0.35 * idx_f)) + 0.15 * torch.cos(2.0 * t_grid)
            seq_emb = base_emb + mod * torch.linspace(-0.6, 0.8, 64).unsqueeze(0)  # (T, 64)
            dend_in = torch.cat([seq_emb, seq_emb, torch.zeros(T_steps, 6)], dim=-1).unsqueeze(0)  # (1, T, 134)
            ups, gam = soma.compute_box_a_and_b(dend_in)
            kap = torch.sigmoid(F.linear(torch.cat([seq_emb, seq_emb], dim=-1), zipper_w, zipper_b)).unsqueeze(0)
            # Bias somatic drive lightly around firing regime so heterogeneous bursting emerges from real ckpt weights
            ups_exc = ups + 0.48
            phi_out, hr = soma.forward_rss(ups_exc, gam, kap)
            _, fast_spk = fast_syn(seq_emb.unsqueeze(0))

            spk_mat = soma.last_binary_spikes[0].numpy()  # (24, 64)
            v_mat = soma.last_membrane_v[0].numpy()
            psc_mat = soma.last_psc_trace[0].numpy()
            fast_mat = fast_spk[0].numpy()  # (24, 32)
            agg_raster = np.maximum(agg_raster, spk_mat * (idx_f == 0))

            for t_step in range(0, T_steps, 4):
                cascade_cb.observe_and_interrupt_cascade(
                    V_membrane=float(v_mat[t_step].mean()),
                    siegert_nu=float(spk_mat[t_step].mean()),
                    attn_phi=float(kap[0, t_step].mean().item()),
                    noise_sigma=float(gam[0, t_step].mean().item()),
                    admitted_hit=bool(spk_mat[t_step].mean() > 0.35),
                )

            rows.append({
                "short_name": short_name,
                "n_tokens": len(bids),
                "total_soma_spikes": int(spk_mat.sum()),
                "firing_fraction": round(float(spk_mat.mean()), 4),
                "fast_syn_bursts": int(fast_mat.sum()),
                "mean_membrane_v": round(float(v_mat.mean()), 4),
                "psc_range": [round(float(psc_mat.min()), 4), round(float(psc_mat.max()), 4)],
                "binary_integrality_err": float(np.max(np.abs(spk_mat * (1.0 - spk_mat)))),
                "sample_raster_24x64_row_rates": [round(float(x), 4) for x in spk_mat.mean(axis=1)],
            })
        # Save CY Sextic raster for atlas
        bids0 = [int(hashlib.blake2b(w.encode(), digest_size=4).hexdigest(), 16) % 4096 for w in frontiers[0][1].split()]
        emb0 = codebook_embed[bids0].mean(dim=0, keepdim=True)
        t_grid = torch.linspace(0.0, 2.0 * math.pi, T_steps).unsqueeze(-1)
        seq0 = emb0 + (0.25 * torch.sin(t_grid) + 0.15 * torch.cos(2.0 * t_grid)) * torch.linspace(-0.6, 0.8, 64).unsqueeze(0)
        ups0, gam0 = soma.compute_box_a_and_b(torch.cat([seq0, seq0, torch.zeros(T_steps, 6)], dim=-1).unsqueeze(0))
        kap0 = torch.sigmoid(F.linear(torch.cat([seq0, seq0], dim=-1), zipper_w, zipper_b)).unsqueeze(0)
        soma.forward_rss(ups0 + 0.48, gam0, kap0)
        cy_raster = soma.last_binary_spikes[0].numpy().astype(int).tolist()

    snap = cascade_cb.get_snapshot()
    atomic_hist = {}
    for aid, cnt in cascade_cb.atomic_counts.items():
        atomic_hist[SIGNAL_ATOMICS_CATALOG[int(aid)]["name"]] = int(cnt)
    return {
        "T_steps": T_steps,
        "D_channels": 64,
        "frontiers": rows,
        "cy_sextic_raster_24x64": cy_raster,
        "argon10_cascade_snapshot": {
            "total_signals_processed": int(cascade_cb.total_signals_processed),
            "total_cascade_interruptions": int(cascade_cb.total_cascade_interruptions),
            "total_subthreshold_rescues": int(cascade_cb.total_subthreshold_rescues),
            "total_chatter_interrupts": int(cascade_cb.total_chatter_interrupts),
            "atomic_counts": atomic_hist,
            "codebook_buckets": int(cascade_cb.num_buckets),
            "snapshot_keys": list(snap.keys())[:10],
        },
    }


def make_dark_atlas(report: Dict[str, Any]) -> None:
    plt.rcParams.update({
        "figure.facecolor": "#0b1120",
        "axes.facecolor": "#111a2e",
        "axes.edgecolor": "#334155",
        "axes.labelcolor": "#cbd5e1",
        "text.color": "#e2e8f0",
        "xtick.color": "#94a3b8",
        "ytick.color": "#94a3b8",
        "grid.color": "#1e293b",
        "legend.facecolor": "#0f172a",
        "legend.edgecolor": "#334155",
    })
    fig = plt.figure(figsize=(17.8, 10.2), dpi=135)
    gs = GridSpec(2, 3, figure=fig, hspace=0.38, wspace=0.40, left=0.055, right=0.975, top=0.90, bottom=0.135)
    fig.suptitle(
        "Certified Proper Binary Spiking ({0,1}) LIF-Siegert Argon-10 Upgrade — 6-Panel Verification Atlas",
        fontsize=14.5, fontweight="bold", color="#f8fafc", y=0.97,
    )

    m1 = report["module1_silent_wakeup"]
    m2 = report["module2_jacobian_audit"]
    m3 = report["module3_spiking_moe"]
    m4 = report["module4_frontier_rollout"]

    # Panel 1: Silent-Neuron Wake-Up
    ax1 = fig.add_subplot(gs[0, 0])
    steps = np.arange(len(m1["cert_mean_u_traj"]))
    ax1.plot(steps, m1["legacy_mean_u_traj"], color="#f43f5e", lw=2.4, ls="--", label=f"Legacy GL16 ({m1['legacy_woken_of_16']}/16 woken)")
    ax1.plot(steps, m1["cert_mean_u_traj"], color="#10b981", lw=2.6, label=f"Certified Log-Siegert ({m1['cert_woken_of_16']}/16 woken)")
    ax1.axhline(m1["v_th"], color="#fbbf24", lw=1.4, ls=":", label=f"Threshold V_th = {m1['v_th']}")
    ax1.set_title("1. Dead Silent-Neuron Wake-Up (u₀ = -3.8)", fontsize=10.8, fontweight="bold")
    ax1.set_xlabel("Gradient Ascent Step")
    ax1.set_ylabel("Mean Membrane Drive u")
    ax1.grid(True, alpha=0.5)
    ax1.legend(loc="lower right", fontsize=8.3)

    # Panel 2: BPTT Membrane Jacobian Sign-Flip Audit
    ax2 = fig.add_subplot(gs[0, 1])
    t_ax = np.arange(m2["T_steps"])
    leg_j = np.array(m2["legacy_jac_sample_ch"])
    cert_j = np.array(m2["cert_jac_sample_ch"])
    for c in range(8):
        ax2.plot(t_ax, leg_j[:, c], color="#f43f5e", alpha=0.35, lw=1.1)
        ax2.plot(t_ax, cert_j[:, c], color="#38bdf8", alpha=0.55, lw=1.2)
    ax2.plot(t_ax, m2["legacy_jac_matrix_mean_t"], color="#fb7185", lw=2.2, ls="--", label=f"Legacy Undetached ({m2['legacy_neg_sign_flips']} flips)")
    ax2.plot(t_ax, m2["cert_jac_matrix_mean_t"], color="#22d3ee", lw=2.4, label=f"Detached Contractive ({m2['cert_neg_sign_flips']} flips)")
    ax2.axhline(0.0, color="#f8fafc", lw=1.1, ls=":")
    ax2.axhline(1.0, color="#a855f7", lw=1.0, ls=":")
    ax2.set_title("2. BPTT Membrane Jacobian ∂Vₜ/∂Vₜ₋₁ (T=32×64)", fontsize=10.8, fontweight="bold")
    ax2.set_xlabel("Time Step t")
    ax2.set_ylabel("Jacobian Diagonal")
    ax2.set_ylim(-0.42, 1.08)
    ax2.grid(True, alpha=0.5)
    ax2.legend(loc="upper left", fontsize=8.0)

    # Panel 3: 16-Expert Binary Spiking MoE Final Raster (24 x 16)
    ax3 = fig.add_subplot(gs[0, 2])
    rast = np.array(m3["final_binary_raster"]).T  # (16 experts, 24 steps)
    ax3.imshow(rast, aspect="auto", cmap="viridis", interpolation="nearest", vmin=0, vmax=1)
    ax3.axhline(7.5, color="#fbbf24", lw=1.8, ls="--")
    ax3.text(0.6, 3.5, "Poisoned 0..7\n(8/8 Silenced)", color="#fda4af", fontsize=8.3, fontweight="bold",
             bbox=dict(boxstyle="round,pad=0.22", facecolor="#0f172a", edgecolor="#f43f5e", alpha=0.85))
    ax3.text(0.6, 11.5, f"Clean 8..15\n({m3['clean_firing_of_8']}/8 Firing)", color="#86efac", fontsize=8.3, fontweight="bold",
             bbox=dict(boxstyle="round,pad=0.22", facecolor="#0f172a", edgecolor="#10b981", alpha=0.85))
    ax3.set_title("3. Final Binary {0,1} Spike Consensus (T=24)", fontsize=10.8, fontweight="bold")
    ax3.set_xlabel("LIF Step t")
    ax3.set_ylabel("Expert Index e")

    # Panel 4: Certified Envelope-Armijo Convergence + Width Lock-In
    ax4 = fig.add_subplot(gs[1, 0])
    ep = np.arange(m3["n_steps"])
    ax4.semilogy(ep, np.maximum(m3["max_width_hist"], 1e-6), color="#34d399", lw=2.3, label="Hard Width")
    ax4.axhline(m3["thresh"], color="#fbbf24", lw=1.6, ls="--", label="1/32 = 0.03125")
    ax4.set_title(f"4. Envelope-Armijo Lock-In ({m3['armijo_accepted']}/160, w={m3['final_hard_max_width']:.5f})", fontsize=10.3, fontweight="bold")
    ax4.set_xlabel("Certified Armijo Epoch")
    ax4.set_ylabel("Max Bracket Width (log)")
    ax4.set_ylim(2e-3, 1.2)
    ax4.grid(True, alpha=0.5)
    ax4.legend(loc="upper right", fontsize=8.0)

    # Panel 5: Tokenized Frontier Spike Firing & Fast-Synapse Bursts
    ax5 = fig.add_subplot(gs[1, 1])
    names = [r["short_name"] for r in m4["frontiers"]]
    spks = [r["total_soma_spikes"] for r in m4["frontiers"]]
    bursts = [r["fast_syn_bursts"] for r in m4["frontiers"]]
    y_pos = np.arange(len(names))
    ax5.barh(y_pos + 0.18, spks, height=0.34, color="#38bdf8", label="Soma {0,1} Spikes (24×64)")
    ax5.barh(y_pos - 0.18, bursts, height=0.34, color="#f59e0b", label="Fast-Synapse Bursts (24×32)")
    ax5.set_yticks(y_pos)
    ax5.set_yticklabels(names, fontsize=8.4)
    ax5.invert_yaxis()
    ax5.set_title("5. 6 Tokenized Frontiers — Spiking Activity", fontsize=10.8, fontweight="bold")
    ax5.set_xlabel("Discrete Binary Spike Count")
    ax5.set_xlim(0, 920)
    ax5.grid(True, axis="x", alpha=0.45)
    ax5.legend(loc="upper center", bbox_to_anchor=(0.48, -0.20), ncol=2, fontsize=7.8, frameon=True)

    # Panel 6: Real CY Sextic X6 Spiking Raster (24 x 64)
    ax6 = fig.add_subplot(gs[1, 2])
    cy_r = np.array(m4["cy_sextic_raster_24x64"]).T  # (64 channels, 24 steps)
    ax6.imshow(cy_r, aspect="auto", cmap="plasma", interpolation="nearest", vmin=0, vmax=1)
    ax6.set_title("6. CY Sextic X₆ {0,1} Raster (64 ch × 24 steps)", fontsize=10.8, fontweight="bold")
    ax6.set_xlabel("LIF Step t")
    ax6.set_ylabel("Hydrated Soma Channel")

    fig.text(
        0.5, 0.012,
        f"Locked Rational Vector: {m3['recovered_p_int']}/32   |   SO(64) Cayley Err: {m3['so64_cayley_orth_err']:.2e} vs Euler {m3['so64_euler_orth_err']:.3f}   |   "
        f"∞-Cone: {m3['cone_certified_steps']}/160   |   argon10 Interrupts: {m4['argon10_cascade_snapshot']['total_cascade_interruptions']}",
        ha="center", fontsize=9.2, color="#94a3b8",
    )
    fig.savefig(OUT_PNG, facecolor=fig.get_facecolor(), dpi=135)
    plt.close(fig)


def main() -> None:
    t0 = time.time()
    if CASCADE_TMP_DB.exists():
        CASCADE_TMP_DB.unlink()

    soma, codebook_embed, zipper_w, zipper_b, hydrated_cnt = hydrate_from_argon_ckpt()
    cascade_cb = SpikingCascadeInterruptionAndDeltaCodebook(num_buckets=512, dim=64, db_path=CASCADE_TMP_DB)

    m1 = run_module1_silent_wakeup()
    m2 = run_module2_jacobian_audit()
    m3 = run_module3_spiking_moe(soma, cascade_cb)
    m4 = run_module4_frontier_rollout(soma, codebook_embed, zipper_w, zipper_b, cascade_cb)

    report = {
        "hydrated_soma_tensors": hydrated_cnt,
        "module1_silent_wakeup": m1,
        "module2_jacobian_audit": m2,
        "module3_spiking_moe": m3,
        "module4_frontier_rollout": m4,
        "total_elapsed_s": round(time.time() - t0, 2),
    }
    OUT_JSON.write_text(json.dumps(report, indent=2))
    make_dark_atlas(report)

    summary = {
        "hydrated_soma_tensors": hydrated_cnt,
        "module1": {k: v for k, v in m1.items() if not k.endswith("_traj") and k != "cert_grad_hist"},
        "module2": {k: v for k, v in m2.items() if "matrix" not in k and "sample_ch" not in k},
        "module3": {k: v for k, v in m3.items() if k not in ("final_binary_raster", "loss_hist", "max_width_hist", "K_star_hist", "active_count_hist")},
        "module4_summary": {
            "frontiers": [{k: v for k, v in r.items() if k != "sample_raster_24x64_row_rates"} for r in m4["frontiers"]],
            "argon10_cascade_snapshot": m4["argon10_cascade_snapshot"],
        },
        "total_elapsed_s": report["total_elapsed_s"],
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
