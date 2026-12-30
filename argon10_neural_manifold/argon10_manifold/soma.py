"""
Multi-Compartment Dendritic-Siegert Somas (Continuous & Proper Binary ``{0, 1}`` LIF).

Implements:
  - ``CertifiedMultiCompartmentDendriticSiegertSoma`` (exact 17 tensors matching ``dendritic_soma.*``)
  - ``CertifiedProperSpikingDendriticSiegertSoma`` (contractive positive-Jacobian LIF + detached
    reset + convex PSC trace + ``C^infty`` Cayley-Pade ``[2/2]`` + exact Leibniz/log-rate surrogate)
  - ``CertifiedProperSpikingFastSynapse`` (fast transient ``{0, 1}`` spiking synapse)
"""

from __future__ import annotations

import math
from typing import Optional, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F

from .siegert import (
    GAMMA_Z,
    ExactCertifiedSiegertLogRateFn,
    ExactCertifiedSiegertRateFn,
    certified_siegert_surrogate_spike,
)


class CertifiedMultiCompartmentDendriticSiegertSoma(nn.Module):
    """
    Continuous 3-branch Resolvent-Snake-Siegert (``Phi_RSS``) soma with:
      - Box A & B: Excitatory (``W_e >= 0``) and inhibitory (``W_i <= 0``) dendritic trees
        producing somatic drift ``Upsilon`` and noise dispersion ``Gamma``.
      - Box C: Zipper-gated blend of exact Leibniz Siegert firing rate, periodic Snake
        harmonic branch, and ``C^infty`` hyperbolic-smoothed Cayley-Pade ``[2/2]`` resolvent.
    """

    def __init__(
        self,
        total_dend_in: int = 134,
        hidden_dim: int = 64,
        dend_scale_norm_power: float = 0.5,
        eps_smooth: float = 1e-3,
    ) -> None:
        super().__init__()
        self.total_dend_in = int(total_dend_in)
        self.hidden_dim = int(hidden_dim)
        self.dend_scale_norm_power = float(dend_scale_norm_power)
        self.eps_smooth = float(eps_smooth)

        self.raw_w_e = nn.Parameter(torch.randn(self.hidden_dim, self.total_dend_in) * 0.08 - 1.2)
        self.raw_w_i = nn.Parameter(torch.randn(self.hidden_dim, self.total_dend_in) * 0.08 - 1.4)
        self.soma_bias = nn.Parameter(torch.zeros(self.hidden_dim))

        self.theta = nn.Parameter(torch.full((self.hidden_dim,), 0.35))
        self.raw_reset_gap = nn.Parameter(torch.zeros(self.hidden_dim))
        self.raw_tau_m = nn.Parameter(torch.full((self.hidden_dim,), -3.2))
        self.raw_tau_syn = nn.Parameter(torch.full((self.hidden_dim,), -4.8))
        self.raw_t_ref = nn.Parameter(torch.full((self.hidden_dim,), -3.5))
        self.raw_sigma0 = nn.Parameter(torch.full((self.hidden_dim,), -1.8))

        self.raw_omega = nn.Parameter(torch.linspace(0.5, 2.5, self.hidden_dim))
        self.pade_a1 = nn.Parameter(torch.ones(self.hidden_dim))
        self.pade_a2 = nn.Parameter(torch.full((self.hidden_dim,), 0.15))
        self.pade_b1 = nn.Parameter(torch.full((self.hidden_dim,), 0.20))
        self.pade_b2 = nn.Parameter(torch.full((self.hidden_dim,), 0.05))
        self.siegert_gain = nn.Parameter(torch.full((self.hidden_dim,), 2.2))
        self.siegert_offset = nn.Parameter(torch.full((self.hidden_dim,), 0.25))
        self.mix_logits = nn.Parameter(torch.zeros(self.hidden_dim, 3))

    def compute_box_a_and_b(
        self, dend_input: torch.Tensor, extra_variance: Optional[torch.Tensor] = None
    ) -> Tuple[torch.Tensor, torch.Tensor]:
        r_e = F.softplus(dend_input)
        r_i = F.softplus(-dend_input)
        scale_norm = (
            float(dend_input.shape[-1]) ** self.dend_scale_norm_power
            if self.dend_scale_norm_power > 0.0
            else 1.0
        )
        w_e = F.softplus(self.raw_w_e) / max(scale_norm, 1e-4)
        w_i = F.softplus(self.raw_w_i) / max(scale_norm, 1e-4)
        tau_m = F.softplus(self.raw_tau_m).clamp(min=5e-3, max=0.25)
        sigma0 = F.softplus(self.raw_sigma0).clamp(min=1e-2)

        mu_q = F.linear(r_e, w_e) - F.linear(r_i, w_i) + self.soma_bias
        var_q = 0.5 * tau_m * (F.linear(r_e, w_e ** 2) + F.linear(r_i, w_i ** 2))
        if extra_variance is not None:
            var_q = var_q + extra_variance.clamp(min=0.0)
        return mu_q, torch.sqrt(var_q + sigma0 ** 2)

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
        v_th = self.theta
        v_reset = v_th - reset_gap

        sieg_rate = ExactCertifiedSiegertRateFn.apply(
            Upsilon, Gamma, v_th, v_reset, tau_m, tau_syn, t_ref
        )
        phi_siegert = self.siegert_gain * (sieg_rate - self.siegert_offset)

        omega = F.softplus(self.raw_omega).clamp(min=0.1, max=8.0)
        phi_snake = Upsilon + (1.0 / omega) * (torch.sin(omega * Upsilon) ** 2)

        smooth_abs_u = torch.sqrt(Upsilon * Upsilon + self.eps_smooth ** 2)
        num_p = self.pade_a1 * Upsilon + self.pade_a2 * (Upsilon * smooth_abs_u)
        den_p = 1.0 + torch.abs(self.pade_b1) * smooth_abs_u + (self.pade_b2 ** 2) * (Upsilon ** 2)
        phi_pade = num_p / den_p

        if kappa_gate is not None:
            coherent_mode = 0.70 * phi_snake + 0.30 * phi_siegert
            innovation_mode = 0.60 * phi_pade + 0.40 * phi_siegert
            phi_rss = kappa_gate * coherent_mode + (1.0 - kappa_gate) * innovation_mode
        else:
            w = F.softmax(self.mix_logits, dim=-1)
            phi_rss = w[:, 0] * phi_siegert + w[:, 1] * phi_snake + w[:, 2] * phi_pade
        return phi_rss, sieg_rate


class CertifiedProperSpikingDendriticSiegertSoma(CertifiedMultiCompartmentDendriticSiegertSoma):
    """
    Proper discrete binary spiking (``S_t in {0, 1}``) LIF-Siegert soma:
      1. Contractive positive-Jacobian membrane update:
         ``v_cand = alpha_leak * v_mem + (1 - alpha_leak) * u + beta_damp * alpha_leak * tanh(u - v_mem)``
         guaranteeing ``0 < (1 - beta_damp) * alpha_leak <= d(v_cand)/d(v_mem) <= alpha_leak < 1``.
      2. Detached reset ``v_mem = v_cand - spk_t.detach() * reset_gap`` (zero BPTT sign flips).
      3. Underflow-free Leibniz + log-rate Siegert surrogate gradient (silent-neuron wake-up).
      4. Convex post-synaptic current (PSC) trace bounded in ``[0, 1]``.
    """

    def __init__(
        self,
        total_dend_in: int = 134,
        hidden_dim: int = 64,
        dend_scale_norm_power: float = 0.5,
        eps_smooth: float = 1e-3,
        beta_damp: float = 0.18,
    ) -> None:
        super().__init__(
            total_dend_in=total_dend_in,
            hidden_dim=hidden_dim,
            dend_scale_norm_power=dend_scale_norm_power,
            eps_smooth=eps_smooth,
        )
        self.beta_damp = float(beta_damp)
        self.raw_mem_leak = nn.Parameter(torch.linspace(-0.2, 0.8, self.hidden_dim))
        self.raw_psc_decay = nn.Parameter(torch.linspace(0.0, 1.2, self.hidden_dim))
        self.raw_spike_impulse_gain = nn.Parameter(torch.full((self.hidden_dim,), 0.65))

        self._v_mem: Optional[torch.Tensor] = None
        self._psc_trace: Optional[torch.Tensor] = None
        self._refrac_state: Optional[torch.Tensor] = None
        self.last_binary_spikes: Optional[torch.Tensor] = None
        self.last_membrane_v: Optional[torch.Tensor] = None
        self.last_psc_trace: Optional[torch.Tensor] = None

    def reset_spiking_state(
        self,
        batch_size: int = 1,
        device: Optional[torch.device] = None,
        dtype: torch.dtype = torch.float32,
    ) -> None:
        dev = device if device is not None else self.soma_bias.device
        self._v_mem = torch.zeros(batch_size, self.hidden_dim, device=dev, dtype=dtype)
        self._psc_trace = torch.zeros(batch_size, self.hidden_dim, device=dev, dtype=dtype)
        self._refrac_state = torch.zeros(batch_size, self.hidden_dim, device=dev, dtype=dtype)

    def _lif_siegert_step_2d(
        self,
        upsilon_t: torch.Tensor,
        gamma_t: torch.Tensor,
        v_th: torch.Tensor,
        v_reset: torch.Tensor,
        tau_m: torch.Tensor,
        tau_syn: torch.Tensor,
        t_ref: torch.Tensor,
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        B, D = upsilon_t.shape
        if (
            self._v_mem is None
            or self._v_mem.shape != (B, D)
            or self._v_mem.device != upsilon_t.device
            or self._v_mem.dtype != upsilon_t.dtype
        ):
            self.reset_spiking_state(B, upsilon_t.device, upsilon_t.dtype)

        assert self._v_mem is not None and self._psc_trace is not None and self._refrac_state is not None

        alpha_leak = torch.sigmoid(self.raw_mem_leak).view(1, D)
        alpha_psc = torch.sigmoid(self.raw_psc_decay).view(1, D)
        reset_gap = (v_th - v_reset).view(1, D).clamp(min=0.1)

        stoch_drive = self.beta_damp * alpha_leak * torch.tanh(upsilon_t - self._v_mem)
        v_cand = alpha_leak * self._v_mem + (1.0 - alpha_leak) * upsilon_t + stoch_drive

        sieg_rate = ExactCertifiedSiegertRateFn.apply(
            v_cand, gamma_t, v_th, v_reset, tau_m, tau_syn, t_ref
        )
        log_sieg = ExactCertifiedSiegertLogRateFn.apply(
            v_cand, gamma_t, v_th, v_reset, tau_m, tau_syn, t_ref
        )

        k_syn = torch.sqrt(tau_syn / tau_m).view(1, D)
        v_th_eff = v_th.view(1, D) - 0.15 * k_syn * GAMMA_Z * gamma_t
        v_th_refrac = v_th_eff + 0.35 * self._refrac_state * reset_gap

        surrogate = sieg_rate + 1e-3 * log_sieg
        spk_t = certified_siegert_surrogate_spike(v_cand, v_th_refrac, surrogate)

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
        v_th = self.theta
        v_reset = v_th - reset_gap

        if Upsilon.dim() == 2:
            spk_t, psc_t, sieg_rate, v_mem = self._lif_siegert_step_2d(
                Upsilon, Gamma, v_th, v_reset, tau_m, tau_syn, t_ref
            )
            self.last_binary_spikes = spk_t.detach()
            self.last_membrane_v = v_mem.detach()
            self.last_psc_trace = psc_t.detach()
        elif Upsilon.dim() == 3:
            B, T_steps, _D = Upsilon.shape
            self.reset_spiking_state(B, Upsilon.device, Upsilon.dtype)
            spk_list, psc_list, sieg_list, v_list = [], [], [], []
            for t in range(T_steps):
                s_k, p_k, r_k, v_k = self._lif_siegert_step_2d(
                    Upsilon[:, t, :], Gamma[:, t, :], v_th, v_reset, tau_m, tau_syn, t_ref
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
            sieg_rate = ExactCertifiedSiegertRateFn.apply(
                Upsilon, Gamma, v_th, v_reset, tau_m, tau_syn, t_ref
            )
            log_sieg = ExactCertifiedSiegertLogRateFn.apply(
                Upsilon, Gamma, v_th, v_reset, tau_m, tau_syn, t_ref
            )
            spk_t = certified_siegert_surrogate_spike(Upsilon, v_th, sieg_rate + 1e-3 * log_sieg)
            psc_t = 0.5 * spk_t + 0.5 * sieg_rate
            self.last_binary_spikes = spk_t.detach()
            self.last_psc_trace = psc_t.detach()

        eff_rate = 0.55 * sieg_rate + 0.45 * psc_t
        phi_siegert = self.siegert_gain * (eff_rate - self.siegert_offset)

        omega = F.softplus(self.raw_omega).clamp(min=0.1, max=8.0)
        phi_snake = (Upsilon + (1.0 / omega) * (torch.sin(omega * Upsilon) ** 2)) * (
            0.65 + 0.35 * psc_t
        )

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
    """Fast transient LIF synapse emitting discrete binary bursts ``S_fast in {0, 1}``."""

    def __init__(self, in_dim: int = 64, hidden_dim: int = 32, gain: float = 1.0) -> None:
        super().__init__()
        self.in_dim = int(in_dim)
        self.hidden_dim = int(hidden_dim)
        self.gain = float(gain)

        self.fast_e = nn.Linear(self.in_dim, self.hidden_dim)
        self.fast_i = nn.Linear(self.in_dim, self.hidden_dim)
        self.theta_fast = nn.Parameter(torch.full((self.hidden_dim,), 0.28))
        self.raw_tau_m = nn.Parameter(torch.full((self.hidden_dim,), -3.4))
        self.raw_tau_syn = nn.Parameter(torch.full((self.hidden_dim,), -5.0))
        self.raw_t_ref = nn.Parameter(torch.full((self.hidden_dim,), -3.8))
        self.out_proj = nn.Linear(self.hidden_dim, self.hidden_dim)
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

        sieg_rate = ExactCertifiedSiegertRateFn.apply(
            upsilon, gamma, v_th, v_reset, tau_m, tau_syn, t_ref
        )
        log_sieg = ExactCertifiedSiegertLogRateFn.apply(
            upsilon, gamma, v_th, v_reset, tau_m, tau_syn, t_ref
        )
        binary_spk = certified_siegert_surrogate_spike(upsilon, v_th, sieg_rate + 1e-3 * log_sieg)
        self.last_fast_spikes = binary_spk.detach()

        fast_current = self.out_proj(binary_spk * F.softplus(upsilon) + 0.35 * sieg_rate)
        if is_2d:
            return fast_current.squeeze(1), binary_spk.squeeze(1)
        return fast_current, binary_spk
