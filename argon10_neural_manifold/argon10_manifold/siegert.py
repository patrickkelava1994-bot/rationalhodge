"""
Certified Fourcaud-Brunel (2002) Siegert Fokker-Planck Operators.

Provides:
  - ``ExactCertifiedSiegertRateFn``: 4-panel x 32-node Gauss-Legendre log-space forward
    evaluation + analytic Fundamental-Theorem-of-Calculus Leibniz boundary adjoint across
    all 7 inputs ``(Upsilon, Gamma, V_th, V_reset, tau_m, tau_syn, t_ref)``. Zero clamp
    dead zones anywhere on R. (Claim boundary, Audit §3: forward uses 4x32 Gauss-Legendre
    quadrature paired with the analytic continuum endpoint derivative; Lean certifies
    positivity for an abstract strictly monotone ``E``.)
  - ``ExactCertifiedSiegertLogRateFn``: Underflow-free ``log nu`` operator whose exact
    boundary ratio remains strictly positive even at deep hyperpolarization
    (e.g., ``u = -3.8, Gamma = 0.08``, where ``z ~ 36.7`` and raw ``nu ~ exp(-1347)``).
  - ``certified_siegert_surrogate_spike``: Forward true discrete binary Heaviside spike
    ``S_t in {0, 1}``, backward exact Leibniz-boundary Siegert surrogate gradient.
"""

from __future__ import annotations

import math

import numpy as np
import torch
import torch.nn.functional as F

GAMMA_RIEMANN_ZETA: float = 1.46035450880958681289  # |zeta(1/2)|
GAMMA_Z: float = GAMMA_RIEMANN_ZETA

_N32_NP, _W32_NP = np.polynomial.legendre.leggauss(32)


def log_erfcx_neg(z: torch.Tensor) -> torch.Tensor:
    """
    Overflow-free evaluation of ``log(erfcx(-z))`` over the full real line.

    For ``z <= 4`` uses ``torch.special.erfcx(-z)`` directly.
    For ``z > 4`` uses the exact identity ``erfcx(-z) = 2 exp(z^2) - erfcx(z)``
    in log-space: ``z^2 + log(2) + log1p(-0.5 * exp(-z^2) * erfcx(z))``.
    """
    safe_z = torch.clamp(z, max=4.0)
    pos_z = torch.clamp(z, min=4.0)
    val_lo = torch.log(torch.special.erfcx(-safe_z))
    corr = -0.5 * torch.exp(-pos_z * pos_z) * torch.special.erfcx(pos_z)
    val_hi = pos_z * pos_z + math.log(2.0) + torch.log1p(corr)
    return torch.where(z <= 4.0, val_lo, val_hi)


def _reduce_like(grad: torch.Tensor, ref: torch.Tensor, orig_dtype: torch.dtype) -> torch.Tensor:
    """Reduce broadcasted gradient tensor back to the shape of ``ref``."""
    g = grad
    while g.dim() > ref.dim():
        g = g.sum(dim=0)
    for d_i in range(ref.dim()):
        if ref.shape[d_i] == 1 and g.shape[d_i] > 1:
            g = g.sum(dim=d_i, keepdim=True)
    return g.to(orig_dtype)


def _siegert_log_integral(
    u64: torch.Tensor,
    g64: torch.Tensor,
    vth64: torch.Tensor,
    vres64: torch.Tensor,
    tm64: torch.Tensor,
    ts64: torch.Tensor,
    tr64: torch.Tensor,
):
    dev = u64.device
    sq2 = math.sqrt(2.0)
    k = torch.sqrt(ts64 / tm64)
    sh_over_g = k * GAMMA_Z / sq2
    zmin = (vres64 - u64) / (g64 * sq2) + sh_over_g
    zmax = (vth64 - u64) / (g64 * sq2) + sh_over_g

    n32 = torch.tensor(_N32_NP, device=dev, dtype=torch.float64)
    w32 = torch.tensor(_W32_NP, device=dev, dtype=torch.float64)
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
    return k, zmin, zmax, log_c, log_I, log_nu, log_1m_nu


class ExactCertifiedSiegertRateFn(torch.autograd.Function):
    """
    Exact 4-panel x 32-node Gauss-Legendre log-space Siegert firing rate ``nu in (0, 1]``
    with analytical FTC Leibniz-boundary adjoint on all 7 parameters.
    """

    @staticmethod
    def forward(ctx, Upsilon, Gamma, V_th, V_reset, tau_m, tau_syn, t_ref):
        dt = Upsilon.dtype
        u64, g64 = Upsilon.to(torch.float64), Gamma.to(torch.float64)
        vth64, vres64 = V_th.to(torch.float64), V_reset.to(torch.float64)
        tm64, ts64, tr64 = tau_m.to(torch.float64), tau_syn.to(torch.float64), t_ref.to(torch.float64)
        k, zmin, zmax, log_c, _log_I, log_nu, log_1m_nu = _siegert_log_integral(
            u64, g64, vth64, vres64, tm64, ts64, tr64
        )
        ctx.save_for_backward(
            u64, g64, vth64, vres64, tm64, ts64, tr64, k, zmin, zmax, log_c, log_nu, log_1m_nu
        )
        ctx.orig_dtype = dt
        return torch.exp(log_nu).to(dt)

    @staticmethod
    def backward(ctx, grad_out):
        u64, g64, vth64, vres64, tm64, ts64, tr64, k, zmin, zmax, log_c, log_nu, log_1m_nu = (
            ctx.saved_tensors
        )
        go = grad_out.to(torch.float64)
        sq2 = math.sqrt(2.0)

        B_max = torch.exp(2.0 * log_nu + log_c + log_erfcx_neg(zmax))
        B_min = torch.exp(2.0 * log_nu + log_c + log_erfcx_neg(zmin))
        inv_sq2_g = 1.0 / (sq2 * g64)

        d_u = go * (B_max - B_min) * inv_sq2_g
        d_vth = -go * B_max * inv_sq2_g
        d_vres = go * B_min * inv_sq2_g
        d_g = go * (B_max * (vth64 - u64) - B_min * (vres64 - u64)) / (sq2 * g64 * g64)

        dnu_dk = -(B_max - B_min) * (GAMMA_Z / sq2)
        c_dnu_dc = -torch.exp(log_nu + log_1m_nu)
        d_ts = go * dnu_dk * (0.5 / (k * tm64))
        d_tm = go * (dnu_dk * (-0.5 * k / tm64) + c_dnu_dc / tm64)
        d_tr = go * (-c_dnu_dc / tr64)

        dt = ctx.orig_dtype
        return (
            _reduce_like(d_u, u64, dt),
            _reduce_like(d_g, g64, dt),
            _reduce_like(d_vth, vth64, dt),
            _reduce_like(d_vres, vres64, dt),
            _reduce_like(d_tm, tm64, dt),
            _reduce_like(d_ts, ts64, dt),
            _reduce_like(d_tr, tr64, dt),
        )


class ExactCertifiedSiegertLogRateFn(torch.autograd.Function):
    """
    Underflow-free log-space Siegert firing rate ``log nu`` with exact Leibniz FTC adjoint.
    Eliminates float64 underflow even for deeply hyperpolarized silent neurons.
    """

    @staticmethod
    def forward(ctx, Upsilon, Gamma, V_th, V_reset, tau_m, tau_syn, t_ref):
        dt = Upsilon.dtype
        u64, g64 = Upsilon.to(torch.float64), Gamma.to(torch.float64)
        vth64, vres64 = V_th.to(torch.float64), V_reset.to(torch.float64)
        tm64, ts64, tr64 = tau_m.to(torch.float64), tau_syn.to(torch.float64), t_ref.to(torch.float64)
        k, zmin, zmax, log_c, log_I, log_nu, log_1m_nu = _siegert_log_integral(
            u64, g64, vth64, vres64, tm64, ts64, tr64
        )
        ctx.save_for_backward(
            u64, g64, vth64, vres64, tm64, ts64, tr64, k, zmin, zmax, log_c, log_I, log_nu, log_1m_nu
        )
        ctx.orig_dtype = dt
        return log_nu.to(dt)

    @staticmethod
    def backward(ctx, grad_out):
        u64, g64, vth64, vres64, tm64, ts64, tr64, k, zmin, zmax, _log_c, log_I, _log_nu, log_1m_nu = (
            ctx.saved_tensors
        )
        go = grad_out.to(torch.float64)
        sq2 = math.sqrt(2.0)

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
        return (
            _reduce_like(d_u, u64, dt),
            _reduce_like(d_g, g64, dt),
            _reduce_like(d_vth, vth64, dt),
            _reduce_like(d_vres, vres64, dt),
            _reduce_like(d_tm, tm64, dt),
            _reduce_like(d_ts, ts64, dt),
            _reduce_like(d_tr, tr64, dt),
        )


def certified_siegert_surrogate_spike(
    v_mem: torch.Tensor,
    v_th_eff: torch.Tensor,
    siegert_surrogate: torch.Tensor,
) -> torch.Tensor:
    """
    Straight-through binary Heaviside action potential coupled to an exact Siegert adjoint:
      - Forward : ``S_t = 1.0 if v_mem >= v_th_eff else 0.0`` (strictly in ``{0, 1}``)
      - Backward: ``dS_t / d(.) = d(siegert_surrogate) / d(.)``
    """
    binary_spike = (v_mem >= v_th_eff).to(v_mem.dtype)
    return binary_spike.detach() + (siegert_surrogate - siegert_surrogate.detach())
