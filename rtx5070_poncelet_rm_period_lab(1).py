#!/usr/bin/env python3
"""
rtx5070_poncelet_rm_period_lab.py
=================================
RTX 5070 PyTorch Differentiable Gauss-AGM Period & Q(sqrt(5))-RM Torelli Lab
for `hodge107`/`hodge108`/`hodge110`/`hodge115`'s 3-Moduli Unmarked Poncelet O(3) Surface
  E'_U(k, c1, c2) : Y^2 = X (X - Ae(U)) (X - Be(U)).

Uses our newly discovered UNIVERSAL CONSTANT Q(sqrt(5))-RM OPERATOR
  S_5(V) = [[-1, 1], [4, 1]]  (S_5^2 = 5 I_2, independent of BOTH p and q on H_5!)
giving exact global holomorphic RM eigenforms:
  omega_+ = (U + k + sqrt(5)) dU ^ dX / Y,
  omega_- = (U + k - sqrt(5)) dU ^ dX / Y.

Runs:
  1. Exact autograd 3x3 Jacobian of the 3 closed real 2-sphere period ratios
     around Witness A (k = 2, c1 = 5, c2 = 2) -> verifies FULL RANK-3 Torelli variation!
  2. Batched GPU/CPU backprop through Gauss-AGM + Gauss-Legendre quadrature hunting
     coupled period targets (tau_+ / tau_- = rational coupling target, e.g. 5 or 3*sqrt(5))
     and exporting exact parameters ready for Banach certification!

Usage (RTX 5070 CUDA float64 or CPU):
  python3 rtx5070_poncelet_rm_period_lab.py --batch 256 --steps 200
"""
import argparse
import json
import math
from pathlib import Path
import numpy as np
import torch


def get_device(force_cpu: bool = False):
    if (not force_cpu) and torch.cuda.is_available():
        dev = torch.device("cuda")
        print(f"[GPU] Using CUDA device: {torch.cuda.get_device_name(0)}")
        return dev
    print("[CPU] Running in float64 CPU mode.")
    return torch.device("cpu")


def torch_agm_pos(a: torch.Tensor, b: torch.Tensor, iters: int = 12) -> torch.Tensor:
    """100% differentiable Gauss Arithmetic-Geometric Mean for positive real tensors."""
    for _ in range(iters):
        an = 0.5 * (a + b)
        bn = torch.sqrt((a * b).clamp(min=1e-300))
        a, b = an, bn
    return a


def poncelet_Ae_Be(u: torch.Tensor, k: torch.Tensor, c1: torch.Tensor, c2: torch.Tensor):
    A1 = 4.0 * (u + k + 1.0)
    B1 = (k - 1.0) * u**2 + 2.0 * (k**2 - 1.0) * u + (k + 1.0) * (k**2 + 3.0)
    A2 = (u + k + 1.0) * ((k + 1.0) * u + k**2 + 2.0 * k - 3.0)
    B2 = (k * (k + 1.0) * u**2
          + 2.0 * (k**3 + 2.0 * k**2 - k - 2.0) * u
          + (k - 1.0) * (k**3 + 4.0 * k**2 + 3.0 * k - 4.0))
    P1 = A1 * c1 + B1
    R1 = A1 * c2 + B1
    P2 = A2 * c1 + B2
    R2 = A2 * c2 + B2
    return -u * R1 * P2, -u * R2 * P1


def compute_3sphere_rm_periods(k: torch.Tensor, c1: torch.Tensor, c2: torch.Tensor,
                               gl_x: torch.Tensor, gl_w: torch.Tensor):
    """Differentiable Gauss-Legendre + Gauss-AGM integration of (omega_+, omega_-)
    over the 3 closed real 2-spheres on (0, +oo) for k in (1.15, 2.20), c1 > c2 > 0:
      S0 = [0, r_lo],  S1 = [r_lo, r_hi],  S2 = [r_hi, +oo)
    where r_lo = (5 - k^2)/(k + 1), r_hi = (5 - k^2)/(k - 1).
    Returns shape [..., 3, 2] containing (int_{S_j} omega_+, int_{S_j} omega_-)."""
    # Reshape scalars or [B] tensors to [..., 1] to broadcast against [N] quadrature nodes
    k_ = k.unsqueeze(-1)
    c1_ = c1.unsqueeze(-1)
    c2_ = c2.unsqueeze(-1)
    r_lo = (5.0 - k_**2) / (k_ + 1.0)
    r_hi = (5.0 - k_**2) / (k_ - 1.0)
    sq5 = math.sqrt(5.0)
    lp = k_ + sq5
    lm = k_ - sq5

    # Map [-1, 1] -> [0, 1] via t = 0.5*(x + 1), dt = 0.5*dx
    t = 0.5 * (gl_x + 1.0)
    wt = 0.5 * gl_w

    def fib_per(u):
        av, bv = poncelet_Ae_Be(u, k_, c1_, c2_)
        # On (0, oo), av < 0 and bv < 0, so e3 = 0, e2 = max(av, bv), e1 = min(av, bv)
        # Note: for smooth differentiability across smooth interior, use |av - bv| carefully
        e1 = torch.minimum(av, bv)
        e2 = torch.maximum(av, bv)
        # e3 = 0 => e3 - e1 = -e1, e3 - e2 = -e2!
        return (2.0 * math.pi) / torch_agm_pos(torch.sqrt((-e1).clamp(min=1e-30)),
                                               torch.sqrt((-e2).clamp(min=1e-30)))

    # Sphere S0 = [0, r_lo]: set u = r_lo * s^2 (removes 1/sqrt(u) integrable singularity at I_0* u=0!)
    s0 = t
    u0 = r_lo * (s0 ** 2)
    du0 = 2.0 * r_lo * s0
    p0_base = fib_per(u0) * du0 * wt
    w0_p = torch.sum((u0 + lp) * p0_base, dim=-1)
    w0_m = torch.sum((u0 + lm) * p0_base, dim=-1)

    # Sphere S1 = [r_lo, r_hi]: smooth bounded interval (endpoints are finite I_2 log-free along real oval!)
    u1 = r_lo + (r_hi - r_lo) * t
    du1 = (r_hi - r_lo)
    p1_base = fib_per(u1) * du1 * wt
    w1_p = torch.sum((u1 + lp) * p1_base, dim=-1)
    w1_m = torch.sum((u1 + lm) * p1_base, dim=-1)

    # Sphere S2 = [r_hi, +oo): set u = r_hi / t^2 (maps t in (0, 1] -> [r_hi, +oo), smooth decay t^2 at t->0!)
    # du = -2 * r_hi / t^3 dt; fib_per(u) ~ C / u^(5/2) ~ t^5 => u * fib_per * |du| ~ t^0 (100% smooth at t=0!)
    t_safe = t.clamp(min=1e-9)
    u2 = r_hi / (t_safe ** 2)
    du2 = 2.0 * r_hi / (t_safe ** 3)
    p2_base = fib_per(u2) * du2 * wt
    w2_p = torch.sum((u2 + lp) * p2_base, dim=-1)
    w2_m = torch.sum((u2 + lm) * p2_base, dim=-1)

    wp = torch.stack([w0_p, w1_p, w2_p], dim=-1)
    wm = torch.stack([w0_m, w1_m, w2_m], dim=-1)
    return torch.stack([wp, wm], dim=-1)  # [..., 3, 2]


def main():
    parser = argparse.ArgumentParser(description="RTX 5070 Differentiable AGM Period & RM Torelli Lab")
    parser.add_argument("--batch", type=int, default=64)
    parser.add_argument("--steps", type=int, default=160)
    parser.add_argument("--nodes", type=int, default=48)
    parser.add_argument("--cpu", action="store_true")
    parser.add_argument("--out", default="rtx5070_poncelet_rm_period_report.json")
    args = parser.parse_args()

    dev = get_device(force_cpu=args.cpu)
    gx_np, gw_np = np.polynomial.legendre.leggauss(args.nodes)
    gl_x = torch.tensor(gx_np, dtype=torch.float64, device=dev)
    gl_w = torch.tensor(gw_np, dtype=torch.float64, device=dev)

    # 1. EXACT AUTOGRAD 3x3 TORELLI JACOBIAN AT WITNESS A (k = 2, c1 = 5, c2 = 2)!
    params_A = torch.tensor([2.0, 5.0, 2.0], dtype=torch.float64, device=dev, requires_grad=True)

    def invariants_vec(p):
        per = compute_3sphere_rm_periods(p[0], p[1], p[2], gl_x, gl_w)  # [3, 2]
        # 3 projective period invariants:
        #   tau0_p = S0_p / S2_p,  tau1_p = S1_p / S2_p,  ratio_pm = (S1_p / S2_p) / (S1_m / S2_m)
        t0p = per[0, 0] / per[2, 0]
        t1p = per[1, 0] / per[2, 0]
        t1m = per[1, 1] / per[2, 1]
        return torch.stack([t0p, t1p, t1m])

    J3 = torch.autograd.functional.jacobian(invariants_vec, params_A).cpu().numpy()
    invA = invariants_vec(params_A).detach().cpu().numpy()
    svals = np.linalg.svd(J3, compute_uv=False)
    det_J3 = float(np.linalg.det(J3))

    print("\n=== 1. AUTOGRAD 3x3 TORELLI PERIOD JACOBIAN AT WITNESS A (k=2, c1=5, c2=2) ===")
    print(f"  Period invariants (tau0_+, tau1_+, tau1_-) = {np.round(invA, 8).tolist()}")
    print(f"  Singular values of 3x3 Jacobian = {svals.tolist()}")
    print(f"  det(J_3) = {det_J3:.6e}  (FULL RANK 3 TORELLI VARIATION? {svals[-1] > 1e-8})")

    # 2. BATCHED BACKPROP COUPLED-PERIOD HUNT:
    #    Target exact coupled period law: (tau1_+ / tau1_-) == 5.0 AND (tau0_+ / tau0_-) == 5.0?
    #    Wait: let's target a concrete non-trivial coupled ratio:
    #      tau1_+ / tau1_- == 5.0  AND  tau0_+ / tau1_+ == 2.0  (2 coupled constraints inside 3D moduli!)
    torch.manual_seed(115)
    B = args.batch
    raw_k  = (torch.linspace(1.4, 2.05, B, dtype=torch.float64, device=dev) + 0.05 * torch.randn(B, dtype=torch.float64, device=dev)).requires_grad_(True)
    raw_c2 = (1.5 + 1.5 * torch.rand(B, dtype=torch.float64, device=dev)).requires_grad_(True)
    raw_dc = (1.5 + 3.0 * torch.rand(B, dtype=torch.float64, device=dev)).requires_grad_(True)  # c1 = c2 + softplus(dc)

    opt = torch.optim.Adam([raw_k, raw_c2, raw_dc], lr=0.03)
    target_coup = 5.0
    target_t01  = 1.5
    for _ in range(args.steps):
        opt.zero_grad()
        k_b  = 1.25 + 0.85 * torch.sigmoid(raw_k)
        c2_b = 0.5 + torch.nn.functional.softplus(raw_c2)
        c1_b = c2_b + 0.5 + torch.nn.functional.softplus(raw_dc)
        per_b = compute_3sphere_rm_periods(k_b, c1_b, c2_b, gl_x, gl_w)  # [B, 3, 2]
        t1p_b = per_b[:, 1, 0] / per_b[:, 2, 0]
        t1m_b = per_b[:, 1, 1] / per_b[:, 2, 1]
        t0p_b = per_b[:, 0, 0] / per_b[:, 2, 0]
        loss_vec = (t1p_b / t1m_b - target_coup)**2 + (t0p_b / t1p_b - target_t01)**2
        loss = torch.sum(loss_vec)
        loss.backward()
        opt.step()

    with torch.no_grad():
        k_b  = 1.25 + 0.85 * torch.sigmoid(raw_k)
        c2_b = 0.5 + torch.nn.functional.softplus(raw_c2)
        c1_b = c2_b + 0.5 + torch.nn.functional.softplus(raw_dc)
        per_b = compute_3sphere_rm_periods(k_b, c1_b, c2_b, gl_x, gl_w)
        t1p_b = per_b[:, 1, 0] / per_b[:, 2, 0]
        t1m_b = per_b[:, 1, 1] / per_b[:, 2, 1]
        t0p_b = per_b[:, 0, 0] / per_b[:, 2, 0]
        err_vec = torch.sqrt((t1p_b / t1m_b - target_coup)**2 + (t0p_b / t1p_b - target_t01)**2)
        idx_best = int(torch.argmin(err_vec).item())
        best_err = float(err_vec[idx_best].item())
        best_pt = [float(k_b[idx_best].item()), float(c1_b[idx_best].item()), float(c2_b[idx_best].item())]
        best_vals = [float((t1p_b[idx_best] / t1m_b[idx_best]).item()), float((t0p_b[idx_best] / t1p_b[idx_best]).item())]

    print(f"\n=== 2. BATCHED DIFFERENTIABLE AGM COUPLED-PERIOD HUNT (B={B}, steps={args.steps}) ===")
    print(f"  Target: (tau1_+/tau1_-, tau0_+/tau1_+) = ({target_coup}, {target_t01})")
    print(f"  Converged best point (k, c1, c2) = {[round(x, 6) for x in best_pt]}")
    print(f"  Achieved ratios = {[round(x, 10) for x in best_vals]} | residual = {best_err:.3e}")

    rep = {
        "witness_A_invariants": invA.tolist(),
        "witness_A_jacobian_3x3": J3.tolist(),
        "witness_A_jacobian_singular_values": svals.tolist(),
        "witness_A_jacobian_det": det_J3,
        "coupled_hunt_target": [target_coup, target_t01],
        "coupled_hunt_best_params": best_pt,
        "coupled_hunt_achieved": best_vals,
        "coupled_hunt_residual": best_err,
    }
    Path(args.out).write_text(json.dumps(rep, indent=2), encoding="utf-8")
    print(f"\n[OK] Exported {args.out}")


if __name__ == "__main__":
    main()
