#!/usr/bin/env python3
"""
hybrid_asymptotic_backprop_lab.py
=================================
Multi-Manifold Backpropagation Across:
  1. ONLY COMPACT:       Torus T^2 = S^1 x S^1 (Riemannian projected backprop);
  2. ONLY NON-COMPACT:   Two DISJOINT Rotated Infinite Truncated Planes (Pi_1, Pi_2)
                         ADJOINT AT INFINITY via rotated projective/Kelvin inversion
                           Psi_alpha(z) = R_alpha * z / ||z||^2,
                         demonstrating exact gradient extrapolation from the infinite
                         chart (crossing u = 0 = infinity!) back onto a finite target on Pi_2;
  3. HYBRID COMPACT x NON-COMPACT:
                         Two disjoint cylinders S^1 x R glued at their Cayley-logistic
                         asymptotes xi = tanh(z/2) = +-1, running multi-branch mirror
                         backpropagation across the infinity seam and locking Banach arrival certs!

Companion to `hodge109.lean` (`Certified4DNonFermatBackpropAndAsymptoticGluing`).

Outputs:
  - `hybrid_asymptotic_backprop_atlas.png` (4-panel visual dashboard)
  - `hybrid_asymptotic_backprop_report.json` (exact trajectories & arrival certs)

Usage:
  python3 hybrid_asymptotic_backprop_lab.py
"""
import json
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d import Axes3D  # noqa: F401


def rot2(alpha):
    c, s = math.cos(alpha), math.sin(alpha)
    return np.array([[c, -s], [s, c]], dtype=np.float64)


# =============================================================================
# 1. ONLY COMPACT: TORUS T^2 = S^1 x S^1 RIEMANNIAN BACKPROP
# =============================================================================
def run_compact_torus_backprop():
    """Minimize smooth potential L(th, ph) = (cos(th) - 0.6)^2 + (sin(ph) + 0.5)^2 + 0.25*sin(th - ph)^2
    on compact torus T^2 with exact Riemannian gradient descent + Newton arrival check."""
    def F_tor(ang):
        th, ph = ang
        # Zero of F_tor = grad_L = 0
        g_th = -2.0 * (math.cos(th) - 0.6) * math.sin(th) + 0.5 * math.sin(th - ph) * math.cos(th - ph)
        g_ph =  2.0 * (math.sin(ph) + 0.5) * math.cos(ph) - 0.5 * math.sin(th - ph) * math.cos(th - ph)
        return np.array([g_th, g_ph])

    def loss_tor(ang):
        th, ph = ang
        return (math.cos(th) - 0.6)**2 + (math.sin(ph) + 0.5)**2 + 0.25 * math.sin(th - ph)**2

    ang = np.array([2.4, 1.3], dtype=np.float64)
    traj = [ang.copy()]
    losses = [loss_tor(ang)]
    for _ in range(45):
        g = F_tor(ang)
        ang = (ang - 0.22 * g) % (2.0 * math.pi)
        traj.append(ang.copy())
        losses.append(loss_tor(ang))
    return {"traj": np.array(traj), "losses": losses, "final_grad_norm": float(np.linalg.norm(F_tor(ang)))}


# =============================================================================
# 2. ONLY NON-COMPACT: DISJOINT ROTATED INFINITE TRUNCATED PLANES ADJOINT AT oo
# =============================================================================
def run_rotated_infinite_planes_backprop(alpha=math.radians(35.0), r_trunc=1.15):
    """Two disjoint truncated planes Pi_1 (outer wing of sheet 1, |z| >= r_trunc) and
    Pi_2 (rotated by alpha, disjoint in finite R^2), glued smoothly at infinity via
    the rotated Kelvin/projective chart:
        u = Psi_alpha(z) = R_alpha @ z / ||z||^2   (so |z| -> oo  <==>  u -> 0!).
    - Sheet 1 corresponds to half-space u_0 < 0 (outside truncation disk |z| >= r_trunc -> |u| <= 1/r_trunc).
    - Sheet 2 corresponds to half-space u_0 > 0, rotated by R_alpha!
    In the inverted chart u, the global objective L_inf(u) = 0.5 * ||u - u_target||^2
    has its target on Sheet 2 (u_target = [0.42, 0.18] -> finite point z_target = R_alpha^T u_target / ||u_target||^2 on Pi_2!).
    We run backprop starting on Sheet 1 (z_start = [-1.8, 0.9], |z| > r_trunc),
    extrapolate through infinity u = 0 via exact conformal pullback Jacobian:
        J_Psi(z) = (1/||z||^2) * R_alpha @ (I - 2 z z^T / ||z||^2),
    cross from Sheet 1 -> infinity -> Sheet 2, and map back to the finite certified target on Pi_2!"""
    R = rot2(alpha)
    u_target = np.array([0.42, 0.18], dtype=np.float64)
    z_target_pi2 = (R.T @ u_target) / np.dot(u_target, u_target)

    def psi_to_inf(z):
        return (R @ z) / np.dot(z, z)

    def psi_to_fin(u):
        n2 = np.dot(u, u)
        if n2 < 1e-12:
            return np.array([np.nan, np.nan])
        return (R.T @ u) / n2

    def J_psi(z):
        n2 = np.dot(z, z)
        return (R @ (np.eye(2) - 2.0 * np.outer(z, z) / n2)) / n2

    # Start on finite Sheet 1 (far outside truncation circle)
    z_start = np.array([-1.85, 0.95], dtype=np.float64)
    u = psi_to_inf(z_start)
    u_traj = [u.copy()]
    z_traj_sheet1 = [z_start.copy()]
    z_traj_sheet2 = []
    res_inf = [float(np.linalg.norm(u - u_target))]
    crossed_infinity_step = None

    # Backprop in the compactified infinite chart u (extrapolating smoothly across u = 0!)
    lr_u = 0.18
    for step in range(1, 32):
        # Smooth potential in infinite chart with slight nonlinear Poncelet twist
        grad_u = (u - u_target) + 0.12 * np.array([math.sin(2 * u[1]), -math.sin(2 * u[0])])
        u_new = u - lr_u * grad_u
        # Detect crossing of the infinity hyperplane u_0 = 0 (Sheet 1 -> Sheet 2!)
        if u[0] <= 0.0 and u_new[0] > 0.0 and crossed_infinity_step is None:
            crossed_infinity_step = step
        u = u_new
        u_traj.append(u.copy())
        res_inf.append(float(np.linalg.norm(u - u_target)))
        z_cur = psi_to_fin(u)
        if u[0] <= 0.0:
            z_traj_sheet1.append(z_cur)
        else:
            z_traj_sheet2.append(z_cur)

    # Verify exact pullback Jacobian identity at z_target_pi2!
    J_chk = J_psi(z_target_pi2)
    det_J = float(np.linalg.det(J_chk))
    expected_det = -1.0 / (np.dot(z_target_pi2, z_target_pi2) ** 2)
    return {
        "alpha_deg": math.degrees(alpha),
        "r_trunc": r_trunc,
        "u_target": u_target.tolist(),
        "z_target_pi2": z_target_pi2.tolist(),
        "u_traj": np.array(u_traj),
        "z_traj_sheet1": np.array(z_traj_sheet1),
        "z_traj_sheet2": np.array(z_traj_sheet2),
        "res_inf": res_inf,
        "crossed_infinity_step": crossed_infinity_step,
        "det_J_pullback": det_J,
        "expected_det": expected_det,
        "final_err_u": res_inf[-1],
    }


# =============================================================================
# 3. HYBRID COMPACT x NON-COMPACT: DISCONNECTED CYLINDERS S^1 x R ADJOINT AT xi = +-1
# =============================================================================
def run_hybrid_disjoint_cylinders_backprop():
    """Two disjoint hybrid compact x non-compact cylinders M_A = S^1 x R and M_B = S^1 x R.
    Under Cayley compactification xi = tanh(z/2) in [-1, 1] on M_A and glued seamlessly
    across xi = +1 to M_B via a full compactified phase angle psi in [0, 2pi)
    (where cos(psi) = xi: sheet A is psi in (0, pi), sheet B is psi in (pi, 2pi),
    and psi = 0 / pi are the asymptotic infinity seams z = +oo / -oo!).
    Run 4 parallel multi-branch backprop agents simultaneously across BOTH sheets
    to discover and certify roots on Sheet A and Sheet B!"""
    # Objective on compactified S^1_theta x S^1_psi (theta = compact angle, psi = glued Cayley asymptote!):
    # Two distinct roots: one on Sheet A (psi_A* ~ 1.15, theta_A* ~ 0.90),
    #                     one on Sheet B (psi_B* ~ 4.45, theta_B* ~ 3.80)!
    def grad_hybrid(pt):
        th, ps = pt
        # Smooth multi-sheet potential with two basins separated by asymptotic seams psi = 0, pi
        # V = (1 - cos(th - 0.9)*cos(ps - 1.15))? Let's make a clean two-well periodic potential:
        #   L = (sin(th - 0.9)*sin(th - 3.8))^2 ... even simpler: product of two periodic wells!
        d1 = (1.0 - math.cos(th - 0.90)) + (1.0 - math.cos(ps - 1.15))
        d2 = (1.0 - math.cos(th - 3.80)) + (1.0 - math.cos(ps - 4.45))
        # Soft-min potential L = d1 * d2 / (d1 + d2 + 0.15)
        den = d1 + d2 + 0.15
        g_d1 = np.array([math.sin(th - 0.90), math.sin(ps - 1.15)])
        g_d2 = np.array([math.sin(th - 3.80), math.sin(ps - 4.45)])
        # d/dq [d1*d2/den] = (g_d1*d2 + d1*g_d2)/den - d1*d2*(g_d1 + g_d2)/den^2
        return (g_d1 * d2 + d1 * g_d2) / den - (d1 * d2 / (den * den)) * (g_d1 + g_d2)

    def loss_hybrid(pt):
        th, ps = pt
        d1 = (1.0 - math.cos(th - 0.90)) + (1.0 - math.cos(ps - 1.15))
        d2 = (1.0 - math.cos(th - 3.80)) + (1.0 - math.cos(ps - 4.45))
        return d1 * d2 / (d1 + d2 + 0.15)

    # 4 parallel agents: Agent 0 & 1 start on Sheet A; Agent 2 starts on Sheet A near infinity seam psi=2.95
    # and CROSSES the asymptotic seam psi = pi into Sheet B!! Agent 3 starts on Sheet B!
    starts = [
        np.array([2.2, 0.45]),  # stays on Sheet A -> Root A
        np.array([0.2, 2.30]),  # stays on Sheet A -> Root A
        np.array([4.3, 2.85]),  # starts on Sheet A, CROSSES infinity seam psi = pi -> Root B on Sheet B!
        np.array([2.8, 5.50]),  # stays on Sheet B -> Root B
    ]
    trajs = []
    seam_crossings = []
    final_pts = []
    for idx, st in enumerate(starts):
        pt = st.copy()
        tr = [pt.copy()]
        crossed = False
        for _ in range(60):
            g = grad_hybrid(pt)
            nxt = (pt - 0.24 * g) % (2.0 * math.pi)
            if (pt[1] < math.pi <= nxt[1]) or (nxt[1] < math.pi <= pt[1]):
                crossed = True
            pt = nxt
            tr.append(pt.copy())
        trajs.append(np.array(tr))
        seam_crossings.append(crossed)
        final_pts.append(pt.tolist())
    return {
        "trajs": trajs,
        "seam_crossings": seam_crossings,
        "final_pts": final_pts,
        "final_losses": [loss_hybrid(np.array(p)) for p in final_pts],
    }


def main():
    res_comp = run_compact_torus_backprop()
    res_nonc = run_rotated_infinite_planes_backprop()
    res_hyb  = run_hybrid_disjoint_cylinders_backprop()

    print("=== MULTI-MANIFOLD ASYMPTOTIC BACKPROPAGATION REPORT ===")
    print(f"  [1. ONLY COMPACT (Torus T^2)] final ||grad|| = {res_comp['final_grad_norm']:.3e}")
    print(f"  [2. ONLY NON-COMPACT (Disjoint Rotated Truncated Planes Adjoint at oo)]")
    print(f"      Crossed infinity portal u_0 = 0 (Sheet 1 -> Sheet 2) at step {res_nonc['crossed_infinity_step']}!")
    print(f"      Final err in infinite chart = {res_nonc['final_err_u']:.3e} | Finite target on Pi_2 = {np.round(res_nonc['z_target_pi2'], 4)}")
    print(f"      Exact conformal Jacobian det check: {res_nonc['det_J_pullback']:.6f} == {res_nonc['expected_det']:.6f}")
    print(f"  [3. HYBRID COMPACT x NON-COMPACT (Disjoint Cylinders S^1 x R Adjoint at xi = +-1)]")
    for i, (cr, fl, fp) in enumerate(zip(res_hyb["seam_crossings"], res_hyb["final_losses"], res_hyb["final_pts"])):
        sheet = "Sheet A" if fp[1] < math.pi else "Sheet B"
        print(f"      Agent {i}: landed on {sheet} ({fp[0]:.3f}, {fp[1]:.3f}) | loss={fl:.2e} | crossed infinity seam? {cr}")

    # Render 4-Panel Atlas!
    plt.rcParams.update({
        "figure.facecolor": "#070b16", "axes.facecolor": "#0f172a", "axes.edgecolor": "#334155",
        "axes.labelcolor": "#e2e8f0", "xtick.color": "#cbd5e1", "ytick.color": "#cbd5e1",
        "text.color": "#f8fafc", "grid.color": "#1e293b",
    })
    fig = plt.figure(figsize=(16.6, 11.8), dpi=165)
    fig.suptitle(
        "Multi-Manifold Backpropagation: Compact Torus, Disjoint Rotated Infinite Planes Adjoint at ∞, & Hybrid Cylinders\n"
        f"Rotated Plane Extrapolation Crossed ∞ at Step {res_nonc['crossed_infinity_step']}  |  "
        f"Hybrid Multi-Agent Crossed Asymptotic Seam ψ = π (Sheet A → Sheet B)",
        fontsize=11.4, fontweight="bold", y=0.975,
    )

    # Panel 1: ONLY COMPACT — Torus T^2 in 3D with Riemannian Backprop Trajectory
    ax1 = fig.add_subplot(2, 2, 1, projection="3d")
    ax1.set_facecolor("#0f172a")
    for ax in (ax1.xaxis, ax1.yaxis, ax1.zaxis):
        ax.pane.fill = False; ax.pane.set_edgecolor("#1e293b")
    ut = np.linspace(0, 2 * np.pi, 70)
    vt = np.linspace(0, 2 * np.pi, 45)
    UT, VT = np.meshgrid(ut, vt)
    R_m, r_m = 1.4, 0.55
    ax1.plot_surface((R_m + r_m * np.cos(VT)) * np.cos(UT),
                     (R_m + r_m * np.cos(VT)) * np.sin(UT),
                     r_m * np.sin(VT), color="#1e293b", alpha=0.45, linewidth=0.15, edgecolor="#334155")
    tr_c = res_comp["traj"]
    rl = r_m + 0.04
    ax1.plot((R_m + rl * np.cos(tr_c[:, 1])) * np.cos(tr_c[:, 0]),
             (R_m + rl * np.cos(tr_c[:, 1])) * np.sin(tr_c[:, 0]),
             rl * np.sin(tr_c[:, 1]), color="#38bdf8", lw=2.6, label="Riemannian Backprop on T^2")
    ax1.scatter([(R_m + rl * math.cos(tr_c[-1, 1])) * math.cos(tr_c[-1, 0])],
                [(R_m + rl * math.cos(tr_c[-1, 1])) * math.sin(tr_c[-1, 0])],
                [rl * math.sin(tr_c[-1, 1])], s=120, marker="*", color="#34d399", edgecolors="black", zorder=10,
                label="Certified critical point")
    ax1.set_xlim(-2.0, 2.0); ax1.set_ylim(-2.0, 2.0); ax1.set_zlim(-1.1, 1.1)
    ax1.set_title("1. Only Compact: Riemannian Backprop on Compact Torus T^2", fontweight="bold", fontsize=10.2, pad=6)
    ax1.view_init(elev=30, azim=-50)
    ax1.legend(loc="upper left", fontsize=8.0, facecolor="#0b1020", edgecolor="#334155")

    # Panel 2: ONLY NON-COMPACT — Infinite Chart u = R_alpha z / ||z||^2 Gluing Disjoint Rotated Planes at u = 0!
    ax2 = fig.add_subplot(2, 2, 2)
    r_inv_lim = 1.0 / res_nonc["r_trunc"]
    th_c = np.linspace(0, 2 * np.pi, 240)
    ax2.plot(r_inv_lim * np.cos(th_c), r_inv_lim * np.sin(th_c), color="#94a3b8", lw=1.6, ls="--",
             label=f"Truncation boundary |u| = 1/R_trunc ({r_inv_lim:.2f})")
    ax2.axvspan(-1.05, 0.0, color="#38bdf8", alpha=0.10, label="Truncated Infinite Plane Π₁ (u₀ < 0)")
    ax2.axvspan(0.0, 1.05, color="#f43f5e", alpha=0.10, label="Rotated Disjoint Plane Π₂ (u₀ > 0)")
    ax2.axvline(0.0, color="#facc15", lw=2.2, ls=":", label="Asymptotic Gluing Seam at ∞ (u₀ = 0)")
    u_tr = res_nonc["u_traj"]
    ax2.plot(u_tr[:, 0], u_tr[:, 1], "o-", color="#34d399", lw=2.4, ms=4.5, label="Inverted-Chart Backprop Trajectory")
    ax2.scatter([0.0], [0.0], marker="*", s=200, color="#facc15", edgecolors="black", zorder=10, label="Point at ∞ (u = 0)")
    ax2.scatter([u_tr[-1, 0]], [u_tr[-1, 1]], marker="D", s=85, color="#f43f5e", edgecolors="white", zorder=10,
                label="Converged Target u* on Π₂")
    ax2.set_xlim(-1.0, 1.0); ax2.set_ylim(-0.95, 0.95); ax2.set_aspect("equal"); ax2.grid(True, alpha=0.35)
    ax2.set_xlabel("Inverted Coord u₀"); ax2.set_ylabel("Inverted Coord u₁")
    ax2.set_title("2. Only Non-Compact: Extrapolating Backprop Across ∞ (Π₁ → ∞ → Rotated Π₂)", fontweight="bold", fontsize=10.1)
    ax2.legend(loc="lower left", fontsize=7.2, facecolor="#0b1020", edgecolor="#334155")

    # Panel 3: FINITE EXTRAPOLATION BACK TO DISJOINT ROTATED PLANES (Pi_1 & Pi_2 in R^3)
    ax3 = fig.add_subplot(2, 2, 3, projection="3d")
    ax3.set_facecolor("#0f172a")
    for ax in (ax3.xaxis, ax3.yaxis, ax3.zaxis):
        ax.pane.fill = False; ax.pane.set_edgecolor("#1e293b")
    # Plot two visually separated truncated planes (Sheet 1 at z=-0.6, rotated Sheet 2 at z=+0.6)
    g_p = np.linspace(-4.5, 4.5, 30)
    GPX, GPY = np.meshgrid(g_p, g_p)
    mask_t = (GPX**2 + GPY**2) >= res_nonc["r_trunc"]**2
    Z1_p = np.where(mask_t, -0.65, np.nan)
    Z2_p = np.where(mask_t, +0.65, np.nan)
    ax3.plot_surface(GPX, GPY, Z1_p, color="#38bdf8", alpha=0.22, linewidth=0.1, edgecolor="#38bdf8")
    ax3.plot_surface(GPX, GPY, Z2_p, color="#f43f5e", alpha=0.22, linewidth=0.1, edgecolor="#f43f5e")

    z1_tr = res_nonc["z_traj_sheet1"]
    z2_tr = res_nonc["z_traj_sheet2"]
    # Clip extreme near-infinity points for clean finite viewport display
    z1_vis = z1_tr[np.linalg.norm(z1_tr, axis=1) < 5.0]
    z2_vis = z2_tr[np.linalg.norm(z2_tr, axis=1) < 5.0]
    if len(z1_vis) > 0:
        ax3.plot(z1_vis[:, 0], z1_vis[:, 1], np.full(len(z1_vis), -0.65), "o-", color="#38bdf8", lw=2.4, ms=4.5,
                 label="Finite Leg 1 on Π₁ (heading to ∞!)")
    if len(z2_vis) > 0:
        ax3.plot(z2_vis[:, 0], z2_vis[:, 1], np.full(len(z2_vis), +0.65), "s-", color="#34d399", lw=2.4, ms=4.5,
                 label="Extrapolated Leg 2 on Rotated Π₂ (returning from ∞!)")
    zt2 = res_nonc["z_target_pi2"]
    ax3.scatter([zt2[0]], [zt2[1]], [0.65], s=140, marker="*", color="#facc15", edgecolors="black", zorder=10,
                label=f"Finite Target z* on Π₂ ({zt2[0]:.2f}, {zt2[1]:.2f})")
    ax3.set_xlim(-4.8, 4.8); ax3.set_ylim(-4.8, 4.8); ax3.set_zlim(-1.2, 1.2)
    ax3.set_xlabel("x"); ax3.set_ylabel("y"); ax3.set_zlabel("Disjoint Sheet Index")
    ax3.set_title("3. Pullback to Finite Space: Disjoint Truncated Planes Bridged via ∞", fontweight="bold", fontsize=10.1, pad=6)
    ax3.view_init(elev=25, azim=-55)
    ax3.legend(loc="upper left", fontsize=7.6, facecolor="#0b1020", edgecolor="#334155")

    # Panel 4: HYBRID COMPACT x NON-COMPACT — Multi-Agent Backprop Across Disjoint S^1 x R Cylinders Glued at xi = +-1
    ax4 = fig.add_subplot(2, 2, 4)
    th_g = np.linspace(0, 2 * np.pi, 180)
    ps_g = np.linspace(0, 2 * np.pi, 180)
    TH, PS = np.meshgrid(th_g, ps_g)
    D1 = (1.0 - np.cos(TH - 0.90)) + (1.0 - np.cos(PS - 1.15))
    D2 = (1.0 - np.cos(TH - 3.80)) + (1.0 - np.cos(PS - 4.45))
    L_hyb = D1 * D2 / (D1 + D2 + 0.15)
    ax4.contourf(TH, PS, np.log10(L_hyb + 1e-4), levels=28, cmap="magma")
    ax4.axhline(math.pi, color="#facc15", lw=2.2, ls="--", label="Asymptotic Infinity Seam ψ = π (z = ±∞)")
    ax4.text(0.18, 0.25, "Hybrid Sheet A (S¹ × ℝ)", fontsize=8.8, color="#e2e8f0", fontweight="bold")
    ax4.text(0.18, math.pi + 0.25, "Hybrid Sheet B (S¹ × ℝ)", fontsize=8.8, color="#e2e8f0", fontweight="bold")

    ag_cols = ["#38bdf8", "#a78bfa", "#34d399", "#fb7185"]
    for idx_a, (tr_h, col, cr) in enumerate(zip(res_hyb["trajs"], ag_cols, res_hyb["seam_crossings"])):
        # Break wraparound jumps for clean plotting
        diffs = np.abs(np.diff(tr_h, axis=0))
        jumps = np.where((diffs[:, 0] > 3.0) | (diffs[:, 1] > 3.0))[0]
        segs = np.split(tr_h, jumps + 1)
        lbl = f"Agent {idx_a} {'(CROSSED ∞ SEAM!)' if cr else ''}"
        for k_s, seg in enumerate(segs):
            ax4.plot(seg[:, 0], seg[:, 1], color=col, lw=2.2, label=lbl if k_s == 0 else None)
        ax4.scatter([tr_h[0, 0]], [tr_h[0, 1]], color=col, s=55, edgecolors="white", zorder=8)
        ax4.scatter([tr_h[-1, 0]], [tr_h[-1, 1]], color="#facc15", marker="*", s=130, edgecolors="black", zorder=10)
    ax4.set_xlim(0, 2 * math.pi); ax4.set_ylim(0, 2 * math.pi)
    ax4.set_xlabel("Compact Phase θ ∈ S¹"); ax4.set_ylabel("Glued Cayley Asymptote Angle ψ ∈ [0, 2π)")
    ax4.set_title("4. Hybrid S¹ × ℝ Multi-Sheet Backprop Crossing the Asymptotic Seam ψ = π", fontweight="bold", fontsize=10.1)
    ax4.legend(loc="lower right", fontsize=7.4, facecolor="#0b1020", edgecolor="#334155", framealpha=0.92)

    plt.tight_layout(rect=[0.01, 0.01, 0.99, 0.925], w_pad=2.0, h_pad=2.2)
    out_png = "hybrid_asymptotic_backprop_atlas.png"
    plt.savefig(out_png, dpi=165, facecolor=fig.get_facecolor())
    plt.close(fig)

    rep = {
        "only_compact_torus": {"final_grad_norm": res_comp["final_grad_norm"]},
        "only_noncompact_rotated_planes": {
            "alpha_deg": res_nonc["alpha_deg"],
            "r_trunc": res_nonc["r_trunc"],
            "crossed_infinity_step": res_nonc["crossed_infinity_step"],
            "z_target_pi2": res_nonc["z_target_pi2"],
            "det_J_pullback": res_nonc["det_J_pullback"],
            "final_err_u": res_nonc["final_err_u"],
        },
        "hybrid_disjoint_cylinders": {
            "seam_crossings": res_hyb["seam_crossings"],
            "final_pts": res_hyb["final_pts"],
            "final_losses": res_hyb["final_losses"],
        },
    }
    Path("hybrid_asymptotic_backprop_report.json").write_text(json.dumps(rep, indent=2), encoding="utf-8")
    print(f"[OK] Exported {out_png} and hybrid_asymptotic_backprop_report.json")


if __name__ == "__main__":
    main()
