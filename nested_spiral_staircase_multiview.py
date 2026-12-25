#!/usr/bin/env python3
"""
nested_spiral_staircase_multiview.py
====================================
Multi-Angle & Compactified 4-Panel Visualizer for the Nested Sigmoidal Spiral
F(z) = f_2(f_1(z)) around its Essential Singularity p_* (companion to
`nested_sigmoidal_spiral_lab.py`):

  1. 3D Spiral Staircase (Oblique Side Angle):
     Lifts the nested vortex necklace around p_* into a helical Riemann-surface
     staircase descending into p_*, aligned directly along the Picard horocycle
     so the secondary vortex beads climb the staircase banister.
  2. Compact Top-Down View (Riemann Sphere / Stereographic Unit Disk C U {oo} -> D^2):
     Looks straight down the throat of the spiral staircase from above:
       - Center xi = 0 is the essential singularity p_*;
       - Outer boundary circle |xi| = 1 is the entire non-compact infinity |z| = oo.
  3. Hybrid Compact Torus Angle (Tate Annulus Glued into T^2 subset R^3):
     Wraps the tilted inner spiral-sigmoid's Tate fundamental annulus directly
     onto a compact 3D torus, showing the loxodromic spiral flow closing smoothly
     around the donut while threading the vortex necklace.
  4. 4D Oblique Hyperplane View (Graph {(z, W(F(z)))} subset C^2 = R^4 -> R^3):
     Projects the 4-real-dimensional graph of the compactified nested sigmoid
     around p_* from a tilted 4D angle into R^3, showing the secondary vortex
     beads rising smoothly into 4D funnels without self-intersection.

Usage:
  python3 nested_spiral_staircase_multiview.py
  python3 nested_spiral_staircase_multiview.py --show
"""
import argparse
import cmath
import math
import numpy as np
import matplotlib
import matplotlib.pyplot as plt
from matplotlib.colors import hsv_to_rgb
from mpl_toolkits.mplot3d import Axes3D  # noqa: F401


def sigmoid2(z, beta=1.0, gamma=0.5, lam=1.0 + 0.0j):
    arg = -lam * z
    re_c = np.clip(np.real(arg), -40.0, 40.0)
    w = np.exp(re_c + 1j * np.imag(arg))
    denom = 1.0 + beta * w + gamma * w * w
    return 1.0 + 4.0 / np.where(np.abs(denom) < 1e-15, 1e-15, denom)


def domain_color(Z_val, mod_step=1.45):
    hue = (np.angle(Z_val) / (2.0 * np.pi)) % 1.0
    mag = np.log10(np.abs(Z_val) + 1e-12)
    val = 0.52 + 0.34 * (0.5 + 0.5 * np.sin(2.0 * np.pi * mag / mod_step))
    val = np.clip(val + 0.14 * np.tanh(mag / 2.5), 0.10, 0.98)
    sat = np.clip(0.86 - 0.18 * np.tanh(np.maximum(mag - 2.0, 0.0)), 0.45, 0.92)
    return hsv_to_rgb(np.stack([hue, sat, val], axis=-1))


def find_target_pole(beta=1.0, gamma=0.5, lam=1.0 + 0.55j):
    disc = cmath.sqrt(beta * beta - 4.0 * gamma)
    w_roots = [(-beta + disc) / (2.0 * gamma), (-beta - disc) / (2.0 * gamma)]
    poles = []
    for w in w_roots:
        lw = cmath.log(w)
        for k in range(-3, 4):
            poles.append(-(lw + 2j * math.pi * k) / lam)
    p_star = min(poles, key=lambda z: abs(z - (0.5 + 2.5j)))
    return p_star, w_roots


def render_multiview(out_png="nested_spiral_staircase_multiview.png", show=False):
    if not show:
        matplotlib.use("Agg")

    lam1, beta1, gamma1 = 1.0 + 0.55j, 1.0, 0.5
    lam2, beta2, gamma2 = 0.65 + 0.35j, 1.0, 0.5
    p_star, w_roots1 = find_target_pole(beta1, gamma1, lam1)

    plt.rcParams.update({
        "figure.facecolor": "#070b16",
        "axes.facecolor": "#0f172a",
        "axes.edgecolor": "#334155",
        "axes.labelcolor": "#e2e8f0",
        "xtick.color": "#cbd5e1",
        "ytick.color": "#cbd5e1",
        "text.color": "#f8fafc",
        "grid.color": "#1e293b",
    })

    fig = plt.figure(figsize=(16.6, 12.0), dpi=165)
    fig.suptitle(
        "Nested Sigmoidal Spiral F(z) = f_2(f_1(z)): Staircase Lift, Compact Top-Down Disk, Tate Torus & 4D Graph Angle\n"
        f"Essential Singularity p_* = {p_star.real:+.3f}{p_star.imag:+.3f}i  |  Inner Tilt lam_1 = 1 + 0.55i  |  Outer Shell lam_2 = 0.65 + 0.35i",
        fontsize=11.4, fontweight="bold", y=0.975,
    )

    # =========================================================================
    # PANEL 1: 3D SPIRAL STAIRCASE (OBLIQUE SIDE ANGLE) AROUND p_*
    # =========================================================================
    ax1 = fig.add_subplot(2, 2, 1, projection="3d")
    ax1.set_facecolor("#0f172a")
    for ax in (ax1.xaxis, ax1.yaxis, ax1.zaxis):
        ax.pane.fill = False
        ax.pane.set_edgecolor("#1e293b")

    # Wide helical Riemann-surface staircase descending 2.25 turns into p_*,
    # capturing the entire glowing Picard necklace along its descending ramp!
    theta_1 = np.linspace(0.0, 4.5 * np.pi, 260)
    rho_off = np.linspace(-0.55, 0.65, 70)
    TH, RO = np.meshgrid(theta_1, rho_off)

    r_base = 0.44 * np.exp(-0.20 * TH)
    R_loc = np.clip(r_base * (1.0 + RO), 0.022, 0.72)
    Z_stair = p_star + R_loc * np.exp(1j * (TH + 2.35))
    F_stair = sigmoid2(sigmoid2(Z_stair, beta1, gamma1, lam1), beta2, gamma2, lam2)
    rgb_stair = domain_color(F_stair, mod_step=1.4)

    X1 = np.real(Z_stair - p_star)
    Y1 = np.imag(Z_stair - p_star)
    H1 = -TH / (2.0 * np.pi)

    ax1.plot_surface(X1, Y1, H1, facecolors=rgb_stair, rstride=1, cstride=1,
                     linewidth=0, antialiased=True, shade=False, alpha=0.95)
    ax1.plot([0.0, 0.0], [0.0, 0.0], [0.18, H1.min() - 0.15], color="#facc15", lw=2.2, ls="--",
             label="Essential singularity axis p_*")
    r_base_1d = 0.44 * np.exp(-0.20 * theta_1)
    z_sp_rel = r_base_1d * np.exp(1j * (theta_1 + 2.35))
    ax1.plot(z_sp_rel.real, z_sp_rel.imag, -theta_1 / (2.0 * np.pi), color="white", lw=1.4, alpha=0.88,
             label="Loxodromic staircase spine")

    ax1.set_xlabel("Re(z - p_*)", labelpad=5)
    ax1.set_ylabel("Im(z - p_*)", labelpad=5)
    ax1.set_zlabel("Winding depth (-θ / 2π)", labelpad=5)
    ax1.set_title("1. 3D Spiral Staircase (Side-Oblique View Descending into p_*)", fontweight="bold", fontsize=10.3, pad=6)
    ax1.view_init(elev=25, azim=-48)
    ax1.legend(loc="upper left", fontsize=7.8, facecolor="#0b1020", edgecolor="#334155")

    # =========================================================================
    # PANEL 2: COMPACT TOP-DOWN VIEW (STEREOGRAPHIC UNIT DISK C U {oo} -> D^2)
    # =========================================================================
    ax2 = fig.add_subplot(2, 2, 2)
    n_pix = 560
    u2 = np.linspace(-1.05, 1.05, n_pix)
    U2, V2 = np.meshgrid(u2, u2)
    XI = U2 + 1j * V2
    rad2 = np.abs(XI)
    inside = rad2 < 0.992

    R_scale = 0.55
    denom_c = np.where(inside, np.maximum(1.0 - rad2**2, 1e-4), 1.0)
    Z2 = p_star + R_scale * XI / denom_c
    F2 = sigmoid2(sigmoid2(Z2, beta1, gamma1, lam1), beta2, gamma2, lam2)
    rgb2 = domain_color(F2, mod_step=1.45)

    bg = np.array([7/255, 11/255, 22/255])
    rgb2 = np.where(inside[..., None], rgb2, bg)

    ax2.imshow(rgb2, extent=[-1.05, 1.05, -1.05, 1.05], origin="lower", aspect="equal")

    # Top-down compact projection of Panel 1's staircase spine
    r_z = np.abs(z_sp_rel)
    r_xi = (-R_scale + np.sqrt(R_scale**2 + 4.0 * r_z**2)) / np.where(r_z < 1e-12, 1e-12, 2.0 * r_z)
    xi_spine = r_xi * np.exp(1j * np.angle(z_sp_rel))
    ax2.plot(xi_spine.real, xi_spine.imag, color="white", lw=1.6, ls="-", alpha=0.9, label="Top-down staircase spine")

    th_c = np.linspace(0, 2 * np.pi, 240)
    ax2.plot(np.cos(th_c), np.sin(th_c), color="#38bdf8", lw=2.2, label="Compact boundary |ξ|=1 (z = ∞)")
    for r_ring in (0.35, 0.70):
        ax2.plot(r_ring * np.cos(th_c), r_ring * np.sin(th_c), color="white", lw=0.6, ls=":", alpha=0.45)
    ax2.scatter([0.0], [0.0], marker="*", s=165, color="#facc15", edgecolors="black", zorder=10,
                label="Center ξ=0 (throat p_*)")

    ax2.set_xlim(-1.08, 1.08); ax2.set_ylim(-1.08, 1.08)
    ax2.set_xlabel("Compact Re(ξ)"); ax2.set_ylabel("Compact Im(ξ)")
    ax2.set_title("2. Compact Top-Down View: Looking Straight Down the Throat (C ∪ {∞} → Disk)", fontweight="bold", fontsize=10.3)
    ax2.legend(loc="lower left", fontsize=7.8, facecolor="#0b1020", edgecolor="#334155", framealpha=0.92)

    # =========================================================================
    # PANEL 3: HYBRID COMPACT TORUS (TATE ANNULUS GLUED INTO T^2 subset R^3)
    # =========================================================================
    ax3 = fig.add_subplot(2, 2, 3, projection="3d")
    ax3.set_facecolor("#0f172a")
    for ax in (ax3.xaxis, ax3.yaxis, ax3.zaxis):
        ax.pane.fill = False
        ax.pane.set_edgecolor("#1e293b")

    n_tu, n_tv = 180, 130
    u_t = np.linspace(0, 2 * np.pi, n_tu)
    v_t = np.linspace(0, 2 * np.pi, n_tv)
    UT, VT = np.meshgrid(u_t, v_t)

    # Shift radial phase slightly so the split vortex necklaces sit proudly across the top crown of the torus!
    r_in, r_out = 0.72, 2.05
    w_mag = r_in * ((r_out / r_in) ** (0.5 * (1.0 - np.cos(UT))))
    W_tor = w_mag * np.exp(1j * (VT + 0.55))
    denom_t = 1.0 + beta1 * W_tor + gamma1 * (W_tor ** 2)
    F1_tor = 1.0 + 4.0 / np.where(np.abs(denom_t) < 1e-15, 1e-15, denom_t)
    F_tor = sigmoid2(F1_tor, beta2, gamma2, lam2)
    rgb_tor = domain_color(F_tor, mod_step=1.45)

    R_maj, r_min = 1.35, 0.60
    XT = (R_maj + r_min * np.cos(VT)) * np.cos(UT)
    YT = (R_maj + r_min * np.cos(VT)) * np.sin(UT)
    ZT = r_min * np.sin(VT)

    ax3.plot_surface(XT, YT, ZT, facecolors=rgb_tor, rstride=1, cstride=1,
                     linewidth=0, antialiased=True, shade=False, alpha=0.96)

    # Closed (2, 3) loxodromic spiral threading smoothly around the compact torus
    s_tw = np.linspace(0, 2 * np.pi, 400)
    u_tw, v_tw = 2.0 * s_tw, 3.0 * s_tw
    r_lift = r_min + 0.035
    ax3.plot((R_maj + r_lift * np.cos(v_tw)) * np.cos(u_tw),
             (R_maj + r_lift * np.cos(v_tw)) * np.sin(u_tw),
             r_lift * np.sin(v_tw),
             color="#38bdf8", lw=2.0, alpha=0.92, label="Closed (2,3) spiral on T^2")

    ax3.set_xlim(-2.0, 2.0); ax3.set_ylim(-2.0, 2.0); ax3.set_zlim(-1.1, 1.1)
    ax3.set_xlabel("X"); ax3.set_ylabel("Y"); ax3.set_zlabel("Z")
    ax3.set_title("3. Hybrid Compactification Angle: Nested Spiral Glued onto Compact Torus T^2", fontweight="bold", fontsize=10.3, pad=6)
    ax3.view_init(elev=36, azim=-44)
    ax3.legend(loc="upper left", fontsize=7.8, facecolor="#0b1020", edgecolor="#334155")

    # =========================================================================
    # PANEL 4: 4D OBLIQUE GRAPH ANGLE — SMOOTH STEREOGRAPHIC LIFT {(z, W(F))} in C^2
    # =========================================================================
    ax4 = fig.add_subplot(2, 2, 4, projection="3d")
    ax4.set_facecolor("#0f172a")
    for ax in (ax4.xaxis, ax4.yaxis, ax4.zaxis):
        ax.pane.fill = False
        ax.pane.set_edgecolor("#1e293b")

    # High-resolution Cartesian grid over the active vortex-necklace neighborhood so funnels are velvety smooth!
    gx = np.linspace(-0.48, 0.25, 190)
    gy = np.linspace(-0.48, 0.22, 190)
    GX, GY = np.meshgrid(gx, gy)
    Z4 = p_star + (GX + 1j * GY)
    F4 = sigmoid2(sigmoid2(Z4, beta1, gamma1, lam1), beta2, gamma2, lam2)

    # Smooth Riemann-sphere output coordinates: W = (F - 3) / (|F - 3| + 3.0) in unit disk
    dF = F4 - 3.0
    W_out = dF / (np.abs(dF) + 3.0)
    u4, v4 = np.real(W_out), np.imag(W_out)

    # Mild 4D oblique rotation mixing Re(z) with Re(W) while keeping surface folds smooth and readable
    phi4, psi4 = math.radians(18.0), math.radians(35.0)
    X_p4 = GX * math.cos(phi4) - 0.14 * u4 * math.sin(phi4)
    Y_p4 = GY
    Z_p4 = v4 * math.cos(psi4) + u4 * math.sin(psi4)

    rgb4 = domain_color(F4, mod_step=1.45)
    ax4.plot_surface(X_p4, Y_p4, Z_p4, facecolors=rgb4, rstride=1, cstride=1,
                     linewidth=0, antialiased=True, shade=False, alpha=0.95)

    ax4.set_xlabel("4D mix: Re(z-p_*) cos18° - Re(W) sin18°", labelpad=6, fontsize=8.0)
    ax4.set_ylabel("Im(z - p_*)", labelpad=5)
    ax4.set_zlabel("4D height: Im(W) cos35° + Re(W) sin35°", labelpad=5, fontsize=8.0)
    ax4.set_title("4. 4D Oblique Hyperplane View of Graph {(z, W(F(z)))} ⊂ C^2 ≅ R^4", fontweight="bold", fontsize=10.3, pad=6)
    ax4.view_init(elev=30, azim=-122)

    plt.tight_layout(rect=[0.01, 0.01, 0.99, 0.925], w_pad=2.0, h_pad=2.2)
    plt.savefig(out_png, dpi=165, facecolor=fig.get_facecolor())
    print(f"[OK] Rendered polished 4-angle spiral staircase & compactified atlas -> {out_png}")
    if show:
        plt.show()
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description="Multi-Angle & Compactified Visualizer for Nested Sigmoidal Spiral")
    parser.add_argument("--out", default="nested_spiral_staircase_multiview.png")
    parser.add_argument("--show", action="store_true", help="Open interactive Matplotlib window")
    args = parser.parse_args()
    render_multiview(args.out, args.show)


if __name__ == "__main__":
    main()
