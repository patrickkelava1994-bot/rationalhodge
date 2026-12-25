#!/usr/bin/env python3
"""
nested_sigmoidal_spiral_lab.py
==============================
4-Panel Visualizer for the Hybrid Spiral-Compactified & Nested Double-Sigmoid:

  Inner tilted spiral-sigmoid:
      f_1(z) = 1 + 4 / (1 + beta_1 * e^{-lam_1 * z} + gamma_1 * e^{-2 * lam_1 * z})
      with complex loxodromic tilt lam_1 = 1.0 + 0.55i  (tilts poles onto a spiral!)

  Outer non-compact sigmoidal shell wrapped around f_1(z):
      F(z) = f_2(f_1(z)) = 1 + 4 / (1 + beta_2 * e^{-lam_2 * f_1(z)} + gamma_2 * e^{-2 * lam_2 * f_1(z)})

  Every finite vortex pole p_* of the inner sigmoid becomes an ESSENTIAL SINGULARITY
  of F(z), spawning an infinite secondary spiral of poles & zeros (Picard's Great Theorem!).

Panels rendered to `nested_sigmoidal_spiral_atlas.png`:
  1. Inner Tilted Spiral-Sigmoid f_1(z) in the z-plane (tilted vortex pole lattice).
  2. Hybrid Spiral Compactification in the w = e^{-lam_1 * z} plane (logarithmic spiral
     flow + Tate-curve fundamental annulus gluing the spiral ends into a compact torus).
  3. Nested Double-Sigmoid F(z) = f_2(f_1(z)) Macro View (outer sigmoidal plateau
     wrapping around essential-singularity vortex portals).
  4. Deep Zoom into One Essential Singularity p_* of F(z) (infinite nested secondary
     sigmoidal spirals erupting inside the inner pole!).

Usage:
  python3 nested_sigmoidal_spiral_lab.py
"""
import cmath
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import hsv_to_rgb


def sigmoid2(z, beta=1.0, gamma=0.5, lam=1.0 + 0.0j):
    # Clip real part of exponent to avoid overflow far from poles
    arg = -lam * z
    re_c = np.clip(np.real(arg), -40.0, 40.0)
    w = np.exp(re_c + 1j * np.imag(arg))
    denom = 1.0 + beta * w + gamma * w * w
    return 1.0 + 4.0 / np.where(np.abs(denom) < 1e-15, 1e-15, denom)


def domain_color(Z_val, mod_step=1.6):
    hue = (np.angle(Z_val) / (2.0 * np.pi)) % 1.0
    mag = np.log10(np.abs(Z_val) + 1e-12)
    # Smooth shading: dark at zeros, bright at poles, rippled modulus contours
    val = 0.52 + 0.34 * (0.5 + 0.5 * np.sin(2.0 * np.pi * mag / mod_step))
    val = np.clip(val + 0.14 * np.tanh(mag / 2.5), 0.08, 0.98)
    sat = np.clip(0.86 - 0.18 * np.tanh(np.maximum(mag - 2.0, 0.0)), 0.45, 0.92)
    return hsv_to_rgb(np.stack([hue, sat, val], axis=-1))


def inner_poles(beta=1.0, gamma=0.5, lam=1.0 + 0.55j, k_range=(-2, -1, 0, 1, 2)):
    disc = cmath.sqrt(beta * beta - 4.0 * gamma)
    w_roots = [(-beta + disc) / (2.0 * gamma), (-beta - disc) / (2.0 * gamma)]
    poles = []
    for w in w_roots:
        lw = cmath.log(w)
        for k in k_range:
            poles.append(-(lw + 2j * math.pi * k) / lam)
    return poles, w_roots


def main():
    lam1 = 1.0 + 0.55j
    beta1, gamma1 = 1.0, 0.5
    lam2 = 0.65 + 0.35j
    beta2, gamma2 = 1.0, 0.5

    poles1, w_roots1 = inner_poles(beta1, gamma1, lam1, k_range=range(-3, 4))
    # Pick the primary pole closest to origin for the deep zoom
    p_star = min(poles1, key=lambda z: abs(z - (0.5 + 2.5j)))

    plt.rcParams.update({
        "figure.facecolor": "#070b16", "axes.facecolor": "#0f172a", "axes.edgecolor": "#334155",
        "axes.labelcolor": "#e2e8f0", "xtick.color": "#cbd5e1", "ytick.color": "#cbd5e1",
        "text.color": "#f8fafc", "grid.color": "#1e293b",
    })

    fig, axes = plt.subplots(2, 2, figsize=(15.8, 11.4), dpi=165)
    fig.suptitle(
        "Hybrid Spiral-Compactified Sigmoid & Nested Outer Sigmoidal Shell  F(z) = f_2(f_1(z))\n"
        "Inner Tilt lam_1 = 1 + 0.55i (Spiral Lattice -> Tate Annulus)  |  Outer Shell lam_2 = 0.65 + 0.35i (Essential-Singularity Portals)",
        fontsize=11.6, fontweight="bold", y=0.975,
    )

    # =========================================================================
    # PANEL 1: INNER TILTED SPIRAL-SIGMOID f_1(z)
    # =========================================================================
    ax1 = axes[0, 0]
    xr1 = np.linspace(-4.2, 4.2, 420)
    yi1 = np.linspace(-4.2, 5.2, 420)
    XR1, YI1 = np.meshgrid(xr1, yi1)
    Z1 = XR1 + 1j * YI1
    F1 = sigmoid2(Z1, beta1, gamma1, lam1)
    ax1.imshow(domain_color(F1, mod_step=1.4), extent=[xr1[0], xr1[-1], yi1[0], yi1[-1]], origin="lower", aspect="auto")

    # Draw tilted strip period lines (Re(lam1 * z) = const and Im(lam1 * z) = 2pi k)
    t_line = np.linspace(-6, 6, 100)
    for c_re in (-2.0, 0.0, 2.0):
        z_l = (c_re + 1j * t_line) / lam1
        ax1.plot(z_l.real, z_l.imag, color="white", lw=0.75, ls="--", alpha=0.45)

    for idx_p, pp in enumerate(poles1):
        if xr1[0] <= pp.real <= xr1[-1] and yi1[0] <= pp.imag <= yi1[-1]:
            ax1.scatter([pp.real], [pp.imag], marker="X", s=95, color="#f43f5e", edgecolors="white",
                        linewidths=0.9, zorder=7, label="Inner spiral poles p_*" if idx_p == 0 else None)
    ax1.scatter([p_star.real], [p_star.imag], marker="o", s=170, facecolors="none", edgecolors="#facc15",
                linewidths=2.0, zorder=8, label="Target portal p_* (Panel 4 zoom)")

    ax1.set_xlim(xr1[0], xr1[-1]); ax1.set_ylim(yi1[0], yi1[-1])
    ax1.set_xlabel("Re(z)"); ax1.set_ylabel("Im(z)")
    ax1.set_title("1. Inner Tilted Spiral-Sigmoid f_1(z) (Loxodromic Tilt lam_1 = 1 + 0.55i)", fontweight="bold", fontsize=10.3)
    ax1.legend(loc="lower left", fontsize=8.0, facecolor="#0b1020", edgecolor="#334155")

    # =========================================================================
    # PANEL 2: HYBRID SPIRAL COMPACTIFICATION IN w = e^{-lam_1 z} PLANE
    # =========================================================================
    ax2 = axes[0, 1]
    wr = np.linspace(-2.8, 2.8, 420)
    wi = np.linspace(-2.8, 2.8, 420)
    WR, WI = np.meshgrid(wr, wi)
    W_grid = WR + 1j * WI
    denom_w = 1.0 + beta1 * W_grid + gamma1 * W_grid * W_grid
    F1_w = 1.0 + 4.0 / np.where(np.abs(denom_w) < 1e-15, 1e-15, denom_w)
    ax2.imshow(domain_color(F1_w, mod_step=1.4), extent=[wr[0], wr[-1], wi[0], wi[-1]], origin="lower", aspect="auto")

    # Overlay logarithmic spirals w(t) = e^{-lam1 * t} (images of horizontal real lines in z!)
    t_sp = np.linspace(-1.3, 4.0, 500)
    for y_off, col, lbl in [
        (0.0, "#38bdf8", "Real-axis spiral w = exp(-lam_1 x)"),
        (math.pi / abs(lam1), "#facc15", "Phase-shifted spiral"),
    ]:
        w_sp = np.exp(-lam1 * (t_sp + 1j * y_off))
        mask = (np.abs(w_sp.real) <= 2.8) & (np.abs(w_sp.imag) <= 2.8)
        ax2.plot(w_sp.real[mask], w_sp.imag[mask], color=col, lw=1.9, alpha=0.92, label=lbl)

    # Highlight Tate-curve fundamental annulus (r_in = 0.65, r_out = 2.15 -> gluing circles = compact torus!)
    th_c = np.linspace(0, 2 * np.pi, 160)
    ax2.plot(0.65 * np.cos(th_c), 0.65 * np.sin(th_c), color="#34d399", lw=1.6, ls="--", label="Tate spiral annulus (glues to torus!)")
    ax2.plot(2.15 * np.cos(th_c), 2.15 * np.sin(th_c), color="#34d399", lw=1.6, ls="--")

    for idx_w, wr0 in enumerate(w_roots1):
        ax2.scatter([wr0.real], [wr0.imag], marker="X", s=110, color="#f43f5e", edgecolors="white",
                    linewidths=1.0, zorder=8, label="Split vortex poles w_*" if idx_w == 0 else None)

    ax2.set_xlim(-2.8, 2.8); ax2.set_ylim(-2.8, 2.8)
    ax2.set_xlabel("Re(w)"); ax2.set_ylabel("Im(w)")
    ax2.set_title("2. Hybrid Spiral Compactification: w = exp(-lam_1 z) & Tate Annulus", fontweight="bold", fontsize=10.3)
    ax2.legend(loc="lower left", fontsize=7.8, facecolor="#0b1020", edgecolor="#334155")

    # =========================================================================
    # PANEL 3: NESTED DOUBLE-SIGMOID F(z) = f_2(f_1(z)) MACRO VIEW
    # =========================================================================
    ax3 = axes[1, 0]
    F_nest = sigmoid2(F1, beta2, gamma2, lam2)
    ax3.imshow(domain_color(F_nest, mod_step=1.5), extent=[xr1[0], xr1[-1], yi1[0], yi1[-1]], origin="lower", aspect="auto")

    # Highlight the zoom box around p_star
    rad_z = 0.55
    bx = [p_star.real - rad_z, p_star.real + rad_z, p_star.real + rad_z, p_star.real - rad_z, p_star.real - rad_z]
    by = [p_star.imag - rad_z, p_star.imag - rad_z, p_star.imag + rad_z, p_star.imag + rad_z, p_star.imag - rad_z]
    ax3.plot(bx, by, color="#facc15", lw=2.0, label="Panel 4 deep zoom box")
    ax3.scatter([p_star.real], [p_star.imag], marker="*", s=140, color="#facc15", edgecolors="black", zorder=9)

    ax3.set_xlim(xr1[0], xr1[-1]); ax3.set_ylim(yi1[0], yi1[-1])
    ax3.set_xlabel("Re(z)"); ax3.set_ylabel("Im(z)")
    ax3.set_title("3. Nested Outer Sigmoidal Space F(z) = f_2(f_1(z)): Essential-Singularity Portals", fontweight="bold", fontsize=10.3)
    ax3.legend(loc="lower left", fontsize=8.0, facecolor="#0b1020", edgecolor="#334155")

    # =========================================================================
    # PANEL 4: DEEP ZOOM INTO ONE ESSENTIAL SINGULARITY p_* OF F(z)
    # =========================================================================
    ax4 = axes[1, 1]
    xr4 = np.linspace(p_star.real - rad_z, p_star.real + rad_z, 520)
    yi4 = np.linspace(p_star.imag - rad_z, p_star.imag + rad_z, 520)
    XR4, YI4 = np.meshgrid(xr4, yi4)
    Z4 = XR4 + 1j * YI4
    F1_4 = sigmoid2(Z4, beta1, gamma1, lam1)
    F2_4 = sigmoid2(F1_4, beta2, gamma2, lam2)
    ax4.imshow(domain_color(F2_4, mod_step=1.4), extent=[xr4[0], xr4[-1], yi4[0], yi4[-1]], origin="lower", aspect="auto")
    ax4.scatter([p_star.real], [p_star.imag], marker="*", s=180, color="white", edgecolors="black", zorder=9,
                label=f"Essential singularity p* = {p_star.real:+.3f}{p_star.imag:+.3f}i")

    ax4.set_xlabel("Re(z)"); ax4.set_ylabel("Im(z)")
    ax4.set_title("4. Deep Zoom into p_*: Picard's Great Theorem — Infinite Nested Vortex Spirals!", fontweight="bold", fontsize=10.3)
    ax4.legend(loc="lower left", fontsize=8.0, facecolor="#0b1020", edgecolor="#334155")

    plt.tight_layout(rect=[0.01, 0.01, 0.99, 0.925], w_pad=2.0, h_pad=2.2)
    out_png = "nested_sigmoidal_spiral_atlas.png"
    plt.savefig(out_png, dpi=165, facecolor=fig.get_facecolor())
    plt.close(fig)
    print(f"[OK] Rendered 4-panel nested sigmoidal spiral atlas -> {out_png}")
    print(f"     Target essential singularity p_* = {p_star.real:+.6f}{p_star.imag:+.6f}i")


if __name__ == "__main__":
    main()
