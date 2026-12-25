#!/usr/bin/env python3
"""
poncelet_humbert_surface_visualizer.py
======================================
4-Panel Geometric & Complex-Analytic Visualizer for the Non-Cyclic Q(sqrt(5))-RM
Poncelet-Humbert Genus-2-Fibered Surface X_PH (`hodge99.lean`):

  1. Universal Rational Parametrization of Humbert Surface H_5 in (T, k):
       u_t(T, k) = (k+1)^2 (2T+k-1) / ((2T+k+1)(4T+k^2-1))
       a_1 = (T+1) u_t,  a_2 = ...,  a_3 = ...
  2. Clean Rational Slice k = 3, T = s (Genus-2 Fibration X_PH over P^1_s):
       X_PH : y^2 = x (x - 1) (x - a_1(s)) (x - a_2(s)) (x - a_3(s))
       a_1(s) = 4(s+1)^2/(s+2)^2,
       a_2(s) = 2(s+1)(3s+4)/(s+2)^3,
       a_3(s) = -2(s+1)(s^2-2)/(s+2)^2,
       Discriminant Delta_10(s) = 2^14 s^14 (s+1)^18 (2s+3)^4 (3s+4)^4 (s^2-2)^4 / (s+2)^42.

Panels rendered to `poncelet_humbert_surface_atlas.png` (and interactive window with `--show`):
  1. 2D Projective/Affine Poncelet Pentagon Engine at s = 2 (T = 2, k = 3):
     Base parabola Z = Y^2, 5 tangent lines at {0, 1, 9/4, 15/16, -3/4}, all 5 pentagon
     vertices, and the inscribed second parabola Q_tan (tangent to line at infinity X = 0)
     whose dual tangents generate the explicit non-cyclic Q(sqrt(5))-RM correspondence!
  2. Real 3D Slice X_PH(R) subset R^3 over s in [1.45, 3.0] with all 5 branch curves
     {0, 1, a_1(s), a_2(s), a_3(s)} overlaid in color (showing two real ovals = genus 2!).
  3. Complex Base P^1_s: Domain coloring of the quintic discriminant Delta_10(s) showing
     every singular fiber where branch points collide (s = 0, -1, -3/2, -4/3, +-sqrt(2), -2).
  4. 4D-to-3D Genus-2 Double-Donut Fiber Morphing along the real path from s = 2.5 toward
     the collision wall s = sqrt(2) (where a_3(s) -> 0 and a_2(s) -> 1 simultaneously!),
     watching the genus-2 double-torus pinch its vanishing handles!

Usage:
  python3 poncelet_humbert_surface_visualizer.py
  python3 poncelet_humbert_surface_visualizer.py --show
"""
import argparse
import math
import numpy as np
import matplotlib
import matplotlib.pyplot as plt
from matplotlib.colors import hsv_to_rgb
from mpl_toolkits.mplot3d import Axes3D  # noqa: F401


def xph_roots(s):
    """Exact branch points a_1(s), a_2(s), a_3(s), u_t(s) on the k = 3, T = s slice."""
    sp1 = s + 1.0
    sp2 = s + 2.0
    u_t = 4.0 * sp1 / (sp2**2)
    a1 = 4.0 * (sp1**2) / (sp2**2)
    a2 = 2.0 * sp1 * (3.0 * s + 4.0) / (sp2**3)
    a3 = -2.0 * sp1 * (s**2 - 2.0) / (sp2**2)
    return a1, a2, a3, u_t


def xph_disc(s):
    """Exact quintic discriminant Delta_10(s) on the k = 3, T = s slice."""
    num = 16384.0 * (s**14) * ((s + 1.0)**18) * ((2.0 * s + 3.0)**4) * ((3.0 * s + 4.0)**4) * ((s**2 - 2.0)**4)
    den = (s + 2.0)**42
    return num / np.where(np.abs(den) < 1e-30, 1e-30, den)


def build_genus2_mesh(pinch_a=0.0, pinch_b=0.0, center_x=0.0, scale=0.68, n_u=46, n_v=28):
    """Construct a smooth 3D genus-2 double-torus (two coupled handles) with adjustable pinch."""
    # Two tori centered at y = -d_sep and y = +d_sep, smoothly fused along a bridge
    u = np.linspace(0, 2 * np.pi, n_u)
    v = np.linspace(0, 2 * np.pi, n_v)
    U, V = np.meshgrid(u, v)

    meshes = []
    for side, p_val in [(-1.0, pinch_a), (+1.0, pinch_b)]:
        R = 0.56 * scale
        r0 = 0.23 * scale
        # Pinch the outer waist (at cos(U) == side) as p_val -> 1!
        outer_w = 0.5 * (1.0 + side * np.sin(U))
        pinch_fac = 1.0 - 0.88 * np.clip(p_val, 0.0, 0.96) * outer_w
        r_loc = r0 * pinch_fac
        Y_c = side * (0.50 * scale)
        X = center_x + (R + r_loc * np.cos(V)) * np.cos(U) * 0.42
        Y = Y_c + (R + r_loc * np.cos(V)) * np.sin(U)
        Z = r_loc * np.sin(V)
        meshes.append((X, Y, Z))
    return meshes


def render_poncelet_atlas(out_png="poncelet_humbert_surface_atlas.png", show=False):
    if not show:
        matplotlib.use("Agg")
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

    fig = plt.figure(figsize=(16.8, 11.8), dpi=165)
    fig.suptitle(
        "Non-Cyclic Q(sqrt(5))-RM Poncelet-Humbert Genus-2 Surface X_PH  (hodge99.lean)\n"
        "y^2 = x(x - 1)(x - a_1(s))(x - a_2(s))(x - a_3(s))  |  k = 3, T = s on Rational Humbert H_5  |  "
        "Verified RM at s = 2: Delta_RM(p) in {0, 80 = 5*4^2} (p = 11, 13, 17, 19, 23, 29, 31)",
        fontsize=10.8, fontweight="bold", y=0.975, color="#f8fafc",
    )

    # =========================================================================
    # PANEL 1: 2D PONCELET PENTAGON + DUAL PARABOLAS AT s = 2 (T = 2, k = 3)
    # =========================================================================
    ax1 = fig.add_subplot(2, 2, 1)
    a1_0, a2_0, a3_0, ut_0 = xph_roots(2.0)  # 9/4, 15/16, -3/4, 3/4
    ts = [0.0, 1.0, a1_0, a2_0, a3_0]
    t_names = ["0", "1", "a1=9/4", "a2=15/16", "a3=-3/4"]

    # Base parabola Z = Y^2
    Y_p = np.linspace(-1.6, 2.75, 400)
    ax1.plot(Y_p, Y_p**2, color="#38bdf8", lw=2.6, label=r"Base parabola $C_0:\ Z = Y^2$", zorder=4)

    # 5 tangent lines Z = 2*t*Y - t^2 in cyclic pentagon order
    line_cols = ["#94a3b8", "#a78bfa", "#fbbf24", "#34d399", "#fb7185"]
    for t_val, col, nm in zip(ts, line_cols, t_names):
        ax1.plot(Y_p, 2.0 * t_val * Y_p - t_val**2, color=col, lw=1.25, alpha=0.82, ls="--")
        ax1.scatter([t_val], [t_val**2], color=col, s=42, edgecolors="#020617", zorder=6)

    # Exact 5 pentagon vertices q(t_i, t_{i+1}) = ((t_i + t_{i+1})/2, t_i * t_{i+1})
    verts = [((ts[i] + ts[(i + 1) % 5]) / 2.0, ts[i] * ts[(i + 1) % 5]) for i in range(5)]
    vx = [v[0] for v in verts] + [verts[0][0]]
    vy = [v[1] for v in verts] + [verts[0][1]]
    ax1.plot(vx, vy, color="#facc15", lw=2.1, alpha=0.9, label="Poncelet Tangent Pentagon", zorder=5)
    ax1.scatter(vx[:-1], vy[:-1], color="#facc15", marker="*", s=165, edgecolors="#020617", linewidths=0.9, zorder=8)

    # Exact inscribed Poncelet parabola Q_tan(Y, Z) = 0:
    #   Y(w) = 3/2 + (4/3)*w - (32/9)*w^2,  Z(w) = (3/2)*Y(w) - w
    w_arr = np.linspace(-1.15, 1.35, 500)
    Yq = 1.5 + (4.0 / 3.0) * w_arr - (32.0 / 9.0) * (w_arr**2)
    Zq = 1.5 * Yq - w_arr
    ax1.plot(Yq, Zq, color="#f43f5e", lw=2.6, label=r"Inscribed Poncelet parabola $Q_{\tan}$ (slope $2u_t=\frac{3}{2}$)", zorder=7)

    # Label vertices cleanly
    offsets = [(0.08, -0.35), (0.06, -0.38), (0.06, 0.22), (-0.42, 0.22), (-0.52, -0.32)]
    v_lbls = ["q(0,1)", "q(1,a1)", "q(a1,a2)", "q(a2,a3)", "q(a3,0)"]
    for (xv, yv), (dx, dy), lb in zip(verts, offsets, v_lbls):
        ax1.text(xv + dx, yv + dy, lb, fontsize=8.3, color="#fef08a", fontweight="bold")

    ax1.set_xlim(-1.45, 2.55)
    ax1.set_ylim(-2.15, 4.35)
    ax1.grid(True, alpha=0.35)
    ax1.set_xlabel("Affine coordinate Y")
    ax1.set_ylabel("Affine coordinate Z")
    ax1.set_title("1. Poncelet Pentagon Engine (s = 2): Dual Parabolas", fontweight="bold", fontsize=10.5)
    ax1.legend(loc="upper left", fontsize=8.2, facecolor="#0b1020", edgecolor="#334155")

    # =========================================================================
    # PANEL 2: REAL 3D SLICE X_PH(R) subset R^3 (GENUS-2 SHEETS + 5 BRANCH CURVES)
    # =========================================================================
    ax2 = fig.add_subplot(2, 2, 2, projection="3d")
    ax2.set_facecolor("#0f172a")
    for axis in (ax2.xaxis, ax2.yaxis, ax2.zaxis):
        axis.pane.fill = False
        axis.pane.set_edgecolor("#1e293b")

    s_vals = np.linspace(1.42, 2.85, 130)
    x_vals = np.linspace(-2.1, 3.15, 190)
    S_m, X_m = np.meshgrid(s_vals, x_vals)
    A1_m, A2_m, A3_m, _ = xph_roots(S_m)
    F5 = X_m * (X_m - 1.0) * (X_m - A1_m) * (X_m - A2_m) * (X_m - A3_m)
    Y_pos = np.where(F5 >= 0, np.arcsinh(np.sqrt(np.maximum(F5, 0.0)) / 1.6), np.nan)
    Y_neg = -Y_pos

    ax2.plot_surface(S_m, X_m, Y_pos, cmap="viridis", alpha=0.62, linewidth=0, rstride=2, cstride=2, antialiased=True)
    ax2.plot_surface(S_m, X_m, Y_neg, cmap="magma", alpha=0.48, linewidth=0, rstride=2, cstride=2, antialiased=True)

    # Overlay the 5 Weierstrass branch sections {0, 1, a1(s), a2(s), a3(s)} at Y = 0!
    a1_r, a2_r, a3_r, _ = xph_roots(s_vals)
    z0 = np.zeros_like(s_vals)
    ax2.plot(s_vals, z0, z0, color="#f8fafc", lw=2.1, label="x = 0")
    ax2.plot(s_vals, np.ones_like(s_vals), z0, color="#a78bfa", lw=2.1, label="x = 1")
    ax2.plot(s_vals, a1_r, z0, color="#fbbf24", lw=2.3, label="a_1(s)")
    ax2.plot(s_vals, a2_r, z0, color="#34d399", lw=2.3, label="a_2(s)")
    ax2.plot(s_vals, a3_r, z0, color="#fb7185", lw=2.3, label="a_3(s)")

    # Highlight the certified s = 2 fiber C_{2,3}
    x_f2 = np.linspace(-2.1, 3.15, 500)
    f5_2 = x_f2 * (x_f2 - 1.0) * (x_f2 - a1_0) * (x_f2 - a2_0) * (x_f2 - a3_0)
    y_f2 = np.where(f5_2 >= 0, np.arcsinh(np.sqrt(np.maximum(f5_2, 0.0)) / 1.6), np.nan)
    ax2.plot(np.full_like(x_f2, 2.0), x_f2, y_f2, color="#38bdf8", lw=2.6, label="Certified Fiber s=2 (C_{2,3})")
    ax2.plot(np.full_like(x_f2, 2.0), x_f2, -y_f2, color="#38bdf8", lw=2.6)

    ax2.set_xlabel("Base s (R)", labelpad=6)
    ax2.set_ylabel("Fiber coord x", labelpad=6)
    ax2.set_zlabel("asinh(y / 1.6)", labelpad=6)
    ax2.set_title("2. Real 3D Slice X_PH(R) & 5 Branch Curves", fontweight="bold", fontsize=10.5, pad=8)
    ax2.view_init(elev=25, azim=-58)
    ax2.legend(loc="upper left", fontsize=7.8, ncol=2, facecolor="#0b1020", edgecolor="#334155")

    # =========================================================================
    # PANEL 3: COMPLEX BASE P^1_s — IGUSA DISCRIMINANT DELTA_10(s) PHASE PORTRAIT
    # =========================================================================
    ax3 = fig.add_subplot(2, 2, 3)
    re_s = np.linspace(-2.55, 2.85, 460)
    im_s = np.linspace(-1.75, 1.75, 340)
    SR, SI = np.meshgrid(re_s, im_s)
    S_c = SR + 1j * SI
    D_val = xph_disc(S_c)

    hue = (np.angle(D_val) / (2.0 * np.pi)) % 1.0
    log_m = np.log10(np.abs(D_val) + 1e-24)
    val = 0.50 + 0.36 * (0.5 + 0.5 * np.sin(2.0 * np.pi * (log_m / 4.5)))
    sat = 0.80 * np.ones_like(hue)
    rgb = hsv_to_rgb(np.stack([hue, sat, val], axis=-1))

    ax3.imshow(rgb, extent=[re_s[0], re_s[-1], im_s[0], im_s[-1]], origin="lower", aspect="auto")
    ax3.axhline(0.0, color="white", lw=0.85, ls="--", alpha=0.65)

    # Mark all singular fibers in C!
    sing_pts = [
        (-2.0,        "*", "#f43f5e", 190, "s=-2 (pole deg 42)"),
        (-1.0,        "D", "#facc15", 95,  "s=-1 (ord 18, 4-root collision)"),
        (0.0,         "s", "#38bdf8", 85,  "s=0  (ord 14, a1=a2=a3=1)"),
        (-1.5,        "^", "#a3e635", 85,  "s=-3/2, -4/3 (ord 4)"),
        (-4.0 / 3.0,  "^", "#a3e635", 85,  None),
        (-math.sqrt(2), "o", "#fb923c", 85, "s=+-sqrt(2) (ord 4, double pinch!)"),
        ( math.sqrt(2), "o", "#fb923c", 85, None),
    ]
    for sx, mk, col, sz, lbl in sing_pts:
        ax3.scatter([sx], [0.0], marker=mk, color=col, s=sz, edgecolors="#020617", linewidths=1.1, label=lbl, zorder=7)

    # Mark Panel 4 pinching path from s = 2.5 down to s = sqrt(2)!
    path_s = [2.50, 2.00, 1.62, 1.43]
    ax3.plot(path_s, [0.0] * len(path_s), color="#38bdf8", lw=2.8, zorder=6, label="Panel 4 pinching path (s: 2.5 -> sqrt(2))")
    ax3.scatter(path_s, [0.0] * len(path_s), color="#e0f2fe", s=38, edgecolors="#020617", zorder=8)

    ax3.set_xlabel("Re(s)")
    ax3.set_ylabel("Im(s)")
    ax3.set_title(r"3. Complex Base $\mathbb{P}^1_s$: Discriminant $\Delta_{10}(s)$ Portrait", fontweight="bold", fontsize=10.5)
    ax3.legend(loc="lower right", fontsize=7.8, facecolor="#0b1020", edgecolor="#334155", framealpha=0.92)

    # =========================================================================
    # PANEL 4: 4D-TO-3D GENUS-2 DOUBLE-DONUT FIBERS PINCHING AT s -> sqrt(2)
    # =========================================================================
    ax4 = fig.add_subplot(2, 2, 4, projection="3d")
    ax4.set_facecolor("#0f172a")
    for axis in (ax4.xaxis, ax4.yaxis, ax4.zaxis):
        axis.pane.fill = False
        axis.pane.set_edgecolor("#1e293b")

    # At s -> sqrt(2): BOTH a_3(s) -> 0 AND a_2(s) -> 1 simultaneously!!
    # Measure exact normalized gap for BOTH vanishing cycles!
    xs_pos = [0.0, 2.15, 4.30, 6.45]
    cmaps_p = ["cool", "winter", "plasma", "autumn"]
    for idx, (sv, xp, cm) in enumerate(zip(path_s, xs_pos, cmaps_p)):
        a1v, a2v, a3v, _ = xph_roots(sv)
        gap_a = abs(a3v - 0.0)        # vanishes at s = sqrt(2)!
        gap_b = abs(a2v - 1.0)        # vanishes at s = sqrt(2)!
        p_a = math.exp(-gap_a * 2.1)
        p_b = math.exp(-gap_b * 12.0)
        for Xm, Ym, Zm in build_genus2_mesh(pinch_a=p_a, pinch_b=p_b, center_x=xp, scale=0.82):
            ax4.plot_surface(Xm, Ym, Zm, cmap=cm, alpha=0.76, linewidth=0.10, edgecolor="#0f172a", antialiased=True)
        lbl = f"s={sv:.2f}\n|a3|={gap_a:.2f}\n|a2-1|={gap_b:.2f}" if idx < 3 else f"s→√2≈1.41\nDOUBLE PINCH!\n(a3→0, a2→1)"
        ax4.text(xp, 0.0, -0.78, lbl, ha="center", va="top", fontsize=7.4, color="#e2e8f0")

    ax4.plot([xs_pos[0], xs_pos[-1]], [0.0, 0.0], [-0.52, -0.52], color="#38bdf8", lw=2.2)
    ax4.set_xlim(-0.85, 7.30)
    ax4.set_ylim(-1.15, 1.15)
    ax4.set_zlim(-1.05, 0.72)
    ax4.set_xticks([]); ax4.set_yticks([]); ax4.set_zticks([])
    ax4.set_title("4. Genus-2 Double-Donut Pinching Both Handles (s -> sqrt(2))", fontweight="bold", fontsize=10.5, pad=8)
    ax4.view_init(elev=19, azim=-82)

    plt.tight_layout(rect=[0.01, 0.01, 0.99, 0.925], w_pad=2.4, h_pad=2.2)
    plt.savefig(out_png, dpi=165, facecolor=fig.get_facecolor())
    print(f"[OK] Rendered 4-panel Poncelet-Humbert visualization -> {out_png}")
    if show:
        plt.show()
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description="Visualize the Non-Cyclic Q(sqrt(5))-RM Poncelet-Humbert Surface X_PH")
    parser.add_argument("--out", default="poncelet_humbert_surface_atlas.png")
    parser.add_argument("--show", action="store_true", help="Open interactive Matplotlib window")
    args = parser.parse_args()
    render_poncelet_atlas(args.out, args.show)


if __name__ == "__main__":
    main()
