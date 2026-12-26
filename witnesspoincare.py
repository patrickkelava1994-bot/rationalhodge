#!/usr/bin/env python3
"""
poincare_hodge_transfinite_visualizer.py
========================================
Renders BOTH:
  1. `poincare_hodge_transfinite_visualizer.png` (4-panel 3D + 2D Ricci-Flow <-> Hodge atlas)
  2. `punctured_cigar_ricci_flow.gif` (28-frame animated 3D rotating 3-punctured sphere + live 2D Ricci flow)
"""
import io
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.gridspec as gridspec
from mpl_toolkits.mplot3d import Axes3D  # noqa: F401
from matplotlib import cm
from PIL import Image


def build_punctured_sphere_with_3_cigar_tubes(n_theta=96, n_phi=144):
    th = np.linspace(0.02, np.pi - 0.02, n_theta)
    ph = np.linspace(0.0, 2.0 * np.pi, n_phi)
    TH, PH = np.meshgrid(th, ph)
    X0, Y0, Z0 = np.sin(TH) * np.cos(PH), np.sin(TH) * np.sin(PH), np.cos(TH)
    puncts = [
        np.array([math.cos(math.radians(150)), math.sin(math.radians(150)), 0.0]),
        np.array([math.cos(math.radians(30)),  math.sin(math.radians(30)),  0.0]),
        np.array([math.cos(math.radians(270)), math.sin(math.radians(270)), 0.0]),
    ]
    X, Y, Z = X0.copy(), Y0.copy(), Z0.copy()
    curv_field = np.zeros_like(X0)
    for pk in puncts:
        dot = np.clip(X0 * pk[0] + Y0 * pk[1] + Z0 * pk[2], -1.0, 1.0)
        ang = np.arccos(dot)
        horn = 1.65 * np.exp(-((ang / 0.36) ** 1.6))
        pinch = 1.0 - 0.54 * np.exp(-((ang / 0.44) ** 2.0))
        px_perp, py_perp, pz_perp = X0 - dot * pk[0], Y0 - dot * pk[1], Z0 - dot * pk[2]
        w_p = np.exp(-((ang / 0.55) ** 2))
        X += horn * pk[0] - (1.0 - pinch) * px_perp * w_p
        Y += horn * pk[1] - (1.0 - pinch) * py_perp * w_p
        Z += horn * pk[2] - (1.0 - pinch) * pz_perp * w_p
        curv_field += 4.0 / (1.0 + np.exp(2.0 * 2.6 * (ang - 0.38)))
    c_norm = 0.24 + 0.74 * (curv_field - curv_field.min()) / max(curv_field.max() - curv_field.min(), 1e-9)
    return X, Y, Z, c_norm, puncts


def style_3d_dark(ax):
    ax.set_facecolor("#070c19")
    for axis in (ax.xaxis, ax.yaxis, ax.zaxis):
        axis.pane.fill = False
        axis.pane.set_edgecolor("#1e293b")
        axis._axinfo["grid"]["color"] = "#1e293b"
        axis._axinfo["grid"]["linewidth"] = 0.5


def main():
    plt.rcParams.update({
        "figure.facecolor": "#050811", "axes.facecolor": "#0b1222", "axes.edgecolor": "#334155",
        "axes.labelcolor": "#e2e8f0", "xtick.color": "#cbd5e1", "ytick.color": "#cbd5e1",
        "text.color": "#f8fafc", "grid.color": "#1e293b", "grid.alpha": 0.50,
        "mathtext.fontset": "dejavusans",
    })
    X3, Y3, Z3, C3, puncts = build_punctured_sphere_with_3_cigar_tubes()
    t_lp = np.linspace(0, 2 * np.pi, 120)
    p1, p2, p3 = puncts
    e2 = np.array([0.0, 0.0, 1.0])
    L1 = 1.46 * p1[:, None] + 0.58 * (np.array([-p1[1], p1[0], 0.0])[:, None] * np.cos(t_lp) + e2[:, None] * np.sin(t_lp))
    L2 = 1.46 * p2[:, None] + 0.58 * (np.array([-p2[1], p2[0], 0.0])[:, None] * np.cos(t_lp) + e2[:, None] * np.sin(t_lp))
    L3 = 1.46 * p3[:, None] + 0.58 * (np.array([-p3[1], p3[0], 0.0])[:, None] * np.cos(t_lp) + e2[:, None] * np.sin(t_lp))

    fig = plt.figure(figsize=(17.2, 11.2), dpi=170)
    gs = gridspec.GridSpec(2, 2, figure=fig, wspace=0.22, hspace=0.28, left=0.05, right=0.96, top=0.89, bottom=0.06)
    fig.suptitle(
        "Poincare / Ricci-Flow <-> Hodge Transfinite Visualizer (hodge117 | hodge226-236 | Cao-Zhu)\n"
        "3-Punctured Wall #3 Pair-of-Pants with Transfinite Cigar Tubes (chi = -1)  |  Exact Cigar = Sigmoid Gauge  |  3D Hamilton-Ivey Pinching  |  All-Prime Law",
        fontsize=11.6, fontweight="bold", y=0.965,
    )

    ax1 = fig.add_subplot(gs[0, 0], projection="3d")
    ax1.set_facecolor("#070c19")
    ax1.plot_surface(X3, Y3, Z3, facecolors=cm.plasma(C3), rstride=1, cstride=1, linewidth=0.0, antialiased=True, shade=True, alpha=0.95)
    ax1.plot_wireframe(X3, Y3, Z3, rstride=9, cstride=12, color="#94a3b8", lw=0.32, alpha=0.28)
    ax1.plot(L1[0], L1[1], L1[2], color="#38bdf8", lw=2.6, label=r"$\gamma_1 \in \pi_1 \cong F_2$ (IV monodromy)")
    ax1.plot(L2[0], L2[1], L2[2], color="#facc15", lw=2.6, label=r"$\gamma_2 \in \pi_1 \cong F_2$ ($I_1$ cusp loop)")
    ax1.plot(L3[0], L3[1], L3[2], color="#fb7185", lw=2.6, label=r"$\gamma_\infty = (\gamma_1 \gamma_2)^{-1}$ ($I_1^*$ at $\infty$)")
    ax1.view_init(elev=30, azim=-46); ax1.set_xlim(-2.3, 2.3); ax1.set_ylim(-2.3, 2.3); ax1.set_zlim(-1.35, 1.35); ax1.set_axis_off()
    ax1.set_title(r"1. 3-Punctured Sphere + Transfinite Cigar Tubes ($\chi = 2 - 3 = -1$, $\pi_1 \cong F_2$)", fontweight="bold", fontsize=9.8, pad=4)
    ax1.legend(loc="lower left", fontsize=7.5, facecolor="#050811", edgecolor="#334155")

    ax2 = fig.add_subplot(gs[0, 1], projection="3d")
    style_3d_dark(ax2)
    r_grid = np.linspace(0.0, 5.2, 120)
    dz_dr = np.sqrt(np.maximum(0.0, (r_grid**2 * (r_grid**2 + 2.0)) / ((1.0 + r_grid**2) ** 3)))
    z_cig = np.concatenate([[0.0], np.cumsum(0.5 * (dz_dr[:-1] + dz_dr[1:]) * np.diff(r_grid))])
    rho_cig = r_grid / np.sqrt(1.0 + r_grid**2)
    ang_c = np.linspace(0, 2 * np.pi, 90)
    RR_g, AA_g = np.meshgrid(rho_cig, ang_c)
    ZZ_g, _ = np.meshgrid(z_cig, ang_c)
    CC_g, _ = np.meshgrid(0.22 + 0.76 * (1.0 / (1.0 + r_grid**2)), ang_c)
    ax2.plot_surface(ZZ_g, RR_g * np.cos(AA_g), RR_g * np.sin(AA_g), facecolors=cm.plasma(CC_g), rstride=1, cstride=1, linewidth=0.0, antialiased=True, alpha=0.92)
    ax2.plot_wireframe(ZZ_g, RR_g * np.cos(AA_g), RR_g * np.sin(AA_g), rstride=12, cstride=15, color="#e2e8f0", lw=0.30, alpha=0.25)
    ax2.plot(z_cig, rho_cig, np.zeros_like(z_cig), color="#22d3ee", lw=2.8, label=r"$\rho(u) = \sqrt{(f_1(2u)-1)/4} \to 1$")
    ax2.scatter([0.0], [0.0], [0.0], color="#facc15", s=100, edgecolors="white", zorder=12, label=r"Tip $R_{\max} = 4$ ($f_1 = 1$)")
    ax2.view_init(elev=20, azim=-54); ax2.set_xlim(-0.1, 4.6); ax2.set_ylim(-1.25, 1.25); ax2.set_zlim(-1.25, 1.25)
    ax2.set_title(r"2. Hamilton Cigar Soliton = hodge117 Sigmoid Gauge (hodge236 Thm 1)", fontweight="bold", fontsize=9.8, pad=4)
    ax2.legend(loc="upper right", fontsize=7.5, facecolor="#050811", edgecolor="#334155")

    ax3 = fig.add_subplot(gs[1, 0])
    neg_nu = np.linspace(0.05, 30.0, 400)
    hi_bound = neg_nu * (np.log(neg_nu) - 3.0)
    ax3.fill_between(-neg_nu, -35.0, hi_bound, color="#f43f5e", alpha=0.20, label=r"Forbidden by Hamilton-Ivey ($R < (-\nu)(\ln(-\nu)-3)$)")
    ax3.plot(-neg_nu, hi_bound, color="#f43f5e", lw=2.2, ls="--", label=r"Hamilton-Ivey Boundary $R = (-\nu)(\ln(-\nu)-3)$")
    ax3.axvline(0.0, color="#34d399", lw=1.6, ls=":", label=r"Nonnegative Curvature Cone ($\nu \geq 0$)")
    for L0, M0, N0, col, lbl in [
        (2.2, 1.1, -0.8, "#38bdf8", "Neck/Cap Flow (2.2, 1.1, -0.8)"),
        (1.4, -0.2, -0.9, "#facc15", "Mixed Sign (1.4, -0.2, -0.9)"),
        (0.8, -0.5, -0.95, "#c084fc", "Deep Negative (0.8, -0.5, -0.95)"),
        (2.5, 2.0, 0.4, "#34d399", "Positive Curvature (2.5, 2.0, 0.4)"),
    ]:
        L, M, N = L0, M0, N0
        nus, Rs = [N], [L + M + N]
        for _ in range(360):
            L, M, N = L + 0.0025 * (L*L + M*N), M + 0.0025 * (M*M + L*N), N + 0.0025 * (N*N + L*M)
            if L + M + N > 45.0 or abs(N) > 28.0: break
            nus.append(N); Rs.append(L + M + N)
        ax3.plot(nus, Rs, color=col, lw=2.2, label=lbl)
    ax3.set_xlim(-22, 12); ax3.set_ylim(-10, 42); ax3.grid(True)
    ax3.set_xlabel(r"Least Curvature Eigenvalue $\nu$"); ax3.set_ylabel(r"Scalar Curvature $R = \lambda + \mu + \nu$")
    ax3.set_title(r"3. 3D Ricci-Flow ODE & Hamilton-Ivey Pinching Cone (hodge236 Thm 2)", fontweight="bold", fontsize=9.8)
    ax3.legend(loc="upper left", fontsize=7.0, facecolor="#050811", edgecolor="#334155")

    ax4 = fig.add_subplot(gs[1, 1])
    u_ax = np.linspace(-3.2, 3.2, 350)
    g_u = 1.0 / (1.0 + np.exp(-2.0 * u_ax))
    R_u = 4.0 / (1.0 + np.exp(2.0 * u_ax))
    q_u = 2.0 * np.exp(-2.0 * u_ax) / (1.0 + np.exp(-2.0 * u_ax)) ** 2
    ax4.plot(u_ax, g_u, color="#38bdf8", lw=2.3, label=r"Cigar Metric $g_{\mathrm{cigar}}(u) = \frac{f_1(2u)-1}{4}$")
    ax4.plot(u_ax, R_u / 4.0, color="#f43f5e", lw=2.3, label=r"Normalized Curvature $R_{\mathrm{cigar}}(u)/4 = \frac{5 - f_1(2u)}{4}$")
    ax4.plot(u_ax, q_u, color="#facc15", lw=2.2, ls="--", label=r"Metric Derivative $g'(u) = q_{\mathrm{KdV}}(2u)$ (hodge117)")
    ax4.plot(u_ax, (R_u + 4.0 * g_u) / 4.0, color="#34d399", lw=1.8, ls=":", label=r"Soliton Conservation $(R + |\nabla F|^2)/4 \equiv 1$")
    ax4.set_xlim(-3.2, 3.2); ax4.set_ylim(-0.05, 1.25); ax4.grid(True)
    ax4.set_xlabel(r"Conformal Log-Polar Coordinate $u = \ln r$ (hodge45 $\leftrightarrow$ Cao-Zhu)")
    ax4.set_title(r"4. Exact Isomorphism: Hamilton Cigar $\equiv$ hodge117 Sigmoid + KdV", fontweight="bold", fontsize=9.8)
    ax4.legend(loc="upper right", fontsize=7.0, facecolor="#050811", edgecolor="#334155")

    plt.savefig("poincare_hodge_transfinite_visualizer.png", dpi=170, facecolor=fig.get_facecolor())
    plt.close(fig)
    print("[OK] Saved poincare_hodge_transfinite_visualizer.png")

    frames = []
    for fi in range(28):
        frac = fi / 28.0
        az, t_rf = -46.0 + 360.0 * frac, -1.2 + 2.4 * frac
        fa = plt.figure(figsize=(10.4, 5.2), dpi=100)
        gsa = gridspec.GridSpec(1, 2, figure=fa, width_ratios=[1.15, 1.0], wspace=0.18, left=0.02, right=0.97, top=0.86, bottom=0.11)
        fa.suptitle(f"3-Punctured Wall #3 Sphere (3 Cigar Tubes, $\\chi=-1$)  |  2D Ricci Flow Cigar Wave $t={t_rf:+.2f}$ (hodge236)",
                    fontsize=9.8, fontweight="bold", color="#38bdf8", y=0.955)
        axL = fa.add_subplot(gsa[0, 0], projection="3d")
        axL.set_facecolor("#070c19")
        axL.plot_surface(X3, Y3, Z3, facecolors=cm.plasma(C3), rstride=2, cstride=2, linewidth=0.0, antialiased=True, alpha=0.95)
        axL.plot_wireframe(X3, Y3, Z3, rstride=12, cstride=16, color="#94a3b8", lw=0.30, alpha=0.25)
        for Lc, col in [(L1, "#38bdf8"), (L2, "#facc15"), (L3, "#fb7185")]:
            axL.plot(Lc[0], Lc[1], Lc[2], color=col, lw=2.2)
        axL.view_init(elev=30, azim=az); axL.set_xlim(-2.25, 2.25); axL.set_ylim(-2.25, 2.25); axL.set_zlim(-1.3, 1.3); axL.set_axis_off()
        axR = fa.add_subplot(gsa[0, 1])
        xi_f = u_ax - 2.0 * t_rf
        axR.plot(u_ax, 1.0 / (1.0 + np.exp(-2.0 * xi_f)), color="#38bdf8", lw=2.3, label=r"$g(u,t) = \frac{f_1(2u-4t)-1}{4}$")
        axR.plot(u_ax, 1.0 / (1.0 + np.exp(2.0 * xi_f)), color="#f43f5e", lw=2.2, label=r"$R(u,t)/4 = \frac{5 - f_1(2u-4t)}{4}$")
        axR.plot(u_ax, 2.0 * np.exp(-2.0 * xi_f) / (1.0 + np.exp(-2.0 * xi_f)) ** 2, color="#facc15", lw=2.1, ls="--", label=r"$\partial_u g = q_{\mathrm{KdV}}(2u-4t)$")
        axR.set_xlim(-3.2, 3.2); axR.set_ylim(-0.05, 1.15); axR.grid(True)
        axR.set_xlabel(r"Conformal Coordinate $u = \ln r$"); axR.legend(loc="upper right", fontsize=7.5, facecolor="#050811", edgecolor="#334155")
        buf = io.BytesIO()
        fa.savefig(buf, format="png", dpi=100, facecolor=fa.get_facecolor())
        plt.close(fa); buf.seek(0)
        frames.append(Image.open(buf).convert("P", palette=Image.ADAPTIVE))
    frames[0].save("punctured_cigar_ricci_flow.gif", save_all=True, append_images=frames[1:], duration=110, loop=0, optimize=True)
    print("[OK] Saved punctured_cigar_ricci_flow.gif (28 frames)")


if __name__ == "__main__":
    main()
