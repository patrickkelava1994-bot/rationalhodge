#!/usr/bin/env python3
"""
transfinite_hybrid_telemetry_dashboard.py
=========================================
Generates BOTH:
  1. `hybrid_compact_noncompact_transfinite_dashboard.png` (6-panel multi-telemetry & semantic atlas)
  2. `transfinite_hodge_certification_zoom.gif` (32-frame animated live certification HUD)
integrating certified telemetry from `hodge117`, `hodge124-125`, `hodge226-234`, and GLOVE MCP.
"""
import io
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.gridspec as gridspec
from matplotlib.patches import Circle
from PIL import Image

Z_CUSP = 27.0 / 16.0
S_SCALE = 2.4


def disk_to_z(wx, wy):
    r2 = wx * wx + wy * wy
    r = np.sqrt(np.minimum(r2, 0.999999))
    rad = S_SCALE * (2.0 * r) / np.maximum(1.0 - r2, 1e-4)
    ang = np.arctan2(wy, wx)
    return Z_CUSP + rad * (np.cos(ang) + 1j * np.sin(ang))


def z_to_disk(z_val):
    dz = z_val - Z_CUSP
    rad = abs(dz)
    if rad < 1e-12:
        return 0.0, 0.0
    r = (-S_SCALE + math.sqrt(S_SCALE * S_SCALE + rad * rad)) / rad
    ang = math.atan2(dz.imag, dz.real)
    return r * math.cos(ang), r * math.sin(ang)


def compute_hybrid_lattes_disk(N=380, n_iter=6):
    lin = np.linspace(-1.04, 1.04, N)
    WX, WY = np.meshgrid(lin, lin)
    inside = (WX * WX + WY * WY) < 0.996
    Z = np.zeros_like(WX, dtype=np.complex128)
    Z[inside] = disk_to_z(WX[inside], WY[inside])

    accum = np.zeros_like(WX, dtype=np.float64)
    z_in = Z[inside]
    x_in = np.zeros_like(z_in)
    for k in range(n_iter):
        num = x_in**4 - 128.0 * (z_in**2) * x_in + 256.0 * (z_in**3)
        den = 4.0 * (x_in**3 - 4.0 * z_in * (x_in**2) + 16.0 * (z_in**2))
        safe = np.abs(den) > 1e-12
        x_next = np.where(safe, num / np.where(safe, den, 1.0), 1e12)
        accum[inside] += np.log1p(np.minimum(np.abs(x_next) / (1.0 + np.abs(z_in)**2), 1e6)) / (k + 1.0)
        x_in = np.where(np.abs(x_next) < 1e8, x_next, 1e8)

    img = np.full_like(WX, np.nan)
    vals = accum[inside]
    lo, hi = np.percentile(vals, 3), np.percentile(vals, 97)
    img[inside] = np.clip((vals - lo) / max(hi - lo, 1e-9), 0.0, 1.0)
    return img


def main():
    lattes_disk = compute_hybrid_lattes_disk(N=380, n_iter=6)
    plt.rcParams.update({
        "figure.facecolor": "#060913", "axes.facecolor": "#0d1425", "axes.edgecolor": "#334155",
        "axes.labelcolor": "#e2e8f0", "xtick.color": "#cbd5e1", "ytick.color": "#cbd5e1",
        "text.color": "#f8fafc", "grid.color": "#1e293b", "grid.alpha": 0.55,
        "mathtext.fontset": "dejavusans",
    })

    ns = np.arange(1, 13)
    bern_w = 7.0 / (960.0 * (ns ** 5))
    banach_r = ((359.0 / 768.0) ** ns) * (1.0 / 64.0)
    eps_ac = math.sqrt(385.0 / 1024.0)

    # --- 1. 6-PANEL DASHBOARD PNG ---
    fig = plt.figure(figsize=(18.5, 11.4), dpi=160)
    gs = gridspec.GridSpec(2, 3, figure=fig, wspace=0.25, hspace=0.33, left=0.05, right=0.97, top=0.89, bottom=0.06)
    fig.suptitle(
        "Hodge Multi-Telemetry & Semantic Hybrid Transfinite Dashboard (hodge117 | hodge124-125 | hodge226-234 | GLOVE MCP)\n"
        "Hybrid Compact/Non-Compact Poincare-Sigmoid Disk  |  Transfinite Certification Shells  |  Completing PDEs  |  Infinite Shape Exclusion Sieve  |  Bridge B3",
        fontsize=11.6, fontweight="bold", y=0.965,
    )

    ax1 = fig.add_subplot(gs[0, 0])
    ax1.imshow(lattes_disk, extent=[-1.04, 1.04, -1.04, 1.04], origin="lower", cmap="magma", interpolation="bilinear")
    for rk, col_r, ls_r in [(0.32, "#38bdf8", ":"), (0.62, "#34d399", "--"), (0.86, "#facc15", "-."), (1.00, "#f43f5e", "-")]:
        ax1.add_patch(Circle((0, 0), rk, fill=False, edgecolor=col_r, lw=1.8 if rk == 1.0 else 1.1, ls=ls_r, alpha=0.9))
    for lbl, zpt, col, mk, (tx, ty) in [
        (r"$I_1$ Cusp" + "\n(27/16)", complex(27/16, 0), "#facc15", "D", (-0.06, 0.34)),
        (r"$\mathrm{IV}\ (A_2)$" + "\n$z=0$", complex(0, 0), "#38bdf8", "*", (-0.72, 0.34)),
        ("6-Torsion\n$z=2$", complex(2.0, 0), "#f43f5e", "o", (0.14, -0.34)),
        ("CM $j=1728$\n(27/8)", complex(27/8, 0), "#34d399", "^", (0.42, 0.42)),
        ("8-Tors\n$1-\\sqrt{2}/2$", complex(1 - math.sqrt(2)/2, 0), "#c084fc", "s", (-0.78, -0.38)),
        (r"$I_1^*\ (D_5)$" + "\n" + r"$z=\infty$", None, "#fb7185", "P", (0.50, -0.88)),
    ]:
        px, py = z_to_disk(zpt) if zpt is not None else (math.cos(-0.65), math.sin(-0.65))
        ax1.scatter([px], [py], color=col, s=85 if mk != "*" else 140, marker=mk, edgecolors="white", lw=0.8, zorder=10)
        ax1.annotate(lbl, xy=(px, py), xytext=(tx, ty), color=col, fontsize=7.3, fontweight="bold",
                     arrowprops=dict(arrowstyle="->", color=col, lw=0.95, alpha=0.85),
                     bbox=dict(boxstyle="round,pad=0.20", fc="#060913", ec=col, alpha=0.82, lw=0.7))
    t_arc = np.linspace(0, 1, 60)
    ax1.plot(t_arc * math.cos(-0.65) + 0.16 * np.sin(np.pi * t_arc),
             t_arc * math.sin(-0.65) + 0.16 * np.sin(np.pi * t_arc), color="#22d3ee", lw=2.0, ls="--", zorder=8)
    ax1.text(0.45, -0.14, "Fricke Jump\n$w \\mapsto 729/w$", color="#22d3ee", fontsize=7.4, fontweight="bold",
             bbox=dict(boxstyle="round,pad=0.20", fc="#060913", ec="#22d3ee", alpha=0.85))
    ax1.set_xlim(-1.08, 1.08); ax1.set_ylim(-1.08, 1.08); ax1.set_aspect("equal")
    ax1.set_xticks([]); ax1.set_yticks([])
    ax1.set_title(r"1. Hybrid Compact/Non-Compact Disk ($E_z$ Lattes + Fricke Jump)", fontweight="bold", fontsize=9.8)

    ax2 = fig.add_subplot(gs[0, 1])
    ax2.semilogy(ns, bern_w, "o-", color="#38bdf8", lw=2.1, ms=5, label=r"hodge124 Bernoulli Sandwich $7/(960 N^5)$")
    ax2.semilogy(ns, banach_r, "s-", color="#34d399", lw=2.1, ms=5, label=r"hodge117 Banach Shells $(359/768)^n / 64$")
    ax2.semilogy([1, 2, 3, 4], [5.6e-6, 4.1e-8, 1.5e-14, 1.5e-14], "^--", color="#facc15", lw=2.3, ms=7,
                 label=r"hodge125 Sigmoid-Tower Snap ($L_0 \to L_2$)")
    ax2.axhline(1.0 / 16.0, color="#f43f5e", ls=":", lw=1.6, label=r"hodge116 / GLOVE Lock-In Threshold $1/D = 1/16$")
    ax2.axhline(1e-13, color="#a855f7", ls="-.", lw=1.3, label="Machine Precision / Full 12-Sphere RM Floor")
    ax2.fill_between(ns, 1e-15, 1.0 / 16.0, color="#10b981", alpha=0.08)
    ax2.set_ylim(3e-15, 1.0); ax2.set_xlim(1, 12)
    ax2.set_xlabel("Transfinite Depth / Iteration Shell $n$"); ax2.set_ylabel("Certified Error / Shell Width (log)")
    ax2.set_title("2. Transfinite Certification Shells & Lock-In Telemetry", fontweight="bold", fontsize=9.8)
    ax2.grid(True); ax2.legend(loc="lower left", fontsize=7.2, facecolor="#060913", edgecolor="#334155")

    ax3 = fig.add_subplot(gs[0, 2])
    xs = np.linspace(-5.5, 5.5, 400)
    f1_x = 1.0 + 4.0 / (1.0 + np.exp(-xs))
    df1_x = (f1_x - 1.0) * (5.0 - f1_x) / 4.0
    u_ac = (1.0 + 4.0 / (1.0 + np.exp(-math.sqrt(2.0) * xs / eps_ac)) - 3.0) / 2.0
    ax3.plot(xs, 0.5 * df1_x, color="#38bdf8", lw=2.3, label=r"PDE IX KdV Soliton $q = \frac{1}{2} f_1'(x-t)$")
    ax3.plot(xs, u_ac, color="#f43f5e", lw=2.2, label=r"PDE XI Allen-Cahn Kink ($\varepsilon^2 = 385/1024$)")
    ax3.plot(xs, df1_x, color="#facc15", lw=1.9, ls="--", label=r"PDE XIII Rall Riccati $f_1' = (f_1-1)(5-f_1)/4$")
    ax3.plot(xs, np.sqrt(np.maximum(0.0, (f1_x - 1.0) * (5.0 - f1_x) / 16.0)), color="#34d399", lw=1.8, ls=":",
             label=r"PDE X Sine-Gordon $\sin(\theta/2)$")
    ax3.set_xlabel(r"Soliton / Cable Coordinate $\xi = x - t$"); ax3.set_ylabel("Field Amplitude")
    ax3.set_title("3. Completing PDEs (KdV | Allen-Cahn | Sine-Gordon | Riccati)", fontweight="bold", fontsize=9.8)
    ax3.grid(True); ax3.legend(loc="upper left", fontsize=7.1, facecolor="#060913", edgecolor="#334155")

    ax4 = fig.add_subplot(gs[1, 0])
    stages = ["Raw e=36\nSemistable", "Filter 3\n(2 | R)", "Filter 4\n" + r"($R \leq 20$)",
              "Filters 3+4\nCombined", "Torsion\nSurvivors", "Filter 5\nGeneric RM"]
    counts = [17977, 9005, 2705, 1531, 4, 0]
    y_pos = np.arange(len(stages))
    ax4.barh(y_pos, [math.log10(c + 1.0) for c in counts],
             color=["#475569", "#38bdf8", "#818cf8", "#facc15", "#34d399", "#f43f5e"], edgecolor="white", lw=0.7, height=0.62)
    ax4.invert_yaxis()
    ax4.set_yticks(y_pos); ax4.set_yticklabels(stages, fontsize=8.0); ax4.set_xlim(0, 6.4)
    ax4.set_xlabel(r"$\log_{10}(\mathrm{Surviving\ Shapes} + 1)$")
    ax4.set_title(r"4. Infinite Shape Exclusion Sieve (hodge234: $91.5\% \to 100\%$ Generic Cut)", fontweight="bold", fontsize=9.8)
    ax4.grid(True, axis="x")

    ax5 = fig.add_subplot(gs[1, 1])
    m_vals = [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15]
    tot_B2 = [1, 3, 3, 8, 6, 12, 12, 23, 15, 37, 42, 40]
    indec_B2 = [0, 0, 0, 2, 0, 2, 2, 8, 0, 16, 14, 12]
    x_m = np.arange(len(m_vals))
    ax5.bar(x_m - 0.18, tot_B2, width=0.36, color="#38bdf8", alpha=0.85, label=r"Total sorted $B_m^2$ ($n=2$)")
    ax5.bar(x_m + 0.18, indec_B2, width=0.36, color="#f43f5e", alpha=0.92, label="Indecomposable Generators (GLOVE MCP)")
    ax5.set_xticks(x_m); ax5.set_xticklabels([f"m={m}" for m in m_vals], fontsize=7.6, rotation=30)
    ax5.set_ylabel("Fermat Surface Hodge Characters ($n = 2$)")
    ax5.set_title("5. Bridge B3 (hodge232 + GLOVE MCP): Prime Zero-Generator Law", fontweight="bold", fontsize=9.8)
    ax5.grid(True, axis="y"); ax5.legend(loc="upper left", fontsize=7.3, facecolor="#060913", edgecolor="#334155")

    ax6 = fig.add_subplot(gs[1, 2])
    s_path = np.linspace(0.0, 1.0, 320)
    V_sem = np.minimum(0.98, 0.22 + 0.72*np.exp(-((s_path - 0.35)/0.045)**2)
                             + 0.75*np.exp(-((s_path - 0.52)/0.035)**2)
                             + 0.68*np.exp(-((s_path - 0.78)/0.040)**2)
                             + 0.70*np.exp(-((s_path - 0.98)/0.040)**2))
    I_innov = np.abs(np.gradient(V_sem)) * 8.5
    ax6.plot(s_path, V_sem, color="#38bdf8", lw=2.2, label="Argon Spiking $V(s)$ (Torsion/Cusp/CM)")
    ax6.fill_between(s_path, 0, I_innov, color="#facc15", alpha=0.32)
    ax6.plot(s_path, I_innov, color="#facc15", lw=1.6, label="Prime Innovation $I'(s)$ (Regime Breaks)")
    ax6.axhline(0.70, color="#f43f5e", ls=":", lw=1.3, label=r"Firing / Certification Gate $V_{\mathrm{th}} = 0.70$")
    ax6.set_xlim(0, 1); ax6.set_ylim(0, 1.13)
    ax6.set_xlabel(r"Pathfinding $s$: Compact $\mathrm{IV}\ (0) \to I_1 \to$ Fricke Jump $\to$ Non-Compact $I_1^*\ (1)$")
    ax6.set_title(r"6. Semantic Telemetry Pathfinding: Compact $\leftrightarrow$ Non-Compact Asymptote", fontweight="bold", fontsize=9.8)
    ax6.grid(True); ax6.legend(loc="lower left", fontsize=7.0, facecolor="#060913", edgecolor="#334155")

    plt.savefig("hybrid_compact_noncompact_transfinite_dashboard.png", dpi=160, facecolor=fig.get_facecolor())
    plt.close(fig)
    print("[OK] Saved hybrid_compact_noncompact_transfinite_dashboard.png")

    # --- 2. 32-FRAME ANIMATED GIF ---
    frames = []
    xs_anim = np.linspace(-5.5, 5.5, 220)
    u_ac_a = (1.0 + 4.0 / (1.0 + np.exp(-math.sqrt(2.0) * xs_anim / eps_ac)) - 3.0) / 2.0
    waypoints = [z_to_disk(complex(0, 0)), (0.0, 0.0), z_to_disk(complex(2.0, 0)),
                 z_to_disk(complex(27.0 / 8.0, 0)), (math.cos(-0.65), math.sin(-0.65))]
    wp_names = [r"$\mathrm{IV}\ (A_2)$ Compact", r"$I_1$ Cusp (27/16)", "6-Torsion ($z=2$)",
                "CM $j=1728$ (27/8)", r"$I_1^*$ Non-Compact ($\infty$)"]
    for f_idx in range(32):
        u_frac = f_idx / 32.0
        t_wave = -3.0 + 6.0 * u_frac
        seg_f = u_frac * (len(waypoints) - 1)
        seg_i = min(int(seg_f), len(waypoints) - 2)
        a_s = seg_f - seg_i
        px = (1 - a_s) * waypoints[seg_i][0] + a_s * waypoints[seg_i + 1][0]
        py = (1 - a_s) * waypoints[seg_i][1] + a_s * waypoints[seg_i + 1][1]
        cur_depth = 1.0 + 11.0 * u_frac
        cur_err = ((359.0 / 768.0) ** cur_depth) * (1.0 / 64.0)

        fig_a = plt.figure(figsize=(11.2, 5.8), dpi=105)
        gs_a = gridspec.GridSpec(2, 2, figure=fig_a, width_ratios=[1.05, 1.15], wspace=0.26, hspace=0.38,
                                 left=0.04, right=0.97, top=0.86, bottom=0.10)
        fig_a.suptitle(
            f"LIVE Transfinite Certification HUD  |  Probe: {wp_names[min(int(round(seg_f)), 4)]}  |  "
            f"Depth $n={cur_depth:.1f}$  |  Shell $r_n={cur_err:.2e}$  [LOCKED]",
            fontsize=10.0, fontweight="bold", color="#34d399", y=0.955,
        )
        axL = fig_a.add_subplot(gs_a[:, 0])
        axL.imshow(lattes_disk, extent=[-1.04, 1.04, -1.04, 1.04], origin="lower", cmap="magma", interpolation="bilinear")
        axL.add_patch(Circle((0, 0), 1.0, fill=False, edgecolor="#f43f5e", lw=1.8))
        axL.plot([w[0] for w in waypoints], [w[1] for w in waypoints], color="#22d3ee", lw=1.5, ls="--", alpha=0.85)
        axL.add_patch(Circle((px, py), 0.045 + 0.16 * ((359.0 / 768.0) ** (cur_depth * 0.45)),
                             fill=False, edgecolor="#34d399", lw=2.0))
        axL.scatter([px], [py], color="#facc15", s=95, edgecolors="white", zorder=12)
        axL.set_xlim(-1.08, 1.08); axL.set_ylim(-1.08, 1.08); axL.set_aspect("equal")
        axL.set_xticks([]); axL.set_yticks([])

        axTR = fig_a.add_subplot(gs_a[0, 1])
        f1_m = 1.0 + 4.0 / (1.0 + np.exp(-(xs_anim - t_wave)))
        axTR.plot(xs_anim, 0.5 * (f1_m - 1.0) * (5.0 - f1_m) / 4.0, color="#38bdf8", lw=2.3,
                  label=f"KdV 1-Soliton $q(x, t={t_wave:+.2f})$")
        axTR.plot(xs_anim, u_ac_a, color="#f43f5e", lw=1.7, ls="--", label=r"Allen-Cahn Kink ($\varepsilon^2=385/1024$)")
        axTR.set_ylim(-1.15, 1.15); axTR.set_xlim(-5.5, 5.5); axTR.grid(True)
        axTR.legend(loc="upper left", fontsize=7.2, facecolor="#060913", edgecolor="#334155")

        axBR = fig_a.add_subplot(gs_a[1, 1])
        axBR.semilogy(ns, banach_r, "s-", color="#34d399", lw=1.9, ms=4, label=r"Banach $(359/768)^n/64$")
        axBR.semilogy(ns, bern_w, "o-", color="#38bdf8", lw=1.7, ms=4, label=r"Bernoulli $7/(960 N^5)$")
        axBR.axhline(1.0 / 16.0, color="#f43f5e", ls=":", lw=1.4, label=r"Lock-In $1/D = 1/16$")
        axBR.scatter([cur_depth], [cur_err], color="#facc15", s=95, edgecolors="white", zorder=12)
        axBR.set_xlim(1, 12); axBR.set_ylim(1e-7, 0.5); axBR.grid(True)
        axBR.legend(loc="lower left", fontsize=7.0, facecolor="#060913", edgecolor="#334155")

        buf = io.BytesIO()
        fig_a.savefig(buf, format="png", dpi=105, facecolor=fig_a.get_facecolor())
        plt.close(fig_a)
        buf.seek(0)
        frames.append(Image.open(buf).convert("P", palette=Image.ADAPTIVE))

    frames[0].save("transfinite_hodge_certification_zoom.gif", save_all=True, append_images=frames[1:],
                   duration=120, loop=0, optimize=True)
    print("[OK] Saved transfinite_hodge_certification_zoom.gif (32 frames)")


if __name__ == "__main__":
    main()
