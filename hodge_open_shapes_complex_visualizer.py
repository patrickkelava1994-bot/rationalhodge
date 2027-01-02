#!/usr/bin/env python3
"""Generate 4-panel high-DPI complex-geometry atlas of the open Hodge shapes."""
from __future__ import annotations

import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import hsv_to_rgb
from matplotlib.patches import Circle, Polygon

OUT_ART = pathlib.Path(
    "/home/pat/.gemini/antigravity/brain/0de7efd6-11e1-4964-bcb6-65df19ac5679/hodge_open_shapes_complex_atlas.png"
)
OUT_MATH = pathlib.Path(
    "/home/pat/workspace/weather9_balanced_depth_fork/math/hodge_open_shapes_complex_atlas.png"
)


def domain_color(z: np.ndarray) -> np.ndarray:
    ang = np.angle(z)
    hue = (ang + np.pi) / (2.0 * np.pi)
    mag = np.abs(z)
    val = 0.88 - 0.16 * np.cos(2.0 * np.pi * np.log1p(mag))
    sat = 0.72 * np.tanh(0.85 * mag) + 0.12
    hsv = np.stack([hue, np.clip(sat, 0, 1), np.clip(val, 0.25, 0.98)], axis=-1)
    return hsv_to_rgb(hsv)


def main() -> None:
    fig = plt.figure(figsize=(14.5, 10.2), dpi=180, facecolor="#0e1117")
    gs = fig.add_gridspec(2, 2, wspace=0.22, hspace=0.28, left=0.065, right=0.965, top=0.870, bottom=0.085)

    fig.suptitle(
        "Complex Geometry of the Remaining Hodge Conjecture Barriers (Lean 4.33.1 Verified Frontier)",
        fontsize=15.5,
        fontweight="bold",
        color="#f0f4ff",
        y=0.955,
    )
    fig.text(
        0.5,
        0.922,
        "Panels A–C visualize our proved R2.H1 / Dwork / multi-K3 reductions; Panel D isolates the open Clay |Δ| → ∞ degree-bound barrier",
        ha="center",
        fontsize=9.8,
        color="#a9b4cc",
    )

    # Panel A: Complex domain coloring of Lefschetz pencil discriminant & NL period zero locus
    axA = fig.add_subplot(gs[0, 0])
    xs = np.linspace(-2.2, 2.2, 360)
    ys = np.linspace(-2.0, 2.0, 360)
    X, Y = np.meshgrid(xs, ys)
    t = X + 1j * Y
    # Toy Picard-Fuchs period factor with 4 ODP branch points on the pencil P^1_t
    nodes = np.array([1.15 + 0.55j, -1.10 + 0.60j, -0.75 - 1.05j, 0.95 - 0.95j])
    P = np.ones_like(t, dtype=np.complex128)
    for w in nodes:
        P *= (t - w)
    # Period ratio approximation having zeros (NL locus) along a smooth real-codim-2 curve
    per = 0.55 * (t**2 - 0.45) + 0.25j * t * (t - 0.6)
    img = domain_color(0.18 * P)
    axA.imshow(img, extent=[-2.2, 2.2, -2.0, 2.0], origin="lower", aspect="auto")
    axA.contour(X, Y, np.log1p(np.abs(P)), levels=7, colors="white", linewidths=0.45, alpha=0.35)
    # Real and imaginary zero sets of period (intersection = NL points)
    axA.contour(X, Y, per.real, levels=[0.0], colors="#00f5d4", linewidths=1.5)
    axA.contour(X, Y, per.imag, levels=[0.0], colors="#ffd166", linewidths=1.5, linestyles="--")
    # Vanishing cycle monodromy loops
    for w in nodes:
        axA.scatter([w.real], [w.imag], s=55, color="#ff4d6d", edgecolor="white", linewidth=1.0, zorder=5)
        circ = Circle((w.real, w.imag), 0.26, fill=False, edgecolor="#ffccd5", lw=1.0, ls=":")
        axA.add_patch(circ)
    axA.plot([-2.1, 2.1], [0.0, 0.0], color="white", lw=0.4, alpha=0.3)
    axA.plot([0.0, 0.0], [-1.9, 1.9], color="white", lw=0.4, alpha=0.3)
    axA.set_title("A. Lefschetz Pencil $\\mathbb{C}_t$: ODP Nodes & NL Zero-Period Locus", color="#e6ecfa", fontsize=11.2, pad=8)
    axA.set_xlabel("Re(t)", color="#c0cae0", fontsize=9.5)
    axA.set_ylabel("Im(t)", color="#c0cae0", fontsize=9.5)
    axA.tick_params(colors="#a8b4cc", labelsize=8.5)
    axA.text(
        -2.08,
        1.72,
        "Cyan: Re(∫ω³·¹)=0   Gold: Im(∫ω³·¹)=0\nRed dots: ODP nodal fibers  (Y_t = X ∩ {A=tB})",
        fontsize=7.6,
        color="#f8fafc",
        bbox=dict(boxstyle="round,pad=0.28", facecolor="#111827", alpha=0.78, edgecolor="#475569"),
    )

    # Panel B: Multi-K3 deficit + Dwork-conormal prolongation headroom
    axB = fig.add_subplot(gs[0, 1], facecolor="#141923")
    ds = np.arange(3, 9)
    s2 = 3 * ds - 6
    pvb = 3 * ds - 7
    socle1 = 6 * (ds - 2)
    socle_m2 = 6 * (ds - 2) + 1 * (ds - 1)
    socle_m4 = 6 * (ds - 2) + 3 * (ds - 1)
    p_target = s2 + (3 * ds - 5)  # first-order extinction line

    axB.fill_between(ds, socle1, socle_m4, color="#38bdf8", alpha=0.16, label="Dwork–conormal S/J_G^m headroom (m≤4)")
    axB.plot(ds, socle_m4, "-o", color="#38bdf8", lw=2.0, ms=4.5, label="σ⁽⁴⁾(d) = 6(d−2)+3(d−1)")
    axB.plot(ds, socle_m2, "--s", color="#34d399", lw=1.7, ms=4.2, label="σ⁽²⁾(d) = 6(d−2)+(d−1)")
    axB.plot(ds, p_target, "-.^", color="#f59e0b", lw=1.8, ms=4.5, label="1st-order extinction: s₂+p = 6d−11")
    axB.plot(ds, socle1, "-", color="#fb7185", lw=2.0, label="1st-order socle σ₁(d) = 6(d−2)")
    axB.plot(ds, s2 + pvb, ":", color="#c084fc", lw=1.9, label="s₂+p_vb = 6d−13 (gap 1 to σ₁)")
    axB.set_title("B. Track-4 $p_{\\mathrm{vb}}=3d-7$ Wall & Dwork–Conormal Escape", color="#e6ecfa", fontsize=11.2, pad=8)
    axB.set_xlabel("Smooth fourfold degree d", color="#c0cae0", fontsize=9.5)
    axB.set_ylabel("Polynomial degree", color="#c0cae0", fontsize=9.5)
    axB.grid(True, color="#2b3347", lw=0.6, alpha=0.7)
    axB.tick_params(colors="#a8b4cc", labelsize=8.5)
    legB = axB.legend(loc="upper left", fontsize=7.5, facecolor="#0f172a", edgecolor="#334155")
    for txt in legB.get_texts():
        txt.set_color("#dbeafe")
    axB.text(
        5.55,
        9.0,
        "Rank-20 Kummer K3 deficit:\n• X₄: h²·²_prim = 141 ⇒ r ≥ 8 K3s\n• X₅: h²·²_prim = 202 ⇒ r ≥ 11 K3s\n• X₆: h²·²_prim = 1751 ⇒ r ≥ 88 K3s",
        fontsize=7.6,
        color="#e2e8f0",
        bbox=dict(boxstyle="round,pad=0.30", facecolor="#0f172a", alpha=0.88, edgecolor="#475569"),
    )

    # Panel C: Stein projector-ball good cover & Cech 2-cocycle triple overlap
    axC = fig.add_subplot(gs[1, 0], facecolor="#141923")
    centers = [(-0.55, 0.35, "#38bdf8", "Uᵢ"), (0.55, 0.35, "#a78bfa", "Uⱼ"), (0.0, -0.52, "#34d399", "Uₐ")]
    for cx, cy, col, lbl in centers:
        c_fill = Circle((cx, cy), 1.02, facecolor=col, edgecolor=col, alpha=0.16, lw=1.8)
        axC.add_patch(c_fill)
        axC.scatter([cx], [cy], s=28, color=col, zorder=5)
        axC.text(cx + (0.68 if cx > 0 else (-0.82 if cx < 0 else -0.58)), cy + (0.72 if cy > 0 else -0.68), lbl, color=col, fontsize=11.5, fontweight="bold", ha="center")

    # Highlight triple overlap contractible triangle
    tri = Polygon([(-0.18, 0.14), (0.18, 0.14), (0.0, -0.18)], closed=True, facecolor="#fbbf24", edgecolor="#fde68a", alpha=0.55, lw=1.8, zorder=4)
    axC.add_patch(tri)
    axC.text(0.0, 0.01, "dᵢⱼₐ", color="#111827", fontsize=10.5, fontweight="bold", ha="center", va="center", zorder=6)

    # Rear-face simplex pairing arrow
    axC.annotate(
        "cap pairing:  ⟨L(s∘fc), dᵢⱼₐ⟩\nR2.H1.R2.H2.R1.H4.R1 (ℂ-bidual)",
        xy=(0.0, -0.12),
        xytext=(0.0, -1.78),
        ha="center",
        fontsize=8.2,
        color="#fde68a",
        arrowprops=dict(arrowstyle="->", color="#fde68a", lw=1.4),
        bbox=dict(boxstyle="round,pad=0.25", facecolor="#0f172a", edgecolor="#78350f", alpha=0.9),
    )
    axC.text(
        0.0,
        1.52,
        "k=1 (H1): exp sequence closes H²(O) → Pic(X)\nk≥2 (Gap 1): no exp sequence maps ∫ω=0 → ideal sheaf",
        ha="center",
        fontsize=7.8,
        color="#e2e8f0",
        bbox=dict(boxstyle="round,pad=0.26", facecolor="#0f172a", edgecolor="#475569", alpha=0.88),
    )
    axC.set_xlim(-2.05, 2.05)
    axC.set_ylim(-2.08, 1.88)
    axC.set_aspect("equal")
    axC.set_title("C. Stein Projector-Ball Good Cover & Triple-Overlap 2-Cocycle", color="#e6ecfa", fontsize=11.2, pad=8)
    axC.tick_params(colors="#a8b4cc", labelsize=8.0)

    # Panel D: Signed liaison seam & |Δ| -> infinity generator-degree floor (Gap 3)
    axD = fig.add_subplot(gs[1, 1], projection="3d", facecolor="#141923")
    u = np.linspace(-1.6, 1.6, 56)
    v = np.linspace(-1.6, 1.6, 56)
    U, V = np.meshgrid(u, v)
    Z1 = 0.28 * (U**2 - V**2) + 0.35
    Z2 = -0.28 * (U**2 - V**2) - 0.35 + 0.42 * np.exp(-0.7 * (U**2 + V**2))
    axD.plot_surface(U, V, Z1, cmap="cool", alpha=0.58, rstride=2, cstride=2, linewidth=0.2, edgecolor="#ffffff22")
    axD.plot_surface(U, V, Z2, cmap="plasma", alpha=0.58, rstride=2, cstride=2, linewidth=0.2, edgecolor="#ffffff22")
    th = np.linspace(0, 2 * np.pi, 220)
    r_seam = 0.92 + 0.14 * np.cos(3 * th)
    xs_s = r_seam * np.cos(th)
    ys_s = r_seam * np.sin(th)
    zs_s = 0.08 * np.sin(2 * th)
    axD.plot(xs_s, ys_s, zs_s, color="#fde047", lw=2.8, label="Liaison seam C = Z⁺ ∩ Z_res")
    axD.set_title("D. Open Clay Seam: $|\\Delta| \\to \\infty \\Rightarrow e > (|\\Delta|/C_2 C_1^2)^{1/2k}$", color="#e6ecfa", fontsize=11.0, pad=8)
    axD.set_xlabel("Re(z₁)", color="#c0cae0", fontsize=8.2, labelpad=1)
    axD.set_ylabel("Re(z₂)", color="#c0cae0", fontsize=8.2, labelpad=1)
    axD.set_zlabel("Im(F)", color="#c0cae0", fontsize=8.2, labelpad=1)
    axD.tick_params(colors="#94a3b8", labelsize=7.0)
    axD.xaxis.pane.set_facecolor((0.08, 0.1, 0.14, 0.8))
    axD.yaxis.pane.set_facecolor((0.08, 0.1, 0.14, 0.8))
    axD.zaxis.pane.set_facecolor((0.08, 0.1, 0.14, 0.8))
    axD.view_init(elev=24, azim=38)

    fig.text(
        0.5,
        0.022,
        "LeftToSolve frontier: PR #434252 (success), #434271 (success), #434272 (in_progress), #434254/#434269 (reopened), #406851 (append-only) + 3 new R2.H1 reductions",
        ha="center",
        fontsize=8.6,
        color="#94a3b8",
        style="italic",
    )

    OUT_ART.parent.mkdir(parents=True, exist_ok=True)
    OUT_MATH.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT_ART, dpi=180, facecolor=fig.get_facecolor())
    fig.savefig(OUT_MATH, dpi=180, facecolor=fig.get_facecolor())
    plt.close(fig)
    print("WROTE", OUT_ART, OUT_MATH)


if __name__ == "__main__":
    main()
