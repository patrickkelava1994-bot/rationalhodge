#!/usr/bin/env python3
"""
High-DPI 6-panel complex-geometry atlas visualizing the two open Clay Millennium
bottlenecks highlighted in the Hodge workflow:

  Row 1 — Gap 1 (Stein Cover Triple Overlap X ∩ U_i ∩ U_j ∩ U_a, k = 1 -> k >= 2):
    1A (3D): Curved Kahler manifold patch X intersected by three Stein projector balls
             U_i, U_j, U_a, glowing triple-overlap lens d_ija, and rear-face simplex cap.
    1B (3D): k = 1 abelian exponential closure on the 3D Riemann helix O_X -> O_X^*
             where d_ija in Z winds by 2*pi*i*d_ija and projects to g_ij g_ja g_ai = 1.
    1C (2D): k >= 2 non-abelian GL_2(O_X) commutator tear [F_ij, F_ja] != 0 and
             exact-sequence contrast showing why integral omega^{p,q} = 0 needs Sigma_c.

  Row 2 — Gap 3 (Yellow Liaison Seam C = Z^+ ∩ Z_res & Disconnected NL Orphans, |Delta| -> inf):
    2A (3D): True intersecting complete-intersection sheets Z^+ and Z_res fused along
             the glowing yellow 1D algebraic seam curve C = Z^+ ∩ Z_res (m = 5 vs m = 2).
    2B (2D): Proved degree-growth law e_min(|Delta|) = (|Delta| / (C_2 C_1^2))^{1/2k}
             from ThreeGapMultiK3DworkAndDegreeBridge.lean piercing fixed caps.
    2C (3D): Moduli period-energy terrain E(t_1, t_2) = ||int omega^{3,1}(t)||^2 >= 0
             contrasting the connected NL anchor valley with an isolated high-|Delta|
             NL orphan crater ringed by an E > 0 energy wall.
"""

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch, Circle
from matplotlib.gridspec import GridSpec
from mpl_toolkits.mplot3d.art3d import Poly3DCollection


ARTIFACT_OUT = Path(
    "/home/pat/.gemini/antigravity/brain/0de7efd6-11e1-4964-bcb6-65df19ac5679/gap1_gap3_mechanisms_atlas.png"
)
MATH_OUT = Path(
    "/home/pat/workspace/weather9_balanced_depth_fork/math/gap1_gap3_mechanisms_atlas.png"
)

BG_FIG = "#090d16"
BG_AX = "#0f1523"
FG = "#e5e7eb"
MUTED = "#94a3b8"
GRID = "#1e293b"
CYAN = "#38bdf8"
VIOLET = "#a78bfa"
EMERALD = "#34d399"
AMBER = "#fbbf24"
YELLOW = "#fde047"
ROSE = "#fb7185"


def style_3d_ax(ax, title, subtitle=None):
    ax.set_facecolor(BG_AX)
    for pane in (ax.xaxis.pane, ax.yaxis.pane, ax.zaxis.pane):
        pane.fill = True
        pane.set_facecolor((0.06, 0.08, 0.14, 0.85))
        pane.set_edgecolor("#223047")
    ax.grid(True, color="#1d283a", linewidth=0.55, alpha=0.7)
    ax.tick_params(colors=MUTED, labelsize=7.5, pad=1)
    ax.set_title(title, color=FG, fontsize=10.8, fontweight="bold", pad=22, loc="left")
    if subtitle:
        ax.text2D(
            0.0, 1.018, subtitle, transform=ax.transAxes,
            color=MUTED, fontsize=7.8, va="bottom"
        )


def plot_wire_sphere(ax, center, radius, color, alpha_surf=0.14, alpha_wire=0.32, nu=24, nv=16):
    u = np.linspace(0, 2 * np.pi, nu)
    v = np.linspace(0, np.pi, nv)
    x = center[0] + radius * np.outer(np.cos(u), np.sin(v))
    y = center[1] + radius * np.outer(np.sin(u), np.sin(v))
    z = center[2] + radius * np.outer(np.ones_like(u), np.cos(v))
    ax.plot_surface(x, y, z, color=color, alpha=alpha_surf, edgecolor="none", shade=True)
    ax.plot_wireframe(x, y, z, color=color, rstride=3, cstride=3, linewidth=0.55, alpha=alpha_wire)


def build_panel_1a(ax):
    """3D Stein projector-ball cover on curved Kahler manifold X + triple overlap + simplex cap."""
    style_3d_ax(
        ax,
        "1A. Stein Triple Overlap  $X \\cap U_i \\cap U_j \\cap U_a$",
        "Contractible projector balls + rear-face 2-simplex cap $s \\circ \\mathrm{fc}$",
    )

    # Curved manifold patch X
    uu = np.linspace(-1.75, 1.75, 36)
    vv = np.linspace(-1.75, 1.75, 36)
    U, V = np.meshgrid(uu, vv)
    Z = 0.24 * (U**2 - V**2) - 0.12 - 0.06 * (U**2 + V**2)
    ax.plot_surface(
        U, V, Z, cmap="cividis", alpha=0.28, edgecolor="#334155", linewidth=0.25, antialiased=True
    )

    # Three Stein projector spheres centered symmetrically near X
    centers = [
        np.array([-0.55, -0.34, 0.14]),
        np.array([0.56, -0.30, 0.12]),
        np.array([0.02, 0.58, 0.04]),
    ]
    colors = [CYAN, VIOLET, EMERALD]
    labels = ["$U_i$", "$U_j$", "$U_a$"]
    rad = 0.88
    for c, col, lbl in zip(centers, colors, labels):
        plot_wire_sphere(ax, c, rad, col, alpha_surf=0.11, alpha_wire=0.28)
        tip = c + np.array([0.0, 0.0, rad + 0.14])
        if lbl == "$U_a$":
            tip = c + np.array([0.0, rad * 0.72, 0.62])
        ax.text(tip[0], tip[1], tip[2], lbl, color=col, fontsize=10, fontweight="bold", ha="center")

    # Glowing amber triple-overlap core X ∩ U_i ∩ U_j ∩ U_a
    u = np.linspace(0, 2 * np.pi, 20)
    v = np.linspace(0, np.pi, 14)
    ox = 0.01 + 0.25 * np.outer(np.cos(u), np.sin(v))
    oy = -0.02 + 0.24 * np.outer(np.sin(u), np.sin(v))
    oz = 0.04 + 0.19 * np.outer(np.ones_like(u), np.cos(v))
    ax.plot_surface(ox, oy, oz, color=AMBER, alpha=0.80, edgecolor=YELLOW, linewidth=0.25)

    # Rear-face 2-simplex cap s o fc anchored on the triple overlap
    verts = np.array([
        [-0.36, -0.22, -0.28],
        [0.39, -0.19, -0.24],
        [0.02, 0.36, -0.34],
    ])
    tri = Poly3DCollection([verts], facecolor=ROSE, alpha=0.38, edgecolor=YELLOW, linewidth=1.6)
    ax.add_collection3d(tri)
    ax.scatter(verts[:, 0], verts[:, 1], verts[:, 2], color=YELLOW, s=26, depthshade=False)

    # Pairing arrow connecting simplex cap to cocycle core
    ax.plot([0.01, 0.01], [-0.02, -0.02], [-0.26, 0.05], color=YELLOW, linewidth=1.8, linestyle="--")
    ax.text2D(0.51, 0.56, "$d_{ija}$", transform=ax.transAxes, color=YELLOW, fontsize=9.2,
              fontweight="bold", ha="center", zorder=30,
              bbox=dict(boxstyle="round,pad=0.14", fc="#1c190c", ec=YELLOW, alpha=0.95))
    ax.text2D(0.50, 0.24, "$\\langle L(s\\circ\\mathrm{fc}),\\, d_{ija}\\rangle$",
              transform=ax.transAxes, color=ROSE, fontsize=8.2, ha="center", zorder=30,
              bbox=dict(boxstyle="round,pad=0.22", fc="#1e1526", ec=ROSE, alpha=0.95))

    # Label manifold X
    ax.text(-1.55, 1.35, -0.58, "$X$", color=FG, fontsize=10, fontweight="bold")

    ax.set_xlim(-1.8, 1.8)
    ax.set_ylim(-1.8, 1.8)
    ax.set_zlim(-1.05, 1.15)
    ax.set_xlabel("Re $z_1$", color=MUTED, fontsize=7.5, labelpad=-2)
    ax.set_ylabel("Re $z_2$", color=MUTED, fontsize=7.5, labelpad=-2)
    ax.set_zlabel("Im slice", color=MUTED, fontsize=7.5, labelpad=-2)
    ax.view_init(elev=22, azim=-48)


def build_panel_1b(ax):
    """3D Riemann helix showing k=1 abelian exponential closure exp(-2*pi*i * d_ija) = 1."""
    style_3d_ax(
        ax,
        "1B. $k=1$ Abelian Closure:  $\\mathcal{O}_X \\to \\mathcal{O}_X^\\times$ ($\\exp$)",
        "Integer $d_{ija}=1$ climbs helix by $2\\pi i$; shadow closes at $1+0i$",
    )

    # Full background Riemann helix
    th_all = np.linspace(0, 2 * np.pi * 1.18, 220)
    hx = np.cos(th_all)
    hy = np.sin(th_all)
    hz = th_all / (2 * np.pi)
    ax.plot(hx, hy, hz, color="#334155", linewidth=1.2, alpha=0.65)

    # Base unit circle S^1 subset C^* at z = 0
    th_c = np.linspace(0, 2 * np.pi, 180)
    ax.plot(np.cos(th_c), np.sin(th_c), np.zeros_like(th_c), color=EMERALD, linewidth=1.8, alpha=0.75)

    # Faint translucent cylinder guide
    zz = np.linspace(0, 1.05, 2)
    TH, ZZ = np.meshgrid(np.linspace(0, 2 * np.pi, 48), zz)
    ax.plot_surface(np.cos(TH), np.sin(TH), ZZ, color=EMERALD, alpha=0.05, edgecolor="none")

    # Three cocycle arcs f_ij, f_ja, -f_ia summing to d_ija = 1
    segs = [
        (0.0, 2 * np.pi * 0.36, CYAN, "$f_{ij}$", "$g_{ij}$"),
        (2 * np.pi * 0.36, 2 * np.pi * 0.72, VIOLET, "$f_{ja}$", "$g_{ja}$"),
        (2 * np.pi * 0.72, 2 * np.pi * 1.00, AMBER, "$-f_{ia}$", "$g_{ai}$"),
    ]
    for a0, a1, col, h_lbl, b_lbl in segs:
        t = np.linspace(a0, a1, 50)
        x, y, z = np.cos(t), np.sin(t), t / (2 * np.pi)
        ax.plot(x, y, z, color=col, linewidth=3.4)
        ax.plot(x, y, np.zeros_like(z), color=col, linewidth=2.6, linestyle="-")
        mid = 0.5 * (a0 + a1)
        ax.text(1.22 * np.cos(mid), 1.22 * np.sin(mid), mid / (2 * np.pi) + 0.04,
                h_lbl, color=col, fontsize=8.8, fontweight="bold", ha="center")
        ax.text(1.23 * np.cos(mid), 1.23 * np.sin(mid), -0.02,
                b_lbl, color=col, fontsize=8.0, ha="center")
        # Vertical projection drop at segment endpoint
        ax.plot([np.cos(a1), np.cos(a1)], [np.sin(a1), np.sin(a1)], [0.0, a1 / (2 * np.pi)],
                color=col, linestyle=":", linewidth=1.1, alpha=0.85)

    # Vertical jump arrow showing Delta z = d_ija = 1
    ax.plot([1.0, 1.0], [0.0, 0.0], [0.0, 1.0], color=YELLOW, linewidth=2.3, linestyle="--")
    ax.scatter([1.0, 1.0], [0.0, 0.0], [0.0, 1.0], color=[EMERALD, YELLOW], s=65, depthshade=False,
               edgecolor="#ffffff", linewidth=1.0)
    ax.text2D(0.75, 0.48, "$d_{ija}=1 \\in \\mathbb{Z}$", transform=ax.transAxes, color=YELLOW,
              fontsize=8.3, fontweight="bold", ha="center",
              bbox=dict(boxstyle="round,pad=0.14", fc="#1d1a0b", ec=YELLOW, alpha=0.9))
    ax.text2D(0.74, 0.14, "$g_{ij}g_{ja}g_{ai}=1$\n$\\Rightarrow\\ \\mathcal{L}\\in\\mathrm{Pic}(X)$",
              transform=ax.transAxes, color=EMERALD, fontsize=8.0, fontweight="bold", ha="center",
              bbox=dict(boxstyle="round,pad=0.2", fc="#0c2620", ec=EMERALD, alpha=0.92))

    ax.set_xlim(-1.45, 1.55)
    ax.set_ylim(-1.45, 1.45)
    ax.set_zlim(-0.25, 1.25)
    ax.set_xlabel("Re", color=MUTED, fontsize=7.5, labelpad=-2)
    ax.set_ylabel("Im", color=MUTED, fontsize=7.5, labelpad=-2)
    ax.set_zlabel("Sheet $z$", color=MUTED, fontsize=7.5, labelpad=-2)
    ax.view_init(elev=21, azim=-36)


def build_panel_1c(ax):
    """2D geometric/sheaf-theoretic contrast: k>=2 non-abelian GL_2 commutator tear + missing Sigma_c."""
    ax.set_facecolor(BG_AX)
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 10)
    ax.set_xticks([])
    ax.set_yticks([])
    for sp in ax.spines.values():
        sp.set_edgecolor("#223047")
        sp.set_linewidth(1.0)

    ax.set_title(
        "1C. $k \\geq 2$ Non-Abelian Tear & Missing $\\Sigma_c$ (Gap 1 OPEN)",
        color=FG, fontsize=10.8, fontweight="bold", pad=22, loc="left",
    )
    ax.text(
        0.0, 1.018,
        "$e^{F_{ij}} e^{F_{ja}} \\neq e^{F_{ij}+F_{ja}}$ leaves $[F_{ij}, F_{ja}]$ defect; no map $\\int\\omega^{p,q}=0 \\to \\mathcal{I}_Z$",
        transform=ax.transAxes, color=MUTED, fontsize=7.6, va="bottom",
    )

    # Top half: non-abelian cocycle triangle / torn loop diagram
    cx, cy, R = 2.48, 6.28, 1.58
    circ = Circle((cx, cy), R, fill=False, edgecolor="#273449", linewidth=1.4, linestyle="--")
    ax.add_patch(circ)

    # Three non-commuting arcs that fail to close back to I_2
    def arc_pts(a0, a1, r_off=0.0):
        t = np.linspace(a0, a1, 60)
        rr = R + r_off
        return cx + rr * np.cos(t), cy + rr * np.sin(t)

    # Arc 1: G_ij
    x1, y1 = arc_pts(0.0, 2.02, 0.0)
    ax.plot(x1, y1, color=CYAN, lw=3.0)
    ax.text(cx + 0.95, cy + 1.82, "$G_{ij}=e^{F_{ij}}$", color=CYAN, fontsize=8.0, fontweight="bold", ha="center")
    # Arc 2: G_ja
    x2, y2 = arc_pts(2.02, 4.10, 0.14)
    ax.plot(x2, y2, color=VIOLET, lw=3.0)
    ax.text(cx - 2.18, cy + 0.08, "$G_{ja}=e^{F_{ja}}$", color=VIOLET, fontsize=7.8, fontweight="bold", ha="left", va="center",
            bbox=dict(boxstyle="round,pad=0.1", fc=BG_AX, ec="none", alpha=0.85))
    # Arc 3: G_ai (fails to reach angle 0)
    x3, y3 = arc_pts(4.10, 5.52, -0.10)
    ax.plot(x3, y3, color=AMBER, lw=3.0)
    ax.text(cx - 0.10, cy - 2.02, "$G_{ai}=e^{F_{ai}}$", color=AMBER, fontsize=8.0, fontweight="bold", ha="center")

    # Anchor I_2 vs landing point G_ij G_ja G_ai
    p_start = (cx + R, cy)
    p_end = (x3[-1], y3[-1])
    ax.scatter([p_start[0]], [p_start[1]], color=EMERALD, s=68, zorder=5, edgecolor="#fff", lw=1.0)
    ax.scatter([p_end[0]], [p_end[1]], color=ROSE, s=68, zorder=5, edgecolor="#fff", lw=1.0)
    ax.text(p_start[0] + 0.15, p_start[1] + 0.16, "$I_2$", color=EMERALD, fontsize=9.0, fontweight="bold")
    gap_arrow = FancyArrowPatch(
        p_end, p_start, arrowstyle="<->", mutation_scale=12, color=ROSE, lw=2.3, linestyle="-"
    )
    ax.add_patch(gap_arrow)
    ax.text(
        p_end[0] + 0.36, p_end[1] - 0.05,
        "gap $\\neq 0$",
        color=ROSE, fontsize=7.7, fontweight="bold", ha="left", va="center",
    )

    # Right side box: Rank-2 BCH formula & missing syzygy
    bch_box = FancyBboxPatch(
        (5.05, 4.72), 4.65, 3.68,
        boxstyle="round,pad=0.22", fc="#141c2f", ec=ROSE, lw=1.35
    )
    ax.add_patch(bch_box)
    ax.text(7.38, 8.02, "Rank $r \\geq 2$ Frame Failure", color=ROSE,
            fontsize=9.2, fontweight="bold", ha="center")
    ax.text(5.28, 7.22, "Local ideal:  $\\mathcal{I}_Z|_{U_i} = (f_1^{(i)},\\dots,f_r^{(i)})$",
            color=FG, fontsize=8.0)
    ax.text(5.28, 6.46, "BCH defect on $U_i \\cap U_j \\cap U_a$:",
            color=MUTED, fontsize=7.9)
    ax.text(5.28, 5.74, "$G_{ij}G_{ja}G_{ai} = I_r + \\frac{1}{2}[F_{ij}, F_{ja}] + \\cdots$",
            color=YELLOW, fontsize=8.1, fontweight="bold")
    ax.text(5.28, 5.02, "2-gerbe twist $\\Rightarrow$ no scalar $\\exp$ gluing!",
            color=ROSE, fontsize=7.9)

    # Bottom contrast strip: k=1 (closed) vs k>=2 (broken bridge)
    # Row k=1
    row1_l = FancyBboxPatch((0.35, 2.35), 2.55, 1.12, boxstyle="round,pad=0.14",
                            fc="#0d2621", ec=EMERALD, lw=1.2)
    row1_m = FancyBboxPatch((3.65, 2.35), 2.55, 1.12, boxstyle="round,pad=0.14",
                            fc="#0d2621", ec=EMERALD, lw=1.2)
    row1_r = FancyBboxPatch((6.95, 2.35), 2.70, 1.12, boxstyle="round,pad=0.14",
                            fc="#0d2621", ec=EMERALD, lw=1.2)
    for p in (row1_l, row1_m, row1_r):
        ax.add_patch(p)
    ax.text(1.62, 2.91, "$k=1$: $\\int_{c^\\vee}\\omega^{2,0}=0$", color=EMERALD, fontsize=8.0, ha="center", va="center", fontweight="bold")
    ax.text(4.92, 2.91, "$d_{ija}\\in H^2(\\mathcal{O}_X)$\n$\\exp:\\ \\mathcal{O}_X \\to \\mathcal{O}_X^\\times$", color=EMERALD, fontsize=7.8, ha="center", va="center")
    ax.text(8.30, 2.91, "Line bundle $\\mathcal{L}$\n$\\Rightarrow$ Divisor $D$", color=EMERALD, fontsize=8.0, ha="center", va="center", fontweight="bold")
    ax.add_patch(FancyArrowPatch((2.95, 2.91), (3.60, 2.91), arrowstyle="->", mutation_scale=12, color=EMERALD, lw=1.8))
    ax.add_patch(FancyArrowPatch((6.25, 2.91), (6.90, 2.91), arrowstyle="->", mutation_scale=12, color=EMERALD, lw=1.8))

    # Row k>=2
    row2_l = FancyBboxPatch((0.35, 0.65), 2.55, 1.18, boxstyle="round,pad=0.14",
                            fc="#2a121b", ec=ROSE, lw=1.2)
    row2_m = FancyBboxPatch((3.65, 0.65), 2.55, 1.18, boxstyle="round,pad=0.14",
                            fc="#261f0d", ec=AMBER, lw=1.2, linestyle="--")
    row2_r = FancyBboxPatch((6.95, 0.65), 2.70, 1.18, boxstyle="round,pad=0.14",
                            fc="#2a121b", ec=ROSE, lw=1.2)
    for p in (row2_l, row2_m, row2_r):
        ax.add_patch(p)
    ax.text(1.62, 1.24, "$k\\geq 2$: $\\int_{\\alpha^\\vee}\\omega^{p,q}=0$", color=ROSE, fontsize=8.0, ha="center", va="center", fontweight="bold")
    ax.text(4.92, 1.24, "MISSING BRIDGE:\nNeeds $\\Sigma_c \\in R_G(s_k)$", color=AMBER, fontsize=7.8, ha="center", va="center", fontweight="bold")
    ax.text(8.30, 1.24, "Coherent ideal $\\mathcal{I}_Z$\n(no exp sequence!)", color=ROSE, fontsize=7.9, ha="center", va="center")
    ax.add_patch(FancyArrowPatch((2.95, 1.24), (3.60, 1.24), arrowstyle="->", mutation_scale=12, color=ROSE, lw=1.8, linestyle="--"))
    ax.add_patch(FancyArrowPatch((6.25, 1.24), (6.90, 1.24), arrowstyle="->", mutation_scale=12, color=AMBER, lw=1.8, linestyle="--"))
    ax.text(3.27, 1.56, "$\\times$", color=ROSE, fontsize=11, ha="center", fontweight="bold")


def build_panel_2a(ax):
    """3D complete-intersection fusion V(f1, f2) = Z^+ U_C Z_res with real intersection seam C."""
    style_3d_ax(
        ax,
        "2A. Liaison Sheet Fusion:  $V(f_1, f_2) = Z^+ \\cup_C Z_{\\mathrm{res}}$",
        "True intersection curve $C = Z^+ \\cap Z_{\\mathrm{res}}$ (yellow, $m=5$ vs dashed $m=2$)",
    )

    nr, nt = 34, 96
    r = np.linspace(0.05, 1.38, nr)
    th = np.linspace(0, 2 * np.pi, nt)
    R, TH = np.meshgrid(r, th)
    U = R * np.cos(TH)
    V = R * np.sin(TH)

    # Common base saddle h_0(u, v) and seam sign function psi_m(r, theta)
    h0 = 0.24 * (U**2 - V**2)
    m_hi = 5
    psi_hi = R - (0.78 + 0.19 * np.cos(m_hi * TH))

    Z_plus = h0 + 0.48 * psi_hi
    Z_res = h0 - 0.48 * psi_hi

    ax.plot_surface(U, V, Z_plus, color=CYAN, alpha=0.44, edgecolor="#0ea5e9", linewidth=0.12, antialiased=True)
    ax.plot_surface(U, V, Z_res, color=VIOLET, alpha=0.44, edgecolor="#7c3aed", linewidth=0.12, antialiased=True)

    # Exact intersection curve C_high: psi_hi = 0 => Z_plus == Z_res == h0
    tc = np.linspace(0, 2 * np.pi, 320)
    rc_hi = 0.78 + 0.19 * np.cos(m_hi * tc)
    uc_hi = rc_hi * np.cos(tc)
    vc_hi = rc_hi * np.sin(tc)
    zc_hi = 0.24 * (uc_hi**2 - vc_hi**2)
    ax.plot(uc_hi, vc_hi, zc_hi, color=YELLOW, linewidth=3.3, label="High $|\\Delta|$ seam ($m=5$)")

    # Low-|Delta| reference seam (m = 2) projected subtly as dashed white/amber ring
    rc_lo = 0.78 + 0.10 * np.cos(2 * tc)
    uc_lo = rc_lo * np.cos(tc)
    vc_lo = rc_lo * np.sin(tc)
    zc_lo = 0.24 * (uc_lo**2 - vc_lo**2) + 0.015
    ax.plot(uc_lo, vc_lo, zc_lo, color=EMERALD, linewidth=1.6, linestyle="--", alpha=0.92,
            label="Low $|\\Delta|$ seam ($m=2$)")

    ax.text2D(0.76, 0.72, "$Z^+$", transform=ax.transAxes, color=CYAN, fontsize=10, fontweight="bold",
              bbox=dict(boxstyle="round,pad=0.14", fc="#0b1524", ec=CYAN, alpha=0.88))
    ax.text2D(0.18, 0.30, "$Z_{\\mathrm{res}}$", transform=ax.transAxes, color=VIOLET, fontsize=10, fontweight="bold",
              bbox=dict(boxstyle="round,pad=0.14", fc="#181228", ec=VIOLET, alpha=0.88))
    ax.text2D(0.68, 0.16, "$C = Z^+ \\cap Z_{\\mathrm{res}}$", transform=ax.transAxes, color=YELLOW, fontsize=8.5,
              fontweight="bold", ha="center",
              bbox=dict(boxstyle="round,pad=0.18", fc="#1e1b10", ec=YELLOW, alpha=0.92))

    ax.legend(loc="upper left", fontsize=7.6, facecolor="#0b1220", edgecolor="#334155", labelcolor=FG)
    ax.set_xlim(-1.45, 1.45)
    ax.set_ylim(-1.45, 1.45)
    ax.set_zlim(-0.95, 0.95)
    ax.set_xlabel("$u$", color=MUTED, fontsize=7.5, labelpad=-2)
    ax.set_ylabel("$v$", color=MUTED, fontsize=7.5, labelpad=-2)
    ax.set_zlabel("$h$", color=MUTED, fontsize=7.5, labelpad=-2)
    ax.view_init(elev=27, azim=-42)


def build_panel_2b(ax):
    """Proved degree-growth law from ThreeGapMultiK3DworkAndDegreeBridge.lean."""
    ax.set_facecolor(BG_AX)
    ax.grid(True, color=GRID, linewidth=0.7, alpha=0.9)
    for sp in ax.spines.values():
        sp.set_edgecolor("#223047")

    disc = np.logspace(0.6, 4.2, 300)  # |Delta| from ~4 to ~16000
    # Normalized illustrative C_2 * C_1^2 = 1 matching Lean lower bound e > (|Delta|/C2 C1^2)^{1/2k}
    e_k2 = disc ** 0.25
    e_k3 = disc ** (1.0 / 6.0)
    deg_c = 0.72 * (disc ** 0.5)

    ax.loglog(disc, e_k2, color=CYAN, lw=2.6, label="$e_{\\min}(k=2) = |\\Delta|^{1/4}$ (fourfold)")
    ax.loglog(disc, e_k3, color=VIOLET, lw=2.3, linestyle="-.", label="$e_{\\min}(k=3) = |\\Delta|^{1/6}$ (sixfold)")

    # Fixed degree caps pierced as |Delta| -> inf
    caps = [
        (3.0, EMERALD, "Linear monad cap ($e=3$)"),
        (4.0, AMBER, "Single-fiber quartic wall ($e=4$)"),
        (6.0, ROSE, "Fixed-page WASM cap ($e=6$)"),
    ]
    for ycap, col, lbl in caps:
        ax.axhline(ycap, color=col, lw=1.4, linestyle="--", alpha=0.9)
        ax.text(4.8, ycap * 1.07, lbl, color=col, fontsize=7.8, fontweight="bold", va="bottom")

    # Highlight piercing points on k=2 curve
    for ycap, col, _ in caps:
        xp = ycap ** 4
        if xp <= disc[-1]:
            ax.scatter([xp], [ycap], color=col, s=50, zorder=5, edgecolor="#fff", lw=0.8)
            ax.text(xp, ycap * 0.78, f"$|\\Delta|>{int(xp)}$", color=col, fontsize=7.3, ha="center")

    # Secondary axis for yellow seam degree deg(C) ~ |Delta|^{1/2}
    ax2 = ax.twinx()
    ax2.set_yscale("log")
    ax2.loglog(disc, deg_c, color=YELLOW, lw=2.0, linestyle=":", label="$\\deg(C) \\propto |\\Delta|^{1/2}$")
    ax2.set_ylabel("Seam degree $\\deg(C)$ (dashed yellow)", color=YELLOW, fontsize=8.4)
    ax2.tick_params(colors=YELLOW, labelsize=7.5)
    ax2.spines["right"].set_edgecolor("#4b4620")
    ax2.spines["top"].set_visible(False)
    ax2.spines["left"].set_visible(False)
    ax2.spines["bottom"].set_visible(False)

    ax.set_title(
        "2B. Proved Degree Floor:  $e > (|\\Delta| / C_2 C_1^2)^{1/2k}$",
        color=FG, fontsize=10.8, fontweight="bold", pad=22, loc="left",
    )
    ax.text(
        0.0, 1.018,
        "No fixed-degree cap survives $|\\Delta| \\to \\infty$  (ThreeGapMultiK3DworkAndDegreeBridge.lean)",
        transform=ax.transAxes, color=MUTED, fontsize=7.8, va="bottom",
    )
    ax.set_xlabel("Hodge discriminant $|\\Delta| = |\\langle \\Sigma_c, \\Sigma_c \\rangle|$", color=FG, fontsize=8.6)
    ax.set_ylabel("Minimal generator degree $e_{\\min}$", color=CYAN, fontsize=8.6)
    ax.tick_params(axis="both", which="both", colors=MUTED, labelsize=7.5)
    ax.set_xlim(disc[0], disc[-1])
    ax.set_ylim(1.1, 16.0)

    # Combined legend
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, loc="upper left", fontsize=7.4,
              facecolor="#0b1220", edgecolor="#334155", labelcolor=FG)


def build_panel_2c(ax):
    """3D Moduli period-energy terrain E(t1, t2) showing connected NL valley vs orphan crater."""
    style_3d_ax(
        ax,
        "2C. Moduli Energy $\\mathcal{E}(t) = \\|\\int_{\\alpha^\\vee}\\omega^{3,1}(t)\\|^2$",
        "Connected anchor valley ($\\mathcal{E}=0$) vs isolated high-$|\\Delta|$ NL orphan crater",
    )

    x = np.linspace(-2.1, 2.1, 64)
    y = np.linspace(-1.8, 1.8, 64)
    X, Y = np.meshgrid(x, y)

    # Connected NL valley curving on left (x ≈ -0.95 + 0.25*sin(1.4*y))
    dist_valley = np.abs(X + 0.92 - 0.26 * np.sin(1.35 * Y))
    E_base = 0.85 * (1.0 - np.exp(-2.8 * dist_valley**2))

    # Isolated orphan crater centered at (1.05, 0.22), ringed 360 deg by a positive energy ridge E > 0
    r_orph = np.sqrt((X - 1.05) ** 2 + (Y - 0.22) ** 2)
    wall = 1.18 * np.exp(-((r_orph - 0.62) / 0.26) ** 2)
    crater_dip = 1.0 - 0.99 * np.exp(-(r_orph / 0.28) ** 2)
    # Blend terrain cleanly so valley stays E=0 and orphan stays E=0 inside a raised barrier
    blend = 1.0 / (1.0 + np.exp(-4.2 * (X - 0.08)))
    E = (1.0 - blend) * E_base + blend * (0.28 + wall) * crater_dip
    E = np.maximum(E, 0.0)

    ax.plot_surface(
        X, Y, E, cmap="magma", alpha=0.88, edgecolor="#111827", linewidth=0.15, antialiased=True,
        vmin=0.0, vmax=1.55
    )

    # Connected NL anchor path along valley bottom
    yp = np.linspace(-1.6, 1.6, 80)
    xp = -0.92 + 0.26 * np.sin(1.35 * yp)
    zp = np.full_like(yp, 0.03)
    ax.plot(xp, yp, zp, color=EMERALD, lw=3.0, label="Connected NL locus ($\\mathcal{E}=0$)")
    ax.scatter([xp[18]], [yp[18]], [0.06], color=CYAN, s=78, edgecolor="#fff", lw=1.0, depthshade=False)
    ax.text2D(0.18, 0.24, "CM / Kummer\nAnchor ($\\mathcal{E}=0$)", transform=ax.transAxes, color=CYAN, fontsize=7.7,
              fontweight="bold", ha="center", zorder=30,
              bbox=dict(boxstyle="round,pad=0.18", fc="#0a1929", ec=CYAN, alpha=0.95))

    # Isolated orphan point inside crater + barrier ring
    ax.scatter([1.05], [0.22], [0.06], color=YELLOW, s=82, edgecolor="#fff", lw=1.0, depthshade=False)
    ax.text2D(0.76, 0.84, "NL Orphan\n($\\mathcal{E}=0$ inside crater)", transform=ax.transAxes, color=YELLOW, fontsize=7.8,
              fontweight="bold", ha="center", zorder=30,
              bbox=dict(boxstyle="round,pad=0.18", fc="#241c09", ec=YELLOW, alpha=0.95))

    th_r = np.linspace(0, 2 * np.pi, 100)
    xr = 1.05 + 0.62 * np.cos(th_r)
    yr = 0.22 + 0.62 * np.sin(th_r)
    zr = np.full_like(th_r, 1.44)
    ax.plot(xr, yr, zr, color=ROSE, lw=2.0, linestyle="--", alpha=0.95)
    ax.text2D(0.30, 0.78, "$\\mathcal{E}>0$ wall\n(no GM path)", transform=ax.transAxes, color=ROSE, fontsize=7.6,
              fontweight="bold", ha="center", zorder=30,
              bbox=dict(boxstyle="round,pad=0.16", fc="#261219", ec=ROSE, alpha=0.95))

    ax.set_xlim(-2.1, 2.1)
    ax.set_ylim(-1.8, 1.8)
    ax.set_zlim(0.0, 1.80)
    ax.set_xlabel("Moduli $t_1$", color=MUTED, fontsize=7.5, labelpad=-2)
    ax.set_ylabel("Moduli $t_2$", color=MUTED, fontsize=7.5, labelpad=-2)
    ax.set_zlabel("$\\mathcal{E}(t)$", color=MUTED, fontsize=7.5, labelpad=-2)
    ax.view_init(elev=30, azim=-56)


def main():
    fig = plt.figure(figsize=(18.6, 11.4), facecolor=BG_FIG)
    fig.suptitle(
        "Geometric Anatomy of Gap 1 (Stein Cover $k=1 \\to k \\geq 2$)  &  Gap 3 (Liaison Seam $C = Z^+ \\cap Z_{\\mathrm{res}}$ & NL Orphans)",
        color=FG, fontsize=15.0, fontweight="bold", y=0.972,
    )
    fig.text(
        0.5, 0.938,
        "Row 1: Abelian Riemann-helix closure ($k=1$) vs non-abelian $\\mathrm{GL}_r(\\mathcal{O}_X)$ commutator tear & missing $\\Sigma_c$ ($k \\geq 2$)   |   "
        "Row 2: Complete-intersection fusion seam $C$, proved $|\\Delta|^{1/2k}$ degree wall, and disconnected moduli orphans",
        color=MUTED, fontsize=9.8, ha="center",
    )

    gs = GridSpec(2, 3, figure=fig, left=0.032, right=0.962, top=0.865, bottom=0.082,
                  wspace=0.16, hspace=0.31)

    ax1a = fig.add_subplot(gs[0, 0], projection="3d")
    ax1b = fig.add_subplot(gs[0, 1], projection="3d")
    ax1c = fig.add_subplot(gs[0, 2])
    ax2a = fig.add_subplot(gs[1, 0], projection="3d")
    ax2b = fig.add_subplot(gs[1, 1])
    ax2c = fig.add_subplot(gs[1, 2], projection="3d")

    build_panel_1a(ax1a)
    build_panel_1b(ax1b)
    build_panel_1c(ax1c)
    build_panel_2a(ax2a)
    build_panel_2b(ax2b)
    build_panel_2c(ax2c)

    fig.text(
        0.5, 0.014,
        "Proved bounds: R2.H1.R2.H2.R1.H4.R1 (C-biduality on Stein 2-cocycles) & ThreeGapMultiK3DworkAndDegreeBridge.lean ($e > (|\\Delta|/C_2 C_1^2)^{1/2k}$).   "
        "Open Clay gaps: functorial $\\int\\omega^{p,q}=0 \\Rightarrow \\mathcal{I}_Z$ ($k\\geq 2$) and ruling out high-$|\\Delta|$ disconnected NL orphans.",
        color="#64748b", fontsize=8.4, ha="center",
    )

    ARTIFACT_OUT.parent.mkdir(parents=True, exist_ok=True)
    MATH_OUT.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(ARTIFACT_OUT, dpi=200, facecolor=BG_FIG)
    fig.savefig(MATH_OUT, dpi=200, facecolor=BG_FIG)
    plt.close(fig)
    print(f"Saved: {ARTIFACT_OUT} ({ARTIFACT_OUT.stat().st_size} bytes)")
    print(f"Saved: {MATH_OUT} ({MATH_OUT.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
