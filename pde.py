#!/usr/bin/env python3
"""
pde.py — Interactive + Animated GIF 3-Perspective PDE & Partial-Certificate Dashboard
Usage:
  python3 pde.py          # headless: exports hodge_pde_perspectives.png + hodge_pde_vortex.gif (no Qt warning)
  python3 pde.py --show   # interactive Wayland window + exports PNG & GIF
"""
import argparse
import heapq
import os
import sys

# Fix Wayland Qt warning BEFORE importing matplotlib
SHOW_INTERACTIVE = "--show" in sys.argv
if SHOW_INTERACTIVE:
    os.environ.setdefault("QT_QPA_PLATFORM", "wayland")

import matplotlib
if not SHOW_INTERACTIVE:
    matplotlib.use("Agg")

import numpy as np
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, PillowWriter
from matplotlib.patches import Rectangle


def lex_dijkstra(edges, start, goal):
    adj = {}
    for u, v, name, b, r, w in edges:
        adj.setdefault(u, []).append((v, name, b, r, w))
    pq = [((0, 0, 0.0), start, [])]
    best = {start: (0, 0, 0.0)}
    while pq:
        sc, u, path = heapq.heappop(pq)
        if u == goal:
            return sc, path
        if sc > best.get(u, (10**9, 10**9, 1e18)):
            continue
        for v, name, b, r, w in adj.get(u, []):
            ns = (sc[0] + b, sc[1] + r, sc[2] + w)
            if ns < best.get(v, (10**9, 10**9, 1e18)):
                best[v] = ns
                heapq.heappush(pq, (ns, v, path + [(u, v, name, b, r, w)]))
    return None, []


def build_figure():
    fig, axes = plt.subplots(1, 3, figsize=(18, 5.6), dpi=130)
    fig.suptitle("Hodge Dungeon — Live PDE Vortex, Picard–Fuchs Phase Space & Certificate Graph",
                 fontsize=13, fontweight="bold")

    # ------------------------------------------------------------------
    # PANEL 1: Animated Vortical Sigmoid Intersection g_alpha(z)
    # ------------------------------------------------------------------
    ax1 = axes[0]
    re = np.linspace(-1.5, 1.8, 220)
    im = np.linspace(-1.6, 1.6, 220)
    X, Y = np.meshgrid(re, im)
    Z = X + 1j * Y
    exp_neg_Z = np.exp(-Z)

    def eval_vortex(alpha):
        r1 = (1.0 + 0.5j) * np.exp(1j * alpha)
        r2 = 0.3 * np.exp(-1j * alpha)
        r3 = -0.8
        P = (Z - r1) * (Z - r2) * (Z - r3)
        return (P - 1.0) * exp_neg_Z + (P - 5.0), [r1, r2, r3]

    G0, roots0 = eval_vortex(0.0)
    im1 = ax1.imshow(
        np.angle(G0),
        extent=[re[0], re[-1], im[0], im[-1]],
        origin="lower",
        cmap="twilight",
        aspect="auto",
        vmin=-np.pi,
        vmax=np.pi,
    )
    root_pts, = ax1.plot([r.real for r in roots0], [r.imag for r in roots0],
                         "o", color="#00ff88", ms=6, mec="black", label="Polynomial roots")
    title1 = ax1.set_title("1. Vortical Sigmoid Intersection\nViewport angle α = 0.00 rad")
    ax1.set_xlabel("Re(z)")
    ax1.set_ylabel("Im(z)")
    ax1.legend(loc="upper right", fontsize=7.5)
    plt.colorbar(im1, ax=ax1, fraction=0.046, pad=0.04, label="arg g_α(z) [rad]")

    # ------------------------------------------------------------------
    # PANEL 2: Wall-1 2-Parameter Picard-Fuchs Phase Space + Moving Probe
    # ------------------------------------------------------------------
    ax2 = axes[1]
    psi_v = np.linspace(-0.95, 0.95, 240)
    phi_v = np.linspace(-3.0, 3.0, 240)
    PSI, PHI = np.meshgrid(psi_v, phi_v)
    Delta1 = (PHI + 16.0 * PSI**5) ** 2 - 1.0
    im2 = ax2.imshow(
        np.log10(np.abs(Delta1) + 1e-4),
        extent=[psi_v[0], psi_v[-1], phi_v[0], phi_v[-1]],
        origin="lower",
        cmap="magma",
        aspect="auto",
    )
    ax2.contour(PSI, PHI, Delta1, levels=[0.0], colors=["#00e5ff"], linewidths=1.8)
    ax2.plot(psi_v, (8.0 - 3.0 * psi_v**5) / 8.0, "--", color="#ffe066", lw=1.6, label=r"$8\phi+3\psi^5=+8$")
    ax2.plot(psi_v, (-8.0 - 3.0 * psi_v**5) / 8.0, ":", color="#ff9966", lw=1.6, label=r"$8\phi+3\psi^5=-8$")
    ax2.axvline(0.0, color="#66ff99", lw=1.0, alpha=0.8, label=r"$\psi=0\;({}_2F_1)$")
    ax2.axhline(0.0, color="#99ccff", lw=1.0, alpha=0.8, label=r"$\phi=0\;({}_5F_4)$")
    probe_dot, = ax2.plot([0.0], [1.0], "o", color="#00ff88", ms=8, mec="black", zorder=5, label="Jumping-curve probe")
    ax2.set_ylim(-3.0, 3.0)
    ax2.set_title("2. Wall-1 Picard–Fuchs PDE Phase Space\nConifold (cyan) + Jumping Curves")
    ax2.set_xlabel(r"$\psi$")
    ax2.set_ylabel(r"$\phi$")
    ax2.legend(loc="upper right", fontsize=7.2, framealpha=0.85)
    plt.colorbar(im2, ax=ax2, fraction=0.046, pad=0.04, label=r"$\log_{10}|\Delta_1(\psi,\phi)|$")

    # ------------------------------------------------------------------
    # PANEL 3: Lexicographic Partial-Certificate Reduction Graph
    # ------------------------------------------------------------------
    ax3 = axes[2]
    nodes = {
        "START": (0.05, 0.50),
        "Wannerer\nU2m1+U2m2\n(h16+h23)": (0.42, 0.88),
        "Sigmoid\nDarboux\n(h22)": (0.42, 0.65),
        "W1 80.2%\n+5D PF\n(h18,20,21)": (0.42, 0.36),
        "W1 Full\nGHC": (0.86, 0.36),
        "HC 3D Prym\nQ(√-3)\n(h14,18,19)": (0.42, 0.12),
        "Full\nMillennium\nHC": (0.86, 0.12),
    }
    edges = [
        ("START", "Wannerer\nU2m1+U2m2\n(h16+h23)", "verified", 0, 0, 2.0),
        ("START", "Sigmoid\nDarboux\n(h22)", "verified", 0, 0, 1.0),
        ("START", "W1 80.2%\n+5D PF\n(h18,20,21)", "partial (r=424)", 0, 424, 3.0),
        ("W1 80.2%\n+5D PF\n(h18,20,21)", "W1 Full\nGHC", "OPEN (b=1)", 1, 0, 10.0),
        ("START", "HC 3D Prym\nQ(√-3)\n(h14,18,19)", "verified", 0, 0, 3.0),
        ("HC 3D Prym\nQ(√-3)\n(h14,18,19)", "Full\nMillennium\nHC", "OPEN (b=2)", 2, 0, 20.0),
    ]
    for u, v, lbl, b, r, w in edges:
        x0, y0 = nodes[u]
        x1, y1 = nodes[v]
        color = "#d62728" if b > 0 else ("#ff9800" if r > 0 else "#2ca02c")
        style = "--" if b > 0 else "-"
        ax3.annotate("", xy=(x1, y1), xytext=(x0, y0),
                     arrowprops=dict(arrowstyle="->", color=color, lw=2.0, ls=style, shrinkA=24, shrinkB=28))
        ax3.text(0.5 * (x0 + x1), 0.5 * (y0 + y1) + 0.03, lbl,
                 fontsize=7.3, color=color, ha="center", fontweight="bold")
    for name, (x, y) in nodes.items():
        is_open = "Full" in name
        fc = "#ffe5e5" if is_open else ("#e8f5e9" if "START" not in name else "#e3f2fd")
        ec = "#d62728" if is_open else "#1b5e20"
        ax3.text(x, y, name, ha="center", va="center", fontsize=7.5, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.32", facecolor=fc, edgecolor=ec, lw=1.4))
    ax3.set_xlim(-0.08, 1.02)
    ax3.set_ylim(-0.02, 1.02)
    ax3.axis("off")
    ax3.set_title("3. Partial-Certificate Dijkstra Graph\nGreen=Verified | Orange=Partial | Red=Open Cut")

    plt.tight_layout()
    return fig, eval_vortex, im1, root_pts, title1, probe_dot, edges


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--show", action="store_true", help="Open interactive Wayland window")
    parser.add_argument("--frames", type=int, default=48, help="Number of GIF frames")
    parser.add_argument("--fps", type=int, default=16, help="GIF frames per second")
    args = parser.parse_args()

    fig, eval_vortex, im1, root_pts, title1, probe_dot, edges = build_figure()
    fig.savefig("hodge_pde_perspectives.png", dpi=150)
    print("Saved hodge_pde_perspectives.png")

    def update(frame):
        alpha = 2.0 * np.pi * frame / args.frames
        G, roots = eval_vortex(alpha)
        im1.set_data(np.angle(G))
        root_pts.set_data([r.real for r in roots], [r.imag for r in roots])
        title1.set_text(f"1. Vortical Sigmoid Intersection\nViewport angle α = {alpha:.2f} rad")

        psi_cur = 0.85 * np.sin(alpha)
        phi_cur = (8.0 - 3.0 * psi_cur**5) / 8.0
        probe_dot.set_data([psi_cur], [phi_cur])
        return im1, root_pts, title1, probe_dot

    anim = FuncAnimation(fig, update, frames=args.frames, interval=int(1000 / args.fps), blit=False)
    anim.save("hodge_pde_vortex.gif", writer=PillowWriter(fps=args.fps))
    print("Saved hodge_pde_vortex.gif")

    for tgt in ["Wannerer\nU2m1+U2m2\n(h16+h23)", "W1 Full\nGHC", "Full\nMillennium\nHC"]:
        sc, _ = lex_dijkstra(edges, "START", tgt)
        print(f"  Lex-Dijkstra START -> {tgt.replace(chr(10), ' '):30s}: barriers={sc[0]}, residual_dim={sc[1]}, cost={sc[2]:.1f}")

    if args.show:
        plt.show()


if __name__ == "__main__":
    main()
