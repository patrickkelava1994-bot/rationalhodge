#!/usr/bin/env python3
"""
pythagorean_vortex_demo.py

Exact rational Pythagorean-Cayley sigmoid vortex:
    w_n = (3/4 + i)^n  in Q(i)        (|w_0| = 5/4, arg(w_0)/pi irrational)
    a_n = g(w_n) = 1 + 4*w_n/(w_n+1)  in Q(i)  (spirals into squashed infinity a = 5)
    f1'(z_n) = (a_n - 1)(5 - a_n)/4   in Q(i)  (purely rational sigmoid gradient)

Paired with a dyadic rational zoom tree locking onto the real fixed point
a* ~= 4.9724869 of h(a) = ln((a - 1)/(5 - a)) - a = 0 right next to a = 5.

Emits:
  - pythagorean_vortex.csv : exact rational coordinates, gradients & dyadic zoom brackets
  - pythagorean_vortex.gif : 2-panel dark-mode animation (global bipolar view + live zoom)

Dependencies: numpy, matplotlib, pillow
Usage:
    python3 pythagorean_vortex_demo.py
"""
import csv
import math
from fractions import Fraction

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
from matplotlib.animation import FuncAnimation, PillowWriter


# ---------------------------------------------------------------------------
# 1. Exact Gaussian-Rational Arithmetic Q(i) & Cayley-Sigmoid Map
# ---------------------------------------------------------------------------

def g_mul(z1, z2):
    a, b = z1
    c, d = z2
    return (a * c - b * d, a * d + b * c)


def g_pow(z, n):
    """Exact integer power of Gaussian rational z = (re, im), supporting n < 0."""
    if n == 0:
        return (Fraction(1), Fraction(0))
    if n < 0:
        a, b = z
        norm2 = a * a + b * b
        z = (a / norm2, -b / norm2)
        n = -n
    res = (Fraction(1), Fraction(0))
    base = z
    while n > 0:
        if n & 1:
            res = g_mul(res, base)
        base = g_mul(base, base)
        n >>= 1
    return res


def cayley_sigmoid_exact(w):
    """g(w) = 1 + 4*w / (w + 1) in exact Q(i)."""
    u, v = w
    den = (u + 1) * (u + 1) + v * v
    a_re = Fraction(1) + 4 * (u * (u + 1) + v * v) / den
    a_im = 4 * v / den
    return (a_re, a_im)


def sigmoid_gradient_exact(a):
    """Exact rational gradient f1'(z) = (a - 1)*(5 - a) / 4 in Q(i)."""
    ar, ai = a
    p = (ar - 1, ai)
    q = (5 - ar, -ai)
    pr, pi = g_mul(p, q)
    return (pr / 4, pi / 4)


def dist_to_5_sq_exact(a):
    """Exact squared Euclidean distance |5 - a|^2 in Q."""
    ar, ai = a
    return (5 - ar) * (5 - ar) + ai * ai


def short_frac(f, max_len=16):
    s = f"{f.numerator}/{f.denominator}" if f.denominator != 1 else f"{f.numerator}"
    return s if len(s) <= max_len else s[:max_len - 3] + "..."


# ---------------------------------------------------------------------------
# 2. Build Vortex Trajectory + Synchronized Dyadic Zoom Tree
# ---------------------------------------------------------------------------

def build_vortex_and_zoom(n_min=-10, n_max=25):
    """Compute exact rational vortex points for n in [n_min, n_max] and a
       synchronized dyadic zoom tree isolating a* of ln((a-1)/(5-a)) - a = 0."""
    w0 = (Fraction(3, 4), Fraction(1, 1))  # (3, 4, 5) Pythagorean seed: |w0| = 5/4
    n_vals = list(range(n_min, n_max + 1))

    # Dyadic zoom tree on [3, 5) for h(a) = ln((a-1)/(5-a)) - a = 0
    # h'(a) = 4 / ((a - 1)*(5 - a)) - 1 > 0 strictly on (3, 5)
    lo = Fraction(3, 1)
    hi = Fraction(5, 1)

    records = []
    for step_idx, n in enumerate(n_vals):
        w = g_pow(w0, n)
        a = cayley_sigmoid_exact(w)
        grad = sigmoid_gradient_exact(a)
        d5_sq = dist_to_5_sq_exact(a)

        # Advance dyadic zoom once per frame starting from step 0 (capped at depth 24)
        mid = (lo + hi) / 2
        mid_f = float(mid)
        h_mid = math.log((mid_f - 1.0) / (5.0 - mid_f)) - mid_f
        h_grad_exact = Fraction(4, 1) / ((mid - 1) * (5 - mid)) - 1

        rec = {
            "step": step_idx,
            "n": n,
            "w_re_exact": str(w[0]),
            "w_im_exact": str(w[1]),
            "a_re_exact": str(a[0]),
            "a_im_exact": str(a[1]),
            "a_re_float": float(a[0]),
            "a_im_float": float(a[1]),
            "a_re_short": short_frac(a[0]),
            "a_im_short": short_frac(a[1]),
            "grad_re_exact": str(grad[0]),
            "grad_im_exact": str(grad[1]),
            "grad_abs_float": math.hypot(float(grad[0]), float(grad[1])),
            "dist5_sq_exact": str(d5_sq),
            "dist5_float": math.sqrt(float(d5_sq)),
            "x_real_equiv": n * math.log(5.0 / 4.0),
            "zoom_lo_exact": str(lo),
            "zoom_hi_exact": str(hi),
            "zoom_lo_float": float(lo),
            "zoom_hi_float": float(hi),
            "zoom_mid_exact": str(mid),
            "zoom_h_mid": h_mid,
            "zoom_h_grad_exact": str(h_grad_exact),
            "zoom_h_grad_float": float(h_grad_exact),
        }
        records.append(rec)

        if step_idx < 24:
            if h_mid < 0.0:
                lo = mid
            else:
                hi = mid

    return records


def write_csv(records, csv_path="pythagorean_vortex.csv"):
    fieldnames = [
        "step", "n",
        "w_re_exact", "w_im_exact",
        "a_re_exact", "a_im_exact", "a_re_float", "a_im_float",
        "grad_re_exact", "grad_im_exact", "grad_abs_float",
        "dist5_sq_exact", "dist5_float", "x_real_equiv",
        "zoom_lo_exact", "zoom_hi_exact", "zoom_mid_exact",
        "zoom_h_mid", "zoom_h_grad_exact",
    ]
    with open(csv_path, "w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=fieldnames)
        writer.writeheader()
        for r in records:
            writer.writerow({k: r[k] for k in fieldnames})
    print(f"Wrote {len(records)} exact rational vortex & zoom rows -> {csv_path}")


# ---------------------------------------------------------------------------
# 3. Render 2-Panel Dark-Mode Animation (Global Bipolar + Live Singularity Zoom)
# ---------------------------------------------------------------------------

def render_animation(records, gif_path="pythagorean_vortex.gif", fps=6):
    # Smooth continuous spiral reference curve: g((5/4 * exp(i*atan(4/3)))^t)
    theta0 = math.atan2(4.0, 3.0)
    r0 = 5.0 / 4.0
    t_dense = np.linspace(records[0]["n"], records[-1]["n"], 1600)
    w_dense = (r0 ** t_dense) * np.exp(1j * theta0 * t_dense)
    a_dense = 1.0 + 4.0 * w_dense / (w_dense + 1.0)

    a_re = np.array([r["a_re_float"] for r in records])
    a_im = np.array([r["a_im_float"] for r in records])

    # Certified fixed-point roots of z = f1(z) in the a-plane (a* = z*)
    a_star_real = 4.9724869
    a_star_cplx = (-0.70547805, 2.5795851)

    bg, panel_bg, fg, grid_col = "#0d1117", "#161b22", "#e6edf3", "#30363d"
    c_spiral, c_vortex, c_cut, c_root, c_box = "#388bfd", "#58a6ff", "#f85149", "#3fb950", "#d2a8ff"

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.5, 6.2), dpi=120)
    fig.patch.set_facecolor(bg)
    fig.subplots_adjust(left=0.06, right=0.97, top=0.86, bottom=0.11, wspace=0.22)

    # --- Panel 1: Global Bipolar a-Plane ---
    ax1.set_facecolor(panel_bg)
    ax1.plot([-2.5, 1.0], [0, 0], color=c_cut, lw=3.0, label=r"Branch cuts $(-\infty,1]\cup[5,\infty)$")
    ax1.plot([5.0, 7.5], [0, 0], color=c_cut, lw=3.0)
    ax1.plot(a_dense.real, a_dense.imag, color=c_spiral, alpha=0.22, lw=1.2)
    ax1.scatter([1.0, 3.0, 5.0], [0.0, 0.0, 0.0], color=["#ffa657", "#ffffff", c_cut], s=48, zorder=5)
    ax1.scatter([a_star_real, a_star_cplx[0], a_star_cplx[0]],
                [0.0, a_star_cplx[1], -a_star_cplx[1]],
                color=c_root, marker="*", s=110, zorder=6, label=r"Roots of $z = f_1(z)$")
    ax1.set_xlim(-2.2, 6.8)
    ax1.set_ylim(-3.6, 3.6)
    ax1.set_title(r"1. Exact Rational Pythagorean Vortex $a_n = g((\frac{3}{4}+i)^n)$",
                  color=fg, fontsize=11, fontweight="bold")
    ax1.set_xlabel(r"$\mathrm{Re}(a)$", color=fg)
    ax1.set_ylabel(r"$\mathrm{Im}(a)$", color=fg)
    ax1.tick_params(colors=fg)
    ax1.grid(color=grid_col, alpha=0.35)
    ax1.legend(facecolor=bg, edgecolor=grid_col, labelcolor=fg, fontsize=8, loc="upper left")

    trail1, = ax1.plot([], [], color=c_vortex, lw=1.6, alpha=0.85)
    pts1 = ax1.scatter([], [], color=c_vortex, s=26, zorder=4)
    head1 = ax1.scatter([], [], color="#ffdf5d", edgecolor="#000000", s=85, zorder=7)
    hud1 = ax1.text(0.03, 0.04, "", transform=ax1.transAxes, color=fg, fontsize=8.3,
                    family="monospace", verticalalignment="bottom",
                    bbox=dict(boxstyle="round,pad=0.35", facecolor=bg, edgecolor=grid_col, alpha=0.9))

    # --- Panel 2: Live Singularity Zoom Camera into a = 5 & Dyadic Root Lockpick ---
    ax2.set_facecolor(panel_bg)
    ax2.plot([5.0, 7.5], [0, 0], color=c_cut, lw=3.0)
    ax2.plot(a_dense.real, a_dense.imag, color=c_spiral, alpha=0.28, lw=1.3)
    ax2.scatter([5.0], [0.0], color=c_cut, s=60, zorder=6, label=r"Squashed infinity $a = 5$")
    ax2.scatter([a_star_real], [0.0], color=c_root, marker="*", s=140, zorder=7,
                label=r"Fixed point $a^* \approx 4.972487$")
    trail2, = ax2.plot([], [], color=c_vortex, lw=1.8, alpha=0.9)
    pts2 = ax2.scatter([], [], color=c_vortex, s=34, zorder=5)
    head2 = ax2.scatter([], [], color="#ffdf5d", edgecolor="#000000", s=95, zorder=8)
    zoom_box = patches.Rectangle((3.0, -0.5), 2.0, 1.0, linewidth=1.8,
                                 edgecolor=c_box, facecolor=c_box, alpha=0.20, zorder=4,
                                 label=r"Dyadic $\mathbb{Q}$-zoom bracket $[a_L, a_R]$")
    ax2.add_patch(zoom_box)
    ax2.set_title(r"2. Live Singularity Zoom ($a \to 5$) & Dyadic Root Bracket",
                  color=fg, fontsize=11, fontweight="bold")
    ax2.set_xlabel(r"$\mathrm{Re}(a)$", color=fg)
    ax2.set_ylabel(r"$\mathrm{Im}(a)$", color=fg)
    ax2.tick_params(colors=fg)
    ax2.grid(color=grid_col, alpha=0.35)
    ax2.legend(facecolor=bg, edgecolor=grid_col, labelcolor=fg, fontsize=8, loc="upper left")
    hud2 = ax2.text(0.03, 0.04, "", transform=ax2.transAxes, color=fg, fontsize=8.3,
                    family="monospace", verticalalignment="bottom",
                    bbox=dict(boxstyle="round,pad=0.35", facecolor=bg, edgecolor=grid_col, alpha=0.9))

    suptitle = fig.suptitle("", color=fg, fontsize=13, fontweight="bold", y=0.95)

    def update(frame):
        r = records[frame]
        xs, ys = a_re[:frame + 1], a_im[:frame + 1]

        # Update Panel 1
        trail1.set_data(xs, ys)
        pts1.set_offsets(np.column_stack([xs, ys]))
        head1.set_offsets([[xs[-1], ys[-1]]])
        hud1.set_text(
            f"n = {r['n']:+3d}   |5 - a_n| = {r['dist5_float']:.5e}\n"
            f"Re(a_n) = {r['a_re_short']}\n"
            f"Im(a_n) = {r['a_im_short']}\n"
            f"|f1'(z_n)| = {r['grad_abs_float']:.5e}"
        )

        # Update Panel 2 dynamic zoom window around a = 5
        trail2.set_data(xs, ys)
        pts2.set_offsets(np.column_stack([xs, ys]))
        head2.set_offsets([[xs[-1], ys[-1]]])

        zoom_k = max(0, frame - 8)
        span = max(0.045, 2.3 * (0.83 ** zoom_k))
        ax2.set_xlim(5.0 - 1.35 * span, 5.0 + 0.45 * span)
        ax2.set_ylim(-0.90 * span, 0.90 * span)

        lo_f, hi_f = r["zoom_lo_float"], r["zoom_hi_float"]
        box_h = max(0.06 * span, (hi_f - lo_f) * 0.65)
        zoom_box.set_xy((lo_f, -box_h / 2.0))
        zoom_box.set_width(hi_f - lo_f)
        zoom_box.set_height(box_h)

        hud2.set_text(
            f"Dyadic bracket: [{r['zoom_lo_exact']}, {r['zoom_hi_exact']}]\n"
            f"Width = {hi_f - lo_f:.6e}\n"
            f"h(mid) = {r['zoom_h_mid']:+.5e}\n"
            f"Exact rational h'(mid) ~= {r['zoom_h_grad_float']:.3f}"
        )
        suptitle.set_text(
            f"Exact Rational Pythagorean-Sigmoid Vortex & Dyadic Zoom Lockpick  (Step {frame + 1}/{len(records)}, n = {r['n']:+d})"
        )
        return trail1, pts1, head1, hud1, trail2, pts2, head2, zoom_box, hud2, suptitle

    anim = FuncAnimation(fig, update, frames=len(records), interval=int(1000 / fps), blit=False)
    anim.save(gif_path, writer=PillowWriter(fps=fps), savefig_kwargs={"facecolor": bg})
    plt.close(fig)
    print(f"Saved vortex animation ({len(records)} frames @ {fps} fps) -> {gif_path}")


if __name__ == "__main__":
    recs = build_vortex_and_zoom(n_min=-10, n_max=25)
    write_csv(recs, "pythagorean_vortex.csv")
    render_animation(recs, "pythagorean_vortex.gif", fps=6)
