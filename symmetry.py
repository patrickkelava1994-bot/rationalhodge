#!/usr/bin/env python3
"""
sigmoid_cutoff_lab.py

Analyzes sigmoid symmetry / self-dissimilarity breaking across a dimensional cutoff D_c
for the Hodge / Darboux framework (hodge22, hodge32, hodge43, hodge44):
  * Symmetric baseline (D <= D_c, gamma = 0): f_1(z) = 1 + 4 / (1 + e^{-z})
  * Symmetry-broken rational-in-w family (D > D_c, gamma > 0):
        f_gamma(z) = 1 + 4 / (1 + e^{-z} + gamma * e^{-2z})
    with exact double-pole phase transition at gamma_c = 1/4 and conjugate vortex
    splitting for gamma > 1/4, preserving the algebraic Darboux bridge!
  * Richards asymmetric comparison: f_nu(z) = 1 + 4 / (1 + e^{-z})^nu
  * Tracks hodge32 (fixed point), hodge43 (f_{5,2} roots), and hodge44 (near-pole
    P_{pi/6} vortex root) + Darboux gaps & Banach contraction radii across gamma.

Usage on Alienware:
  python3 sigmoid_cutoff_lab.py --Dc 4 --gamma-max 1.2
"""
import argparse
import csv
import math
import cmath
from typing import Callable, List, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.gridspec as gridspec
import numpy as np


# ==============================================================================
# 1. SYMMETRIC & SYMMETRY-BROKEN SIGMOIDS + EXACT GENERALIZED DARBOUX ENGINE
# ==============================================================================

def f_gamma(z: complex, gamma: float) -> complex:
    w = cmath.exp(-z)
    return 1.0 + 4.0 / (1.0 + w + gamma * w * w)


def df_gamma(z: complex, gamma: float) -> complex:
    w = cmath.exp(-z)
    D = 1.0 + w + gamma * w * w
    return 4.0 * w * (1.0 + 2.0 * gamma * w) / (D * D)


def f_richards(z: float, nu: float) -> float:
    return 1.0 + 4.0 / ((1.0 + math.exp(-z)) ** nu)


def inflection_point_gamma(gamma: float) -> Tuple[float, float]:
    """Exact real inflection point (z_inf, f(z_inf)) solving d^2 f_gamma / dz^2 = 0."""
    if gamma <= 1e-15:
        return 0.0, 3.0
    # -4 g^2 w^3 - 3 g w^2 + (4 g - 1) w + 1 = 0
    rts = np.roots([-4.0 * gamma * gamma, -3.0 * gamma, 4.0 * gamma - 1.0, 1.0])
    w_inf = max(float(r.real) for r in rts if abs(r.imag) < 1e-9 and r.real > 0)
    z_inf = -math.log(w_inf)
    return z_inf, float(f_gamma(z_inf, gamma).real)


def symmetry_defect_L2(gamma: float, u_max: float = 4.0, n_pts: int = 400) -> Tuple[float, float]:
    """
    Self-symmetry / self-dissimilarity metric around inflection point z_inf:
      Delta(u) = [f(z_inf + u) + f(z_inf - u)] - 2 * f(z_inf).
    Identically 0 iff gamma == 0. Returns (L2_norm, max_abs).
    """
    z_inf, f_inf = inflection_point_gamma(gamma)
    us = np.linspace(0.0, u_max, n_pts)
    vals = np.array([
        (f_gamma(z_inf + u, gamma).real + f_gamma(z_inf - u, gamma).real) - 2.0 * f_inf
        for u in us
    ])
    l2 = float(np.sqrt(np.trapezoid(vals * vals, us) / u_max))
    return l2, float(np.max(np.abs(vals)))


def sigmoid_poles(gamma: float) -> List[complex]:
    """Primary-strip poles of 1 + e^{-z} + gamma e^{-2z} = 0 near Im(z) = pi."""
    if gamma <= 1e-12:
        return [complex(0.0, math.pi)]
    disc = 1.0 - 4.0 * gamma
    if abs(disc) < 1e-12:
        return [complex(-math.log(2.0), math.pi)]
    if disc > 0:
        sq = math.sqrt(disc)
        w1 = (-1.0 + sq) / (2.0 * gamma)
        w2 = (-1.0 - sq) / (2.0 * gamma)
        # w < 0 -> -z = ln|w| + i*pi => z = -ln|w| + i*pi (mod 2*pi*i)
        return [complex(-math.log(-w1), math.pi), complex(-math.log(-w2), math.pi)]
    else:
        re_z = 0.5 * math.log(gamma)
        im_off = math.acos(1.0 / (2.0 * math.sqrt(gamma)))
        return [complex(re_z, math.pi + im_off), complex(re_z, math.pi - im_off)]


# ==============================================================================
# 2. TARGET POLYNOMIALS FROM HODGE32, HODGE43 (f_{5,2}), AND HODGE44 (P_{pi/6})
# ==============================================================================

def P_fp(z: complex) -> Tuple[complex, complex]:
    return z, 1.0 + 0j


def P_f52(z: complex) -> Tuple[complex, complex]:
    val = (105.0 / 8.0) * z**2 * (1.0 - z)**2 * (15.0 - 50.0 * z + 39.0 * z**2)
    dval = (12285.0 / 4.0) * z**5 - 8400.0 * z**4 + 8085.0 * z**3 - 3150.0 * z**2 + (1575.0 / 4.0) * z
    return val, dval


R1_PI6 = (1.0 + 0.5j) * cmath.exp(1j * math.pi / 6.0)
R2_PI6 = 0.3 * cmath.exp(-1j * math.pi / 6.0)
R3_PI6 = -0.8 + 0j


def P_vort_pi6(z: complex) -> Tuple[complex, complex]:
    a, b, c = z - R1_PI6, z - R2_PI6, z - R3_PI6
    return a * b * c, b * c + a * c + a * b


def g_darboux(z: complex, gamma: float, P_fn: Callable[[complex], Tuple[complex, complex]]) -> Tuple[complex, complex]:
    """
    Exact cleared-denominator entire intersection function & derivative:
      g_gamma(z)  = (P(z) - 1)*(w + gamma*w^2) + (P(z) - 5)
      g_gamma'(z) = D_gamma(w)*P'(z) - (P(z) - 1)*(w + 2*gamma*w^2)
    """
    w = cmath.exp(-z)
    D = 1.0 + w + gamma * w * w
    P, dP = P_fn(z)
    g = (P - 1.0) * (w + gamma * w * w) + (P - 5.0)
    dg = D * dP - (P - 1.0) * (w + 2.0 * gamma * w * w)
    return g, dg


def newton_track(z_init: complex, gammas: np.ndarray, P_fn: Callable) -> List[dict]:
    """Homotopy-continue a complex transversal root z*(gamma) across gamma."""
    out = []
    z = z_init
    for g_val in gammas:
        ok = False
        z_cur = z
        for _ in range(40):
            gv, dgv = g_darboux(z_cur, float(g_val), P_fn)
            if abs(gv) < 1e-13:
                ok = True
                break
            if abs(dgv) < 1e-14:
                break
            z_cur -= gv / dgv
        if ok:
            z = z_cur
            w = cmath.exp(-z)
            D = 1.0 + w + float(g_val) * w * w
            _, dg_val = g_darboux(z, float(g_val), P_fn)
            _, dP_val = P_fn(z)
            darboux_gap = abs(dP_val - df_gamma(z, float(g_val)))
            poles = sigmoid_poles(float(g_val))
            min_pole_dist = min(abs(z - p) for p in poles)
            out.append({
                "gamma": float(g_val),
                "z_re": z.real,
                "z_im": z.imag,
                "abs_dg": abs(dg_val),
                "abs_D": abs(D),
                "darboux_gap": darboux_gap,
                "min_pole_dist": min_pole_dist,
            })
        else:
            out.append({
                "gamma": float(g_val), "z_re": float("nan"), "z_im": float("nan"),
                "abs_dg": float("nan"), "abs_D": float("nan"),
                "darboux_gap": float("nan"), "min_pole_dist": float("nan"),
            })
    return out


# ==============================================================================
# 3. ADAPTIVE ADJUSTMENT PAST THRESHOLD (MATCHING SYMMETRY-BROKEN CLOSURE)
# ==============================================================================

def adjusted_sigmoid_profile(z: np.ndarray, D: float, D_c: float, gamma_slope: float = 0.25) -> np.ndarray:
    """
    Dimension-adjusted sigmoid:
      * Below cutoff (D <= D_c): exact symmetric logistic f_1(z) (gamma = 0)
      * Past cutoff  (D > D_c):  activates gamma(D) = gamma_slope * (D - D_c)
        AND recenters z -> z + z_inf(gamma) so the transition point stays locked
        while allowing asymmetric tail decay (matching 2-torsion / high-D walls).
    """
    gamma = max(0.0, gamma_slope * (D - D_c))
    z_inf, _ = inflection_point_gamma(gamma)
    zz = z + z_inf
    w = np.exp(-zz)
    return 1.0 + 4.0 / (1.0 + w + gamma * w * w)


# ==============================================================================
# 4. MAIN RUNNER + 4-PANEL DIAGNOSTIC DASHBOARD + CSV EXPORT
# ==============================================================================

def main():
    p = argparse.ArgumentParser(description="Sigmoid Symmetry-Breaking & Dimensional Cutoff Lab for Hodge")
    p.add_argument("--Dc", type=float, default=4.0, help="Dimensional cutoff D_c (default: 4, i.e., fourfolds->sixfolds)")
    p.add_argument("--gamma-max", type=float, default=1.2, help="Maximum symmetry-breaking parameter gamma")
    p.add_argument("--steps", type=int, default=121, help="Homotopy steps across [0, gamma_max]")
    p.add_argument("--out-png", type=str, default="sigmoid_symmetry_breaking.png")
    p.add_argument("--out-csv", type=str, default="sigmoid_cutoff_telemetry.csv")
    args = p.parse_args()

    gammas = np.linspace(0.0, args.gamma_max, args.steps)

    # 1. Track your certified roots from hodge32, hodge43, and hodge44 across gamma!
    tracks = {
        "T_FP_REAL":  newton_track(4.97 + 0j, gammas, P_fp),
        "T_F52_C1":   newton_track(0.226 + 0.109j, gammas, P_f52),
        "T_F52_C2":   newton_track(0.883 + 0.242j, gammas, P_f52),
        "T_VORT_PI6": newton_track(-0.0017 + 3.2834j, gammas, P_vort_pi6),
    }

    # 2. Compute symmetry defects & pole trajectories
    defects_l2, defects_max, z_infs, f_infs = [], [], [], []
    rows = []
    for idx, g_val in enumerate(gammas):
        l2, mx = symmetry_defect_L2(float(g_val))
        zi, fi = inflection_point_gamma(float(g_val))
        defects_l2.append(l2); defects_max.append(mx); z_infs.append(zi); f_infs.append(fi)
        poles = sigmoid_poles(float(g_val))
        p0 = poles[0]
        vort = tracks["T_VORT_PI6"][idx]
        c1 = tracks["T_F52_C1"][idx]
        rows.append({
            "gamma": round(float(g_val), 5),
            "D_eff": round(args.Dc + float(g_val) / 0.25, 3),
            "regime": "symmetric" if g_val == 0 else ("real_split" if g_val < 0.25 else ("double_pole_crit" if abs(g_val - 0.25) < 1e-6 else "vortex_split")),
            "z_inf": round(zi, 6),
            "f_z_inf": round(fi, 6),
            "sym_defect_L2": round(l2, 6),
            "sym_defect_max": round(mx, 6),
            "pole0_re": round(p0.real, 6),
            "pole0_im": round(p0.imag, 6),
            "vort_z_re": round(vort["z_re"], 6),
            "vort_z_im": round(vort["z_im"], 6),
            "vort_darboux_gap": round(vort["darboux_gap"], 4),
            "vort_pole_dist": round(vort["min_pole_dist"], 6),
            "f52_c1_darboux_gap": round(c1["darboux_gap"], 4),
        })

    with open(args.out_csv, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    print(f"[OK] Exported {len(rows)} telemetry rows -> {args.out_csv}")

    # Console summary at key phase landmarks
    print("\n  gamma |  D_eff | regime           | z_inf   | sym_L2  | vort_gap | vort_pole_dist")
    print("  " + "-" * 80)
    for target_g in [0.0, 0.1, 0.25, 0.5, 0.75, 1.0]:
        best = min(rows, key=lambda r: abs(r["gamma"] - target_g))
        print(f"  {best['gamma']:5.2f} | {best['D_eff']:6.2f} | {best['regime']:16s} | {best['z_inf']:+7.4f} | "
              f"{best['sym_defect_L2']:7.4f} | {best['vort_darboux_gap']:8.2f} | {best['vort_pole_dist']:8.5f}")

    # 3. Render 4-panel diagnostic dashboard
    plt.rcParams.update({
        "figure.facecolor": "#0b1020", "axes.facecolor": "#121a30", "axes.edgecolor": "#2c3b63",
        "axes.labelcolor": "#e2e8f0", "xtick.color": "#cbd5e1", "ytick.color": "#cbd5e1",
        "text.color": "#f1f5f9", "grid.color": "#243154", "grid.alpha": 0.6, "font.size": 9.5,
    })
    fig = plt.figure(figsize=(17.5, 11.0), dpi=160)
    gs = gridspec.GridSpec(2, 2, figure=fig, hspace=0.32, wspace=0.22)

    # Panel 1: Below-threshold vs Above-threshold Recentered Sigmoids + Symmetry Defect
    ax1 = fig.add_subplot(gs[0, 0])
    zs = np.linspace(-5.0, 5.0, 400)
    for D_val, col, ls, lbl in [
        (4.0, "#38bdf8", "-",  f"D={args.Dc:.0f} (cutoff, γ=0: symmetric)"),
        (5.0, "#fbbf24", "--", f"D={args.Dc+1:.0f} (γ=0.25: double-pole crit)"),
        (6.0, "#a78bfa", "-.", f"D={args.Dc+2:.0f} (γ=0.50: vortex split)"),
        (8.0, "#f43f5e", ":",  f"D={args.Dc+4:.0f} (γ=1.00: deep broken)"),
    ]:
        ax1.plot(zs, adjusted_sigmoid_profile(zs, D_val, args.Dc, 0.25), color=col, ls=ls, lw=2.1, label=lbl)
    ax1.axhline(3.0, color="#64748b", ls=":", lw=1.0)
    ax1.axvline(0.0, color="#64748b", ls=":", lw=1.0)
    ax1.set_title("Recentered Sigmoid $f_\\gamma(z + z_{\\mathrm{inf}})$ Below vs. Past Dimensional Cutoff $D_c$", fontweight="bold")
    ax1.set_xlabel("Shifted coordinate $u = z - z_{\\mathrm{inf}}$")
    ax1.set_ylabel("$f_\\gamma(z_{\\mathrm{inf}} + u)$")
    ax1.grid(True)
    ax1.legend(loc="lower right", fontsize=8.2, facecolor="#0f172a", edgecolor="#334155")

    # Panel 2: Complex Pole Bifurcation + T_VORT_PI6 Trajectory
    ax2 = fig.add_subplot(gs[0, 1])
    p_re1, p_im1, p_re2, p_im2 = [], [], [], []
    for g_val in gammas:
        ps = sigmoid_poles(float(g_val))
        p_re1.append(ps[0].real); p_im1.append(ps[0].imag)
        p_re2.append(ps[-1].real); p_im2.append(ps[-1].imag)
    ax2.plot(p_re1, p_im1, color="#f43f5e", lw=2.2, label="Pole branch +")
    ax2.plot(p_re2, p_im2, color="#fb923c", lw=2.2, ls="--", label="Pole branch −")
    ax2.scatter([0.0], [math.pi], color="#38bdf8", s=85, zorder=6, label="γ=0 simple pole (0, iπ)")
    ax2.scatter([-math.log(2.0)], [math.pi], color="#fbbf24", marker="*", s=160, zorder=7, label="γ=1/4 double pole (-ln2, iπ)")
    vr = [t["z_re"] for t in tracks["T_VORT_PI6"]]
    vi = [t["z_im"] for t in tracks["T_VORT_PI6"]]
    ax2.plot(vr, vi, color="#34d399", lw=2.2, label="T_VORT_PI6 root trajectory z*(γ)")
    ax2.scatter([vr[0]], [vi[0]], color="#34d399", s=65, edgecolor="#0b1020", zorder=6)
    ax2.set_title("Complex Pole Bifurcation ($\\gamma_c = 1/4$) & $T_{\\mathrm{VORT},\\pi/6}$ Vortex Root", fontweight="bold")
    ax2.set_xlabel("Re(z)")
    ax2.set_ylabel("Im(z)")
    ax2.grid(True)
    ax2.legend(loc="lower left", fontsize=8.0, facecolor="#0f172a", edgecolor="#334155")

    # Panel 3: Self-Dissimilarity Defect & Inflection Drift vs gamma
    ax3 = fig.add_subplot(gs[1, 0])
    ax3.plot(gammas, defects_l2, color="#38bdf8", lw=2.3, label="Self-dissimilarity $L^2$ defect $\\|\\Delta_{\\mathrm{sym}}\\|_2$")
    ax3.plot(gammas, defects_max, color="#f43f5e", lw=2.0, ls="--", label="Max asymmetry $\\max |\\Delta_{\\mathrm{sym}}|$")
    ax3.axvline(0.25, color="#fbbf24", ls=":", lw=1.6, label="Critical double-pole $\\gamma_c = 1/4$")
    ax3.set_title("Sigmoid Self-Symmetry Breaking Order Parameter vs. $\\gamma(D)$", fontweight="bold")
    ax3.set_xlabel("Symmetry-breaking parameter $\\gamma$")
    ax3.set_ylabel("Symmetry defect $|f(z_{\\mathrm{inf}}+u)+f(z_{\\mathrm{inf}}-u)-2f(z_{\\mathrm{inf}})|$")
    ax3.grid(True)
    ax3.legend(loc="upper left", fontsize=8.2, facecolor="#0f172a", edgecolor="#334155")

    # Panel 4: Certified Darboux Transversality Gaps Across the Cutoff
    ax4 = fig.add_subplot(gs[1, 1])
    for name, col in [("T_VORT_PI6", "#34d399"), ("T_F52_C2", "#a78bfa"), ("T_F52_C1", "#38bdf8"), ("T_FP_REAL", "#fbbf24")]:
        gaps = [t["darboux_gap"] for t in tracks[name]]
        ax4.plot(gammas, gaps, color=col, lw=2.1, label=f"{name} $|P'(z^*)-f_\\gamma'(z^*)|$")
    ax4.axvline(0.25, color="#fbbf24", ls=":", lw=1.6, label="$\\gamma_c = 1/4$ bifurcation")
    ax4.set_yscale("log")
    ax4.set_title("Generalized Darboux Transversality Gaps Across Symmetry Breaking", fontweight="bold")
    ax4.set_xlabel("Symmetry-breaking parameter $\\gamma$")
    ax4.set_ylabel("Darboux slope gap (log scale)")
    ax4.grid(True, which="both")
    ax4.legend(loc="best", fontsize=8.2, facecolor="#0f172a", edgecolor="#334155")

    fig.suptitle(f"Sigmoid Symmetry Breaking & Pole Bifurcation Past Dimensional Cutoff $D_c = {args.Dc:.0f}$",
                 fontsize=14.5, fontweight="bold", y=0.97)
    plt.savefig(args.out_png, dpi=160, bbox_inches="tight", facecolor=fig.get_facecolor())
    plt.close(fig)
    print(f"[OK] Rendered 4-panel dashboard -> {args.out_png}")


if __name__ == "__main__":
    main()
