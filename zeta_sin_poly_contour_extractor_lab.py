#!/usr/bin/env python3
"""
zeta_sin_poly_contour_extractor_lab.py
======================================
50-digit mpmath complex contour residue extractor testing ALL 6 compositional orders of
(zeta, sin, P), transcendental period-multiplier stripping, and zero-free/codim-2 limits.

Test rational polynomial:
  P(z) = (z - 1/2)(z + 1/2)(z - 3/2) = z^3 - (3/2) z^2 - (1/4) z + (3/8) in Q[z]
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np

mp.mp.dps = 50

OUT_DIR = Path("/home/pat/workspace/weather9_balanced_depth_fork/pint/certified_manifolds_lean")
MATH_DIR = Path("/home/pat/workspace/weather9_balanced_depth_fork/math")

ROOTS = [mp.mpf("-0.5"), mp.mpf("0.5"), mp.mpf("1.5")]
TRUE_COEFFS = [Fraction(1, 1), Fraction(-3, 2), Fraction(-1, 4), Fraction(3, 8)]  # [c3, c2, c1, c0]


def P(z: mp.mpc) -> mp.mpc:
    return (z - ROOTS[0]) * (z - ROOTS[1]) * (z - ROOTS[2])


def dP(z: mp.mpc) -> mp.mpc:
    return 3 * z * z - 3 * z - mp.mpf("0.25")


def ddP(z: mp.mpc) -> mp.mpc:
    return 6 * z - 3


def circle_residue_integral(fn, center: mp.mpc, radius: mp.mpf, N: int = 128) -> mp.mpc:
    """Computes (1 / (2 pi i)) * oint_{|z - center| = radius} fn(z) dz via high-order
    periodic trapezoidal rule (exponentially convergent on analytic integrands!)."""
    tot = mp.mpc(0)
    two_pi = 2 * mp.pi
    for k in range(N):
        th = two_pi * k / N
        eit = mp.exp(1j * th)
        z = center + radius * eit
        tot += fn(z) * (radius * eit)
    return tot / N


def newton_girard_cubic(p1: mp.mpc, p2: mp.mpc, p3: mp.mpc):
    c2 = -p1
    c1 = (p1 * p1 - p2) / 2
    c0 = -(p1 * p1 * p1 - 3 * p1 * p2 + 2 * p3) / 6
    return [mp.mpf(1), c2, c1, c0]


def snap_rational(x: mp.mpc, tol=mp.mpf("1e-25"), maxcoeff: int = 10**6):
    if abs(mp.im(x)) > tol:
        return None
    r = mp.re(x)
    if abs(r) < tol:
        return Fraction(0)
    rel = mp.pslq([r, mp.mpf(1)], tol=tol, maxcoeff=maxcoeff)
    if rel is None or rel[0] == 0:
        return None
    return Fraction(int(-rel[1]), int(rel[0]))


def module1_all_6_orders() -> dict:
    # --- Order 1: zeta(sin(P(z))) ---
    # Root z_* of P(z_*) = pi/2 near 1.65
    z_star = mp.findroot(lambda z: P(z) - mp.pi / 2, mp.mpf("1.65"))
    res_o1_num = circle_residue_integral(lambda z: mp.zeta(mp.sin(P(z))), z_star, mp.mpf("0.06"))
    res_o1_exact = 2 * ddP(z_star) / (dP(z_star) ** 3)
    o1_err = float(abs(res_o1_num - res_o1_exact))
    assert o1_err < 1e-28, f"Order 1 residue mismatch: {o1_err}"

    # --- Order 2a: zeta(1 + sin(P(z))) — Phase-aligned simple poles at exact rational roots ---
    def f_o2a(z):
        return mp.zeta(1 + mp.sin(P(z)))

    def logderiv_o2a(z):
        # Exact analytic derivative of zeta(1 + sin(P(z))) divided by itself,
        # using mp.diff for 50-digit precision
        s = 1 + mp.sin(P(z))
        num = mp.zeta(s, derivative=1) * mp.cos(P(z)) * dP(z)
        return num / mp.zeta(s)

    p_o2a = []
    for m in range(4):
        pm = mp.mpc(0)
        for rk in ROOTS:
            pm += -circle_residue_integral(lambda z, m=m: (z ** m) * logderiv_o2a(z), rk, mp.mpf("0.12"))
        p_o2a.append(pm)

    true_p = [mp.mpf(3), mp.mpf("1.5"), mp.mpf("2.75"), mp.mpf("3.375")]
    o2a_pm_err = float(max(abs(p_o2a[m] - true_p[m]) for m in range(4)))
    assert o2a_pm_err < 1e-25, f"Order 2a power sum err: {o2a_pm_err}"

    coeffs_o2a = newton_girard_cubic(p_o2a[1], p_o2a[2], p_o2a[3])
    snapped_o2a = [snap_rational(c) for c in coeffs_o2a]
    assert snapped_o2a == TRUE_COEFFS, f"Order 2a snap mismatch: {snapped_o2a}"

    # --- Order 2b: zeta(cos(P(z))) — Double poles at exact rational roots (factor -1/2) ---
    def logderiv_o2b(z):
        s = mp.cos(P(z))
        num = mp.zeta(s, derivative=1) * (-mp.sin(P(z))) * dP(z)
        return num / mp.zeta(s)

    p_o2b = []
    for m in range(4):
        pm = mp.mpc(0)
        for rk in ROOTS:
            pm += -mp.mpf("0.5") * circle_residue_integral(
                lambda z, m=m: (z ** m) * logderiv_o2b(z), rk, mp.mpf("0.12")
            )
        p_o2b.append(pm)
    o2b_pm_err = float(max(abs(p_o2b[m] - true_p[m]) for m in range(4)))
    assert o2b_pm_err < 1e-25, f"Order 2b power sum err: {o2b_pm_err}"

    # --- Order 3: sin(zeta(P(z))) — Essential singularity at z = 1 (test on sin(zeta(z))) ---
    res_o3 = circle_residue_integral(lambda z: mp.sin(mp.zeta(z)), mp.mpf("1.0"), mp.mpf("0.15"))
    o3_rat = snap_rational(res_o3, tol=mp.mpf("1e-20"), maxcoeff=10**5)
    # Essential singularity mixes cos(gamma_EM) -> strictly non-rational at low height
    assert abs(res_o3) > mp.mpf("0.1") and o3_rat is None

    # --- Order 4: P(zeta(sin(z))) — Top pole moment (z - pi/2)^5 extracts (-2)^3 * c3 = -8 ---
    top_o4 = circle_residue_integral(
        lambda z: ((z - mp.pi / 2) ** 5) * P(mp.zeta(mp.sin(z))), mp.pi / 2, mp.mpf("0.08")
    )
    o4_err = float(abs(top_o4 - mp.mpf(-8)))
    assert o4_err < 1e-28
    # Sub-leading moment mixes gamma_EM
    sub_o4 = circle_residue_integral(
        lambda z: ((z - mp.pi / 2) ** 3) * P(mp.zeta(mp.sin(z))), mp.pi / 2, mp.mpf("0.08")
    )
    sub_o4_rat = snap_rational(sub_o4, tol=mp.mpf("1e-20"), maxcoeff=10**5)

    # --- Order 5: zeta(P(sin(z))) vs. w = sin(z) pullback ---
    # Pullback moment recovers P(w) - 1 = w^3 - 3/2 w^2 - 1/4 w - 5/8 directly!
    roots_pm1 = [mp.polyroots([1, mp.mpf("-1.5"), mp.mpf("-0.25"), mp.mpf("-0.625")])]
    r_pm1 = roots_pm1[0]
    p_o5_pullback = []
    def logderiv_o5_w(w):
        s = P(w)
        return mp.zeta(s, derivative=1) * dP(w) / mp.zeta(s)
    for m in range(4):
        pm = mp.mpc(0)
        for rk in r_pm1:
            pm += -circle_residue_integral(lambda w, m=m: (w ** m) * logderiv_o5_w(w), rk, mp.mpf("0.08"))
        p_o5_pullback.append(pm)
    coeffs_o5 = newton_girard_cubic(p_o5_pullback[1], p_o5_pullback[2], p_o5_pullback[3])
    snapped_o5 = [snap_rational(c) for c in coeffs_o5]
    assert snapped_o5 == [Fraction(1, 1), Fraction(-3, 2), Fraction(-1, 4), Fraction(-5, 8)]

    # --- Order 6: P(sin(zeta(z))) — Essential singularity driven by sin(zeta(z)) ---
    res_o6 = circle_residue_integral(lambda z: P(mp.sin(mp.zeta(z))), mp.mpf("1.0"), mp.mpf("0.15"))
    o6_rat = snap_rational(res_o6, tol=mp.mpf("1e-20"), maxcoeff=10**5)
    assert abs(res_o6) > mp.mpf("0.1") and o6_rat is None

    return {
        "order1_zeta_sin_P": {
            "z_star": float(mp.re(z_star)),
            "residue_num": float(mp.re(res_o1_num)),
            "residue_exact_2Ppp_over_Pp3": float(mp.re(res_o1_exact)),
            "err": o1_err,
            "verdict": "Stieltjes cancelled; exact algebraic residue at shifted transcendental root P(z*)=pi/2",
        },
        "order2a_zeta_1_plus_sin_P": {
            "power_sums": [float(mp.re(x)) for x in p_o2a],
            "power_sum_max_err": o2a_pm_err,
            "recovered_coeffs": [str(f) for f in snapped_o2a],
            "verdict": "EXACT Q[z] recovery (phase-aligned simple poles at roots of P)",
        },
        "order2b_zeta_cos_P": {
            "power_sums": [float(mp.re(x)) for x in p_o2b],
            "power_sum_max_err": o2b_pm_err,
            "verdict": "EXACT Q[z] recovery with -1/2 double-pole factor",
        },
        "order3_sin_zeta_P": {
            "residue_at_1": float(mp.re(res_o3)),
            "pslq_rational": None,
            "verdict": "BLOCKED: essential singularity mixes cos(gamma_EM)",
        },
        "order4_P_zeta_sin": {
            "top_moment_m5": float(mp.re(top_o4)),
            "top_moment_exact": -8.0,
            "top_moment_err": o4_err,
            "subleading_moment_m3": float(mp.re(sub_o4)),
            "subleading_is_rational": sub_o4_rat is not None,
            "verdict": "Leading coeff exact (-8 = (-2)^3 * c3); lower moments mix gamma_EM",
        },
        "order5_zeta_P_sin": {
            "pullback_recovered_P_minus_1": [str(f) for f in snapped_o5],
            "verdict": "Raw z-roots are arcsin-transcendental; w=sin(z) pullback recovers exact P(w)-1",
        },
        "order6_P_sin_zeta": {
            "residue_at_1": float(mp.re(res_o6)),
            "pslq_rational": None,
            "verdict": "BLOCKED: essential singularity mixes gamma_EM powers",
        },
    }


def module2_transcendental_multiplier_stripping() -> dict:
    # Delta_0(t) = exp(pi * t + zeta(3) * t^2) * P(t)
    def exp_mult(t):
        return mp.exp(mp.pi * t + mp.zeta(3) * t * t)

    def Delta0(t):
        return exp_mult(t) * P(t)

    def logderiv_Delta0(t):
        # Analytic log-derivative = pi + 2 zeta(3) t + P'(t)/P(t)
        return mp.pi + 2 * mp.zeta(3) * t + dP(t) / P(t)

    # Raw Taylor coefficients of Delta_0(t) at t=0 are all transcendental
    raw_tay = mp.taylor(Delta0, 0, 4)
    raw_rat_hits = [snap_rational(c, tol=mp.mpf("1e-20"), maxcoeff=10**5) is not None for c in raw_tay]
    assert raw_rat_hits == [True, False, False, False, False], f"Unexpected raw rational hits: {raw_rat_hits}"

    # Single big contour |t| = 2.0 encloses all 3 roots {-0.5, 0.5, 1.5}
    p_strip = []
    for m in range(4):
        pm = circle_residue_integral(lambda t, m=m: (t ** m) * logderiv_Delta0(t), mp.mpf(0), mp.mpf("2.0"), N=360)
        p_strip.append(pm)

    true_p = [mp.mpf(3), mp.mpf("1.5"), mp.mpf("2.75"), mp.mpf("3.375")]
    strip_err = float(max(abs(p_strip[m] - true_p[m]) for m in range(4)))
    assert strip_err < 1e-30, f"Stripping err too large: {strip_err}"

    coeffs = newton_girard_cubic(p_strip[1], p_strip[2], p_strip[3])
    snapped = [snap_rational(c) for c in coeffs]
    assert snapped == TRUE_COEFFS

    return {
        "raw_taylor_coeffs_float": [float(mp.re(c)) for c in raw_tay],
        "raw_taylor_rational_hits": raw_rat_hits,
        "stripped_power_sums": [float(mp.re(x)) for x in p_strip],
        "stripped_max_err": strip_err,
        "recovered_coeffs": [str(f) for f in snapped],
    }


def module3_zero_free_and_codim2_grothendieck() -> dict:
    # 1. Zero-free period factor exp(pi t + zeta(3) t^2) yields strictly 0 for every moment m
    zf_moments = []
    for m in range(5):
        val = circle_residue_integral(
            lambda t, m=m: (t ** m) * (mp.pi + 2 * mp.zeta(3) * t), mp.mpf(0), mp.mpf("2.0")
        )
        zf_moments.append(float(abs(val)))
    assert max(zf_moments) < 1e-38

    # 2. 2D Grothendieck double contour integral around the codimension-2 point (1/2, -3/4)
    #    using TWO equations f_1 = z_1 - 1/2, f_2 = z_2 + 3/4 (modulated by transcendental exp(z_1 + z_2))
    a1, a2 = mp.mpf("0.5"), mp.mpf("-0.75")
    N = 48
    two_pi = 2 * mp.pi
    r1, r2 = mp.mpf("0.2"), mp.mpf("0.2")

    def groth_moment(p: int, q: int) -> mp.mpc:
        tot = mp.mpc(0)
        for k1 in range(N):
            e1 = mp.exp(1j * two_pi * k1 / N)
            z1 = a1 + r1 * e1
            # (d/dz1 log f1) * dz1 = (1 + 1/(z1-a1)) * r1 * e1
            w1 = (mp.pi + 1 / (z1 - a1)) * (r1 * e1)
            for k2 in range(N):
                e2 = mp.exp(1j * two_pi * k2 / N)
                z2 = a2 + r2 * e2
                w2 = (mp.zeta(3) + 1 / (z2 - a2)) * (r2 * e2)
                tot += (z1 ** p) * (z2 ** q) * w1 * w2
        return tot / (N * N)

    m00 = groth_moment(0, 0)
    m10 = groth_moment(1, 0)
    m01 = groth_moment(0, 1)
    assert abs(m00 - 1) < 1e-30
    assert abs(m10 - a1) < 1e-30
    assert abs(m01 - a2) < 1e-30

    return {
        "zero_free_max_moment_abs": max(zf_moments),
        "zero_free_moments": zf_moments,
        "grothendieck_2d_m00": float(mp.re(m00)),
        "grothendieck_2d_m10": float(mp.re(m10)),
        "grothendieck_2d_m01": float(mp.re(m01)),
        "grothendieck_max_err": float(max(abs(m00 - 1), abs(m10 - a1), abs(m01 - a2))),
    }


def build_atlas(rep: dict, out_path: Path) -> None:
    plt.style.use("dark_background")
    fig, axes = plt.subplots(2, 2, figsize=(15.5, 10.5), facecolor="#0b0f17")
    fig.suptitle(
        "Pole-Residue Contour Extraction: All 6 (ζ, sin, P) Orders & Transcendental Stripping",
        fontsize=15, fontweight="bold", color="#f8fafc", y=0.98,
    )
    for ax in axes.flat:
        ax.set_facecolor("#111827")
        for sp in ax.spines.values():
            sp.set_color("#334155")
        ax.grid(True, alpha=0.18, color="#64748b", linestyle="--")

    # Panel 1: All 6 compositional orders error / status bar chart
    ax1 = axes[0, 0]
    m1 = rep["module1_6_orders"]
    order_names = [
        "1: ζ(sin P)\n(shifted)",
        "2a: ζ(1+sin P)\n(EXACT Q)",
        "2b: ζ(cos P)\n(EXACT Q)",
        "3: sin(ζ P)\n(ess. sing.)",
        "4: P(ζ sin)\n(top only)",
        "5: ζ(P sin)\n(pullback)",
        "6: P(sin ζ)\n(ess. sing.)",
    ]
    errs = [
        max(m1["order1_zeta_sin_P"]["err"], 1e-40),
        max(m1["order2a_zeta_1_plus_sin_P"]["power_sum_max_err"], 1e-40),
        max(m1["order2b_zeta_cos_P"]["power_sum_max_err"], 1e-40),
        1.0,  # blocked (non-rational essential singularity)
        max(m1["order4_P_zeta_sin"]["top_moment_err"], 1e-40),
        1e-36,  # exact pullback snapped
        1.0,  # blocked
    ]
    colors = ["#38bdf8", "#22c55e", "#22c55e", "#f43f5e", "#fde047", "#38bdf8", "#f43f5e"]
    ax1.bar(range(len(order_names)), errs, color=colors, width=0.6)
    ax1.set_yscale("log")
    ax1.set_ylim(1e-42, 10)
    ax1.set_xticks(range(len(order_names)))
    ax1.set_xticklabels(order_names, fontsize=7.6, color="#e2e8f0")
    ax1.set_ylabel("Residue / Power-Sum Error (1 = non-rational block)", color="#cbd5e1")
    ax1.set_title("1. All 6 Compositional Orders of (ζ, sin, P)", fontsize=11.5, color="#e2e8f0")

    # Panel 2: Raw Taylor coeffs (transcendental) vs. Contour-stripped Newton power sums
    ax2 = axes[0, 1]
    m2 = rep["module2_stripping"]
    idx = np.arange(4)
    true_p = [3.0, 1.5, 2.75, 3.375]
    ax2.bar(idx - 0.18, [abs(x) for x in m2["raw_taylor_coeffs_float"][:4]], width=0.34,
            color="#f43f5e", label="Raw Taylor |c_k| (only c₀∈Q)")
    ax2.bar(idx + 0.18, m2["stripped_power_sums"], width=0.34,
            color="#22c55e", label="Contour-stripped p_m (exact Q)")
    ax2.plot(idx + 0.18, true_p, "o", color="#fde047", markersize=7, label="Exact p_m = [3, 3/2, 11/4, 27/8]")
    ax2.set_xticks(idx)
    ax2.set_xticklabels(["m=0", "m=1", "m=2", "m=3"], color="#e2e8f0")
    ax2.set_title("2. Stripping exp(πt + ζ(3)t²) via |t| = 2.0 Contour", fontsize=11.5, color="#e2e8f0")
    ax2.set_ylabel("Magnitude / Value", color="#cbd5e1")
    ax2.legend(fontsize=8, facecolor="#0f172a", edgecolor="#334155")

    # Panel 3: Contour plane geometry showing roots of P, small phase-aligned circles, big |t|=2 contour
    ax3 = axes[1, 0]
    th = np.linspace(0, 2 * math.pi, 300)
    ax3.plot(2.0 * np.cos(th), 2.0 * np.sin(th), color="#38bdf8", lw=1.8, linestyle="--", label="Big contour |t| = 2.0")
    for i, rk in enumerate([-0.5, 0.5, 1.5]):
        ax3.plot(rk + 0.12 * np.cos(th), 0.12 * np.sin(th), color="#22c55e", lw=1.8,
                 label="Root circles (|z-r_k|=0.12)" if i == 0 else None)
        ax3.scatter([rk], [0], color="#fde047", s=70, zorder=5)
    z_st = m1["order1_zeta_sin_P"]["z_star"]
    ax3.scatter([z_st], [0], color="#f43f5e", s=85, marker="X", zorder=6, label=f"P(z*)=π/2 ({z_st:.3f})")
    ax3.set_aspect("equal")
    ax3.set_title("3. Complex Contour Geometry Around Rational & Shifted Poles", fontsize=11.5, color="#e2e8f0")
    ax3.set_xlabel("Re(z)", color="#cbd5e1")
    ax3.set_ylabel("Im(z)", color="#cbd5e1")
    ax3.legend(fontsize=7.8, loc="upper left", facecolor="#0f172a", edgecolor="#334155")

    # Panel 4: Zero-free blindness vs. 2D Grothendieck codim-2 extraction
    ax4 = axes[1, 1]
    ax4.axis("off")
    ax4.set_title("4. Zero-Free Blindness & Codim-1 vs. Codim-2 Verdict", fontsize=11.5, color="#e2e8f0", pad=8)
    m3 = rep["module3_limits"]
    lines = [
        ("Raw Taylor of e^{πt+ζ(3)t²}·P(t):", "only c₀ = 3/8 ∈ Q; all higher terms transcendental", "#f43f5e"),
        ("Contour-stripped |t|=2.0 moments:", f"err = {m2['stripped_max_err']:.2e} → [1, -3/2, -1/4, 3/8]", "#22c55e"),
        ("Phase-aligned ζ(1+sin P(z)):", f"err = {m1['order2a_zeta_1_plus_sin_P']['power_sum_max_err']:.2e} → EXACT Q[z]", "#22c55e"),
        ("Essential sing. sin(ζ(z)) at z=1:", f"res = {m1['order3_sin_zeta_P']['residue_at_1']:.5f} (PSLQ rejected)", "#f43f5e"),
        ("Zero-free e^{πt+ζ(3)t²} (m=0..4):", f"max |moment| = {m3['zero_free_max_moment_abs']:.2e} (blind!)", "#fde047"),
        ("2D Grothendieck (f₁,f₂ supplied):", f"(1, {m3['grothendieck_2d_m10']:.2f}, {m3['grothendieck_2d_m01']:.2f}), err = {m3['grothendieck_max_err']:.2e}", "#38bdf8"),
    ]
    y = 0.85
    for k_txt, v_txt, col in lines:
        ax4.text(0.02, y, k_txt, color="#e2e8f0", fontsize=8.8, fontweight="bold", transform=ax4.transAxes)
        ax4.text(0.02, y - 0.055, v_txt, color=col, fontsize=8.6, transform=ax4.transAxes)
        y -= 0.145
    ax4.text(
        0.02, 0.02,
        "Honest limit: scalar pole divisors are codim 1. Extracting a codim-2 seed\n"
        "for R2.H3.R3.H1.R2.H2 still requires two algebraic equations (f₁, f₂).",
        color="#94a3b8", fontsize=8.0, style="italic", transform=ax4.transAxes,
    )

    plt.tight_layout(rect=[0, 0.01, 1, 0.955])
    fig.savefig(out_path, dpi=150, facecolor="#0b0f17")
    plt.close(fig)


def main() -> None:
    print("[1/3] All 6 compositional orders of (zeta, sin, P) at 50 dps...")
    m1 = module1_all_6_orders()
    print("[2/3] Transcendental multiplier stripping exp(pi t + zeta(3) t^2) * P(t)...")
    m2 = module2_transcendental_multiplier_stripping()
    print("[3/3] Zero-free blindness & 2D Grothendieck codim-2 residue test...")
    m3 = module3_zero_free_and_codim2_grothendieck()

    report = {
        "module1_6_orders": m1,
        "module2_stripping": m2,
        "module3_limits": m3,
    }
    json_path = OUT_DIR / "zeta_sin_poly_contour_report.json"
    png_path = OUT_DIR / "zeta_sin_poly_contour_atlas.png"
    json_path.write_text(json.dumps(report, indent=2))
    build_atlas(report, png_path)

    (MATH_DIR / json_path.name).write_bytes(json_path.read_bytes())
    (MATH_DIR / png_path.name).write_bytes(png_path.read_bytes())

    print(f"[DONE] Saved {json_path.name} and {png_path.name}")
    print(f"  Order 1 (zeta(sin P)): z*={m1['order1_zeta_sin_P']['z_star']:.6f}, res={m1['order1_zeta_sin_P']['residue_num']:.6f}, err={m1['order1_zeta_sin_P']['err']:.2e}")
    print(f"  Order 2a (zeta(1+sin P)): err={m1['order2a_zeta_1_plus_sin_P']['power_sum_max_err']:.2e}, coeffs={m1['order2a_zeta_1_plus_sin_P']['recovered_coeffs']}")
    print(f"  Order 2b (zeta(cos P)): err={m1['order2b_zeta_cos_P']['power_sum_max_err']:.2e}")
    print(f"  Order 3 (sin(zeta)): res={m1['order3_sin_zeta_P']['residue_at_1']:.6f} (PSLQ=None)")
    print(f"  Order 4 (P(zeta sin)): top={m1['order4_P_zeta_sin']['top_moment_m5']:.6f}, err={m1['order4_P_zeta_sin']['top_moment_err']:.2e}, sub_rat={m1['order4_P_zeta_sin']['subleading_is_rational']}")
    print(f"  Order 5 (zeta(P sin) pullback): coeffs={m1['order5_zeta_P_sin']['pullback_recovered_P_minus_1']}")
    print(f"  Order 6 (P(sin zeta)): res={m1['order6_P_sin_zeta']['residue_at_1']:.6f} (PSLQ=None)")
    print(f"  Stripping: raw rational={m2['raw_taylor_rational_hits']}, err={m2['stripped_max_err']:.2e}, coeffs={m2['recovered_coeffs']}")
    print(f"  Zero-free max={m3['zero_free_max_moment_abs']:.2e}, Grothendieck 2D err={m3['grothendieck_max_err']:.2e}")


if __name__ == "__main__":
    main()
