#!/usr/bin/env python3
"""hodge259_visual.py

Differential-algebraic sigmoid / phase reconstruction / rational dynamics atlas.

Model:
    S(z) = 1 + 4 / (1 + exp(-z) + 1/2 exp(-2z))
    R(w) = 1 + 8 / (w*w + 2*w + 2)
    E(z) = exp(P(S(z)))

The figure has three panels:
  1. Domain colouring of E(z), with the two sigmoid poles in one 2*pi*i strip.
  2. Numerical convergence-time portrait for the rational map R. The slow-convergence
     filaments approximate the Julia boundary; this is a visualization, not a
     Hausdorff-dimension certificate.
  3. Recovery of P' from the phase gradient of E. The code only fits P' as a
     polynomial in S using the identity
        P'(S) = (Theta_y + i Theta_x) / S'(z).

Dependencies: numpy, matplotlib.
Run:
    python3 hodge259_visual.py
    python3 hodge259_visual.py --out hodge259_atlas.png --resolution 900 --maxiter 100
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


# P(X) = a0 + a1 X + ... + a_d X^d.  The coefficients are deliberately
# nontrivial but moderate so the phase portrait remains legible.
P_COEFFS_ASC = np.array([0.35, -0.60, 0.22, 0.08], dtype=np.complex128)
BETA = 1.0
GAMMA = 0.5


def sigmoid(z: np.ndarray | complex) -> np.ndarray | complex:
    w = np.exp(-z)
    return 1.0 + 4.0 / (1.0 + BETA * w + GAMMA * w * w)


def sigmoid_derivative(z: np.ndarray | complex) -> np.ndarray | complex:
    w = np.exp(-z)
    d = 1.0 + BETA * w + GAMMA * w * w
    return 4.0 * w * (BETA + 2.0 * GAMMA * w) / (d * d)


def polynomial_value(x: np.ndarray | complex, coeffs: np.ndarray = P_COEFFS_ASC):
    return np.polynomial.polynomial.polyval(x, coeffs)


def polynomial_derivative_value(x: np.ndarray | complex, coeffs: np.ndarray = P_COEFFS_ASC):
    deriv_coeffs = np.arange(1, len(coeffs), dtype=float) * coeffs[1:]
    return np.polynomial.polynomial.polyval(x, deriv_coeffs)


def rational_map(w: np.ndarray | complex):
    """R(w) = 1 + 8/(w^2 + 2w + 2), interpreted on the Riemann sphere."""
    w = np.asarray(w, dtype=np.complex128)
    out = np.empty_like(w)
    huge = np.abs(w) > 1e100
    den = w * w + 2.0 * w + 2.0
    near_pole = np.abs(den) < 1e-14
    regular = ~(huge | near_pole)
    out[regular] = 1.0 + 8.0 / den[regular]
    # The value at infinity is 1.  An exact pole maps to infinity; representing
    # that projective point by inf lets the next iteration use R(infinity)=1.
    out[huge] = 1.0 + 0.0j
    out[near_pole] = complex(np.inf, 0.0)
    return out


def fixed_point_real() -> float:
    # The real fixed point is the unique positive root of x^3 + x^2 - 10 = 0.
    roots = np.roots([1.0, 1.0, 0.0, -10.0])
    real_roots = roots[np.abs(roots.imag) < 1e-10].real
    positive = real_roots[real_roots > 0]
    if len(positive) != 1:
        raise RuntimeError("Could not isolate the positive real fixed point")
    return float(positive[0])


def inverse_branch_julia_sample(n_points: int = 180_000, seed: int = 259):
    """Random backward orbit starting at a repelling fixed point.

    If y is a target value, its two preimages solve
        w^2 + 2w + 2 - 8/(y-1) = 0,
    hence w = -1 ± sqrt(-1 + 8/(y-1)).

    Starting at a repelling periodic point puts every exact backward iterate
    on the Julia set. A long sampled backward orbit gives a numerical portrait
    of that set (not a proof of its Hausdorff dimension).
    """
    roots = np.roots([1.0, 1.0, 0.0, -10.0])
    # Numerical approximation to one of the two repelling complex fixed points.
    repelling = roots[np.argmax(roots.imag)]
    rng = np.random.default_rng(seed)
    z = complex(repelling)
    xs = np.empty(n_points, dtype=float)
    ys = np.empty(n_points, dtype=float)
    branches = np.empty(n_points, dtype=np.int8)
    burn_in = 300
    total = n_points + burn_in
    for k in range(total):
        if abs(z - 1.0) < 1e-14:
            # The inverse formula has a pole at y=1; this is a measure-zero
            # degeneracy. Nudge along the repelling orbit deterministically.
            z += 1e-10 + 1e-10j
        root = np.sqrt(-1.0 + 8.0 / (z - 1.0))
        bit = int(rng.integers(0, 2))
        z = -1.0 + root if bit == 0 else -1.0 - root
        if k >= burn_in:
            j = k - burn_in
            xs[j], ys[j], branches[j] = z.real, z.imag, bit
    return xs, ys, branches, complex(repelling)


def phase_reconstruction(seed: int = 259, n_samples: int = 1200) -> dict[str, Any]:
    """Recover the coefficients of P' from phase-gradient samples.

    For a local holomorphic logarithm of E=exp(P(S)), write E=exp(U+i Theta).
    Then E'/E = Theta_y + i Theta_x = P'(S) S'.

    Here Theta is the continuous lift Im(P(S)); unlike a principal arg image,
    it does not introduce artificial 2*pi jumps before differentiating.
    """
    rng = np.random.default_rng(seed)
    # Sample in a bounded z-window and discard points too close to sigmoid poles.
    accepted_z: list[complex] = []
    accepted_s: list[complex] = []
    accepted_sprime: list[complex] = []
    trials = 0
    while len(accepted_z) < n_samples and trials < n_samples * 30:
        trials += 1
        z = complex(rng.uniform(-1.6, 1.6), rng.uniform(0.25, 5.9))
        w = np.exp(-z)
        den = 1.0 + BETA * w + GAMMA * w * w
        if abs(den) < 0.12:
            continue
        s = 1.0 + 4.0 / den
        sp = 4.0 * w * (BETA + 2.0 * GAMMA * w) / (den * den)
        if abs(sp) < 1e-4 or abs(s) > 18:
            continue
        accepted_z.append(z)
        accepted_s.append(s)
        accepted_sprime.append(sp)

    if len(accepted_z) < max(12, n_samples // 2):
        raise RuntimeError("Not enough well-conditioned phase samples; widen the sample window")

    z = np.asarray(accepted_z)
    s = np.asarray(accepted_s)
    sp = np.asarray(accepted_sprime)

    # Analytic local phase gradient: Theta_x = Im(E'/E), Theta_y = Re(E'/E).
    pprime = polynomial_derivative_value(s)
    logarithmic_derivative = pprime * sp
    theta_x = logarithmic_derivative.imag
    theta_y = logarithmic_derivative.real

    # Reconstruct P'(X) = c0 + c1 X + ... from phase data alone.
    recovered_values = (theta_y + 1j * theta_x) / sp
    degree_pprime = len(P_COEFFS_ASC) - 2
    vandermonde = np.column_stack([s ** k for k in range(degree_pprime + 1)])
    recovered, residuals, rank, singular_values = np.linalg.lstsq(vandermonde, recovered_values, rcond=None)
    true_derivative_coeffs = np.arange(1, len(P_COEFFS_ASC), dtype=float) * P_COEFFS_ASC[1:]

    coeff_error = float(np.max(np.abs(recovered - true_derivative_coeffs)))
    rel_residual = float(np.linalg.norm(vandermonde @ recovered - recovered_values) /
                         max(np.linalg.norm(recovered_values), 1e-30))
    condition = float(singular_values[0] / singular_values[-1]) if len(singular_values) else float("inf")

    # A separate normalization E(z0) fixes the additive constant a0, after
    # choosing a compatible logarithm branch. The phase-gradient fit alone
    # intentionally reconstructs P' rather than P's constant term.
    z0 = 0.0 + 0.0j
    s0 = sigmoid(z0)
    anchor_E = np.exp(polynomial_value(s0))

    return {
        "sample_count": len(z),
        "rank": int(rank),
        "condition_number": condition,
        "max_abs_derivative_coefficient_error": coeff_error,
        "relative_fit_residual": rel_residual,
        "true_P_coefficients_ascending": [[float(c.real), float(c.imag)] for c in P_COEFFS_ASC],
        "true_Pprime_coefficients_ascending": [[float(c.real), float(c.imag)] for c in true_derivative_coeffs],
        "recovered_Pprime_coefficients_ascending": [[float(c.real), float(c.imag)] for c in recovered],
        "phase_relation": "P'(S) = (Theta_y + i Theta_x) / S'(z)",
        "constant_term_note": "a0 is not present in E'/E and requires a separate normalization/log branch anchor",
        "anchor_z0": [z0.real, z0.imag],
        "anchor_E": [float(anchor_E.real), float(anchor_E.imag)],
    }


def render(out_path: Path, resolution: int, maxiter: int, dpi: int = 180):
    plt.rcParams.update({"font.size": 9.5, "axes.titleweight": "bold"})
    fig, axes = plt.subplots(1, 3, figsize=(19, 6.4), constrained_layout=True)
    fig.suptitle("Hodge 259 | Broken-Symmetry Sigmoid · Phase Reconstruction · Rational Dynamics",
                 fontsize=15, fontweight="bold")

    # Panel A: complex phase portrait of E(z)=exp(P(S(z))).
    ax = axes[0]
    nx = resolution
    ny = max(420, int(resolution * 0.78))
    xr = np.linspace(-2.2, 2.2, nx)
    yi = np.linspace(0.0, 2.0 * np.pi, ny)
    X, Y = np.meshgrid(xr, yi)
    Z = X + 1j * Y
    W = np.exp(-Z)
    D = 1.0 + BETA * W + GAMMA * W * W
    with np.errstate(divide="ignore", invalid="ignore", over="ignore"):
        S = 1.0 + 4.0 / D
        F = polynomial_value(S)
        phase = np.angle(np.exp(1j * F.imag))
        log_mod = np.clip(F.real, -7.0, 7.0)
        brightness = (log_mod - log_mod.min()) / max(float(log_mod.max() - log_mod.min()), 1e-12)
        phase_rgb = plt.get_cmap("twilight")((phase + np.pi) / (2.0 * np.pi))[:, :, :3]
        # Use logarithmic modulus to modulate brightness while retaining phase hue.
        rgb = np.clip(phase_rgb * (0.32 + 0.68 * brightness[:, :, None]), 0.0, 1.0)
    singular = np.abs(D) < 2e-4
    rgb[singular] = np.array([0.02, 0.02, 0.04])
    ax.imshow(rgb, extent=[xr[0], xr[-1], yi[0], yi[-1]], origin="lower", aspect="auto")

    # Pole lifts for w=-1±i in the 0<=Im(z)<2pi strip.
    pole_ws = [-1.0 + 1.0j, -1.0 - 1.0j]
    pole_zs = []
    for wp in pole_ws:
        zp = -np.log(wp)
        zp = complex(zp.real, zp.imag % (2.0 * np.pi))
        pole_zs.append(zp)
        ax.scatter([zp.real], [zp.imag], marker="x", s=75, linewidths=2.0,
                   label="sigmoid pole" if len(pole_zs) == 1 else None)
    ax.set_xlim(xr[0], xr[-1]); ax.set_ylim(yi[0], yi[-1])
    ax.set_xlabel("Re(z)"); ax.set_ylabel("Im(z)")
    ax.set_title("A. Phase portrait of E(z)=exp(P(S(z)))")
    ax.legend(loc="upper right", framealpha=0.88)
    ax.text(0.02, 0.02, "Hue: arg(E)   Brightness: log|E|", transform=ax.transAxes,
            fontsize=8, bbox={"facecolor": "white", "alpha": 0.8, "edgecolor": "none"})

    # Panel B: inverse-branch orbit on the Julia set.
    ax = axes[1]
    jx, jy, branch_bits, repelling = inverse_branch_julia_sample(
        n_points=max(80_000, resolution * resolution // 3)
    )
    ax.scatter(jx[branch_bits == 0], jy[branch_bits == 0], s=0.9, alpha=0.55,
               label="inverse branch −", rasterized=True)
    ax.scatter(jx[branch_bits == 1], jy[branch_bits == 1], s=0.9, alpha=0.55,
               label="inverse branch +", rasterized=True)
    ax.set_xlim(-1.95, -0.05); ax.set_ylim(-2.08, 2.08)
    ax.set_aspect("equal", adjustable="box")
    ax.set_xlabel("Re(w)"); ax.set_ylabel("Im(w)")
    ax.set_title("B. Julia portrait from coded inverse branches")
    ax.legend(loc="upper right", fontsize=7.5, framealpha=0.88, markerscale=5)
    ax.text(0.02, 0.02, "Each address digit chooses one quadratic preimage.\n"
            "Backward orbit is sampled numerically; no dimension claim.",
            transform=ax.transAxes, fontsize=7.0,
            bbox={"facecolor": "white", "alpha": 0.86, "edgecolor": "none"})
    # A magnified viewport makes the disconnected fine-scale clusters visible.
    inset = ax.inset_axes([0.50, 0.50, 0.46, 0.43])
    inset.scatter(jx[branch_bits == 0], jy[branch_bits == 0], s=1.0, alpha=0.65, rasterized=True)
    inset.scatter(jx[branch_bits == 1], jy[branch_bits == 1], s=1.0, alpha=0.65, rasterized=True)
    inset.set_xlim(-1.84, -1.62); inset.set_ylim(1.72, 1.96)
    inset.set_title("zoom", fontsize=7, pad=2)
    inset.tick_params(labelsize=6)

    # Panel C: phase-gradient polynomial reconstruction.
    ax = axes[2]
    reconstruction = phase_reconstruction()
    truth = np.array([float(c.real) for c in np.arange(1, len(P_COEFFS_ASC)) * P_COEFFS_ASC[1:]])
    recovered = np.array([v[0] for v in reconstruction["recovered_Pprime_coefficients_ascending"]])
    indices = np.arange(len(truth))
    width = 0.36
    ax.bar(indices - width / 2, truth, width, label="true P′ coefficients")
    ax.bar(indices + width / 2, recovered, width, label="recovered from phase")
    ax.set_xticks(indices, [f"X^{i}" if i else "1" for i in indices])
    ax.set_xlabel("basis coefficient of P′(X)")
    ax.set_ylabel("coefficient value")
    ax.set_title("C. Recovering P′ from phase-gradient samples")
    ax.legend(loc="best", fontsize=8)
    ax.text(0.03, 0.03,
            f"samples = {reconstruction['sample_count']}\n"
            f"rank = {reconstruction['rank']}\n"
            f"max coefficient error = {reconstruction['max_abs_derivative_coefficient_error']:.2e}\n"
            f"relative fit residual = {reconstruction['relative_fit_residual']:.2e}\n"
            f"cond(V) = {reconstruction['condition_number']:.2e}",
            transform=ax.transAxes, fontsize=8,
            bbox={"facecolor": "white", "alpha": 0.88, "edgecolor": "none"})

    fig.savefig(out_path, dpi=dpi)
    plt.close(fig)
    return reconstruction, {"pole_lifts": [[p.real, p.imag] for p in pole_zs],
                             "rational_map_fixed_point": fixed_point_real(),
                             "julia_inverse_orbit_seed": [float(repelling.real), float(repelling.imag)],
                             "julia_inverse_orbit_points": int(len(jx)),
                             "julia_inverse_branch_counts": [int(np.sum(branch_bits == 0)), int(np.sum(branch_bits == 1))]}


def main():
    parser = argparse.ArgumentParser(description="Render the Hodge 259 sigmoid/phase/Julia atlas")
    parser.add_argument("--out", default="hodge259_atlas.png", help="output PNG path")
    parser.add_argument("--report", default="hodge259_report.json", help="output JSON report path")
    parser.add_argument("--resolution", type=int, default=760)
    parser.add_argument("--maxiter", type=int, default=90)
    parser.add_argument("--dpi", type=int, default=180)
    args = parser.parse_args()
    if args.resolution < 200:
        parser.error("--resolution must be at least 200")
    if args.maxiter < 20:
        parser.error("--maxiter must be at least 20")

    out_path = Path(args.out)
    report_path = Path(args.report)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.parent.mkdir(parents=True, exist_ok=True)

    reconstruction, dynamics = render(out_path, args.resolution, args.maxiter, args.dpi)
    report = {
        "model": {
            "beta": BETA,
            "gamma": GAMMA,
            "sigmoid": "S(z)=1+4/(1+exp(-z)+(1/2)exp(-2z))",
            "rational_map": "R(w)=1+8/(w^2+2w+2)",
            "P_coefficients_ascending": [[float(c.real), float(c.imag)] for c in P_COEFFS_ASC],
        },
        "phase_reconstruction": reconstruction,
        "dynamics_visual": dynamics,
        "interpretation": {
            "certified_in_lean": [
                "exact cleared-denominator differential identity for the asymmetric sigmoid",
                "exact finite critical-orbit values entering a trapping interval",
                "interval invariance and a uniform derivative contraction bound",
                "injectivity of the degree-2 polynomial coefficient recovery map from three distinct samples",
            ],
            "numerical_only": [
                "the rendered coded inverse-branch orbit is a floating-point Julia-set portrait",
                "least-squares phase reconstruction is a synthetic numerical demonstration, not blind recovery from independent measurements",
                "the repelling fixed-point seed and inverse orbit are floating-point approximations",
                "no Hausdorff dimension is claimed",
            ],
        },
    }
    report_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"[OK] wrote {out_path}")
    print(f"[OK] wrote {report_path}")
    print(f"[phase fit] max coefficient error = {reconstruction['max_abs_derivative_coefficient_error']:.3e}")
    print(f"[phase fit] relative residual = {reconstruction['relative_fit_residual']:.3e}")
    print(f"[dynamics] attracting fixed point = {dynamics['rational_map_fixed_point']:.12f}")
    print(f"[dynamics] sampled inverse-branch points = {dynamics['julia_inverse_orbit_points']}")
    print("[note] Julia portrait is a numerical inverse-orbit sample; no dimension claim is made")


if __name__ == "__main__":
    main()
