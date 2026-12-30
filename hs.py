#!/usr/bin/env python3
"""
sum_asymptotics_gif.py — Finite-Time Faulhaber Algebraic Dependence vs.
                         Compactified-Infinity Heat-Kernel Zeta Regularization

Exports: gif_05_zeta_summation_infinity.gif
Run:     python3 sum_asymptotics_gif.py
"""
import io
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image


def fig_to_pil(fig) -> Image.Image:
    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=110)
    buf.seek(0)
    return Image.open(buf).convert("P", palette=Image.ADAPTIVE)


def main():
    # Compactified cutoff axis s = T / (1 + T) in [0.05, 0.995] -> T in [0.053, 199]
    s_all = np.linspace(0.05, 0.995, 300)
    T_all = s_all / (1.0 - s_all)
    u_all = 1.0 / T_all

    # Exact heat-kernel regularized sums:
    #   F0(T) = sum_{n>=1} e^{-n/T}     = 1 / (e^u - 1)   = T   - 1/2  + O(1/T)
    #   F1(T) = sum_{n>=1} n e^{-n/T}   = e^u / (e^u-1)^2 = T^2 - 1/12 + O(1/T^2)
    #   F3(T) = sum_{n>=1} n^3 e^{-n/T}                   = 6 T^4 + 1/120 + O(1/T^2)
    eu = np.exp(u_all)
    F0 = 1.0 / (eu - 1.0)
    F1 = eu / (eu - 1.0) ** 2
    R0 = F0 - T_all            # -> zeta(0)  = -1/2
    R1 = F1 - T_all ** 2       # -> zeta(-1) = -1/12
    ratio = R1 / R0            # -> (-1/12) / (-1/2) = +1/6

    # Finite-time Faulhaber algebraic curve on compactified disk coords:
    N_pts = np.arange(1, 80, dtype=float)
    S0_pts = N_pts
    S1_pts = N_pts * (N_pts + 1.0) / 2.0
    S2_pts = N_pts * (N_pts + 1.0) * (2.0 * N_pts + 1.0) / 6.0
    x_alg = np.tanh(S0_pts / 15.0)
    y_alg1 = np.tanh(S1_pts / 225.0)
    y_alg2 = np.tanh(S2_pts / 3375.0)

    frames = []
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.9))
    idx_steps = np.linspace(12, len(s_all) - 1, 36, dtype=int)

    for idx in idx_steps:
        s_cur = s_all[idx]
        T_cur = T_all[idx]
        n_show = max(2, int(len(N_pts) * (idx / len(s_all))))

        # --- LEFT: Compactified Finite-Time Algebraic Dependence ---
        ax1.cla()
        ax1.plot(x_alg, y_alg1, "c-", lw=2.0, alpha=0.45, label="S₁ = S₀(S₀+1)/2 (deg 2)")
        ax1.plot(x_alg, y_alg2, "m-", lw=2.0, alpha=0.45, label="9 S₂² = S₁²(8 S₁+1) (deg 3)")
        ax1.scatter(x_alg[:n_show], y_alg1[:n_show], c="cyan", s=16)
        ax1.scatter(x_alg[:n_show], y_alg2[:n_show], c="magenta", s=14)
        ax1.scatter([1.0], [1.0], c="red", s=65, zorder=5, label="∞ corner (N → ∞)")
        ax1.set_xlim(0.0, 1.06); ax1.set_ylim(0.0, 1.06)
        ax1.set_xlabel("Compactified time tanh(S₀(N) / 15)")
        ax1.set_ylabel("Compactified sum tanh(Sₖ(N) / 15^{k+1})")
        ax1.set_title(
            f"Finite-Time Faulhaber Algebraic Manifold\n"
            f"N = {int(N_pts[n_show-1])} | S₁/S₀² = {S1_pts[n_show-1]/S0_pts[n_show-1]**2:.4f} → 1/2",
            fontsize=9.5,
        )
        ax1.grid(alpha=0.25); ax1.legend(loc="lower right", fontsize=8)

        # --- RIGHT: Smooth Cutoff Heat-Kernel Residual -> Exact Zeta Values at s = 1 ---
        ax2.cla()
        ax2.plot(s_all[:idx+1], R0[:idx+1], color="#1f77b4", lw=2.2, label="F₀(T) - T → ζ(0) = -1/2")
        ax2.plot(s_all[:idx+1], R1[:idx+1], color="#ff7f0e", lw=2.2, label="F₁(T) - T² → ζ(-1) = -1/12")
        ax2.plot(s_all[:idx+1], ratio[:idx+1], color="#2ca02c", lw=2.0, ls="--", label="Ratio R₁/R₀ → 1/6")
        ax2.axhline(-0.5, color="#1f77b4", ls=":", alpha=0.6)
        ax2.axhline(-1.0 / 12.0, color="#ff7f0e", ls=":", alpha=0.6)
        ax2.axhline(1.0 / 6.0, color="#2ca02c", ls=":", alpha=0.6)
        ax2.axvline(1.0, color="red", lw=1.5, ls="-", alpha=0.7)
        ax2.scatter([s_cur, s_cur, s_cur], [R0[idx], R1[idx], ratio[idx]], c=["#1f77b4", "#ff7f0e", "#2ca02c"], s=40, zorder=5)
        ax2.set_xlim(0.0, 1.04); ax2.set_ylim(-0.62, 0.35)
        ax2.set_xlabel("Compactified cutoff s = T / (1 + T)  [s = 1 is T = ∞]")
        ax2.set_ylabel("Regularized residual / ratio")
        ax2.set_title(
            f"Smooth Cutoff Regularization as T → ∞ (T = {T_cur:.1f})\n"
            f"R₀={R0[idx]:+.5f}, R₁={R1[idx]:+.5f}, R₁/R₀={ratio[idx]:+.5f} (exact 1/6={1/6:.5f})",
            fontsize=9.2,
        )
        ax2.grid(alpha=0.25); ax2.legend(loc="lower left", fontsize=8)

        fig.tight_layout()
        frames.append(fig_to_pil(fig))

    plt.close(fig)
    frames[0].save("gif_05_zeta_summation_infinity.gif", save_all=True, append_images=frames[1:], duration=110, loop=0, optimize=True)
    print("Saved gif_05_zeta_summation_infinity.gif (36 frames)")
    print(f"  At T = {T_all[-1]:.1f}:")
    print(f"    F0(T) - T    = {R0[-1]:+.10f}  (exact zeta(0)  = -0.5000000000)")
    print(f"    F1(T) - T^2  = {R1[-1]:+.10f}  (exact zeta(-1) = -0.0833333333)")
    print(f"    Ratio R1/R0  = {ratio[-1]:+.10f}  (exact 1/6      = +0.1666666667)")
    print(f"    Compare positive s: zeta(2)/pi^2 = {1/6:.10f} (rational!), zeta(4)/zeta(2)^2 = {2/5:.10f} (algebraic!),")
    zeta3 = sum(1.0 / (n ** 3) for n in range(1, 50000))
    print(f"                        zeta(3)/pi^3 = {zeta3 / (np.pi**3):.10f} (irrational / conj. transcendental)")


if __name__ == "__main__":
    main()
