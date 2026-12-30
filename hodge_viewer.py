#!/usr/bin/env python3
"""
hodge_viewer.py — Interactive 3D Quaternion-Sigmoid Complementary Hypersurface
                  & n-D Givens-Rotation 2D-by-2D Hodge Projector

Dependencies: numpy, matplotlib
Run:          python3 hodge_viewer.py
"""
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.widgets import Slider, RadioButtons, Button


# ==============================================================================
# EXACT MATRICES FROM VERIFIED LEAN FILES (hodge28, hodge31, hodge14/26)
# ==============================================================================

G_K5 = np.array([
    [32, 14, 16,  7, -7,  7, 14, -14,  7, -7],
    [14, 32,  7, 14, -14, 16,  7,  -7, -7,  7],
    [16,  7, 32, 14,  7, 14,  7,  -7, -7, -14],
    [ 7, 14, 14, 32, 14,  7, 16,   7,  7, 14],
    [-7, -14, 7, 14, 32, -7,  7,  16, 14,  7],
    [ 7, 16, 14,  7, -7, 32, 14,   7, -14, -7],
    [14,  7,  7, 16,  7, 14, 32,  14, 14,  7],
    [-14, -7, -7, 7, 16,  7, 14,  32,  7, 14],
    [ 7, -7, -7,  7, 14, -14, 14,  7, 32, 16],
    [-7,  7, -14, 14, 7, -7,  7,  14, 16, 32],
], dtype=float)


def u35_primitive_matrix(v_val: float) -> np.ndarray:
    """Exact 4x4 primitive Hodge-Riemann matrix for U_{3,5}+B_1 (hodge28.lean).
    v_val=1.0 is Euclidean (PD); v_val=3.0 is the Q=-8 counterexample."""
    w = np.array([1.0, 1.0, 1.0, 1.0, 3.0])
    A = np.zeros((5, 5))
    for i in range(5):
        for j in range(5):
            if i == j:
                continue
            s = 0.0
            for k in range(5):
                if k == i or k == j:
                    continue
                tr = tuple(sorted((i, j, k)))
                V = v_val if tr in ((0, 1, 4), (2, 3, 4)) else 1.0
                s += w[k] * V
            A[i, j] = 2.0 * s
    c = A @ w
    _, _, Vt = np.linalg.svd(c.reshape(1, 5))
    B = Vt[1:].T  # 5 x 4 orthonormal basis of H0 = {w^T A y = 0}
    return -B.T @ A @ B


def weil_hermitian_matrix(field: str = "Qi") -> np.ndarray:
    """8x8 real quadratic form of signature (4, 4) for non-split Weil 4-folds."""
    if field == "Qi":
        # K = Q(i), det(H) = 3 not a norm from Q(i) (hodge26.lean)
        return np.diag([1.0, 1.0, 1.0, 1.0, -1.0, -1.0, -3.0, -3.0])
    # K = Q(sqrt(-3)), det(H) = 2 (equiv. 8) not a norm from Q(sqrt(-3)) (hodge14/18)
    return np.diag([1.0, 3.0, 1.0, 3.0, -1.0, -3.0, -2.0, -6.0])


def givens_pairs(n: int):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def apply_givens(n: int, pair_idx: int, theta: float, mix_angle: float) -> np.ndarray:
    """Build an SO(n) rotation combining the active Givens plane (i, j)
    with a secondary cyclic sweep so every 2D slice is reachable smoothly."""
    R = np.eye(n)
    pairs = givens_pairs(n)
    i, j = pairs[pair_idx % len(pairs)]
    c, s = np.cos(theta), np.sin(theta)
    R[i, i], R[i, j] = c, -s
    R[j, i], R[j, j] = s, c
    # Secondary orthogonal plane rotation for richer n-D exploration
    if n >= 4:
        k, l = pairs[(pair_idx + n) % len(pairs)]
        G2 = np.eye(n)
        cm, sm = np.cos(mix_angle), np.sin(mix_angle)
        G2[k, k], G2[k, l] = cm, -sm
        G2[l, k], G2[l, l] = sm, cm
        R = G2 @ R
    return R


# ==============================================================================
# MAIN INTERACTIVE FIGURE
# ==============================================================================

def main():
    fig = plt.figure(figsize=(13.5, 7.6))
    fig.canvas.manager.set_window_title("Hodge & Quaternion Sigmoid n-D Projection Viewer")

    # Left: 3D view (Quaternion Sigmoid OR 3D slice of Q)
    ax3d = fig.add_axes([0.04, 0.24, 0.43, 0.68], projection="3d")
    # Right: 2D projection view (2D slice of Q or complex slice of sigmoid)
    ax2d = fig.add_axes([0.53, 0.27, 0.44, 0.63])

    # Controls
    ax_radio = fig.add_axes([0.04, 0.03, 0.20, 0.17])
    radio = RadioButtons(
        ax_radio,
        ("Quaternion Sigmoid", "U35+B1 (4D)", "Coxeter M(K5) (10D)", "Weil Q(i) (8D)"),
        active=0,
    )

    ax_s1 = fig.add_axes([0.31, 0.14, 0.46, 0.03])
    ax_s2 = fig.add_axes([0.31, 0.09, 0.46, 0.03])
    ax_s3 = fig.add_axes([0.31, 0.04, 0.46, 0.03])

    s_plane = Slider(ax_s1, "Plane / x-slice", 0.0, 44.0, valinit=0.0, valstep=1.0)
    s_theta = Slider(ax_s2, "Givens θ (rad)", 0.0, 2.0 * np.pi, valinit=0.35)
    s_param = Slider(ax_s3, "Deform V / Mix φ", 1.0, 3.0, valinit=1.0)

    ax_btn = fig.add_axes([0.82, 0.06, 0.13, 0.08])
    btn_step = Button(ax_btn, "Next 2D Plane")

    state = {"mode": "Quaternion Sigmoid", "plane": 0}

    # Pre-build a small integer lattice sample in Z^8 for Weil mode (radius <= 1)
    rng = np.random.default_rng(42)
    Z8_pts = rng.integers(-1, 2, size=(600, 8)).astype(float)
    Z8_pts = Z8_pts[np.any(Z8_pts != 0, axis=1)]

    def draw(_=None):
        mode = state["mode"]
        ax3d.cla()
        ax2d.cla()

        if mode == "Quaternion Sigmoid":
            # Map sliders to real-part x_slice in [-2.5, 5.2], rotation angle theta, and pole cutoff
            x_slice = -2.5 + 7.7 * (s_param.val - 1.0) / 2.0
            theta_rot = s_theta.val

            # --- LEFT 3D: f1(x + r u) and antisurface 6 - f1(x + r u) over (x, r) ---
            xs = np.linspace(-3.0, 5.5, 70)
            rs = np.linspace(-2.6, 2.6, 70)
            X, R = np.meshgrid(xs, rs)
            ex = np.exp(-X)
            denom = 1.0 + 2.0 * ex * np.cos(R) + ex**2
            denom_safe = np.where(denom < 0.08, np.nan, denom)
            re_f1 = 1.0 + 4.0 * (1.0 + ex * np.cos(R)) / denom_safe
            re_anti = 6.0 - re_f1

            ax3d.plot_surface(X, R, np.clip(re_f1, -2, 8), alpha=0.72, cmap="viridis", linewidth=0)
            ax3d.plot_surface(X, R, np.clip(re_anti, -2, 8), alpha=0.55, cmap="plasma", linewidth=0)
            # Mark certified T_FP_REAL fixed point x* ~ 4.9725 on r = 0
            x_star = 4.972486943658245
            ax3d.scatter([x_star], [0.0], [x_star], color="red", s=60, label="T_FP_REAL (hodge32)")
            ax3d.set_title("Quaternion Sigmoid f₁(q) & Antisurface 6 - f₁(q)\nSlice q = x + r·u (u² = -1)")
            ax3d.set_xlabel("Re(q) = x")
            ax3d.set_ylabel("|Im(q)| = r")
            ax3d.set_zlabel("Re(f₁) / Re(anti)")
            ax3d.view_init(elev=24, azim=np.degrees(theta_rot) - 60)

            # --- RIGHT 2D: Cross-section at fixed Re(q) = x_slice in Im(H) (r1, r2) ---
            g = np.linspace(-7.0, 7.0, 220)
            U1, U2 = np.meshgrid(g, g)
            rad = np.sqrt(U1**2 + U2**2)
            ex0 = np.exp(-x_slice)
            den0 = 1.0 + 2.0 * ex0 * np.cos(rad) + ex0**2
            # Signed gap magnitude |f1 - f1_anti| = 4 |tanh(q/2)|
            gap_re = 4.0 * (1.0 - ex0**2) / np.maximum(den0, 1e-4)
            gap_im = 8.0 * ex0 * np.sin(rad) / np.maximum(den0, 1e-4)
            gap_mag = np.log1p(np.sqrt(gap_re**2 + gap_im**2))

            ax2d.contourf(U1, U2, gap_mag, levels=28, cmap="inferno")
            # Overlay theoretical zero-shells r = 2*pi and pole-shells r = pi, 3*pi
            ang = np.linspace(0, 2 * np.pi, 300)
            ax2d.plot(np.pi * np.cos(ang), np.pi * np.sin(ang), "c--", lw=1.4, label="Pole shell r = π")
            ax2d.plot(2 * np.pi * np.cos(ang), 2 * np.pi * np.sin(ang), "w:", lw=1.5, label="Zero shell r = 2π")
            ax2d.set_aspect("equal")
            ax2d.set_title(f"2D Slice of Im(ℍ) at Re(q) = {x_slice:.2f}\nlog(1 + |f₁ - f₁_anti|) = log(1 + 4|tanh(q/2)|)")
            ax2d.set_xlabel("i-axis")
            ax2d.set_ylabel("j-axis")
            ax2d.legend(loc="upper right", fontsize=8)

        else:
            if mode == "U35+B1 (4D)":
                v_val = s_param.val
                M = u35_primitive_matrix(v_val)
                n = 4
                subtitle = f"U_{{3,5}} ⊕ B₁ (4D P²): V₀₁₄=V₂₃₄={v_val:.2f}  (crit ≈ 2.67, Q=-8 at 3.0)"
                mix = 0.4 * s_theta.val
            elif mode == "Coxeter M(K5) (10D)":
                M = G_K5
                n = 10
                mix = (s_param.val - 1.0) * np.pi
                subtitle = f"Coxeter A₄ / M(K₅) (10D P²): Bareiss PD, Δ₁₀=188956800000"
            else:
                M = weil_hermitian_matrix("Qi")
                n = 8
                mix = (s_param.val - 1.0) * np.pi
                subtitle = "Non-Split Weil 4-Fold K=ℚ(i) (8D, det H = 3 ∉ N(ℚ(i)ˣ))"

            pairs = givens_pairs(n)
            pidx = int(s_plane.val) % len(pairs)
            i_p, j_p = pairs[pidx]
            R = apply_givens(n, pidx, s_theta.val, mix)
            M_rot = R.T @ M @ R

            # Leading 2x2 slice (projected 2D plane (e_0, e_1) after n-D Givens rotation)
            M2 = M_rot[np.ix_([i_p, j_p], [i_p, j_p])]
            eigs_all = np.linalg.eigvalsh(M)
            eigs_2d = np.linalg.eigvalsh(M2)

            # --- RIGHT 2D: Level curves u^T M2 u = c ---
            lim = 1.6
            gx = np.linspace(-lim, lim, 220)
            U, V = np.meshgrid(gx, gx)
            Q2 = M2[0, 0] * U**2 + 2.0 * M2[0, 1] * U * V + M2[1, 1] * V**2

            vmax = max(abs(Q2).max(), 1.0)
            ax2d.contourf(U, V, Q2, levels=25, cmap="RdBu_r", vmin=-vmax, vmax=vmax, alpha=0.75)
            ax2d.contour(U, V, Q2, levels=[0.0], colors=["black"], linewidths=2.2)
            # Highlight unit level sets Q = +1 and Q = -1
            if Q2.max() > 1.0:
                ax2d.contour(U, V, Q2, levels=[1.0], colors=["lime"], linewidths=1.8)
            if Q2.min() < -1.0:
                ax2d.contour(U, V, Q2, levels=[-1.0], colors=["yellow"], linewidths=1.8, linestyles="--")

            # In Weil mode, overlay projected Z^8 lattice points colored by sign of Q_H
            if mode == "Weil Q(i) (8D)":
                q_vals = np.einsum("bi,ij,bj->b", Z8_pts, M, Z8_pts)
                proj = Z8_pts @ R[:, [i_p, j_p]]
                mask_in = (np.abs(proj[:, 0]) < lim) & (np.abs(proj[:, 1]) < lim)
                pos = mask_in & (q_vals > 0)
                neg = mask_in & (q_vals < 0)
                zer = mask_in & (np.abs(q_vals) < 1e-9)
                ax2d.scatter(proj[pos, 0], proj[pos, 1], s=10, c="cyan", alpha=0.55, label="ℤ⁸ (Q>0)")
                ax2d.scatter(proj[neg, 0], proj[neg, 1], s=10, c="orange", alpha=0.55, label="ℤ⁸ (Q<0)")
                if np.any(zer):
                    ax2d.scatter(proj[zer, 0], proj[zer, 1], s=26, c="white", edgecolors="k", label="Isotropic ℤ⁸")
                ax2d.legend(loc="upper right", fontsize=8)

            ax2d.set_aspect("equal")
            status = "ELLIPTIC (PD)" if eigs_2d[0] > 1e-9 else ("HYPERBOLIC (INDEF)" if eigs_2d[0] < -1e-9 else "CRITICAL")
            ax2d.set_title(
                f"{subtitle}\nGivens Plane #{pidx+1}/{len(pairs)} (e_{i_p}, e_{j_p}) | "
                f"2D λ = ({eigs_2d[0]:+.2f}, {eigs_2d[1]:+.2f}) [{status}]"
            )
            ax2d.set_xlabel("Rotated coord u₀")
            ax2d.set_ylabel("Rotated coord u₁")

            # --- LEFT 3D: Surface z = Q2(u₀, u₁) + global spectrum bar readout ---
            step = 4
            ax3d.plot_surface(
                U[::step, ::step], V[::step, ::step], Q2[::step, ::step],
                cmap="RdBu_r", vmin=-vmax, vmax=vmax, alpha=0.88, linewidth=0
            )
            ax3d.plot_surface(
                U[::step, ::step], V[::step, ::step], np.zeros_like(Q2[::step, ::step]),
                color="gray", alpha=0.18, linewidth=0
            )
            ax3d.set_title(
                f"3D Quadratic Relief z = Q(u₀, u₁)\n"
                f"Global {n}D min λ = {eigs_all[0]:+.3f}, max λ = {eigs_all[-1]:+.3f}"
            )
            ax3d.set_xlabel("u₀")
            ax3d.set_ylabel("u₁")
            ax3d.set_zlabel("Q(u₀, u₁)")

        fig.canvas.draw_idle()

    def on_mode(label):
        state["mode"] = label
        if label == "Quaternion Sigmoid":
            s_plane.label.set_text("Unused (Sigmoid)")
            s_param.label.set_text("Re(q) sweep")
        elif label == "U35+B1 (4D)":
            s_plane.label.set_text("Plane (0..5)")
            s_param.label.set_text("V₀₁₄ = V₂₃₄")
        elif label == "Coxeter M(K5) (10D)":
            s_plane.label.set_text("Plane (0..44)")
            s_param.label.set_text("2nd Givens φ")
        else:
            s_plane.label.set_text("Plane (0..27)")
            s_param.label.set_text("2nd Givens φ")
        draw()

    def on_next(_):
        mode = state["mode"]
        n_map = {"U35+B1 (4D)": 6, "Coxeter M(K5) (10D)": 45, "Weil Q(i) (8D)": 28}
        total = n_map.get(mode, 1)
        nxt = (int(s_plane.val) + 1) % total
        s_plane.set_val(nxt)

    radio.on_clicked(on_mode)
    s_plane.on_changed(draw)
    s_theta.on_changed(draw)
    s_param.on_changed(draw)
    btn_step.on_clicked(on_next)

    draw()
    plt.show()


if __name__ == "__main__":
    main()
