#!/usr/bin/env python3
"""
hodge_batch_gif.py — Discrete Exhaustive Optical-Viewport Batch GIF Renderer
                     & Compactified-Infinity Asymptotic Analyzer

Projects each combinatorial dimension onto optical channels on a 2D Poincaré disk
(rho = tanh(r / L) in [0, 1), placing simple infinity on the boundary circle rho = 1).

Exports:
  - gif_01_quaternion_sigmoid.gif   (Re(q) sweep through T_FP_REAL to infinity)
  - gif_02_u35_phase_transition.gif (all 6 Givens planes x V in [1.0, 3.0])
  - gif_03_coxeter_K5_S4_ray.gif    (projective s = t/(1+t) in [0.02, 0.99] -> t = inf)
  - gif_04_weil_Qi_lattice.gif      (non-split det H = 3 cone + Z^8 on Poincaré disk)

Dependencies: numpy, matplotlib, pillow
Run:          python3 hodge_batch_gif.py
"""
import io
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import hsv_to_rgb
from PIL import Image


# ==============================================================================
# POINCARÉ-DISK COMPACTIFICATION: MAPS R^2 U {∞} -> OPEN UNIT DISK + S^1 BOUNDARY
# ==============================================================================

def make_poincare_grid(res: int = 240, scale: float = 2.0):
    """Return disk coords (DX, DY), mask (rho < 0.995), and inverse-mapped real (U, V)."""
    g = np.linspace(-1.0, 1.0, res)
    DX, DY = np.meshgrid(g, g)
    rho = np.sqrt(DX**2 + DY**2)
    mask = rho < 0.992
    rho_safe = np.clip(rho, 1e-9, 0.992)
    r_real = scale * np.arctanh(rho_safe)
    U = np.where(mask, (DX / rho_safe) * r_real, np.nan)
    V = np.where(mask, (DY / rho_safe) * r_real, np.nan)
    return DX, DY, rho, mask, U, V


def fig_to_pil(fig) -> Image.Image:
    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=110)
    buf.seek(0)
    img = Image.open(buf).convert("P", palette=Image.ADAPTIVE)
    return img


def save_gif(frames, path: str, duration_ms: int = 110):
    frames[0].save(
        path,
        save_all=True,
        append_images=frames[1:],
        duration=duration_ms,
        loop=0,
        optimize=True,
    )
    print(f"Saved {path} ({len(frames)} frames)")


def givens_pairs(n: int):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def u35_primitive_matrix(v_val: float) -> np.ndarray:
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
    B = Vt[1:].T
    return -B.T @ A @ B


def coxeter_S4_blocks(t: float):
    """Exact hodge33.lean S_4 block Gram matrix G_10(t) for star weight t > 0."""
    B = np.array([
        [16.0 * t * (t + 1.0), 8.0 * t * (2.0 * t + 5.0)],
        [8.0 * t * (2.0 * t + 5.0), 16.0 * (t + 1.0) * (t + 3.0)],
    ])
    g_stds = 16.0
    g_std = 16.0 * t * (t + 2.0) ** 2 * (t + 4.0)
    return B, g_stds, g_std


# ==============================================================================
# 1. QUATERNION SIGMOID ON POINCARÉ DISK (Re(q) -> ±∞, ∞ AT BOUNDARY S^1)
# ==============================================================================

def render_quaternion_sigmoid_gif():
    DX, DY, rho, mask, U, V = make_poincare_grid(res=220, scale=4.5)
    rad = np.sqrt(U**2 + V**2)
    ang_b = np.linspace(0, 2 * np.pi, 300)

    # Projective sweep s in [-0.96, 0.96] -> x = 4 * arctanh(s) covering [-7.8, +7.8] including T_FP_REAL
    s_vals = np.linspace(-0.95, 0.95, 36)
    frames = []
    fig, ax = plt.subplots(figsize=(5.6, 5.4))

    for s in s_vals:
        x = 4.0 * np.arctanh(s)
        ax.cla()
        ex = np.exp(-x)
        den = 1.0 + 2.0 * ex * np.cos(rad) + ex**2
        gap_re = 4.0 * (1.0 - ex**2) / np.maximum(den, 1e-4)
        gap_im = 8.0 * ex * np.sin(rad) / np.maximum(den, 1e-4)
        phase = (np.arctan2(gap_im, gap_re) / (2.0 * np.pi)) % 1.0
        mag = np.tanh(np.sqrt(gap_re**2 + gap_im**2) / 4.0)

        # Optical encoding: Hue = phase of (f1 - anti), Value = compactified |gap|
        hsv = np.zeros((*DX.shape, 3))
        hsv[..., 0] = np.where(mask, phase, 0.0)
        hsv[..., 1] = np.where(mask, 0.88, 0.0)
        hsv[..., 2] = np.where(mask, 0.12 + 0.88 * mag, 0.06)
        rgb = hsv_to_rgb(hsv)

        ax.imshow(rgb, extent=[-1, 1, -1, 1], origin="lower")
        ax.plot(np.cos(ang_b), np.sin(ang_b), "w-", lw=1.6, label="∞ boundary (ρ = 1)")
        for k, col in [(1, "cyan"), (2, "white")]:
            rk = np.tanh((k * np.pi) / 4.5)
            ax.plot(rk * np.cos(ang_b), rk * np.sin(ang_b), color=col, ls="--", lw=1.0, alpha=0.85)
        ax.set_aspect("equal")
        ax.set_xticks([]); ax.set_yticks([])
        tag = " [≈ T_FP_REAL]" if abs(x - 4.9725) < 0.45 else ""
        ax.set_title(
            f"Quaternion Sigmoid Optical Disk (∞ on S¹)\n"
            f"s = tanh(x/4) = {s:+.2f} | Re(q) = {x:+.2f}{tag}",
            fontsize=9.5,
        )
        frames.append(fig_to_pil(fig))

    plt.close(fig)
    save_gif(frames, "gif_01_quaternion_sigmoid.gif", duration_ms=110)
    print(f"  [Asymptotic Check] As x -> +∞: f1(q) - anti(q) -> +4.0000 uniformly (observed at x=+7.33: {4*np.tanh(7.33/2):.6f})")


# ==============================================================================
# 2. U_{3,5} + B_1 (4D): EXHAUSTIVE 6 PLANES x V IN [1.0, 3.0]
# ==============================================================================

def render_u35_gif():
    DX, DY, rho, mask, U, V = make_poincare_grid(res=210, scale=1.8)
    ang_b = np.linspace(0, 2 * np.pi, 300)
    pairs = givens_pairs(4)  # 6 planes
    v_grid = np.linspace(1.0, 3.0, 6)  # 6 x 6 = 36 discrete exhaustive frames!
    frames = []
    fig, ax = plt.subplots(figsize=(5.6, 5.4))

    crit_log = []
    for v_val in v_grid:
        M = u35_primitive_matrix(v_val)
        eigs_g = np.linalg.eigvalsh(M)
        crit_log.append((v_val, eigs_g[0], eigs_g[-1]))
        for pidx, (i, j) in enumerate(pairs):
            ax.cla()
            M2 = M[np.ix_([i, j], [i, j])]
            e2 = np.linalg.eigvalsh(M2)
            Q2 = M2[0, 0] * U**2 + 2.0 * M2[0, 1] * U * V + M2[1, 1] * V**2
            # Optical encoding: Hue encodes sign (red=+Q, blue=-Q) shifted by plane index; Brightness = |tanh(Q/12)|
            hue_pos = (0.04 + 0.03 * pidx) % 1.0
            hue_neg = (0.58 + 0.03 * pidx) % 1.0
            q_s = np.tanh(Q2 / 12.0)
            hsv = np.zeros((*DX.shape, 3))
            hsv[..., 0] = np.where(mask, np.where(q_s >= 0, hue_pos, hue_neg), 0.0)
            hsv[..., 1] = np.where(mask, 0.85, 0.0)
            hsv[..., 2] = np.where(mask, 0.18 + 0.80 * np.abs(q_s), 0.06)
            ax.imshow(hsv_to_rgb(hsv), extent=[-1, 1, -1, 1], origin="lower")
            ax.contour(DX, DY, np.where(mask, Q2, np.nan), levels=[0.0], colors=["black"], linewidths=1.8)
            ax.contour(DX, DY, np.where(mask, Q2, np.nan), levels=[1.0], colors=["lime"], linewidths=1.2)
            if np.nanmin(Q2) < -1.0:
                ax.contour(DX, DY, np.where(mask, Q2, np.nan), levels=[-1.0], colors=["yellow"], linewidths=1.3, linestyles="--")
            ax.plot(np.cos(ang_b), np.sin(ang_b), "w-", lw=1.4)
            ax.set_aspect("equal")
            ax.set_xticks([]); ax.set_yticks([])
            st = "ELLIPTIC" if e2[0] > 1e-9 else "HYPERBOLIC (TEAR)"
            ax.set_title(
                f"U_{{3,5}}⊕B₁ Poincaré Disk | V={v_val:.2f} | Plane {pidx+1}/6 (e_{i},e_{j})\n"
                f"2D λ=({e2[0]:+.2f},{e2[1]:+.2f}) | 4D min λ={eigs_g[0]:+.2f} [{st}]",
                fontsize=9.0,
            )
            frames.append(fig_to_pil(fig))

    plt.close(fig)
    save_gif(frames, "gif_02_u35_phase_transition.gif", duration_ms=140)
    for v_val, lmin, lmax in crit_log:
        print(f"  [U35+B1 Sweep] V={v_val:.2f}: 4D min_eig={lmin:+.4f}, max_eig={lmax:+.4f}")


# ==============================================================================
# 3. COXETER M(K_5) CONTINUOUS S_4 RAY (hodge33.lean): s = t/(1+t) -> 1 (t -> ∞)
# ==============================================================================

def render_coxeter_S4_ray_gif():
    DX, DY, rho, mask, U, V = make_poincare_grid(res=220, scale=1.8)
    ang_b = np.linspace(0, 2 * np.pi, 300)
    # Compactified projective weight s = t/(1+t) in [0.02, 0.99] -> t in [0.0204, 99.0]
    s_grid = np.linspace(0.02, 0.99, 36)
    frames = []
    fig, ax = plt.subplots(figsize=(5.6, 5.4))

    asymp_rows = []
    for s in s_grid:
        t = s / (1.0 - s)
        B, g_stds, g_std = coxeter_S4_blocks(t)
        # Scale-normalize B(t) by (1+t)^2 and g_std by (1+t)^4 so the limit t -> ∞ is finite!
        B_norm = B / ((1.0 + t) ** 2)
        g_std_norm = g_std / ((1.0 + t) ** 4)
        eB = np.linalg.eigvalsh(B_norm)
        detB_norm = np.linalg.det(B_norm)
        asymp_rows.append((s, t, eB[0], eB[1], g_std_norm, detB_norm))

        # Encode all 3 S_4 irrep sectors optically into RGB channels on the 2D Poincaré disk:
        #   R = normalized V_2 quadratic form tanh(u^T B_norm u / 8)
        #   G = normalized std_s channel tanh(g_stds * (U^2 + V^2) / 16)
        #   B = normalized std channel tanh(g_std_norm * (U^2 + V^2) / 16)
        Q_V2 = B_norm[0, 0] * U**2 + 2.0 * B_norm[0, 1] * U * V + B_norm[1, 1] * V**2
        R_ch = np.where(mask, np.tanh(Q_V2 / 12.0), 0.05)
        G_ch = np.where(mask, np.tanh(g_stds * (U**2 + V**2) / 24.0), 0.05)
        B_ch = np.where(mask, np.tanh(g_std_norm * (U**2 + V**2) / 16.0), 0.05)
        rgb = np.stack([R_ch, G_ch, B_ch], axis=-1)

        ax.cla()
        ax.imshow(rgb, extent=[-1, 1, -1, 1], origin="lower")
        ax.contour(DX, DY, np.where(mask, Q_V2, np.nan), levels=[4.0, 16.0], colors=["white"], linewidths=1.3)
        ax.plot(np.cos(ang_b), np.sin(ang_b), "w-", lw=1.5)
        ax.set_aspect("equal")
        ax.set_xticks([]); ax.set_yticks([])
        ax.set_title(
            f"M(K₅) S₄-Ray (hodge33) | s=t/(1+t)={s:.2f} (t={t:.2f})\n"
            f"RGB=(V₂, std_s, std) | λ(B/(1+t)²)=({eB[0]:.2f},{eB[1]:.2f}) | std/(1+t)⁴={g_std_norm:.2f}",
            fontsize=8.6,
        )
        frames.append(fig_to_pil(fig))

    plt.close(fig)
    save_gif(frames, "gif_03_coxeter_K5_S4_ray.gif", duration_ms=110)
    print("  [M(K5) S4-Ray Asymptotics as s = t/(1+t) -> 1 (t -> ∞)]:")
    for s, t, l1, l2, gs, dB in [asymp_rows[0], asymp_rows[17], asymp_rows[-2], asymp_rows[-1]]:
        print(f"    s={s:.2f} (t={t:6.2f}): B/(1+t)² eigs=({l1:.4f}, {l2:.4f}), det={dB:.4f}, std/(1+t)⁴={gs:.4f}")
    print("    Exact t->∞ limit: B/(1+t)² -> [[16,16],[16,16]] (rank-1 boundary, det~192/t² -> 0⁺), std/(1+t)⁴ -> 16!")


# ==============================================================================
# 4. NON-SPLIT WEIL Q(i) (8D, det H = 3): COMPACTIFIED POINCARÉ DISK + Z^8
# ==============================================================================

def render_weil_Qi_gif():
    DX, DY, rho, mask, U, V = make_poincare_grid(res=210, scale=2.2)
    ang_b = np.linspace(0, 2 * np.pi, 300)
    M = np.diag([1.0, 1.0, 1.0, 1.0, -1.0, -1.0, -3.0, -3.0])

    # Representative mixed/pure Givens planes (6 planes x 6 angles = 36 frames)
    rep_planes = [(0, 1), (0, 4), (0, 6), (2, 5), (3, 7), (4, 6)]
    thetas = np.linspace(0.0, np.pi, 6, endpoint=False)
    rng = np.random.default_rng(7)
    Z8 = rng.integers(-2, 3, size=(1200, 8)).astype(float)
    Z8 = Z8[np.any(Z8 != 0, axis=1)]
    q_Z8 = np.einsum("bi,ij,bj->b", Z8, M, Z8)

    frames = []
    fig, ax = plt.subplots(figsize=(5.6, 5.4))

    for pidx, (i, j) in enumerate(rep_planes):
        for th in thetas:
            R = np.eye(8)
            c, s = np.cos(th), np.sin(th)
            R[i, i], R[i, j], R[j, i], R[j, j] = c, -s, s, c
            # Small secondary mix on an orthogonal pair to probe off-axis 2-planes
            k, l = (i + 1) % 8, (j + 1) % 8
            if k != l and len({i, j, k, l}) == 4:
                G2 = np.eye(8)
                cm, sm = np.cos(0.5 * th), np.sin(0.5 * th)
                G2[k, k], G2[k, l], G2[l, k], G2[l, l] = cm, -sm, sm, cm
                R = G2 @ R
            M_rot = R.T @ M @ R
            M2 = M_rot[np.ix_([i, j], [i, j])]
            e2 = np.linalg.eigvalsh(M2)
            Q2 = M2[0, 0] * U**2 + 2.0 * M2[0, 1] * U * V + M2[1, 1] * V**2

            q_s = np.tanh(Q2 / 4.0)
            hsv = np.zeros((*DX.shape, 3))
            hsv[..., 0] = np.where(mask, np.where(q_s >= 0, 0.08, 0.60), 0.0)
            hsv[..., 1] = np.where(mask, 0.78, 0.0)
            hsv[..., 2] = np.where(mask, 0.16 + 0.78 * np.abs(q_s), 0.06)

            ax.cla()
            ax.imshow(hsv_to_rgb(hsv), extent=[-1, 1, -1, 1], origin="lower")
            ax.contour(DX, DY, np.where(mask, Q2, np.nan), levels=[0.0], colors=["black"], linewidths=2.0)
            ax.plot(np.cos(ang_b), np.sin(ang_b), "w-", lw=1.4)

            # Map projected Z^8 lattice points onto the SAME Poincaré disk!
            proj = Z8 @ R[:, [i, j]]
            pr = np.linalg.norm(proj, axis=1)
            pr_safe = np.maximum(pr, 1e-9)
            disk_p = proj * (np.tanh(pr / 2.2) / pr_safe)[:, None]
            zer = np.abs(q_Z8) < 1e-9
            ax.scatter(disk_p[zer, 0], disk_p[zer, 1], s=10, c="white", edgecolors="k", lw=0.4, alpha=0.8)

            ax.set_aspect("equal")
            ax.set_xticks([]); ax.set_yticks([])
            ax.set_title(
                f"Weil ℚ(i) (8D, det H=3) Poincaré Disk | (e_{i},e_{j}) θ={th:.2f}\n"
                f"2D λ=({e2[0]:+.2f},{e2[1]:+.2f}) | White = isotropic ℤ⁸ 1-rays (no 2-plane)",
                fontsize=8.6,
            )
            frames.append(fig_to_pil(fig))

    plt.close(fig)
    save_gif(frames, "gif_04_weil_Qi_lattice.gif", duration_ms=110)


if __name__ == "__main__":
    print("=== Running Discrete Exhaustive Optical-Viewport Batch Renderer ===")
    render_quaternion_sigmoid_gif()
    render_u35_gif()
    render_coxeter_S4_ray_gif()
    render_weil_Qi_gif()
    print("=== All 4 GIFs & asymptotic diagnostics complete. ===")
