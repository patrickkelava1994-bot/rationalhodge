#!/usr/bin/env python3
"""
inward_gated_ray_blowup_lab.py
==============================
Companion numerical lab for `InwardGatedRayBlowupBridge.lean`:

1. Experiment 1 — One-Way Inward Radial Rays in C^2 & Blowup Incidence Lift (C^2 x P^1)
2. Experiment 2 — One-Way 1D Burgers Characteristic Semiflow (u_0(x) = -tanh(x))
3. Experiment 3 — Programmable 4-Station Lagrange Polynomial Gatter (6 rays, 4 partitions)
4. Experiment 4 — Double-Gate Arch Homology Cycle Rank (dim ker bdry: 0 vs 0 vs N - 1)
"""

from __future__ import annotations

import cmath
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT_DIR = Path("/home/pat/workspace/weather9_balanced_depth_fork/pint/certified_manifolds_lean")
MATH_DIR = Path("/home/pat/workspace/weather9_balanced_depth_fork/math")


def exp1_inward_rays_and_blowup() -> dict:
    K = 12
    w1, w2 = math.log(2.0), math.log(3.0)
    ks = np.arange(K)
    # Unit directions in C^2 from irrational prime-log winding
    u = np.stack([
        np.array([cmath.exp(1j * w1 * k) / math.sqrt(2.0) for k in ks]),
        np.array([cmath.exp(1j * w2 * k) / math.sqrt(2.0) for k in ks]),
    ], axis=1)  # [K, 2]
    R = 1.2 + 0.18 * ks  # strictly positive launch radii

    # Minimum pairwise distance on reverse/outward half-lines s in [-4, 0]
    s_rev = np.linspace(-4.0, 0.0, 120)
    pts_rev = (R[:, None] - s_rev[None, :])[:, :, None] * u[:, None, :]  # [K, S, 2]
    min_rev_dist = float("inf")
    for s_idx in range(len(s_rev)):
        p = pts_rev[:, s_idx, :]
        dmat = np.linalg.norm(p[:, None, :] - p[None, :, :], axis=-1)
        np.fill_diagonal(dmat, np.inf)
        min_rev_dist = min(min_rev_dist, float(np.min(dmat)))

    # Exact forward focal collision at s = R_k > 0
    apex_pts = np.array([(R[k] - R[k]) * u[k] for k in range(K)])
    max_apex_norm = float(np.max(np.linalg.norm(apex_pts, axis=-1)))

    # Blowup / incidence-graph lift (x, u_k) across all s in [-4, +4]
    s_all = np.linspace(-4.0, 4.0, 160)
    min_lift_dist = float("inf")
    for s_val in s_all:
        p = (R[:, None] - s_val) * u
        lifted = np.concatenate([p, u], axis=-1)
        dmat = np.linalg.norm(lifted[:, None, :] - lifted[None, :, :], axis=-1)
        np.fill_diagonal(dmat, np.inf)
        min_lift_dist = min(min_lift_dist, float(np.min(dmat)))

    assert min_rev_dist > 0.3, f"Reverse min dist too small: {min_rev_dist}"
    assert max_apex_norm < 1e-15
    assert min_lift_dist > 0.2, f"Lift min dist too small: {min_lift_dist}"

    return {
        "n_rays": K,
        "min_reverse_pairwise_dist": min_rev_dist,
        "max_forward_apex_norm": max_apex_norm,
        "min_blowup_lift_pairwise_dist": min_lift_dist,
        "radii": R.tolist(),
        "u_real_2d": np.real(u[:, 0]).tolist(),
        "u_imag_2d": np.imag(u[:, 0]).tolist(),
    }


def exp2_burgers_semiflow() -> dict:
    x0 = np.linspace(-3.0, 3.0, 40)
    u0 = -np.tanh(x0)
    # Reverse times t in [-3, 0]: check strict ordering X(x_1, t) < X(x_2, t)
    t_rev = np.linspace(-3.0, 0.0, 150)
    inversions_rev = 0
    min_rev_gap = float("inf")
    for t in t_rev:
        xt = x0 + u0 * t
        gaps = np.diff(xt)
        if np.any(gaps <= 0):
            inversions_rev += 1
        min_rev_gap = min(min_rev_gap, float(np.min(gaps)))

    # Forward collision times between adjacent pairs
    shock_times = -(np.diff(x0)) / np.diff(u0)
    assert inversions_rev == 0
    assert float(np.min(shock_times)) > 1.0  # -u0'(0) = 1.0 -> exact inf shock time = 1.0

    # Also test forward crossings at t = 2.0
    xt_fwd = x0 + u0 * 2.0
    inversions_fwd = int(np.sum(np.diff(xt_fwd) <= 0))
    assert inversions_fwd > 0

    return {
        "n_chars": len(x0),
        "reverse_inversions": inversions_rev,
        "min_reverse_gap": min_rev_gap,
        "min_forward_shock_time": float(np.min(shock_times)),
        "forward_inversions_at_t2": inversions_fwd,
        "x0": x0[::3].tolist(),
        "u0": u0[::3].tolist(),
    }


def lagrange_eval(a: np.ndarray, m: int, t: np.ndarray) -> np.ndarray:
    res = np.ones_like(t, dtype=float)
    for j in range(len(a)):
        if j != m:
            res *= (t - a[j]) / (a[m] - a[j])
    return res


def exp3_programmable_lagrange_gatter() -> dict:
    a = np.array([-3.0, -1.0, 1.0, 3.0])
    # 6 rays, 4 stations:
    #   a_0=-3: [{0,1}, {2,3}, {4,5}]
    #   a_1=-1: [{0,2,4}, {1,3,5}]
    #   a_2= 1: [{0,1,2,3,4,5}] (total pinch at y=0)
    #   a_3= 3: [{0},{1},{2},{3},{4},{5}] (total separation)
    c = np.array([
        [-1.0, -0.8, 0.0, -2.5],  # ray 0
        [-1.0,  0.8, 0.0, -1.5],  # ray 1
        [ 0.0, -0.8, 0.0, -0.5],  # ray 2
        [ 0.0,  0.8, 0.0,  0.5],  # ray 3
        [ 1.0, -0.8, 0.0,  1.5],  # ray 4
        [ 1.0,  0.8, 0.0,  2.5],  # ray 5
    ])
    u = np.array([-2.5, -1.5, -0.5, 0.5, 1.5, 2.5])

    def eval_rays(ts: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        K = c.shape[0]
        W = np.zeros((K, len(ts)))
        V = np.zeros((K, len(ts)))
        guard = np.ones_like(ts)
        for j in range(len(a)):
            guard *= (ts - a[j])
        for m in range(len(a)):
            Lm = lagrange_eval(a, m, ts)
            for k in range(K):
                W[k] += Lm * c[k, m]
        for k in range(K):
            V[k] = guard * u[k]
        return W, V

    # Station partition verification
    Ws, Vs = eval_rays(a)
    max_station_err = float(np.max(np.abs(Ws - c))) + float(np.max(np.abs(Vs)))
    assert max_station_err < 1e-13

    station_partitions = []
    for m in range(len(a)):
        groups: dict[int, list[int]] = {}
        for k in range(6):
            key = round(float(Ws[k, m]) * 1000)
            groups.setdefault(key, []).append(k)
        station_partitions.append(sorted(sorted(g) for g in groups.values()))

    # Off-gate continuum non-intersection check (2000 points avoiding stations by >= 1e-3)
    ts = np.linspace(-3.4, 3.4, 2001)
    mask_off = np.all(np.abs(ts[:, None] - a[None, :]) >= 1e-2, axis=1)
    ts_off = ts[mask_off]
    Wo, Vo = eval_rays(ts_off)
    min_off_dist = float("inf")
    for idx in range(len(ts_off)):
        pts = np.stack([Wo[:, idx], Vo[:, idx]], axis=1)
        dmat = np.linalg.norm(pts[:, None, :] - pts[None, :, :], axis=-1)
        np.fill_diagonal(dmat, np.inf)
        min_off_dist = min(min_off_dist, float(np.min(dmat)))
    assert min_off_dist > 0.05, f"Off-gate near collision: {min_off_dist}"

    # Curves for plotting (use a smaller grid)
    tp = np.linspace(-3.2, 3.2, 400)
    Wp, Vp = eval_rays(tp)

    return {
        "stations": a.tolist(),
        "station_partitions": station_partitions,
        "max_station_routing_err": max_station_err,
        "min_off_gate_2d_dist": min_off_dist,
        "off_gate_samples_checked": int(len(ts_off)),
        "plot_t": tp.tolist(),
        "plot_W": Wp.tolist(),
        "plot_V_scaled": (Vp / 20.0).tolist(),
    }


def exp4_double_gate_homology() -> dict:
    N = 6  # number of rays/edges
    # Case 1: N disjoint rays (2N vertices: s_k -> e_k)
    d1 = np.zeros((2 * N, N))
    for k in range(N):
        d1[2 * k, k] = -1.0
        d1[2 * k + 1, k] = 1.0
    ker1 = N - int(np.linalg.matrix_rank(d1))

    # Case 2: Single inward sink (N start vertices + 1 sink vertex)
    d2 = np.zeros((N + 1, N))
    for k in range(N):
        d2[k, k] = -1.0
        d2[N, k] = 1.0
    ker2 = N - int(np.linalg.matrix_rank(d2))

    # Case 3: Double-gate pinch (2 vertices: p_in and p_out)
    d3 = np.zeros((2, N))
    for k in range(N):
        d3[0, k] = -1.0
        d3[1, k] = 1.0
    ker3 = N - int(np.linalg.matrix_rank(d3))

    assert ker1 == 0 and ker2 == 0 and ker3 == N - 1
    return {
        "n_rays": N,
        "ungated_disjoint_ker_dim": ker1,
        "single_sink_inward_ker_dim": ker2,
        "double_gate_pinch_ker_dim": ker3,
    }


def build_atlas(rep: dict, out_path: Path) -> None:
    plt.style.use("dark_background")
    fig, axes = plt.subplots(2, 2, figsize=(15.5, 10.5), facecolor="#0b0f17")
    fig.suptitle(
        "One-Way Inward Collision Semiflows & Programmable Gated Intersection Bridge",
        fontsize=15, fontweight="bold", color="#f8fafc", y=0.98,
    )
    for ax in axes.flat:
        ax.set_facecolor("#111827")
        for sp in ax.spines.values():
            sp.set_color("#334155")
        ax.grid(True, alpha=0.18, color="#64748b", linestyle="--")

    # Panel 1: Inward radial rays (one-way sink at origin)
    ax1 = axes[0, 0]
    e1 = rep["exp1_inward_rays"]
    ur, ui, Rs = e1["u_real_2d"], e1["u_imag_2d"], e1["radii"]
    for k in range(e1["n_rays"]):
        s_rev = np.linspace(-1.0, 0.0, 20)
        s_fwd = np.linspace(0.0, Rs[k], 20)
        ax1.plot((Rs[k] - s_rev) * ur[k], (Rs[k] - s_rev) * ui[k], color="#38bdf8", lw=1.4, alpha=0.8)
        ax1.plot((Rs[k] - s_fwd) * ur[k], (Rs[k] - s_fwd) * ui[k], color="#f43f5e", lw=1.4, alpha=0.85)
    ax1.scatter([0], [0], color="#fde047", s=120, zorder=5, edgecolor="white", label="Forward sink (s = R_k)")
    ax1.set_title("1. Inward Radial Rays: Reverse Safe, Forward Sink", fontsize=11.5, color="#e2e8f0")
    ax1.set_xlabel("Re(z₁)", color="#cbd5e1")
    ax1.set_ylabel("Im(z₁)", color="#cbd5e1")
    ax1.legend(fontsize=8.5, facecolor="#0f172a", edgecolor="#334155")

    # Panel 2: Burgers characteristics (t <= 0 injective, t > 0 shock collisions)
    ax2 = axes[0, 1]
    e2 = rep["exp2_burgers"]
    ts = np.linspace(-2.5, 2.5, 100)
    for x0, u0 in zip(e2["x0"], e2["u0"]):
        t_r = ts[ts <= 0]
        t_f = ts[ts >= 0]
        ax2.plot(x0 + u0 * t_r, t_r, color="#22c55e", lw=1.3, alpha=0.85)
        ax2.plot(x0 + u0 * t_f, t_f, color="#f43f5e", lw=1.3, alpha=0.85)
    ax2.axhline(0.0, color="#fde047", lw=1.2, linestyle="--", label="t = 0 boundary")
    ax2.axhline(1.0, color="#a855f7", lw=1.2, linestyle=":", label="First shock t* = 1.0")
    ax2.set_title("2. Burgers Semiflow: u₀(x) = -tanh(x)", fontsize=11.5, color="#e2e8f0")
    ax2.set_xlabel("x(t)", color="#cbd5e1")
    ax2.set_ylabel("time t (green: reverse, red: forward)", color="#cbd5e1")
    ax2.legend(fontsize=8.5, facecolor="#0f172a", edgecolor="#334155")

    # Panel 3: Programmable 4-station Lagrange gatter (W-projection)
    ax3 = axes[1, 0]
    e3 = rep["exp3_lagrange_gatter"]
    tp = np.array(e3["plot_t"])
    colors = ["#38bdf8", "#22c55e", "#fde047", "#f43f5e", "#a855f7", "#fb923c"]
    for k in range(6):
        ax3.plot(tp, e3["plot_W"][k], color=colors[k], lw=1.8, alpha=0.9, label=f"ray {k}")
    for st in e3["stations"]:
        ax3.axvline(st, color="#94a3b8", lw=1.0, linestyle="--", alpha=0.6)
    ax3.set_title("3. 4-Station Lagrange Gatter (W-coord; guard V ≠ 0 off-gate)", fontsize=11.5, color="#e2e8f0")
    ax3.set_xlabel("t  (stations: -3, -1, +1, +3)", color="#cbd5e1")
    ax3.set_ylabel("W(t)", color="#cbd5e1")
    ax3.legend(fontsize=7.5, ncol=3, loc="upper left", facecolor="#0f172a", edgecolor="#334155")

    # Panel 4: Homology cycle rank ker(∂)
    ax4 = axes[1, 1]
    e4 = rep["exp4_homology"]
    cats = ["Un-gated\nDisjoint", "Single Inward\nSink", "Double-Gate\nPinch (Arches)"]
    vals = [e4["ungated_disjoint_ker_dim"], e4["single_sink_inward_ker_dim"], e4["double_gate_pinch_ker_dim"]]
    bars = ax4.bar(cats, vals, color=["#64748b", "#f43f5e", "#22c55e"], width=0.55)
    for b, v in zip(bars, vals):
        ax4.text(b.get_x() + b.get_width() / 2, v + 0.15, f"dim ker ∂ = {v}",
                 ha="center", va="bottom", color="#f8fafc", fontsize=11, fontweight="bold")
    ax4.set_ylim(0, 6.2)
    ax4.set_title("4. Homology Cycle Generation (N = 6 Rays)", fontsize=11.5, color="#e2e8f0")
    ax4.set_ylabel("Independent Closed Cycles (dim ker ∂)", color="#cbd5e1")

    plt.tight_layout(rect=[0, 0.01, 1, 0.955])
    fig.savefig(out_path, dpi=150, facecolor="#0b0f17")
    plt.close(fig)


def main() -> None:
    print("[1/4] Inward radial rays in C^2 & blowup lift...")
    e1 = exp1_inward_rays_and_blowup()
    print("[2/4] One-way 1D Burgers characteristics...")
    e2 = exp2_burgers_semiflow()
    print("[3/4] Programmable 4-station Lagrange polynomial gatter...")
    e3 = exp3_programmable_lagrange_gatter()
    print("[4/4] Double-gate arch homology cycle rank...")
    e4 = exp4_double_gate_homology()

    report = {
        "exp1_inward_rays": e1,
        "exp2_burgers": e2,
        "exp3_lagrange_gatter": e3,
        "exp4_homology": e4,
    }
    json_path = OUT_DIR / "inward_gated_ray_blowup_report.json"
    png_path = OUT_DIR / "inward_gated_ray_blowup_atlas.png"
    json_path.write_text(json.dumps(report, indent=2))
    build_atlas(report, png_path)

    (MATH_DIR / json_path.name).write_bytes(json_path.read_bytes())
    (MATH_DIR / png_path.name).write_bytes(png_path.read_bytes())

    print(f"[DONE] Saved {json_path.name} and {png_path.name}")
    print(f"  Exp 1: min rev dist={e1['min_reverse_pairwise_dist']:.4f}, max apex={e1['max_forward_apex_norm']:.2e}, min lift dist={e1['min_blowup_lift_pairwise_dist']:.4f}")
    print(f"  Exp 2: rev inversions={e2['reverse_inversions']}, min shock t*={e2['min_forward_shock_time']:.4f}, fwd inversions@t=2={e2['forward_inversions_at_t2']}")
    print(f"  Exp 3: station err={e3['max_station_routing_err']:.2e}, min off-gate 2D dist={e3['min_off_gate_2d_dist']:.4f}, partitions={e3['station_partitions']}")
    print(f"  Exp 4: dim ker(bdry) = disjoint:{e4['ungated_disjoint_ker_dim']}, single-sink:{e4['single_sink_inward_ker_dim']}, double-gate:{e4['double_gate_pinch_ker_dim']}")


if __name__ == "__main__":
    main()
