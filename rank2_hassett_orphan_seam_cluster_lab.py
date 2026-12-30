#!/usr/bin/env python3
"""
4-Programmer x 8-Agent Argon-10 Distributed Cluster Campaign:
Rank-2 Non-K3 Hassett Antithesis Accretion Turing Machine, O(log log Delta_0)
Square-Root Moduli-Hop Cascade (up to Delta_0 = 10,000,019), Castelnuovo Ghost Zone,
and Exact-Q Macaulay 0D Point-Pinch vs 1D Curve-Seam Smoothing Dichotomy.

Emits:
  - `rank2_hassett_orphan_seam_report.json`
  - `rank2_hassett_orphan_seam_atlas.png` (4-panel dark-theme atlas)
"""
from __future__ import annotations

import json
import math
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

WS = Path("/home/pat/workspace/weather9_balanced_depth_fork")
if str(WS) not in sys.path:
    sys.path.insert(0, str(WS))
if str(WS / "argon10_neural_manifold") not in sys.path:
    sys.path.insert(0, str(WS / "argon10_neural_manifold"))

from argon10_distributed_cluster import (
    Argon10ClusterClient,
    Argon10ExperimentWorker,
    ClusterCoordinatorDB,
    ClusterHTTPServer,
    CodeManifestWatcher,
)
from argon10_manifold.rank2_hassett_seam import (
    quantize_rank2_hodge_lattice_cone,
    scan_hassett_k3_vs_orphan_carrier_growth,
    verify_point_pinch_vs_curve_seam_macaulay_exact_q,
)

OUT_DIR = WS / "argon10_wasm_dual_sandbox"
ART_DIR = Path("/home/pat/.gemini/antigravity/brain/0de7efd6-11e1-4964-bcb6-65df19ac5679")


def main() -> int:
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="r2_hassett_cluster_") as tmp_str:
        db = ClusterCoordinatorDB(
            db_path=Path(tmp_str) / "r2_hassett_campaign.sqlite",
            manifest_watcher=CodeManifestWatcher(workspace_root=WS),
            offline_timeout_sec=30.0,
            strict_code_sync=False,
        )
        srv = ClusterHTTPServer(("127.0.0.1", 0), db)
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            clients = [
                Argon10ClusterClient(srv.base_url, pid, f"agent-{ai}", device_info=f"seat-{pid}")
                for pid in ("pat", "dev-2", "dev-3", "dev-4")
                for ai in (1, 2)
            ]
            for cl in clients:
                cl.heartbeat()

            configs = [
                (1, 29, "floor_115"),
                (1, 253, "p2_anchor_1011"),
                (1, 1003, "s12_anchor_4011"),
                (1, 2503, "q2_anchor_10011"),
                (1, 10001, "p2_anchor_40003"),
                (1, 25004, "q2_anchor_100015"),
                (1, 99999, "q2_anchor_399995"),
                (1, 250001, "prime_1000003"),
                (1, 499998, "q2_anchor_1999991"),
                (1, 999995, "q2_anchor_3999979"),
                (1, 1749993, "p2_anchor_6999971"),
                (1, 2500001, "p2_anchor_10000003"),
            ]
            proposals = []
            for idx, (d0, s0, label) in enumerate(configs):
                proposals.append((
                    idx % 8,
                    {
                        "experiment_kind": "rank2_hassett_antithesis_seam",
                        "target_variety": {
                            "name": f"X4_rank2_{label}",
                            "poly": "x0^4+x1^4+x2^4+x3^4+x4^4+x5^4",
                            "dimension": 4,
                            "codimension": 2,
                        },
                        "params": {
                            "label": label,
                            "d0": d0,
                            "s0": s0,
                            "c0_castelnuovo": 27,
                            "max_hops": 12,
                            "max_delta_scan": 500,
                            "seed": 200 + idx,
                        },
                        "title": f"Antithesis TM + Seam {label} (Δ={4*s0-d0*d0})",
                    },
                ))
            # 4 deliberate duplicates (must reject HTTP 409)
            for idx in range(4):
                proposals.append(((idx + 3) % 8, proposals[idx][1]))

            accepted = 0
            rejected = 0
            for c_idx, prop in proposals:
                sc, _ = clients[c_idx].propose_experiment(prop)
                if sc == 201:
                    accepted += 1
                elif sc == 409:
                    rejected += 1
                else:
                    raise RuntimeError(f"Unexpected HTTP {sc}")

            results_by_delta = {}
            lock = threading.Lock()

            def _drain(cl: Argon10ClusterClient) -> int:
                w = Argon10ExperimentWorker(cl, lease_ttl_sec=30.0)
                done = 0
                for _ in range(12):
                    r = w.run_once()
                    if r["action"] == "IDLE":
                        break
                    if r["action"] == "COMPLETED":
                        done += 1
                        with lock:
                            res = r["result"]
                            results_by_delta[res["delta0"]] = res
                    else:
                        raise RuntimeError(f"Worker failure: {r}")
                return done

            with ThreadPoolExecutor(max_workers=8) as ex:
                futs = [ex.submit(_drain, cl) for cl in clients]
                total_done = sum(f.result() for f in as_completed(futs))
        finally:
            srv.shutdown()
            srv.server_close()

    ordered = [results_by_delta[k] for k in sorted(results_by_delta.keys())]
    assert accepted == 12, f"Expected 12 accepted, got {accepted}"
    assert rejected == 4, f"Expected 4 rejected, got {rejected}"
    assert total_done == 12, f"Expected 12 completed, got {total_done}"
    assert all(r["exact_reconstruction_ok"] for r in ordered)
    assert all(r["strict_delta_accretion_halted"] for r in ordered)
    assert all(r["all_gram_pd"] for r in ordered)
    assert all(r["all_involution_exact"] for r in ordered)
    assert all(r["all_sqrt_bound_ok"] for r in ordered)
    assert all(r["all_lll_unimodular"] for r in ordered)
    assert all(r["quantization_exact"] for r in ordered)
    assert all(r["seam_certified_ok"] for r in ordered)

    seam_cert = verify_point_pinch_vs_curve_seam_macaulay_exact_q()
    quant_demo = quantize_rank2_hodge_lattice_cone(d0=1, s0=250001, c0_castelnuovo=27, a_range=(-2, 18), b_range=(-2, 2))
    carrier_scan = scan_hassett_k3_vs_orphan_carrier_growth(max_delta=2000, c0_castelnuovo=27)

    report = {
        "campaign": "rank2_hassett_antithesis_seam_cluster",
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "jobs_unique_accepted": accepted,
        "duplicates_rejected_409": rejected,
        "jobs_verified": total_done,
        "max_delta_reconstructed": ordered[-1]["delta0"],
        "max_hop_count": max(r["hop_count"] for r in ordered),
        "all_exact_reconstruction": True,
        "all_involution_exact": True,
        "all_gram_pd": True,
        "all_lll_unimodular": True,
        "all_quantization_exact": True,
        "all_seam_certified": True,
        "jobs_summary": [
            {
                "d0": r["d0"],
                "s0": r["s0"],
                "delta0": r["delta0"],
                "hop_count": r["hop_count"],
                "anchor_name": r["anchor_name"],
                "max_ghost_k_lift": r["max_ghost_k_lift"],
                "max_min_seam_carrier_e": r["max_min_seam_carrier_e"],
                "d_effective_min": r["d_effective_min"],
            }
            for r in ordered
        ],
        "million_orphan_trace": results_by_delta[1000003]["accretion_trace"],
        "million_orphan_tape_hops": results_by_delta[1000003]["tape_hops"],
        "seam_vs_pinch_cert": seam_cert,
        "carrier_scan_bucket_counts_2000": carrier_scan["bucket_counts"],
    }

    report_path = OUT_DIR / "rank2_hassett_orphan_seam_report.json"
    report_path.write_text(json.dumps(report, indent=2), encoding="utf-8")

    # ── Render crisp 4-panel dark-theme atlas PNG ──────────────────────────────
    plt.style.use("dark_background")
    fig, axes = plt.subplots(2, 2, figsize=(15.5, 10.2), dpi=150)
    fig.patch.set_facecolor("#0b1020")
    fig.suptitle(
        "Rank-2 Non-K3 Hassett Orphans: Antithesis Accretion TM, Ghost Zone & 1D Curve-Seam vs 0D Point-Pinch",
        fontsize=14, fontweight="bold", color="#f1f5f9", y=0.975,
    )

    # Panel A: Thesis Peeler vs Antithesis Accretion TM (log10 Delta across hops up to 10^7)
    ax0 = axes[0, 0]
    ax0.set_facecolor("#111827")
    million = results_by_delta[1000003]
    big10m = results_by_delta[10000003]

    t_mil_x = list(range(len(million["accretion_trace"])))
    t_mil_y = [max(1, pt["delta"]) for pt in reversed(million["accretion_trace"])]
    a_mil_y = [max(1, pt["delta"]) for pt in million["accretion_trace"]]

    t_10m_x = list(range(len(big10m["accretion_trace"])))
    t_10m_y = [max(1, pt["delta"]) for pt in reversed(big10m["accretion_trace"])]
    a_10m_y = [max(1, pt["delta"]) for pt in big10m["accretion_trace"]]

    ax0.plot(t_mil_x, t_mil_y, "-o", color="#f43f5e", lw=2.3, ms=7, label="Thesis Peel (1,000,003 → 451 → 27)")
    ax0.plot(t_mil_x, a_mil_y, "--s", color="#38bdf8", lw=2.3, ms=7, label="Antithesis TM (27 → 451 → 1,000,003)")
    ax0.plot(t_10m_x, t_10m_y, "-^", color="#fb923c", lw=1.8, ms=6, alpha=0.85, label="Thesis Peel (10,000,003 → 832 → 27)")
    ax0.plot(t_10m_x, a_10m_y, ":d", color="#4ade80", lw=2.0, ms=6, alpha=0.95, label="Antithesis TM (27 → 832 → 10,000,003)")

    for i, val in enumerate(a_mil_y):
        dy = -16 if i == 1 else 9
        ax0.annotate(f"{val:,}", (i, val), textcoords="offset points", xytext=(0, dy),
                     ha="center", fontsize=8, color="#7dd3fc", fontweight="bold")
    ax0.annotate(f"{a_10m_y[1]:,}", (1, a_10m_y[1]), textcoords="offset points", xytext=(0, 10),
                 ha="center", fontsize=8, color="#86efac", fontweight="bold")
    ax0.annotate(f"{a_10m_y[2]:,}", (2, a_10m_y[2]), textcoords="offset points", xytext=(-6, 10),
                 ha="center", fontsize=8, color="#86efac", fontweight="bold")

    ax0.set_yscale("log")
    ax0.set_ylim(10, 8e7)
    ax0.set_xticks(range(max(len(t_mil_x), len(t_10m_x))))
    ax0.set_title("A. Thesis Peel ⇄ Antithesis Accretion TM (O(log log Δ₀))", fontsize=11, color="#e2e8f0", fontweight="bold")
    ax0.set_xlabel("Moduli-Hop Step / Rung (via C_Δ ∩ C₂₇)", color="#cbd5e1")
    ax0.set_ylabel("Primitive Discriminant Δ (log scale)", color="#cbd5e1")
    ax0.grid(True, alpha=0.22, color="#64748b")
    ax0.legend(loc="center right", fontsize=8, framealpha=0.85, facecolor="#0f172a", edgecolor="#334155")

    # Panel B: Rank-2 Quantization (Δ = b² Δ₀) & Castelnuovo Ghost Zone Paraboloid
    ax1 = axes[0, 1]
    ax1.set_facecolor("#111827")
    d_grid = np.linspace(0, 260, 260)
    # Effective curve: C_0 * d^2 >= Delta => Delta <= 27 * d^2
    ax1.fill_between(d_grid, 27 * d_grid ** 2, 1.5e6, color="#ef4444", alpha=0.14, label="Castelnuovo Ghost Zone (k ≥ 1 lift)")
    ax1.plot(d_grid, 27 * d_grid ** 2, color="#fbbf24", lw=2.3, label="Effective Boundary Δ = 27·d²")

    # Plot horizontal quantization levels for Δ₀ = 1,000,003 (b=1) and show d_eff_min
    d_eff_b1 = quant_demo["d_effective_min"]
    ax1.axhline(1000003, color="#38bdf8", ls="--", lw=1.4, alpha=0.85, label="Pure Rank-2 Level b=1 (Δ = 1,000,003)")
    ax1.axhspan(1, 1000003, color="#475569", alpha=0.18, label="Forbidden Gap (0 < b² < 1 empty!)")

    # Highlight b=1 lattice points: ghost vs lifted
    pts_b1 = [p for p in quant_demo["points"] if p["b"] == 1 and 0 < p["deg"] <= 240]
    gh_x = [p["deg"] for p in pts_b1 if p["in_castelnuovo_ghost_zone"]]
    gh_y = [p["delta"] for p in pts_b1 if p["in_castelnuovo_ghost_zone"]]
    ax1.scatter(gh_x[:10], gh_y[:10], c="#f43f5e", s=38, zorder=5, edgecolors="#ffe4e6", lw=0.5, label="Ghost Lattice Classes v_a")
    ax1.scatter([d_eff_b1], [1000003], c="#4ade80", s=110, marker="*", zorder=6, label=f"Min Effective d ≥ {d_eff_b1}")
    if gh_x:
        ax1.annotate("", xy=(d_eff_b1 - 2, 1000003), xytext=(gh_x[0] + 2, 1000003),
                     arrowprops=dict(arrowstyle="->", color="#4ade80", lw=1.8))
        ax1.text((gh_x[0] + d_eff_b1) / 2, 1.07e6, "+k[H²] CI lift", color="#86efac", fontsize=8, ha="center", fontweight="bold")

    ax1.set_xlim(0, 260)
    ax1.set_ylim(0, 1.48e6)
    ax1.set_title("B. Rank-2 Quantization & Castelnuovo Ghost Zone (Δ₀ = 10⁶+3)", fontsize=11, color="#e2e8f0", fontweight="bold")
    ax1.set_xlabel("Degree d (or lifted d + 4k)", color="#cbd5e1")
    ax1.set_ylabel("Primitive Discriminant Δ = b²·Δ₀", color="#cbd5e1")
    ax1.grid(True, alpha=0.22, color="#64748b")
    ax1.legend(loc="lower right", fontsize=8, framealpha=0.85, facecolor="#0f172a", edgecolor="#334155")

    # Panel C: Auslander-Buchsbaum Depth & Macaulay Betti Dichotomy
    ax2 = axes[1, 0]
    ax2.set_facecolor("#111827")
    cats = ["Min Gens\nμ(I)", "Proj. Dim\npd(R/I)", "Depth\n4 − pd", "CM Defect\n2 − depth", "Colon dim\n(deg 1)"]
    x_pos = np.arange(len(cats))
    w_bar = 0.34
    pinch_vals = [
        seam_cert["point_pinch"]["num_generators"],
        seam_cert["point_pinch"]["pd"],
        seam_cert["point_pinch"]["depth"],
        seam_cert["point_pinch"]["cm_defect"],
        seam_cert["point_pinch"]["colon_deg1_dim_q"],
    ]
    seam_vals = [
        seam_cert["curve_seam"]["num_generators"],
        seam_cert["curve_seam"]["pd"],
        seam_cert["curve_seam"]["depth"],
        seam_cert["curve_seam"]["cm_defect"],
        seam_cert["curve_seam"]["colon_deg1_dim_q"],
    ]
    b1 = ax2.bar(x_pos - w_bar / 2, pinch_vals, w_bar, color="#f43f5e", alpha=0.9, label="0D Point-Pinch (x₀x₂,x₀x₃,x₁x₂,x₁x₃) — Rigid")
    b2 = ax2.bar(x_pos + w_bar / 2, seam_vals, w_bar, color="#22d3ee", alpha=0.9, label="1D Curve-Seam (x₀, x₁x₂) — Smoothable CM")
    for bar in list(b1) + list(b2):
        h = bar.get_height()
        ax2.text(bar.get_x() + bar.get_width() / 2, h + 0.12, str(int(h)),
                 ha="center", va="bottom", fontsize=9, fontweight="bold", color="#f8fafc")
    ax2.set_ylim(0, 5.2)
    ax2.set_xticks(x_pos)
    ax2.set_xticklabels(cats, fontsize=9, color="#e2e8f0")
    ax2.set_title("C. Exact-ℚ Macaulay: 0D Point-Pinch vs 1D Curve-Seam", fontsize=11, color="#e2e8f0", fontweight="bold")
    ax2.set_ylabel("Exact Algebraic Invariant", color="#cbd5e1")
    ax2.grid(True, axis="y", alpha=0.22, color="#64748b")
    ax2.legend(loc="upper right", fontsize=8, framealpha=0.85, facecolor="#0f172a", edgecolor="#334155")

    # Panel D: K3-Associated vs Non-K3 Orphan 3-Fold Seam-Carrier Degree Wall
    ax3 = axes[1, 1]
    ax3.set_facecolor("#111827")
    deltas_all = np.array([r["delta0"] for r in ordered], dtype=float)
    e_mins_all = np.array([r["max_min_seam_carrier_e"] for r in ordered], dtype=float)
    hops_all = np.array([r["hop_count"] for r in ordered], dtype=float)

    d_curve = np.logspace(2, 7.2, 200)
    e_bound = (d_curve / (16.0 * 27.0)) ** 0.25
    ax3.plot(d_curve, e_bound, "--", color="#fbbf24", lw=2.0, label="Theorem 9 Wall: e ≥ (Δ / 432)^(1/4)")
    sc = ax3.scatter(deltas_all, e_mins_all, c=hops_all, cmap="cool", s=85, zorder=5, edgecolors="#f8fafc", lw=0.7,
                     label="12 Verified Cluster Targets (color = # hops)")
    cbar = fig.colorbar(sc, ax=ax3, pad=0.02)
    cbar.set_label("Square-Root Hops", color="#cbd5e1", fontsize=8)
    cbar.ax.tick_params(colors="#cbd5e1", labelsize=8)

    ax3.axhline(1.0, color="#4ade80", ls=":", lw=1.6, label="Fixed-Degree Carrier Floor (e = 1)")
    ax3.set_xscale("log")
    ax3.set_ylim(0.5, 16.5)
    ax3.set_title("D. 3-Fold Curve-Seam Carrier Degree Divergence (|Δ| → ∞)", fontsize=11, color="#e2e8f0", fontweight="bold")
    ax3.set_xlabel("Target Discriminant Δ₀ (log scale)", color="#cbd5e1")
    ax3.set_ylabel("Min Symmetric Carrier Degree e_min", color="#cbd5e1")
    ax3.grid(True, alpha=0.22, color="#64748b")
    ax3.legend(loc="upper left", fontsize=8, framealpha=0.85, facecolor="#0f172a", edgecolor="#334155")

    fig.tight_layout(rect=[0, 0.01, 1, 0.94])
    png_path = ART_DIR / "rank2_hassett_orphan_seam_atlas.png"
    fig.savefig(png_path, facecolor=fig.get_facecolor(), dpi=150)
    local_png = OUT_DIR / "rank2_hassett_orphan_seam_atlas.png"
    fig.savefig(local_png, facecolor=fig.get_facecolor(), dpi=150)
    plt.close(fig)

    print(json.dumps({
        "status": "OK",
        "elapsed_sec": report["elapsed_sec"],
        "jobs_unique_accepted": accepted,
        "duplicates_rejected_409": rejected,
        "jobs_verified": total_done,
        "max_delta_reconstructed": report["max_delta_reconstructed"],
        "max_hop_count": report["max_hop_count"],
        "report_path": str(report_path),
        "png_path": str(png_path),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
