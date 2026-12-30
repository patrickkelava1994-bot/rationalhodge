#!/usr/bin/env python3
"""
4-Programmer x 8-Agent Distributed Cluster Campaign:
Signed-Cancellation Liaison Degree-Descent & Discriminant-to-Degree Frontier Lab
(`signed_liaison_discriminant_cluster_lab.py`).

Spins up the real concurrent `argon10_distributed_cluster` HTTP coordinator with 4 programmer
seats x 2 agents (8 workers), submits 12 distinct signed-liaison & discriminant-sweep jobs
plus intentional duplicate storms, collects verified exact-Q trajectories and Macaulay colon
ideal checks, writes JSON report + renders a crisp 4-panel PNG atlas.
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

WS = Path("/home/pat/workspace/weather9_balanced_depth_fork")
if str(WS) not in sys.path:
    sys.path.insert(0, str(WS))
A10 = WS / "argon10_neural_manifold"
if str(A10) not in sys.path:
    sys.path.insert(0, str(A10))

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from argon10_distributed_cluster import (
    Argon10ClusterClient,
    Argon10ExperimentWorker,
    ClusterCoordinatorDB,
    ClusterHTTPServer,
    CodeManifestWatcher,
)
from argon10_manifold.signed_liaison_descent import scan_discriminant_to_degree_frontier

OUT_DIR = WS / "argon10_wasm_dual_sandbox"
ART_DIR = Path("/home/pat/.gemini/antigravity/brain/0de7efd6-11e1-4964-bcb6-65df19ac5679")


def _build_campaign_jobs() -> list[dict]:
    pairs = [
        ("P2_vs_Q2", {"name": "P2", "deg_s": 1, "h_dot_k": -3, "k_sq": 9, "euler_e": 3},
         {"name": "Q2", "deg_s": 2, "h_dot_k": -4, "k_sq": 8, "euler_e": 4}),
        ("P2_vs_S12", {"name": "P2", "deg_s": 1, "h_dot_k": -3, "k_sq": 9, "euler_e": 3},
         {"name": "S12", "deg_s": 3, "h_dot_k": -5, "k_sq": 8, "euler_e": 4}),
        ("Q2_vs_S22", {"name": "Q2", "deg_s": 2, "h_dot_k": -4, "k_sq": 8, "euler_e": 4},
         {"name": "S22", "deg_s": 4, "h_dot_k": -6, "k_sq": 8, "euler_e": 4}),
        ("CI_vs_S22", {"name": "CI_K3", "deg_s": 4, "h_dot_k": 0, "k_sq": 0, "euler_e": 24},
         {"name": "S22", "deg_s": 4, "h_dot_k": -6, "k_sq": 8, "euler_e": 4}),
    ]
    schedules = [
        [2, 5, 11],
        [2, 5, 11, 23],
        [3, 7, 15, 31],
    ]
    jobs = []
    for p_idx, (label, bp, bn) in enumerate(pairs):
        for s_idx, sched in enumerate(schedules):
            jobs.append(
                {
                    "experiment_kind": "signed_liaison_degree_descent",
                    "title": f"{label} signed liaison peeling (sched={sched})",
                    "priority": 90 - p_idx * 5 - s_idx,
                    "target_variety": {"family": "quartic_fourfold_X4", "dim": 4, "degree": 4},
                    "params": {
                        "pair_label": label,
                        "base_pos": bp,
                        "base_neg": bn,
                        "link_schedule_k_ci": sched,
                        "include_frontier_scan": (p_idx == 0 and s_idx == 0),
                        "max_coeff": 8,
                    },
                }
            )
    return jobs


def main() -> int:
    t0 = time.perf_counter()
    jobs = _build_campaign_jobs()

    with tempfile.TemporaryDirectory(prefix="signed_liaison_cluster_") as tmp_dir:
        db = ClusterCoordinatorDB(
            db_path=Path(tmp_dir) / "campaign.sqlite",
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

            accepted = 0
            rejected = 0
            for idx, job in enumerate(jobs):
                sc, _ = clients[idx % 8].propose_experiment(job)
                if sc == 201:
                    accepted += 1
                # Fire 4 intentional duplicates
                if idx < 4:
                    dup = dict(job)
                    dup["title"] = f"DUP-{job['title']}"
                    sc_d, _ = clients[(idx + 3) % 8].propose_experiment(dup)
                    if sc_d == 409:
                        rejected += 1

            def _drain(cl: Argon10ClusterClient) -> list[dict]:
                w = Argon10ExperimentWorker(cl, lease_ttl_sec=30.0)
                res = []
                for _ in range(10):
                    r = w.run_once()
                    if r["action"] == "IDLE":
                        break
                    res.append(r)
                return res

            completed = []
            with ThreadPoolExecutor(max_workers=8) as ex:
                for fut in as_completed([ex.submit(_drain, cl) for cl in clients]):
                    completed.extend(fut.result())

            state = clients[0].get_state(event_limit=100)
        finally:
            srv.shutdown()
            srv.server_close()

    exps = state["experiments"]
    frontier = scan_discriminant_to_degree_frontier(max_coeff=8)

    report = {
        "campaign_ok": True,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "jobs_unique_accepted": accepted,
        "duplicates_rejected_409": rejected,
        "jobs_verified": len([e for e in exps if e["status"] == "VERIFIED"]),
        "all_strict_monotone": all(e["result"]["strict_monotone_descent"] for e in exps),
        "all_delta_invariant": all(e["result"]["delta_invariant_all_steps"] for e in exps),
        "all_colon_certified": all(e["result"]["colon_hadamard_certified"] and e["result"]["colon_dim_q"] == 2 for e in exps),
        "max_start_deg_sum": max(e["result"]["deg_sum_start"] for e in exps),
        "min_end_deg_sum": min(e["result"]["deg_sum_end"] for e in exps),
        "experiments": [
            {
                "title": e["title"],
                "pair_label": e["params"]["pair_label"],
                "schedule": e["result"]["link_schedule_k_ci"],
                "deg_pos_start": e["result"]["deg_pos_start"],
                "deg_neg_start": e["result"]["deg_neg_start"],
                "deg_sum_start": e["result"]["deg_sum_start"],
                "deg_sum_end": e["result"]["deg_sum_end"],
                "deg_pos_end": e["result"]["deg_pos_end"],
                "deg_neg_end": e["result"]["deg_neg_end"],
                "delta_pos": e["result"]["delta_pos"],
                "delta_neg": e["result"]["delta_neg"],
                "steps_taken": e["result"]["steps_taken"],
                "trajectory": e["result"]["trajectory"],
            }
            for e in exps
        ],
        "frontier_summary": {
            "canonical_surfaces": frontier["canonical_surfaces"],
            "regime_a_max_delta": frontier["regime_a_max_delta"],
            "regime_a_max_component_deg": frontier["regime_a_max_component_deg"],
            "regime_b_peak_delta": frontier["regime_b_peak_delta"],
            "regime_b_peak_deg": frontier["regime_b_peak_deg"],
        },
    }

    report_path = OUT_DIR / "signed_liaison_discriminant_cluster_report.json"
    report_path.write_text(json.dumps(report, indent=2), encoding="utf-8")

    # Render crisp 4-panel PNG atlas
    fig, axes = plt.subplots(2, 2, figsize=(13.5, 9.2), dpi=150)
    fig.patch.set_facecolor("#0f172a")
    for ax in axes.flat:
        ax.set_facecolor("#1e293b")
        ax.tick_params(colors="#cbd5e1", labelsize=9)
        for sp in ax.spines.values():
            sp.set_color("#475569")
        ax.grid(True, alpha=0.22, color="#94a3b8", linestyle="--")

    # Panel A: Greedy Residual Liaison Monotonic Descent Trajectories (deg+ + deg-)
    ax0 = axes[0, 0]
    palette = ["#38bdf8", "#a78bfa", "#34d399", "#fb923c"]
    shown = {}
    for e in sorted(report["experiments"], key=lambda x: -x["deg_sum_start"]):
        lbl = e["pair_label"]
        if lbl in shown:
            continue
        shown[lbl] = True
        xs = [p["step"] for p in e["trajectory"]]
        ys = [p["deg_sum"] for p in e["trajectory"]]
        c = palette[len(shown) - 1]
        ax0.plot(xs, ys, marker="o", linewidth=2.2, markersize=6, color=c,
                 label=f"{lbl}: {ys[0]} -> {ys[-1]}")
    ax0.set_title("A. Greedy Residual Liaison Descent (deg Z+ + deg Z-)", color="#f8fafc", fontsize=11, fontweight="bold")
    ax0.set_xlabel("Residual Liaison Peeling Step", color="#e2e8f0")
    ax0.set_ylabel("Total Degree (deg Z+ + deg Z-)", color="#e2e8f0")
    ax0.legend(facecolor="#0f172a", edgecolor="#475569", labelcolor="#e2e8f0", fontsize=8.5)

    # Panel B: Exact Primitive Hodge Discriminant Invariance Along Descent
    ax1 = axes[0, 1]
    shown_b = set()
    for e in sorted(report["experiments"], key=lambda x: -x["deg_sum_start"]):
        lbl = e["pair_label"]
        if lbl in shown_b:
            continue
        shown_b.add(lbl)
        idx = len(shown_b) - 1
        xs = [p["step"] for p in e["trajectory"]]
        dp = [p["delta_pos"] for p in e["trajectory"]]
        dn = [p["delta_neg"] for p in e["trajectory"]]
        c = palette[idx % 4]
        ax1.plot(xs, dp, marker="s", linewidth=1.8, color=c, label=f"{lbl}: Z+ Δ={dp[0]}, Z- Δ={dn[0]}")
        ax1.plot(xs, dn, marker="^", linestyle=":", linewidth=1.6, color=c, alpha=0.85)
    ax1.set_title("B. Exact Discriminant Invariance (Δ = 4⟨S,S⟩ - d²)", color="#f8fafc", fontsize=11, fontweight="bold")
    ax1.set_xlabel("Residual Liaison Peeling Step", color="#e2e8f0")
    ax1.set_ylabel("Primitive Discriminant Δ", color="#e2e8f0")
    ax1.legend(facecolor="#0f172a", edgecolor="#475569", labelcolor="#e2e8f0", fontsize=8)

    # Panel C: Regime A (Fixed-deg combinations) vs Regime B (Scrolls) vs Regime C (sqrt(Δ/3) lower bound)
    ax2 = axes[1, 0]
    ra_d = [r["discriminant_delta"] for r in frontier["regime_a_fixed_deg_combinations"]]
    ra_deg = [r["max_component_deg"] for r in frontier["regime_a_fixed_deg_combinations"]]
    rb_d = [r["discriminant_delta"] for r in frontier["regime_b_rational_scroll_ladder"]]
    rb_deg = [r["deg_s"] for r in frontier["regime_b_rational_scroll_ladder"]]
    rc_d = [r["delta_envelope_max"] for r in frontier["regime_c_quadratic_envelope"]]
    rc_deg = [r["d_min_lower_bound"] for r in frontier["regime_c_quadratic_envelope"]]

    ax2.scatter(ra_d, ra_deg, s=22, alpha=0.65, color="#34d399", label="Regime A: a₁[P²]-a₂[S(2,2)] (deg≤4)")
    ax2.plot(rb_d, rb_deg, marker="o", linewidth=2.0, color="#fbbf24", label="Regime B: Rational scrolls (Δ peak=100)")
    ax2.plot(rc_d, rc_deg, linewidth=2.2, linestyle="--", color="#f87171", label="Regime C: d_min ≥ √(Δ/3) envelope")
    ax2.set_xscale("log")
    ax2.set_title("C. Signed-Cancellation Discriminant vs Min Component Degree", color="#f8fafc", fontsize=11, fontweight="bold")
    ax2.set_xlabel("Primitive Hodge Discriminant |Δ| (log scale)", color="#e2e8f0")
    ax2.set_ylabel("Minimum Component Degree d", color="#e2e8f0")
    ax2.legend(facecolor="#0f172a", edgecolor="#475569", labelcolor="#e2e8f0", fontsize=8)

    # Panel D: Canonical Quartic Fourfold Surface Ladder (⟨S,S⟩ vs Δ)
    ax3 = axes[1, 1]
    canon = frontier["canonical_surfaces"]
    names = [c["name"] for c in canon]
    deltas = [c["discriminant_delta"] for c in canon]
    self_ints = [c["self_int"] for c in canon]
    x_pos = np.arange(len(names))
    w = 0.36
    b1 = ax3.bar(x_pos - w / 2, self_ints, width=w, color="#38bdf8", label="⟨S, S⟩ = c₂(N_{S/X₄})")
    b2 = ax3.bar(x_pos + w / 2, deltas, width=w, color="#fb923c", label="Δ = 4⟨S, S⟩ - d²")
    for bar in list(b1) + list(b2):
        h = bar.get_height()
        ax3.text(bar.get_x() + bar.get_width() / 2, h + 1.2, f"{int(h)}", ha="center", va="bottom", color="#f8fafc", fontsize=8)
    ax3.set_xticks(x_pos)
    ax3.set_xticklabels(names, rotation=16, ha="right", color="#e2e8f0", fontsize=8.5)
    ax3.set_title("D. Canonical Quartic Fourfold Surfaces (X₄ ⊂ ℙ⁵)", color="#f8fafc", fontsize=11, fontweight="bold")
    ax3.set_ylabel("Exact Integer Invariant", color="#e2e8f0")
    ax3.legend(facecolor="#0f172a", edgecolor="#475569", labelcolor="#e2e8f0", fontsize=8.5)

    fig.suptitle(
        f"4-Programmer Argon-10 Cluster: Signed-Cancellation Liaison Degree Descent\n"
        f"({report['jobs_verified']}/12 verified, {rejected} dupes blocked, max deg sum {report['max_start_deg_sum']} → {report['min_end_deg_sum']})",
        color="#f8fafc",
        fontsize=11.5,
        fontweight="bold",
        y=0.982,
    )
    plt.tight_layout(rect=[0, 0, 1, 0.935])
    atlas_path = ART_DIR / "signed_liaison_discriminant_descent_atlas.png"
    fig.savefig(atlas_path, facecolor=fig.get_facecolor())
    plt.close(fig)

    print(json.dumps({k: v for k, v in report.items() if k not in ("experiments",)}, indent=2))
    print(f"REPORT: {report_path}")
    print(f"ATLAS:  {atlas_path}")
    return 0 if (report["all_strict_monotone"] and report["all_delta_invariant"] and report["all_colon_certified"]) else 1


if __name__ == "__main__":
    raise SystemExit(main())
