#!/usr/bin/env python3
"""
4-Programmer x 8-Agent Argon-10 Distributed Cluster Campaign:
Non-CI Gorenstein Biliaison 2D `(Delta, deg)` Descent, Exact-Q Hodge-Lattice LLL
Peeling, and Inward-Spiral Non-Overlap (`nu -> 0`) Union Cutoff Analysis.

Emits:
  - `gorenstein_lll_delta_descent_report.json`
  - `gorenstein_lll_delta_descent_atlas.png` (4-panel dark-theme atlas)
"""
from __future__ import annotations

import json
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
from argon10_manifold.gorenstein_lll_descent import scan_non_overlap_spiral_union_regimes

OUT_DIR = WS / "argon10_wasm_dual_sandbox"
ART_DIR = Path("/home/pat/.gemini/antigravity/brain/0de7efd6-11e1-4964-bcb6-65df19ac5679")


def main() -> int:
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="gor_lll_cluster_") as tmp_str:
        db = ClusterCoordinatorDB(
            db_path=Path(tmp_str) / "gor_lll_campaign.sqlite",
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
                (18, 120, [[1,0,0,0],[18,1,0,0],[11,13,1,0],[9,16,8,1]], "S_18_d156"),
                (25, 250, [[1,0,0,0],[24,1,0,0],[14,17,1,0],[11,19,10,1]], "S_25_d375"),
                (32, 420, [[1,0,0,0],[30,1,0,0],[19,22,1,0],[16,25,14,1]], "S_32_d656"),
                (40, 680, [[1,0,0,0],[38,1,0,0],[23,27,1,0],[19,31,17,1]], "S_40_d1120"),
            ]
            proposals = []
            for ci, (deg, si, Tmat, label) in enumerate(configs):
                for s_off in (0, 1, 2):
                    proposals.append((
                        (ci * 3 + s_off) % 8,
                        {
                            "experiment_kind": "gorenstein_biliaison_lll_descent",
                            "target_variety": {
                                "name": "X4_quartic",
                                "poly": "x0^4+x1^4+x2^4+x3^4+x4^4+x5^4",
                                "dimension": 4,
                                "codimension": 2,
                            },
                            "params": {
                                "label": label,
                                "start_deg": deg,
                                "start_self_int": si,
                                "d_cap": 200,
                                "max_steps": 8,
                                "seed": 100 + ci * 10 + s_off,
                                "scramble_T": Tmat,
                            },
                            "title": f"Gorenstein+LLL {label} seed={100+ci*10+s_off}",
                        },
                    ))
            # Add 4 deliberate duplicate proposals (must be rejected HTTP 409)
            for idx in range(4):
                proposals.append((idx + 4, proposals[idx][1]))

            accepted = 0
            rejected = 0
            for c_idx, prop in proposals:
                sc, _ = clients[c_idx].propose_experiment(prop)
                if sc == 201:
                    accepted += 1
                elif sc == 409:
                    rejected += 1
                else:
                    raise RuntimeError(f"Unexpected submit status {sc}")

            def _drain(cl: Argon10ClusterClient) -> int:
                w = Argon10ExperimentWorker(cl, lease_ttl_sec=30.0)
                done = 0
                for _ in range(12):
                    r = w.run_once()
                    if r["action"] == "IDLE":
                        break
                    if r["action"] == "COMPLETED":
                        done += 1
                return done

            with ThreadPoolExecutor(max_workers=8) as ex:
                for fut in as_completed([ex.submit(_drain, cl) for cl in clients]):
                    fut.result()

            state = clients[0].get_state(event_limit=80)
        finally:
            srv.shutdown()
            srv.server_close()

    exps = state["experiments"]
    non_ov = scan_non_overlap_spiral_union_regimes(max_deg_partner=18)

    report = {
        "campaign_ok": True,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "jobs_unique_accepted": accepted,
        "duplicates_rejected_409": rejected,
        "jobs_verified": len([e for e in exps if e["status"] == "VERIFIED"]),
        "all_strict_lex_descent": all(e["result"]["strict_lex_potential_descent"] for e in exps),
        "all_gorenstein_delta_drop": all(e["result"]["used_gorenstein_delta_drop"] for e in exps),
        "all_reached_anchor": all(e["result"]["reached_canonical_anchor"] for e in exps),
        "all_lll_unimodular": all(e["result"]["lll_is_unimodular"] and e["result"]["lll_det_preserved"] and e["result"]["lll_congruence_exact"] for e in exps),
        "all_det_colon_certified": all(e["result"]["det_colon_certified"] for e in exps),
        "max_start_delta": max(e["result"]["start_delta"] for e in exps),
        "min_end_delta": min(e["result"]["end_delta"] for e in exps),
        "max_lll_diag_before": max(e["result"]["lll_max_diag_before"] for e in exps),
        "max_lll_diag_after": max(e["result"]["lll_max_diag_after"] for e in exps),
        "non_overlap_cutoffs": non_ov["cutoffs"],
        "experiments": [
            {
                "label": e["params"]["label"],
                "start_deg": e["result"]["start_deg"],
                "start_delta": e["result"]["start_delta"],
                "end_deg": e["result"]["end_deg"],
                "end_delta": e["result"]["end_delta"],
                "lll_max_diag_before": e["result"]["lll_max_diag_before"],
                "lll_max_diag_after": e["result"]["lll_max_diag_after"],
                "trajectory": e["result"]["trajectory"],
            }
            for e in exps
        ],
    }

    report_path = OUT_DIR / "gorenstein_lll_delta_descent_report.json"
    report_path.write_text(json.dumps(report, indent=2), encoding="utf-8")

    # 4-panel dark-theme PNG atlas
    fig, axes = plt.subplots(2, 2, figsize=(13.6, 9.4), dpi=150)
    fig.patch.set_facecolor("#0f172a")
    for ax in axes.flat:
        ax.set_facecolor("#1e293b")
        ax.tick_params(colors="#cbd5e1", labelsize=9)
        for sp in ax.spines.values():
            sp.set_color("#475569")
        ax.grid(True, alpha=0.22, color="#94a3b8", linestyle="--")

    palette = ["#38bdf8", "#a78bfa", "#34d399", "#fb923c"]

    # Panel A: 2D (deg, Delta) Argon-10-routed Gorenstein + CI trajectories
    ax0 = axes[0, 0]
    seen_lbl = set()
    for e in sorted(report["experiments"], key=lambda x: -x["start_delta"]):
        lbl = e["label"]
        if lbl in seen_lbl:
            continue
        seen_lbl.add(lbl)
        c = palette[len(seen_lbl) - 1]
        ds = [p["deg"] for p in e["trajectory"]]
        dels = [p["delta"] for p in e["trajectory"]]
        ax0.plot(ds, dels, marker="o", linewidth=2.2, markersize=6, color=c,
                 label=f"{lbl}: Δ {dels[0]} → {dels[-1]}")
        ax0.scatter([ds[0]], [dels[0]], s=55, color=c, edgecolor="#f8fafc", zorder=5)
    ax0.set_title("A. 2D Argon-10 Routed Gorenstein + CI Descent (deg, Δ)", color="#f8fafc", fontsize=10.8, fontweight="bold")
    ax0.set_xlabel("Surface Degree d", color="#e2e8f0")
    ax0.set_ylabel("Primitive Discriminant Δ", color="#e2e8f0")
    ax0.legend(facecolor="#0f172a", edgecolor="#475569", labelcolor="#e2e8f0", fontsize=8.3)

    # Panel B: Exact-Q SL_4(Z) Hodge-Lattice LLL Reduction
    ax1 = axes[0, 1]
    seen_b = []
    seen_b_set = set()
    for e in report["experiments"]:
        if e["label"] not in seen_b_set:
            seen_b_set.add(e["label"])
            seen_b.append(e)
    seen_b.sort(key=lambda x: x["lll_max_diag_before"])
    labels_b = [x["label"] for x in seen_b]
    bef_b = [x["lll_max_diag_before"] for x in seen_b]
    aft_b = [x["lll_max_diag_after"] for x in seen_b]
    xp = np.arange(len(labels_b))
    w = 0.36
    b1 = ax1.bar(xp - w / 2, bef_b, width=w, color="#f87171", label="Scrambled SL₄(ℤ) max Δ")
    b2 = ax1.bar(xp + w / 2, aft_b, width=w, color="#34d399", label="Exact-ℚ LLL reduced max Δ")
    ax1.set_yscale("log")
    ax1.set_ylim(30, 3.8e5)
    for bar in list(b1) + list(b2):
        h = bar.get_height()
        ax1.text(bar.get_x() + bar.get_width() / 2, h * 1.18, f"{int(h):,}", ha="center", va="bottom", color="#f8fafc", fontsize=7.5)
    ax1.set_xticks(xp)
    ax1.set_xticklabels(labels_b, color="#e2e8f0", fontsize=8.5)
    ax1.set_title("B. Exact-ℚ Hodge-Lattice LLL Collapse (det preserved)", color="#f8fafc", fontsize=10.8, fontweight="bold")
    ax1.set_ylabel("Max Basis Discriminant (log scale)", color="#e2e8f0")
    ax1.legend(facecolor="#0f172a", edgecolor="#475569", labelcolor="#e2e8f0", fontsize=8.3)

    # Panel C: Inward-Spiral Overlap nu -> 0 (Delta(S cup S') decreases linearly to non-overlap)
    ax2 = axes[1, 0]
    for idx, a in enumerate(non_ov["anchor_scans"]):
        nus = [r["nu"] for r in a["nu_sweep"]]
        dg = [r["delta_union_g"] for r in a["nu_sweep"]]
        ax2.plot(nus, dg, marker="o", markersize=4.5, linewidth=2.0, color=palette[idx % 4],
                 label=f"{a['name']} (d'={a['nu_sweep_partner_deg']}, ν_CI={a['ci_required_nu_k1']:.1f})")
    ax2.axvline(0, color="#fbbf24", linestyle="--", linewidth=1.6, label="Non-overlap limit ν = 0")
    ax2.set_xlim(12.5, -0.8)
    ax2.set_title("C. Spiral Convergence to Non-Overlap (ν = ⟨S,S'⟩ → 0)", color="#f8fafc", fontsize=10.8, fontweight="bold")
    ax2.set_xlabel("Transverse Overlap ν = ⟨S, S'⟩ (decreasing →)", color="#e2e8f0")
    ax2.set_ylabel("Union Discriminant Δ(S ∪ S')", color="#e2e8f0")
    ax2.legend(facecolor="#0f172a", edgecolor="#475569", labelcolor="#e2e8f0", fontsize=7.8)

    # Panel D: Non-Overlap (nu = 0) Degree Cutoff Dichotomy: Delta(S') - Delta(G) = 2 d_S d_S' - Delta(S)
    ax3 = axes[1, 1]
    for idx, a in enumerate(non_ov["anchor_scans"]):
        dps = [r["deg_s_prime"] for r in a["partner_rows"]]
        shifts = [r["delta_shift_peeling_s"] for r in a["partner_rows"]]
        ax3.plot(dps, shifts, marker="s", markersize=4, linewidth=2.0, color=palette[idx % 4],
                 label=f"{a['name']}: drops iff d' ≤ {a['non_overlap_degree_cutoff']}")
    ax3.axhline(0, color="#f8fafc", linestyle="--", linewidth=1.4, label="Sign reversal (0-shift cutoff)")
    ax3.axhspan(-35, 0, color="#34d399", alpha=0.08)
    ax3.axhspan(0, 125, color="#f87171", alpha=0.07)
    ax3.set_title("D. Non-Overlap (ν=0) Peeling Shift: 2 d_S d_S' - Δ(S)", color="#f8fafc", fontsize=10.8, fontweight="bold")
    ax3.set_xlabel("Partner Surface Degree d_S'", color="#e2e8f0")
    ax3.set_ylabel("Δ(S') - Δ(S ⊔ S')   (< 0 = drops Δ)", color="#e2e8f0")
    ax3.legend(facecolor="#0f172a", edgecolor="#475569", labelcolor="#e2e8f0", fontsize=8)

    fig.suptitle(
        f"Track A: Non-CI Gorenstein Δ-Descent, Exact-ℚ LLL Peeler & Non-Overlap Spiral Union\n"
        f"({report['jobs_verified']}/12 cluster jobs verified, {rejected} dupes blocked, Δ {report['max_start_delta']} → {report['min_end_delta']}, LLL max Δ {report['max_lll_diag_before']:,} → {report['max_lll_diag_after']})",
        color="#f8fafc",
        fontsize=11.3,
        fontweight="bold",
        y=0.982,
    )
    plt.tight_layout(rect=[0, 0, 1, 0.935])
    atlas_path = ART_DIR / "gorenstein_lll_delta_descent_atlas.png"
    fig.savefig(atlas_path, facecolor=fig.get_facecolor())
    plt.close(fig)

    print(json.dumps({k: v for k, v in report.items() if k != "experiments"}, indent=2))
    print(f"REPORT: {report_path}")
    print(f"ATLAS:  {atlas_path}")
    return 0 if (
        report["all_strict_lex_descent"]
        and report["all_gorenstein_delta_drop"]
        and report["all_reached_anchor"]
        and report["all_lll_unimodular"]
        and report["all_det_colon_certified"]
    ) else 1


if __name__ == "__main__":
    raise SystemExit(main())
