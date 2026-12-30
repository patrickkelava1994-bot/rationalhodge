"""
End-to-end 4-Programmer x 8-Agent Concurrent Stress Test for `argon10_distributed_cluster`:
  1. Concurrent Duplicate Storm (exact, scale/sign-equivalent poly, swapped/rescaled composite weights, FAISS near-dup)
  2. Disjoint Leases + Zombie Worker Expiry & Monotonic Fencing-Token Rejection (HTTP 409)
  3. Live Python Code Update Broadcast (v1 -> v2), Stale-Worker Claim Gate (HTTP 426), & `.tar.gz` Bundle Sync
  4. Concurrent execution across all 4 workloads (including Tier-1 Gr(6,21) O(6) frame-canonicalized polish!)
  5. Bidirectional SHAKE-256 / SHA3-512 Witness Ledger tamper detection & bit-exact XOR self-heal
  6. Exports `distributed_cluster_verification_report.json` for the live/offline dashboard!
"""

from __future__ import annotations

import json
import sys
import tempfile
import threading
import time
import unittest
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

_CLUSTER_ROOT = Path(__file__).resolve().parent.parent
_WORKSPACE_ROOT = _CLUSTER_ROOT.parent
if str(_WORKSPACE_ROOT) not in sys.path:
    sys.path.insert(0, str(_WORKSPACE_ROOT))

from argon10_distributed_cluster import (  # noqa: E402
    Argon10ClusterClient,
    Argon10ExperimentWorker,
    ClusterCoordinatorDB,
    ClusterHTTPServer,
    CodeManifestWatcher,
    canonicalize_polynomial_str,
)


def _build_unique_proposals() -> list[dict]:
    return [
        {
            "experiment_kind": "grassmann_cfm_polish",
            "title": "Gr(6,21) O(6) canonicalized polish (seed 101)",
            "priority": 95,
            "target_variety": {"family": "quartic_fourfold", "dim": 4, "degree": 4, "poly": "x0^4 + x1^4 + x2^4 + x3^4 + x4^4 + x5^4"},
            "params": {"ambient_n": 21, "subspace_k": 6, "n_flow_steps": 12, "polish_iters": 15, "seed": 101},
        },
        {
            "experiment_kind": "grassmann_cfm_polish",
            "title": "Gr(6,21) O(6) canonicalized polish (seed 202)",
            "priority": 90,
            "target_variety": {"family": "quartic_fourfold", "dim": 4, "degree": 4, "poly": "x0^4 + 2*x1^4 + x2^4 + x3^4 + x4^4 + x5^4"},
            "params": {"ambient_n": 21, "subspace_k": 6, "n_flow_steps": 12, "polish_iters": 15, "seed": 202},
        },
        {
            "experiment_kind": "oblique_composite_deflation",
            "title": "Oblique composite peeling (1.7, -3.1)",
            "priority": 88,
            "target_variety": {"family": "quartic_composite", "dim": 4, "degree": 4, "poly": "x0^4 + x1^4 + x2^4 + x3^4 + x4^4 + x5^4"},
            "params": {
                "components": [{"type": "P2", "poly": "x0 - x1"}, {"type": "S22", "poly": "x2^2 - x3*x4"}],
                "weights": [1.7, -3.1],
                "rank_z1": 15,
                "ker_z2": 6,
                "seed": 7,
            },
        },
        {
            "experiment_kind": "oblique_composite_deflation",
            "title": "Oblique composite peeling (0.9, 2.4)",
            "priority": 82,
            "target_variety": {"family": "quartic_composite", "dim": 4, "degree": 4, "poly": "x0^4 + x1^4 + x2^4 + x3^4 + x4^4 + x5^4"},
            "params": {
                "components": [{"type": "P2", "poly": "x0 + x2"}, {"type": "S22", "poly": "x1^2 - x4*x5"}],
                "weights": [0.9, 2.4],
                "rank_z1": 15,
                "ker_z2": 6,
                "seed": 19,
            },
        },
        {
            "experiment_kind": "argon10_rung_routing",
            "title": "Argon-10 SPG rung router (seed 42)",
            "priority": 75,
            "target_variety": {"family": "quartic_family_A", "dim": 4, "degree": 4},
            "params": {"n_samples": 64, "hidden_dim": 64, "seed": 42},
        },
        {
            "experiment_kind": "argon10_rung_routing",
            "title": "Argon-10 SPG rung router (seed 99)",
            "priority": 70,
            "target_variety": {"family": "quartic_family_B", "dim": 4, "degree": 4},
            "params": {"n_samples": 64, "hidden_dim": 64, "seed": 99},
        },
        {
            "experiment_kind": "zero_oracle_wasm_cert",
            "title": "Zero-Oracle v2 WASM instantiation check (fuel 1024)",
            "priority": 65,
            "target_variety": {"family": "quartic_sl6z", "dim": 4, "degree": 4, "poly": "x0^4 + x1^4 + x2^4 + x3^4 + x4^4 + x5^4"},
            "params": {"fuel_budget": 1024},
        },
        {
            "experiment_kind": "zero_oracle_wasm_cert",
            "title": "Zero-Oracle v2 WASM instantiation check (fuel 2048)",
            "priority": 60,
            "target_variety": {"family": "quartic_sl6z", "dim": 4, "degree": 4, "poly": "x0^4 + 3*x1^4 + x2^4 + x3^4 + x4^4 + x5^4"},
            "params": {"fuel_budget": 2048},
        },
        {
            "experiment_kind": "symbolic_rational_pathfinder",
            "title": "Symbolic Q + Q(sqrt(2)) + monotonic-clock thermostat escape + SL_6(Z) Schubert",
            "priority": 98,
            "target_variety": {"family": "quartic_sl6z_sheared", "dim": 4, "degree": 4, "poly": "7*x0^3 - 3*x0^2 - 14*x0 + 6"},
            "params": {"seed": 2026, "x0": 1.45},
        },
        {
            "experiment_kind": "apu_infinite_pattern_cert",
            "title": "APU memoryless gate-grafted infinite-context Rice-bypass certification",
            "priority": 99,
            "target_variety": {"family": "quartic_hilbert_burch_scroll_family", "dim": 4, "degree": 4, "poly": "x0*x2 - x1^2"},
            "params": {"seed": 2027, "bandwidth_in": 267, "bandwidth_out": 175},
        },
    ]


class TestDistributedCluster(unittest.TestCase):
    def test_canonical_polynomial_algebraic_equivalence(self) -> None:
        c1 = canonicalize_polynomial_str("3*x0^4 - 6*x1^4 + 3*x2^4")
        c2 = canonicalize_polynomial_str("-x2^4 + 2*x1^4 - x0^4")
        c3 = canonicalize_polynomial_str("x2^4 - 2*x1^4 + x0^4")
        c4 = canonicalize_polynomial_str("x0^4 - 2*x1^4 + 2*x2^4")
        self.assertEqual(c1, c2)
        self.assertEqual(c1, c3)
        self.assertNotEqual(c1, c4)

    def test_apu_transducer_bandwidth_and_deviation_refutation(self) -> None:
        from fractions import Fraction
        import sys as _sys
        a10_root = str(_WORKSPACE_ROOT / "argon10_neural_manifold")
        if a10_root not in _sys.path:
            _sys.path.insert(0, a10_root)
        from argon10_manifold.apu_transducer import (
            HODGE_TRANSDUCTION_BANDWIDTH_SPEC,
            AccessProtectionUnitEnvelope,
            GraftedGateValue,
            InfiniteContextPatternCertifier,
        )

        self.assertEqual(HODGE_TRANSDUCTION_BANDWIDTH_SPEC["B_in_total_q_registers"], 267)
        self.assertEqual(HODGE_TRANSDUCTION_BANDWIDTH_SPEC["B_out_per_component_q_registers"], 175)
        self.assertEqual(HODGE_TRANSDUCTION_BANDWIDTH_SPEC["S_persist_internal_state_registers"], 0)

        # Sneaky degree-3 defect vanishing at t=0,1,2 MUST be caught at t=3!
        apu = AccessProtectionUnitEnvelope(lambda xs: (xs[0] * xs[0],), max_gates=64)
        rep = InfiniteContextPatternCertifier.certify_1d_rational_family(
            apu,
            lambda t: (t,),
            lambda xs, ys: ys[0] - xs[0] * xs[0] + xs[0] * (xs[0] - 1) * (xs[0] - 2),
            input_deg_t=1,
        )
        self.assertEqual(rep["verdict"], "REFUTED_PATTERN_DEVIATION")
        self.assertEqual(rep["witness_t"], "3")
        self.assertEqual(rep["D_graft"], 3)
        self.assertEqual(rep["samples_evaluated"], 4)

    def test_signed_liaison_degree_descent_cluster_campaign(self) -> None:
        with tempfile.TemporaryDirectory(prefix="argon10_liaison_test_") as tmp_str:
            db = ClusterCoordinatorDB(
                db_path=Path(tmp_str) / "liaison.sqlite",
                manifest_watcher=CodeManifestWatcher(workspace_root=_WORKSPACE_ROOT),
                offline_timeout_sec=30.0,
                strict_code_sync=False,
            )
            srv = ClusterHTTPServer(("127.0.0.1", 0), db)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cl = Argon10ClusterClient(srv.base_url, "pat", "agent-1", device_info="RTX-5070")
                sc, _ = cl.propose_experiment(
                    {
                        "experiment_kind": "signed_liaison_degree_descent",
                        "title": "P2-Q2 degree-60+ signed liaison peeling",
                        "target_variety": {"family": "quartic_fourfold", "dim": 4, "degree": 4},
                        "params": {"link_schedule_k_ci": [2, 5, 11, 23], "include_frontier_scan": True},
                    }
                )
                self.assertEqual(sc, 201)
                worker = Argon10ExperimentWorker(cl)
                run = worker.run_once()
                self.assertEqual(run["action"], "COMPLETED")
                res = run["result"]
                self.assertTrue(res["strict_monotone_descent"])
                self.assertTrue(res["delta_invariant_all_steps"])
                self.assertTrue(res["net_signed_deg_mod4_preserved"])
                self.assertTrue(res["reached_minimal_floor"])
                self.assertEqual(res["colon_dim_q"], 2)
                self.assertTrue(res["colon_hadamard_certified"])
                self.assertGreater(res["deg_pos_start"], 50)
                self.assertEqual(res["deg_pos_end"], 1)
                self.assertEqual(res["deg_neg_end"], 2)
            finally:
                srv.shutdown()
                srv.server_close()

    def test_four_programmer_eight_agent_concurrent_orchestrator(self) -> None:
        with tempfile.TemporaryDirectory(prefix="argon10_cluster_test_") as tmp_str:
            tmp_dir = Path(tmp_str)
            db_path = tmp_dir / "cluster.sqlite"
            watcher = CodeManifestWatcher(workspace_root=_WORKSPACE_ROOT)
            v1_manifest = watcher.get_manifest()

            db = ClusterCoordinatorDB(
                db_path=db_path,
                manifest_watcher=watcher,
                offline_timeout_sec=30.0,
                strict_code_sync=True,
            )
            srv = ClusterHTTPServer(("127.0.0.1", 0), db)
            srv_thread = threading.Thread(target=srv.serve_forever, daemon=True)
            srv_thread.start()

            try:
                base_url = srv.base_url
                programmers = ["pat", "dev-2", "dev-3", "dev-4"]
                devices = {
                    "pat": "RTX-5070-Laptop",
                    "dev-2": "RTX-4090-Desk",
                    "dev-3": "A100-Node",
                    "dev-4": "CPU-WASM-Rig",
                }
                update_alerts: list[dict] = []
                clients: list[Argon10ClusterClient] = []
                for pid in programmers:
                    for ai in (1, 2):
                        c = Argon10ClusterClient(
                            base_url=base_url,
                            programmer_id=pid,
                            agent_id=f"agent-{ai}",
                            client_code_hash=v1_manifest["code_hash"],
                            client_code_seq=v1_manifest["version_seq"],
                            device_info=devices[pid],
                            on_update_available=lambda n: update_alerts.append(n),
                        )
                        hb = c.heartbeat()
                        self.assertTrue(hb["ok"])
                        clients.append(c)

                # --- Phase 1: Concurrent Duplicate Storm across 8 Agents ---
                unique_props = _build_unique_proposals()
                storm_tasks: list[tuple[Argon10ClusterClient, dict]] = []
                # 8 unique + 8 exact dupes + 2 projective poly dupes + 2 swapped/rescaled composite dupes = 20 submissions
                for idx, p in enumerate(unique_props):
                    storm_tasks.append((clients[idx % 8], dict(p)))
                    dup_exact = dict(p)
                    dup_exact["title"] = f"COPY-{idx}-{p['title']}"
                    dup_exact["priority"] = 10
                    storm_tasks.append((clients[(idx + 3) % 8], dup_exact))

                # Scale/sign polynomial equivalent duplicate of job #0
                poly_dup = json.loads(json.dumps(unique_props[0]))
                poly_dup["title"] = "Scaled negative poly duplicate"
                poly_dup["target_variety"]["poly"] = "-3*x5^4 - 3*x4^4 - 3*x3^4 - 3*x2^4 - 3*x1^4 - 3*x0^4"
                storm_tasks.append((clients[5], poly_dup))

                poly_dup2 = json.loads(json.dumps(unique_props[1]))
                poly_dup2["title"] = "Reordered 2x poly duplicate"
                poly_dup2["target_variety"]["poly"] = "2*x5^4 + 2*x4^4 + 2*x3^4 + 4*x1^4 + 2*x2^4 + 2*x0^4"
                storm_tasks.append((clients[6], poly_dup2))

                # Swapped + rescaled composite cycle duplicates of job #2
                comp_dup = json.loads(json.dumps(unique_props[2]))
                comp_dup["title"] = "Swapped & rescaled composite cycle"
                comp_dup["params"]["components"] = [{"type": "S22", "poly": "-2*x3*x4 + 2*x2^2"}, {"type": "P2", "poly": "3*x1 - 3*x0"}]
                comp_dup["params"]["weights"] = [6.2, -3.4]
                storm_tasks.append((clients[1], comp_dup))

                comp_dup2 = json.loads(json.dumps(unique_props[2]))
                comp_dup2["title"] = "Negative rescaled composite cycle"
                comp_dup2["params"]["weights"] = [-3.4, 6.2]
                storm_tasks.append((clients[7], comp_dup2))

                accepted_ids = []
                rejected_409 = 0
                with ThreadPoolExecutor(max_workers=8) as ex:
                    futs = [ex.submit(cl.propose_experiment, prop) for cl, prop in storm_tasks]
                    for fut in as_completed(futs):
                        sc, resp = fut.result()
                        if sc == 201:
                            accepted_ids.append(resp["experiment_id"])
                        elif sc == 409:
                            rejected_409 += 1
                        else:
                            self.fail(f"Unexpected propose status {sc}: {resp}")

                self.assertEqual(len(accepted_ids), 10, f"Expected 10 unique accepted, got {len(accepted_ids)}")
                self.assertEqual(rejected_409, 14, f"Expected 14 duplicate 409 rejections, got {rejected_409}")

                # --- Phase 2: Zombie Lease Expiry & Monotonic Fencing-Token Safety ---
                zombie_client = clients[0]
                takeover_client = clients[2]
                sc1, claim1 = zombie_client.claim_next(lease_ttl_sec=0.6)
                self.assertEqual(sc1, 200)
                self.assertEqual(claim1["status"], "LEASED")
                z_eid = claim1["experiment"]["experiment_id"]
                z_tok = claim1["experiment"]["fencing_token"]
                self.assertEqual(z_tok, 1)

                # Simulate zombie stalling past lease TTL
                time.sleep(0.85)
                sc2, claim2 = takeover_client.claim_next(lease_ttl_sec=30.0)
                self.assertEqual(sc2, 200)
                self.assertEqual(claim2["experiment"]["experiment_id"], z_eid)
                self.assertEqual(claim2["experiment"]["fencing_token"], 2)

                # Takeover worker executes & commits validly
                takeover_worker = Argon10ExperimentWorker(takeover_client)
                with tempfile.TemporaryDirectory() as sc_dir:
                    t_res = takeover_worker.execute_experiment(claim2["experiment"], Path(sc_dir))
                sc_ok, done_ok = takeover_client.complete_experiment(z_eid, 2, t_res)
                self.assertEqual(sc_ok, 200)
                self.assertEqual(done_ok["status"], "VERIFIED")

                # Zombie wakes up and attempts stale commit with fencing_token=1 -> MUST return 409!
                sc_stale, stale_resp = zombie_client.complete_experiment(z_eid, z_tok, {"spoof": True})
                self.assertEqual(sc_stale, 409)
                self.assertEqual(stale_resp["reason_code"], "STALE_FENCING_TOKEN")

                # --- Phase 3: Python Update Broadcast (v1 -> v2), Claim Block (426) & Bundle Sync ---
                upd_info = clients[0].rescan_code(note="Tier-1 O(6) equivariant Gr(6,21) polish update", force_bump=True)
                self.assertTrue(upd_info["bumped"])
                self.assertEqual(upd_info["version_seq"], 2)

                # Stale v1 client MUST be blocked from claiming with HTTP 426
                sc_blk, blk_resp = clients[3].claim_next(lease_ttl_sec=30.0)
                self.assertEqual(sc_blk, 426)
                self.assertEqual(blk_resp["status"], "CODE_UPDATE_REQUIRED")
                self.assertTrue(len(update_alerts) >= 1)

                # Download & extract bundle via sync_code_bundle for all 8 agent clients
                sync_dir = tmp_dir / "synced_v2"
                sync_res = clients[0].sync_code_bundle(sync_dir)
                self.assertTrue(sync_res["synced"])
                self.assertEqual(sync_res["version_seq"], 2)
                self.assertTrue((sync_dir / "CODE_MANIFEST.json").is_file())
                for cl in clients:
                    cl.set_code_version(sync_res["code_hash"], sync_res["version_seq"])
                    hb = cl.heartbeat()
                    self.assertFalse(hb["python_update"]["update_available"])

                # --- Phase 4: Drain Remaining 7 Unique Jobs Concurrently Across 8 Workers ---
                def _drain(cl: Argon10ClusterClient) -> list[dict]:
                    w = Argon10ExperimentWorker(cl, lease_ttl_sec=30.0)
                    out = []
                    for _ in range(10):
                        r = w.run_once()
                        if r["action"] == "IDLE":
                            break
                        out.append(r)
                    return out

                all_runs = []
                with ThreadPoolExecutor(max_workers=8) as ex:
                    for fut in as_completed([ex.submit(_drain, cl) for cl in clients]):
                        all_runs.extend(fut.result())

                completed_runs = [r for r in all_runs if r["action"] == "COMPLETED"]
                self.assertEqual(len(completed_runs), 9, f"Expected 9 remaining completed runs, got {len(completed_runs)}")

                # --- Phase 5: Ledger Tamper Injection & Exact Neighbor XOR Parity Self-Heal ---
                heal_report = clients[0].verify_or_heal_ledger(inject_tamper_idx=3, auto_heal=True)
                self.assertTrue(heal_report["tamper_tested"])
                self.assertFalse(heal_report["broken_report"]["chain_valid"])
                self.assertTrue(heal_report["healed"])
                self.assertTrue(heal_report["bit_exact"])
                self.assertTrue(heal_report["after_report"]["chain_valid"])

                final_state = clients[0].get_state(event_limit=80)
                self.assertEqual(final_state["summary"]["queue_counts"]["VERIFIED"], 10)
                self.assertEqual(final_state["summary"]["queue_counts"]["QUEUED"], 0)
                self.assertEqual(final_state["summary"]["queue_counts"]["LEASED"], 0)
                self.assertEqual(final_state["summary"]["rejected_duplicates_total"], 14)
                self.assertEqual(final_state["summary"]["team_seats_online"], 4)
                self.assertEqual(final_state["summary"]["workers_online"], 8)
                self.assertEqual(final_state["summary"]["workers_outdated"], 0)
                self.assertTrue(final_state["summary"]["ledger_valid"])

                # Check Symbolic Rational Pathfinder & Monotonic-Clock Thermostat job!
                sym_jobs = [e for e in final_state["experiments"] if e["experiment_kind"] == "symbolic_rational_pathfinder"]
                self.assertEqual(len(sym_jobs), 1)
                sr = sym_jobs[0]["result"]
                self.assertTrue(sr["found_exact_rational"])
                self.assertEqual(sr["exact_root_str"], "3/7")
                self.assertEqual(sr["exact_q_residual"], "0/1")
                self.assertTrue(sr["qsqrt2_exact_autograd_zero"])
                self.assertTrue(sr["sl6z_all_exact_zero"])
                self.assertTrue(sr["sub_fp64_exact_q_grad_nonzero"])
                self.assertTrue(sr["sub_fp64_float64_grad_collapsed"])

                # Check APU Memoryless Gate-Grafted Infinite-Context Rice-Bypass job!
                apu_jobs = [e for e in final_state["experiments"] if e["experiment_kind"] == "apu_infinite_pattern_cert"]
                self.assertEqual(len(apu_jobs), 1)
                ar = apu_jobs[0]["result"]
                self.assertEqual(ar["verdict"], "INFINITE_CONTEXT_PATTERN_CERTIFIED")
                self.assertTrue(ar["certified_infinite_family"])
                self.assertEqual(ar["out_of_sample_exact_zero_hits"], 64)
                self.assertEqual(ar["B_in"], 267)
                self.assertEqual(ar["B_out_per_component"], 175)
                self.assertEqual(ar["S_persist_registers"], 0)
                self.assertTrue(ar["cofactor_witness_verified"])
                self.assertTrue(ar["hidden_state_cheat_blocked"])

                # Check Tier-1 Gap-Closer Grassmannian polish results!
                gr_jobs = [e for e in final_state["experiments"] if e["experiment_kind"] == "grassmann_cfm_polish"]
                self.assertEqual(len(gr_jobs), 2)
                for gj in gr_jobs:
                    self.assertTrue(gj["result"]["tight_snap_achieved"], f"Expected tight snap on {gj['experiment_id']}: {gj['result']}")
                    self.assertLess(gj["result"]["polished_chord"], 1e-8)

                # Save report JSON for the dashboard artifact!
                report_out = {
                    "verification_passed": True,
                    "timestamp": time.time(),
                    "stress_summary": {
                        "programmers_online": final_state["summary"]["team_seats_online"],
                        "agents_online": final_state["summary"]["workers_online"],
                        "total_storm_proposals": len(storm_tasks),
                        "unique_accepted": len(accepted_ids),
                        "duplicates_rejected_409": rejected_409,
                        "zombie_stale_token_rejected_409": True,
                        "stale_code_claim_blocked_426": True,
                        "python_update_bundle_synced_seq": sync_res["version_seq"],
                        "python_update_bundle_bytes": sync_res["bytes_downloaded"],
                        "python_update_files_extracted": sync_res["extracted_count"],
                        "ledger_tamper_flagged": heal_report["broken_report"]["corrupted_count"],
                        "ledger_xor_healed_bit_exact": heal_report["bit_exact"],
                    },
                    "state_snapshot": final_state,
                }
                report_path = _CLUSTER_ROOT / "distributed_cluster_verification_report.json"
                report_path.write_text(json.dumps(report_out, indent=2), encoding="utf-8")
            finally:
                srv.shutdown()
                srv.server_close()

    def test_gorenstein_biliaison_lll_and_non_overlap_spiral_campaign(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_str:
            tmp_dir = Path(tmp_str)
            db = ClusterCoordinatorDB(
                db_path=tmp_dir / "gor_lll.sqlite",
                manifest_watcher=CodeManifestWatcher(workspace_root=_WORKSPACE_ROOT),
                offline_timeout_sec=30.0,
                strict_code_sync=False,
            )
            srv = ClusterHTTPServer(("127.0.0.1", 0), db)
            th = threading.Thread(target=srv.serve_forever, daemon=True)
            th.start()
            try:
                cl = Argon10ClusterClient(srv.base_url, "pat", "gor-agent-1", device_info="seat-pat")
                cl.heartbeat()
                sc, _ = cl.propose_experiment(
                    {
                        "experiment_kind": "gorenstein_biliaison_lll_descent",
                        "target_variety": {"name": "X4_quartic", "poly": "x0^4+x1^4+x2^4+x3^4+x4^4+x5^4", "dimension": 4, "codimension": 2},
                        "params": {"start_deg": 25, "start_self_int": 250, "d_cap": 200, "seed": 42},
                        "title": "2D Gorenstein+CI descent & exact-Q LLL",
                    }
                )
                self.assertEqual(sc, 201)
                w = Argon10ExperimentWorker(cl, lease_ttl_sec=30.0)
                run_res = w.run_once()
                self.assertEqual(run_res["action"], "COMPLETED")
                out = run_res["result"]
                self.assertTrue(out["strict_lex_potential_descent"])
                self.assertTrue(out["used_gorenstein_delta_drop"])
                self.assertTrue(out["reached_canonical_anchor"])
                self.assertEqual(out["end_delta"], 0)
                self.assertTrue(out["lll_is_unimodular"])
                self.assertTrue(out["lll_det_preserved"])
                self.assertTrue(out["lll_congruence_exact"])
                self.assertTrue(out["det_colon_certified"])
                self.assertGreater(out["lll_max_diag_before"], 50000)
                self.assertLessEqual(out["lll_max_diag_after"], 100)
                self.assertEqual(
                    out["non_overlap_cutoffs"],
                    {"P2_plane": 13, "Q2_quadric": 8, "S12_cubic_scroll": 8, "S22_quartic_scroll": 7},
                )
            finally:
                srv.shutdown()
                srv.server_close()

    def test_rank2_hassett_antithesis_seam_worker_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory(prefix="r2_seam_") as tmp_str:
            tmp_dir = Path(tmp_str)
            db = ClusterCoordinatorDB(
                db_path=tmp_dir / "r2_seam.sqlite",
                manifest_watcher=CodeManifestWatcher(workspace_root=_WORKSPACE_ROOT),
                offline_timeout_sec=30.0,
                strict_code_sync=False,
            )
            srv = ClusterHTTPServer(("127.0.0.1", 0), db)
            th = threading.Thread(target=srv.serve_forever, daemon=True)
            th.start()
            try:
                cl = Argon10ClusterClient(srv.base_url, "pat", "seam-agent-1", device_info="seat-pat")
                cl.heartbeat()
                sc, _ = cl.propose_experiment(
                    {
                        "experiment_kind": "rank2_hassett_antithesis_seam",
                        "target_variety": {"name": "X4_rank2_orphan", "poly": "x0^4+x1^4+x2^4+x3^4+x4^4+x5^4", "dimension": 4, "codimension": 2},
                        "params": {"d0": 1, "s0": 250001, "c0_castelnuovo": 27, "max_hops": 12, "seed": 42},
                        "title": "Rank-2 non-K3 orphan Δ=1,000,003 Antithesis TM + seam",
                    }
                )
                self.assertEqual(sc, 201)
                w = Argon10ExperimentWorker(cl, lease_ttl_sec=30.0)
                run_res = w.run_once()
                self.assertEqual(run_res["action"], "COMPLETED")
                out = run_res["result"]
                self.assertEqual(out["delta0"], 1000003)
                self.assertEqual(out["hop_count"], 2)
                self.assertEqual(out["anchor_name"], "P2_plane")
                self.assertTrue(out["exact_reconstruction_ok"])
                self.assertTrue(out["strict_delta_accretion_halted"])
                self.assertTrue(out["all_gram_pd"])
                self.assertTrue(out["all_involution_exact"])
                self.assertTrue(out["all_sqrt_bound_ok"])
                self.assertTrue(out["all_lll_unimodular"])
                self.assertTrue(out["quantization_exact"])
                self.assertTrue(out["seam_certified_ok"])
                self.assertEqual(out["pinch_depth"], 1)
                self.assertEqual(out["seam_depth"], 2)
                self.assertTrue(out["seam_jacobian_all_rank2"])
            finally:
                srv.shutdown()
                srv.server_close()


if __name__ == "__main__":
    unittest.main()
