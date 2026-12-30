"""
Concurrent-safe SQLite WAL + Monotonic Fencing-Token + 3-Layer Deduplication +
Python Update Broadcast + Shake-256/SHA3-512 Witness Ledger Coordinator Server.
"""

from __future__ import annotations

import hashlib
import json
import re
import sqlite3
import sys
import threading
import time
import uuid
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple
from urllib.parse import parse_qs, urlparse

# Ensure sibling standalone argon10_neural_manifold package is importable
_WORKSPACE_ROOT = Path(__file__).resolve().parent.parent
_ARGON10_PKG_ROOT = _WORKSPACE_ROOT / "argon10_neural_manifold"
if str(_ARGON10_PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(_ARGON10_PKG_ROOT))

import torch  # noqa: E402

from argon10_manifold.grassmann_flow_alu import (  # noqa: E402
    Shake512BidirectionalWitnessLedger,
    TorchFAISSWitnessIndex,
)

from .protocol import (  # noqa: E402
    DEFAULT_TEAM_SEATS,
    CodeManifestWatcher,
    ProposalValidationError,
    canonicalize_proposal,
    derive_feature_sketch_64,
)

_LEASE_HB_RE = re.compile(r"^/api/experiments/([^/]+)/lease_heartbeat$")
_COMPLETE_RE = re.compile(r"^/api/experiments/([^/]+)/complete$")
_FAIL_RE = re.compile(r"^/api/experiments/([^/]+)/fail$")


class ClusterCoordinatorDB:
    """
    Thread-safe & process-safe SQLite WAL coordinator guaranteeing:
      - Zero duplicate canonical experiments across concurrent agent submissions
      - Disjoint active worker leases with monotonic `fencing_token` stale-write rejection
      - Live Python/WASM code manifest sync gating (`UPDATE_REQUIRED`)
      - Immutable `Shake512BidirectionalWitnessLedger` + `TorchFAISSWitnessIndex`
    """

    def __init__(
        self,
        db_path: str | Path,
        manifest_watcher: Optional[CodeManifestWatcher] = None,
        team_seats: Optional[Sequence[Dict[str, Any]]] = None,
        offline_timeout_sec: float = 15.0,
        tau_near_dup: float = 0.9995,
        strict_code_sync: bool = True,
    ) -> None:
        self.db_path = Path(db_path).resolve()
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        self.manifest_watcher = manifest_watcher or CodeManifestWatcher(workspace_root=_WORKSPACE_ROOT)
        self.team_seats = list(team_seats or DEFAULT_TEAM_SEATS)
        self.offline_timeout_sec = float(offline_timeout_sec)
        self.tau_near_dup = float(tau_near_dup)
        self.strict_code_sync = bool(strict_code_sync)

        self._mem_lock = threading.RLock()
        self._faiss = TorchFAISSWitnessIndex(dim=64, device="cpu")
        self._faiss_exp_ids: List[str] = []
        self._ledger = Shake512BidirectionalWitnessLedger(payload_bytes=64)

        self._init_schema()
        self._reload_in_memory_indices()

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(str(self.db_path), timeout=15.0, isolation_level=None)
        conn.row_factory = sqlite3.Row
        conn.execute("PRAGMA journal_mode=WAL;")
        conn.execute("PRAGMA synchronous=NORMAL;")
        conn.execute("PRAGMA busy_timeout=15000;")
        conn.execute("PRAGMA foreign_keys=ON;")
        return conn

    def _init_schema(self) -> None:
        conn = self._connect()
        try:
            conn.execute("BEGIN IMMEDIATE;")
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS team_seats (
                    seat_idx INTEGER PRIMARY KEY,
                    programmer_id TEXT UNIQUE NOT NULL,
                    display_name TEXT NOT NULL,
                    role TEXT NOT NULL
                );
                """
            )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS workers (
                    worker_id TEXT PRIMARY KEY,
                    programmer_id TEXT NOT NULL,
                    agent_id TEXT NOT NULL,
                    hostname TEXT NOT NULL,
                    device_info TEXT NOT NULL,
                    client_code_hash TEXT NOT NULL,
                    client_code_seq INTEGER NOT NULL,
                    active_experiment_id TEXT,
                    jobs_completed INTEGER NOT NULL DEFAULT 0,
                    last_heartbeat REAL NOT NULL,
                    status TEXT NOT NULL
                );
                """
            )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS experiments (
                    experiment_id TEXT PRIMARY KEY,
                    canonical_dedup_hash TEXT UNIQUE NOT NULL,
                    experiment_kind TEXT NOT NULL,
                    title TEXT NOT NULL,
                    proposer_programmer TEXT NOT NULL,
                    proposer_agent TEXT NOT NULL,
                    priority INTEGER NOT NULL,
                    target_variety_json TEXT NOT NULL,
                    canonical_params_json TEXT NOT NULL,
                    feature_sketch_json TEXT NOT NULL,
                    min_code_seq INTEGER NOT NULL DEFAULT 1,
                    status TEXT NOT NULL,
                    leased_by TEXT,
                    lease_expires_at REAL,
                    fencing_token INTEGER NOT NULL DEFAULT 0,
                    exec_code_hash TEXT,
                    exec_code_seq INTEGER,
                    result_json TEXT,
                    ledger_idx INTEGER,
                    ledger_seal_hex TEXT,
                    error_msg TEXT,
                    notes TEXT,
                    created_at REAL NOT NULL,
                    updated_at REAL NOT NULL
                );
                """
            )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS rejected_proposals (
                    reject_id INTEGER PRIMARY KEY AUTOINCREMENT,
                    proposer_programmer TEXT NOT NULL,
                    proposer_agent TEXT NOT NULL,
                    title TEXT NOT NULL,
                    reason_code TEXT NOT NULL,
                    conflict_experiment_id TEXT,
                    similarity REAL,
                    canonical_dedup_hash TEXT NOT NULL,
                    created_at REAL NOT NULL
                );
                """
            )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS ledger_records (
                    idx INTEGER PRIMARY KEY,
                    experiment_id TEXT NOT NULL,
                    label TEXT NOT NULL,
                    payload_hex TEXT NOT NULL
                );
                """
            )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS cluster_events (
                    event_id INTEGER PRIMARY KEY AUTOINCREMENT,
                    kind TEXT NOT NULL,
                    actor TEXT NOT NULL,
                    summary TEXT NOT NULL,
                    payload_json TEXT NOT NULL,
                    created_at REAL NOT NULL
                );
                """
            )
            for seat in self.team_seats:
                conn.execute(
                    """
                    INSERT OR IGNORE INTO team_seats(seat_idx, programmer_id, display_name, role)
                    VALUES (?, ?, ?, ?);
                    """,
                    (
                        int(seat["seat_idx"]),
                        str(seat["programmer_id"]),
                        str(seat["display_name"]),
                        str(seat["role"]),
                    ),
                )
            conn.execute("COMMIT;")
        except Exception:
            conn.execute("ROLLBACK;")
            raise
        finally:
            conn.close()

    def _reload_in_memory_indices(self) -> None:
        conn = self._connect()
        try:
            exp_rows = conn.execute(
                "SELECT experiment_id, feature_sketch_json FROM experiments ORDER BY created_at ASC;"
            ).fetchall()
            led_rows = conn.execute(
                "SELECT idx, experiment_id, label, payload_hex FROM ledger_records ORDER BY idx ASC;"
            ).fetchall()
        finally:
            conn.close()

        with self._mem_lock:
            self._faiss = TorchFAISSWitnessIndex(dim=64, device="cpu")
            self._faiss_exp_ids = []
            if exp_rows:
                vecs = [json.loads(r["feature_sketch_json"]) for r in exp_rows]
                payloads = [{"experiment_id": r["experiment_id"]} for r in exp_rows]
                self._faiss.add(torch.tensor(vecs, dtype=torch.float32), payloads)
                self._faiss_exp_ids = [r["experiment_id"] for r in exp_rows]

            self._ledger = Shake512BidirectionalWitnessLedger(payload_bytes=64)
            for r in led_rows:
                self._ledger.append(bytes.fromhex(r["payload_hex"]), label=r["label"])

    def _log_event(
        self,
        conn: sqlite3.Connection,
        kind: str,
        actor: str,
        summary: str,
        payload: Optional[Dict[str, Any]] = None,
    ) -> None:
        conn.execute(
            """
            INSERT INTO cluster_events(kind, actor, summary, payload_json, created_at)
            VALUES (?, ?, ?, ?, ?);
            """,
            (kind, actor, summary, json.dumps(payload or {}, sort_keys=True), time.time()),
        )

    def _reap_expired_leases_locked(self, conn: sqlite3.Connection, now: float) -> List[str]:
        rows = conn.execute(
            """
            SELECT experiment_id, leased_by, fencing_token
            FROM experiments
            WHERE status = 'LEASED' AND lease_expires_at IS NOT NULL AND lease_expires_at < ?;
            """,
            (now,),
        ).fetchall()
        reaped: List[str] = []
        for r in rows:
            eid = r["experiment_id"]
            conn.execute(
                """
                UPDATE experiments
                SET status = 'QUEUED', leased_by = NULL, lease_expires_at = NULL, updated_at = ?
                WHERE experiment_id = ?;
                """,
                (now, eid),
            )
            if r["leased_by"]:
                conn.execute(
                    """
                    UPDATE workers
                    SET active_experiment_id = NULL,
                        status = CASE WHEN status = 'RUNNING_EXPERIMENT' THEN 'ONLINE_IDLE' ELSE status END
                    WHERE worker_id = ? AND active_experiment_id = ?;
                    """,
                    (r["leased_by"], eid),
                )
            self._log_event(
                conn,
                "LEASE_EXPIRED_REQUEUED",
                str(r["leased_by"] or "coordinator"),
                f"Lease expired on {eid} (stale token={r['fencing_token']}); re-queued for safe takeover",
                {"experiment_id": eid, "expired_owner": r["leased_by"], "stale_token": r["fencing_token"]},
            )
            reaped.append(eid)
        return reaped

    def heartbeat_worker(self, payload: Dict[str, Any]) -> Dict[str, Any]:
        worker_id = str(payload.get("worker_id", "")).strip()
        if not worker_id:
            raise ValueError("worker_id is required")
        programmer_id = str(payload.get("programmer_id", "unknown")).strip() or "unknown"
        agent_id = str(payload.get("agent_id", worker_id)).strip() or worker_id
        hostname = str(payload.get("hostname", "unknown-host")).strip() or "unknown-host"
        device_info = str(payload.get("device_info", "cpu")).strip() or "cpu"
        client_hash = str(payload.get("client_code_hash", "")).strip()
        client_seq = int(payload.get("client_code_seq", 0))
        active_eid = payload.get("active_experiment_id")

        manifest = self.manifest_watcher.get_manifest()
        update_available = client_hash != manifest["code_hash"]
        now = time.time()

        conn = self._connect()
        try:
            conn.execute("BEGIN IMMEDIATE;")
            existing = conn.execute(
                "SELECT jobs_completed, active_experiment_id FROM workers WHERE worker_id = ?;",
                (worker_id,),
            ).fetchone()
            jobs_done = int(existing["jobs_completed"]) if existing else 0
            cur_active = active_eid if active_eid is not None else (existing["active_experiment_id"] if existing else None)
            if update_available and not cur_active:
                status = "UPDATE_REQUIRED"
            elif cur_active:
                status = "RUNNING_EXPERIMENT"
            else:
                status = "ONLINE_IDLE"

            conn.execute(
                """
                INSERT INTO workers(
                    worker_id, programmer_id, agent_id, hostname, device_info,
                    client_code_hash, client_code_seq, active_experiment_id,
                    jobs_completed, last_heartbeat, status
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(worker_id) DO UPDATE SET
                    programmer_id = excluded.programmer_id,
                    agent_id = excluded.agent_id,
                    hostname = excluded.hostname,
                    device_info = excluded.device_info,
                    client_code_hash = excluded.client_code_hash,
                    client_code_seq = excluded.client_code_seq,
                    active_experiment_id = excluded.active_experiment_id,
                    last_heartbeat = excluded.last_heartbeat,
                    status = excluded.status;
                """,
                (
                    worker_id,
                    programmer_id,
                    agent_id,
                    hostname,
                    device_info,
                    client_hash,
                    client_seq,
                    cur_active,
                    jobs_done,
                    now,
                    status,
                ),
            )
            conn.execute("COMMIT;")
        except Exception:
            conn.execute("ROLLBACK;")
            raise
        finally:
            conn.close()

        return {
            "ok": True,
            "worker_id": worker_id,
            "status": status,
            "server_time": now,
            "python_update": {
                "update_available": update_available,
                "server_code_hash": manifest["code_hash"],
                "server_code_seq": manifest["version_seq"],
                "changed_files": manifest["changed_files"],
                "note": manifest["note"],
                "bundle_url": "/api/code/bundle.tar.gz",
            },
        }

    def propose_experiment(self, raw_payload: Dict[str, Any]) -> Tuple[int, Dict[str, Any]]:
        prop = canonicalize_proposal(raw_payload)
        now = time.time()
        exp_id = f"exp_{uuid.uuid4().hex[:10]}"

        with self._mem_lock:
            conn = self._connect()
            try:
                conn.execute("BEGIN IMMEDIATE;")
                # Layer A & B: Exact canonical quotient hash lookup
                existing = conn.execute(
                    """
                    SELECT experiment_id, status, title, proposer_programmer, proposer_agent, result_json
                    FROM experiments WHERE canonical_dedup_hash = ?;
                    """,
                    (prop.canonical_dedup_hash,),
                ).fetchone()
                if existing is not None:
                    conn.execute(
                        """
                        INSERT INTO rejected_proposals(
                            proposer_programmer, proposer_agent, title, reason_code,
                            conflict_experiment_id, similarity, canonical_dedup_hash, created_at
                        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?);
                        """,
                        (
                            prop.proposer_programmer,
                            prop.proposer_agent,
                            prop.title,
                            "DUPLICATE_CANONICAL_HASH",
                            existing["experiment_id"],
                            1.0,
                            prop.canonical_dedup_hash,
                            now,
                        ),
                    )
                    self._log_event(
                        conn,
                        "DUPLICATE_REJECTED",
                        f"{prop.proposer_programmer}/{prop.proposer_agent}",
                        f"Rejected canonical duplicate '{prop.title}' (matches {existing['experiment_id']})",
                        {
                            "conflict_experiment_id": existing["experiment_id"],
                            "reason_code": "DUPLICATE_CANONICAL_HASH",
                            "canonical_dedup_hash": prop.canonical_dedup_hash[:16],
                        },
                    )
                    conn.execute("COMMIT;")
                    return (
                        409,
                        {
                            "accepted": False,
                            "reason_code": "DUPLICATE_CANONICAL_HASH",
                            "conflict_experiment_id": existing["experiment_id"],
                            "conflict_status": existing["status"],
                            "conflict_title": existing["title"],
                            "conflict_proposer": f"{existing['proposer_programmer']}/{existing['proposer_agent']}",
                            "conflict_result_preview": json.loads(existing["result_json"]) if existing["result_json"] else None,
                            "similarity": 1.0,
                            "canonical_dedup_hash": prop.canonical_dedup_hash,
                            "canonical_json": prop.canonical_json,
                        },
                    )

                # Layer C: FAISS cosine near-duplicate check
                if not prop.allow_near_duplicate and len(self._faiss) > 0:
                    q_vec = torch.tensor(prop.feature_sketch_64, dtype=torch.float32)
                    res = self._faiss.search(q_vec, top_k=1, tau_match=self.tau_near_dup)
                    top_sim = float(res["scores"][0, 0].item())
                    top_idx = int(res["indices"][0, 0].item())
                    if bool(res["matched_mask"][0].item()):
                        conflict_id = self._faiss_exp_ids[top_idx]
                        c_row = conn.execute(
                            "SELECT status, title, proposer_programmer, proposer_agent FROM experiments WHERE experiment_id = ?;",
                            (conflict_id,),
                        ).fetchone()
                        conn.execute(
                            """
                            INSERT INTO rejected_proposals(
                                proposer_programmer, proposer_agent, title, reason_code,
                                conflict_experiment_id, similarity, canonical_dedup_hash, created_at
                            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?);
                            """,
                            (
                                prop.proposer_programmer,
                                prop.proposer_agent,
                                prop.title,
                                "DUPLICATE_FAISS_NEAR_MATCH",
                                conflict_id,
                                top_sim,
                                prop.canonical_dedup_hash,
                                now,
                            ),
                        )
                        self._log_event(
                            conn,
                            "DUPLICATE_REJECTED",
                            f"{prop.proposer_programmer}/{prop.proposer_agent}",
                            f"Rejected FAISS near-duplicate '{prop.title}' (sim={top_sim:.5f} vs {conflict_id})",
                            {
                                "conflict_experiment_id": conflict_id,
                                "reason_code": "DUPLICATE_FAISS_NEAR_MATCH",
                                "similarity": round(top_sim, 6),
                            },
                        )
                        conn.execute("COMMIT;")
                        return (
                            409,
                            {
                                "accepted": False,
                                "reason_code": "DUPLICATE_FAISS_NEAR_MATCH",
                                "conflict_experiment_id": conflict_id,
                                "conflict_status": c_row["status"] if c_row else "UNKNOWN",
                                "conflict_title": c_row["title"] if c_row else conflict_id,
                                "similarity": round(top_sim, 6),
                                "canonical_dedup_hash": prop.canonical_dedup_hash,
                            },
                        )

                # Atomic admit
                conn.execute(
                    """
                    INSERT INTO experiments(
                        experiment_id, canonical_dedup_hash, experiment_kind, title,
                        proposer_programmer, proposer_agent, priority,
                        target_variety_json, canonical_params_json, feature_sketch_json,
                        min_code_seq, status, fencing_token, notes, created_at, updated_at
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'QUEUED', 0, ?, ?, ?);
                    """,
                    (
                        exp_id,
                        prop.canonical_dedup_hash,
                        prop.experiment_kind,
                        prop.title,
                        prop.proposer_programmer,
                        prop.proposer_agent,
                        prop.priority,
                        json.dumps(prop.target_variety, sort_keys=True),
                        json.dumps(prop.canonical_params, sort_keys=True),
                        json.dumps(prop.feature_sketch_64),
                        prop.min_code_seq,
                        prop.notes,
                        now,
                        now,
                    ),
                )
                self._log_event(
                    conn,
                    "EXPERIMENT_QUEUED",
                    f"{prop.proposer_programmer}/{prop.proposer_agent}",
                    f"Queued {exp_id} [{prop.experiment_kind}] '{prop.title}' (p={prop.priority})",
                    {"experiment_id": exp_id, "canonical_dedup_hash": prop.canonical_dedup_hash[:16]},
                )
                conn.execute("COMMIT;")

                # Keep in-memory FAISS index strictly aligned with committed row
                self._faiss.add(
                    torch.tensor([prop.feature_sketch_64], dtype=torch.float32),
                    [{"experiment_id": exp_id}],
                )
                self._faiss_exp_ids.append(exp_id)

                return (
                    201,
                    {
                        "accepted": True,
                        "experiment_id": exp_id,
                        "status": "QUEUED",
                        "canonical_dedup_hash": prop.canonical_dedup_hash,
                        "canonical_json": prop.canonical_json,
                    },
                )
            except sqlite3.IntegrityError:
                conn.execute("ROLLBACK;")
                return (
                    409,
                    {
                        "accepted": False,
                        "reason_code": "DUPLICATE_CANONICAL_HASH",
                        "canonical_dedup_hash": prop.canonical_dedup_hash,
                    },
                )
            except Exception:
                conn.execute("ROLLBACK;")
                raise
            finally:
                conn.close()

    def claim_experiment(self, payload: Dict[str, Any]) -> Tuple[int, Dict[str, Any]]:
        worker_id = str(payload.get("worker_id", "")).strip()
        if not worker_id:
            raise ValueError("worker_id is required")
        programmer_id = str(payload.get("programmer_id", "unknown")).strip() or "unknown"
        agent_id = str(payload.get("agent_id", worker_id)).strip() or worker_id
        client_hash = str(payload.get("client_code_hash", "")).strip()
        client_seq = int(payload.get("client_code_seq", 0))
        lease_ttl_sec = max(0.5, float(payload.get("lease_ttl_sec", 60.0)))
        allowed_kinds = payload.get("allowed_kinds")
        hostname = str(payload.get("hostname", "unknown-host")).strip() or "unknown-host"
        device_info = str(payload.get("device_info", "cpu")).strip() or "cpu"

        manifest = self.manifest_watcher.get_manifest()
        update_available = client_hash != manifest["code_hash"]
        now = time.time()

        conn = self._connect()
        try:
            conn.execute("BEGIN IMMEDIATE;")
            reaped = self._reap_expired_leases_locked(conn, now)

            if self.strict_code_sync and update_available:
                conn.execute(
                    """
                    INSERT INTO workers(
                        worker_id, programmer_id, agent_id, hostname, device_info,
                        client_code_hash, client_code_seq, active_experiment_id,
                        jobs_completed, last_heartbeat, status
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, NULL, 0, ?, 'UPDATE_REQUIRED')
                    ON CONFLICT(worker_id) DO UPDATE SET
                        client_code_hash = excluded.client_code_hash,
                        client_code_seq = excluded.client_code_seq,
                        last_heartbeat = excluded.last_heartbeat,
                        status = 'UPDATE_REQUIRED';
                    """,
                    (worker_id, programmer_id, agent_id, hostname, device_info, client_hash, client_seq, now),
                )
                self._log_event(
                    conn,
                    "CLAIM_BLOCKED_STALE_CODE",
                    f"{programmer_id}/{agent_id}",
                    f"Blocked claim from {worker_id}: client seq v{client_seq} != server v{manifest['version_seq']}",
                    {"worker_id": worker_id, "client_seq": client_seq, "server_seq": manifest["version_seq"]},
                )
                conn.execute("COMMIT;")
                return (
                    426,
                    {
                        "status": "CODE_UPDATE_REQUIRED",
                        "message": f"Stale Python/WASM bundle (client v{client_seq} vs server v{manifest['version_seq']}). Sync before claiming.",
                        "server_code_hash": manifest["code_hash"],
                        "server_code_seq": manifest["version_seq"],
                        "changed_files": manifest["changed_files"],
                        "bundle_url": "/api/code/bundle.tar.gz",
                        "reaped_expired": reaped,
                    },
                )

            if allowed_kinds:
                placeholders = ",".join("?" for _ in allowed_kinds)
                row = conn.execute(
                    f"""
                    SELECT * FROM experiments
                    WHERE status = 'QUEUED' AND min_code_seq <= ? AND experiment_kind IN ({placeholders})
                    ORDER BY priority DESC, created_at ASC
                    LIMIT 1;
                    """,
                    (manifest["version_seq"], *[str(k) for k in allowed_kinds]),
                ).fetchone()
            else:
                row = conn.execute(
                    """
                    SELECT * FROM experiments
                    WHERE status = 'QUEUED' AND min_code_seq <= ?
                    ORDER BY priority DESC, created_at ASC
                    LIMIT 1;
                    """,
                    (manifest["version_seq"],),
                ).fetchone()

            if row is None:
                conn.execute(
                    """
                    INSERT INTO workers(
                        worker_id, programmer_id, agent_id, hostname, device_info,
                        client_code_hash, client_code_seq, active_experiment_id,
                        jobs_completed, last_heartbeat, status
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, NULL, 0, ?, 'ONLINE_IDLE')
                    ON CONFLICT(worker_id) DO UPDATE SET
                        client_code_hash = excluded.client_code_hash,
                        client_code_seq = excluded.client_code_seq,
                        active_experiment_id = NULL,
                        last_heartbeat = excluded.last_heartbeat,
                        status = 'ONLINE_IDLE';
                    """,
                    (worker_id, programmer_id, agent_id, hostname, device_info, client_hash, client_seq, now),
                )
                conn.execute("COMMIT;")
                return (200, {"status": "EMPTY", "experiment": None, "reaped_expired": reaped})

            eid = row["experiment_id"]
            new_token = int(row["fencing_token"]) + 1
            expires_at = now + lease_ttl_sec

            conn.execute(
                """
                UPDATE experiments
                SET status = 'LEASED', leased_by = ?, lease_expires_at = ?,
                    fencing_token = ?, updated_at = ?
                WHERE experiment_id = ?;
                """,
                (worker_id, expires_at, new_token, now, eid),
            )
            conn.execute(
                """
                INSERT INTO workers(
                    worker_id, programmer_id, agent_id, hostname, device_info,
                    client_code_hash, client_code_seq, active_experiment_id,
                    jobs_completed, last_heartbeat, status
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, 0, ?, 'RUNNING_EXPERIMENT')
                ON CONFLICT(worker_id) DO UPDATE SET
                    programmer_id = excluded.programmer_id,
                    agent_id = excluded.agent_id,
                    hostname = excluded.hostname,
                    device_info = excluded.device_info,
                    client_code_hash = excluded.client_code_hash,
                    client_code_seq = excluded.client_code_seq,
                    active_experiment_id = excluded.active_experiment_id,
                    last_heartbeat = excluded.last_heartbeat,
                    status = 'RUNNING_EXPERIMENT';
                """,
                (worker_id, programmer_id, agent_id, hostname, device_info, client_hash, client_seq, eid, now),
            )
            self._log_event(
                conn,
                "EXPERIMENT_LEASED",
                f"{programmer_id}/{agent_id}",
                f"Leased {eid} ({row['experiment_kind']}) with fencing_token={new_token}",
                {"experiment_id": eid, "worker_id": worker_id, "fencing_token": new_token},
            )
            conn.execute("COMMIT;")
            return (
                200,
                {
                    "status": "LEASED",
                    "reaped_expired": reaped,
                    "experiment": {
                        "experiment_id": eid,
                        "canonical_dedup_hash": row["canonical_dedup_hash"],
                        "experiment_kind": row["experiment_kind"],
                        "title": row["title"],
                        "proposer_programmer": row["proposer_programmer"],
                        "proposer_agent": row["proposer_agent"],
                        "priority": row["priority"],
                        "target_variety": json.loads(row["target_variety_json"]),
                        "params": json.loads(row["canonical_params_json"]),
                        "fencing_token": new_token,
                        "lease_expires_at": expires_at,
                        "min_code_seq": row["min_code_seq"],
                    },
                },
            )
        except Exception:
            conn.execute("ROLLBACK;")
            raise
        finally:
            conn.close()

    def extend_lease(self, experiment_id: str, payload: Dict[str, Any]) -> Tuple[int, Dict[str, Any]]:
        worker_id = str(payload.get("worker_id", "")).strip()
        token = int(payload.get("fencing_token", -1))
        ttl = max(0.5, float(payload.get("lease_ttl_sec", 60.0)))
        now = time.time()

        conn = self._connect()
        try:
            conn.execute("BEGIN IMMEDIATE;")
            row = conn.execute(
                "SELECT status, leased_by, fencing_token FROM experiments WHERE experiment_id = ?;",
                (experiment_id,),
            ).fetchone()
            if row is None:
                conn.execute("ROLLBACK;")
                return (404, {"ok": False, "error": "Experiment not found"})
            if row["status"] != "LEASED" or row["leased_by"] != worker_id or int(row["fencing_token"]) != token:
                conn.execute("ROLLBACK;")
                return (
                    409,
                    {
                        "ok": False,
                        "reason_code": "STALE_FENCING_TOKEN",
                        "current_status": row["status"],
                        "current_owner": row["leased_by"],
                        "current_token": int(row["fencing_token"]),
                    },
                )
            new_exp = now + ttl
            conn.execute(
                "UPDATE experiments SET lease_expires_at = ?, updated_at = ? WHERE experiment_id = ?;",
                (new_exp, now, experiment_id),
            )
            conn.execute(
                "UPDATE workers SET last_heartbeat = ? WHERE worker_id = ?;",
                (now, worker_id),
            )
            conn.execute("COMMIT;")
            return (200, {"ok": True, "lease_expires_at": new_exp, "fencing_token": token})
        except Exception:
            conn.execute("ROLLBACK;")
            raise
        finally:
            conn.close()

    def complete_experiment(self, experiment_id: str, payload: Dict[str, Any]) -> Tuple[int, Dict[str, Any]]:
        worker_id = str(payload.get("worker_id", "")).strip()
        token = int(payload.get("fencing_token", -1))
        client_hash = str(payload.get("client_code_hash", "")).strip()
        client_seq = int(payload.get("client_code_seq", 0))
        result = payload.get("result", {})
        if not isinstance(result, dict):
            raise ValueError("result must be a JSON object")
        now = time.time()

        with self._mem_lock:
            conn = self._connect()
            try:
                conn.execute("BEGIN IMMEDIATE;")
                row = conn.execute(
                    "SELECT * FROM experiments WHERE experiment_id = ?;",
                    (experiment_id,),
                ).fetchone()
                if row is None:
                    conn.execute("ROLLBACK;")
                    return (404, {"ok": False, "error": "Experiment not found"})
                if row["status"] != "LEASED" or row["leased_by"] != worker_id or int(row["fencing_token"]) != token:
                    self._log_event(
                        conn,
                        "STALE_FENCING_REJECTED",
                        worker_id,
                        f"Rejected stale commit for {experiment_id}: attempt tok={token} vs current tok={row['fencing_token']} ({row['status']})",
                        {
                            "experiment_id": experiment_id,
                            "attempt_worker": worker_id,
                            "attempt_token": token,
                            "current_token": int(row["fencing_token"]),
                            "current_owner": row["leased_by"],
                            "current_status": row["status"],
                        },
                    )
                    conn.execute("COMMIT;")
                    return (
                        409,
                        {
                            "ok": False,
                            "reason_code": "STALE_FENCING_TOKEN",
                            "message": f"Commit rejected: attempt fencing_token={token} does not match active lease token={row['fencing_token']} owner={row['leased_by']}.",
                            "current_status": row["status"],
                            "current_owner": row["leased_by"],
                            "current_token": int(row["fencing_token"]),
                        },
                    )

                if int(row["min_code_seq"]) > client_seq:
                    conn.execute("ROLLBACK;")
                    return (
                        426,
                        {
                            "ok": False,
                            "reason_code": "CODE_UPDATE_REQUIRED",
                            "message": f"Job requires code_seq >= {row['min_code_seq']}, got {client_seq}.",
                        },
                    )

                # Seal 64-byte cryptographic witness payload into bidirectional ledger
                witness_obj = {
                    "experiment_id": experiment_id,
                    "canonical_dedup_hash": row["canonical_dedup_hash"],
                    "worker_id": worker_id,
                    "fencing_token": token,
                    "exec_code_hash": client_hash,
                    "exec_code_seq": client_seq,
                    "result": result,
                }
                raw_digest = hashlib.shake_256(
                    json.dumps(witness_obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
                ).digest(64)
                l_idx = self._ledger.append(raw_digest, label=experiment_id)
                seal_hex = self._ledger.records[l_idx]["seal_512"].hex()

                conn.execute(
                    """
                    INSERT INTO ledger_records(idx, experiment_id, label, payload_hex)
                    VALUES (?, ?, ?, ?);
                    """,
                    (l_idx, experiment_id, experiment_id, raw_digest.hex()),
                )
                conn.execute(
                    """
                    UPDATE experiments
                    SET status = 'VERIFIED', leased_by = ?, lease_expires_at = NULL,
                        exec_code_hash = ?, exec_code_seq = ?, result_json = ?,
                        ledger_idx = ?, ledger_seal_hex = ?, updated_at = ?
                    WHERE experiment_id = ?;
                    """,
                    (
                        worker_id,
                        client_hash,
                        client_seq,
                        json.dumps(result, sort_keys=True),
                        l_idx,
                        seal_hex,
                        now,
                        experiment_id,
                    ),
                )
                conn.execute(
                    """
                    UPDATE workers
                    SET active_experiment_id = NULL,
                        jobs_completed = jobs_completed + 1,
                        last_heartbeat = ?,
                        status = 'ONLINE_IDLE'
                    WHERE worker_id = ?;
                    """,
                    (now, worker_id),
                )
                self._log_event(
                    conn,
                    "EXPERIMENT_VERIFIED",
                    worker_id,
                    f"Verified {experiment_id} (tok={token}, ledger #{l_idx}, seal={seal_hex[:12]}...)",
                    {"experiment_id": experiment_id, "ledger_idx": l_idx, "fencing_token": token},
                )
                conn.execute("COMMIT;")
                return (
                    200,
                    {
                        "ok": True,
                        "experiment_id": experiment_id,
                        "status": "VERIFIED",
                        "ledger_idx": l_idx,
                        "ledger_seal_hex": seal_hex,
                        "fencing_token": token,
                    },
                )
            except Exception:
                conn.execute("ROLLBACK;")
                raise
            finally:
                conn.close()

    def fail_experiment(self, experiment_id: str, payload: Dict[str, Any]) -> Tuple[int, Dict[str, Any]]:
        worker_id = str(payload.get("worker_id", "")).strip()
        token = int(payload.get("fencing_token", -1))
        error_msg = str(payload.get("error_msg", "unknown failure"))
        requeue = bool(payload.get("requeue", False))
        now = time.time()

        conn = self._connect()
        try:
            conn.execute("BEGIN IMMEDIATE;")
            row = conn.execute(
                "SELECT status, leased_by, fencing_token FROM experiments WHERE experiment_id = ?;",
                (experiment_id,),
            ).fetchone()
            if row is None:
                conn.execute("ROLLBACK;")
                return (404, {"ok": False, "error": "Experiment not found"})
            if row["status"] != "LEASED" or row["leased_by"] != worker_id or int(row["fencing_token"]) != token:
                conn.execute("ROLLBACK;")
                return (409, {"ok": False, "reason_code": "STALE_FENCING_TOKEN"})

            new_status = "QUEUED" if requeue else "FAILED"
            conn.execute(
                """
                UPDATE experiments
                SET status = ?, leased_by = NULL, lease_expires_at = NULL, error_msg = ?, updated_at = ?
                WHERE experiment_id = ?;
                """,
                (new_status, error_msg, now, experiment_id),
            )
            conn.execute(
                """
                UPDATE workers
                SET active_experiment_id = NULL, last_heartbeat = ?, status = 'ONLINE_IDLE'
                WHERE worker_id = ?;
                """,
                (now, worker_id),
            )
            self._log_event(
                conn,
                "EXPERIMENT_FAILED" if not requeue else "EXPERIMENT_REQUEUED",
                worker_id,
                f"{experiment_id} -> {new_status}: {error_msg[:120]}",
                {"experiment_id": experiment_id, "error_msg": error_msg},
            )
            conn.execute("COMMIT;")
            return (200, {"ok": True, "experiment_id": experiment_id, "status": new_status})
        except Exception:
            conn.execute("ROLLBACK;")
            raise
        finally:
            conn.close()

    def rescan_code_manifest(self, note: str = "", force_bump: bool = False) -> Dict[str, Any]:
        info = self.manifest_watcher.scan(note=note, force_bump=force_bump)
        if info["bumped"]:
            conn = self._connect()
            try:
                conn.execute("BEGIN IMMEDIATE;")
                conn.execute(
                    """
                    UPDATE workers
                    SET status = 'UPDATE_REQUIRED'
                    WHERE client_code_hash != ? AND status != 'RUNNING_EXPERIMENT';
                    """,
                    (info["code_hash"],),
                )
                self._log_event(
                    conn,
                    "PYTHON_UPDATE_BROADCAST",
                    "coordinator",
                    f"Published Python/WASM update v{info['version_seq']} ({len(info['changed_files'])} files): {info['note']}",
                    {
                        "version_seq": info["version_seq"],
                        "code_hash": info["code_hash"][:16],
                        "changed_files": info["changed_files"],
                    },
                )
                conn.execute("COMMIT;")
            except Exception:
                conn.execute("ROLLBACK;")
                raise
            finally:
                conn.close()
        return info

    def verify_or_heal_ledger(self, inject_tamper_idx: Optional[int] = None, auto_heal: bool = True) -> Dict[str, Any]:
        with self._mem_lock:
            n = len(self._ledger.records)
            if n == 0:
                return {"chain_valid": True, "num_records": 0, "tamper_tested": False, "healed": False}
            if inject_tamper_idx is None:
                return {**self._ledger.verify_chain(), "tamper_tested": False, "healed": False}
            idx = max(0, min(n - 1, int(inject_tamper_idx)))
            saved = self._ledger.records[idx]["payload"]
            self._ledger.tamper_record(idx, b"TAMPERED_ADVERSARIAL_ORACLE_SPOOF_" + str(idx).encode("utf-8"))
            broken_report = self._ledger.verify_chain()
            healed = False
            bit_exact = False
            after_report = broken_report
            if auto_heal:
                healed = self._ledger.heal_single_record(idx)
                bit_exact = self._ledger.records[idx]["payload"] == saved
                after_report = self._ledger.verify_chain()
                conn = self._connect()
                try:
                    conn.execute("BEGIN IMMEDIATE;")
                    self._log_event(
                        conn,
                        "LEDGER_TAMPER_HEALED",
                        "coordinator",
                        f"Detected tamper at ledger #{idx} ({broken_report['corrupted_count']} flagged) -> XOR parity healed={healed}, bit_exact={bit_exact}",
                        {"idx": idx, "flagged": broken_report["corrupted_count"], "bit_exact": bit_exact},
                    )
                    conn.execute("COMMIT;")
                finally:
                    conn.close()
            return {
                "tamper_tested": True,
                "tampered_idx": idx,
                "broken_report": broken_report,
                "healed": healed,
                "bit_exact": bit_exact,
                "after_report": after_report,
            }

    def get_state_snapshot(self, event_limit: int = 40) -> Dict[str, Any]:
        now = time.time()
        manifest = self.manifest_watcher.get_manifest()
        conn = self._connect()
        try:
            conn.execute("BEGIN IMMEDIATE;")
            self._reap_expired_leases_locked(conn, now)
            seats = [dict(r) for r in conn.execute("SELECT * FROM team_seats ORDER BY seat_idx ASC;").fetchall()]
            worker_rows = [dict(r) for r in conn.execute("SELECT * FROM workers ORDER BY programmer_id, agent_id;").fetchall()]
            exp_rows = [dict(r) for r in conn.execute("SELECT * FROM experiments ORDER BY created_at DESC LIMIT 200;").fetchall()]
            rej_rows = [dict(r) for r in conn.execute("SELECT * FROM rejected_proposals ORDER BY reject_id DESC LIMIT 100;").fetchall()]
            ev_rows = [
                dict(r)
                for r in conn.execute(
                    "SELECT * FROM cluster_events ORDER BY event_id DESC LIMIT ?;",
                    (int(event_limit),),
                ).fetchall()
            ]
            counts = {
                "QUEUED": 0,
                "LEASED": 0,
                "VERIFIED": 0,
                "FAILED": 0,
            }
            for cr in conn.execute("SELECT status, COUNT(*) AS cnt FROM experiments GROUP BY status;").fetchall():
                counts[str(cr["status"])] = int(cr["cnt"])
            rej_total = int(conn.execute("SELECT COUNT(*) AS cnt FROM rejected_proposals;").fetchone()["cnt"])
            conn.execute("COMMIT;")
        finally:
            conn.close()

        # Enrich workers with live online/offline calculation & update flag
        workers_by_prog: Dict[str, List[Dict[str, Any]]] = {}
        enriched_workers: List[Dict[str, Any]] = []
        online_count = 0
        outdated_count = 0
        for w in worker_rows:
            age = now - float(w["last_heartbeat"])
            is_online = age <= self.offline_timeout_sec
            update_avail = str(w["client_code_hash"]) != manifest["code_hash"]
            eff_status = "OFFLINE" if not is_online else ("UPDATE_REQUIRED" if update_avail and not w["active_experiment_id"] else w["status"])
            if is_online:
                online_count += 1
            if update_avail:
                outdated_count += 1
            item = {
                **w,
                "online": is_online,
                "heartbeat_age_sec": round(age, 2),
                "update_available": update_avail,
                "effective_status": eff_status,
            }
            enriched_workers.append(item)
            workers_by_prog.setdefault(str(w["programmer_id"]), []).append(item)

        seat_roster: List[Dict[str, Any]] = []
        for s in seats:
            pid = str(s["programmer_id"])
            pw = workers_by_prog.get(pid, [])
            p_online = any(x["online"] for x in pw)
            p_jobs = sum(int(x["jobs_completed"]) for x in pw)
            p_update = any(x["update_available"] for x in pw)
            seat_roster.append(
                {
                    **s,
                    "online": p_online,
                    "agent_count": len(pw),
                    "online_agents": sum(1 for x in pw if x["online"]),
                    "jobs_completed": p_jobs,
                    "update_available": p_update,
                    "agents": pw,
                }
            )

        experiments_out: List[Dict[str, Any]] = []
        for e in exp_rows:
            experiments_out.append(
                {
                    "experiment_id": e["experiment_id"],
                    "canonical_dedup_hash": e["canonical_dedup_hash"],
                    "experiment_kind": e["experiment_kind"],
                    "title": e["title"],
                    "proposer_programmer": e["proposer_programmer"],
                    "proposer_agent": e["proposer_agent"],
                    "priority": e["priority"],
                    "target_variety": json.loads(e["target_variety_json"]),
                    "params": json.loads(e["canonical_params_json"]),
                    "status": e["status"],
                    "leased_by": e["leased_by"],
                    "lease_expires_at": e["lease_expires_at"],
                    "fencing_token": e["fencing_token"],
                    "exec_code_seq": e["exec_code_seq"],
                    "result": json.loads(e["result_json"]) if e["result_json"] else None,
                    "ledger_idx": e["ledger_idx"],
                    "ledger_seal_hex": e["ledger_seal_hex"],
                    "error_msg": e["error_msg"],
                    "created_at": e["created_at"],
                    "updated_at": e["updated_at"],
                }
            )

        events_out = [
            {
                "event_id": ev["event_id"],
                "kind": ev["kind"],
                "actor": ev["actor"],
                "summary": ev["summary"],
                "payload": json.loads(ev["payload_json"]),
                "created_at": ev["created_at"],
            }
            for ev in ev_rows
        ]

        with self._mem_lock:
            ledger_status = self._ledger.verify_chain()
            ledger_preview = [
                {
                    "idx": rec["idx"],
                    "label": rec["label"],
                    "fwd_hash": rec["fwd_hash"].hex()[:16],
                    "bwd_hash": rec["bwd_hash"].hex()[:16],
                    "seal_512": rec["seal_512"].hex()[:20],
                    "parity": rec["parity"].hex()[:16],
                }
                for rec in self._ledger.records[-24:]
            ]
            faiss_count = len(self._faiss)

        return {
            "server_time": now,
            "code_manifest": {
                "version_seq": manifest["version_seq"],
                "code_hash": manifest["code_hash"],
                "changed_files": manifest["changed_files"],
                "note": manifest["note"],
                "file_count": manifest["file_count"],
                "updated_at": manifest["updated_at"],
            },
            "summary": {
                "team_seats_total": len(seat_roster),
                "team_seats_online": sum(1 for s in seat_roster if s["online"]),
                "workers_total": len(enriched_workers),
                "workers_online": online_count,
                "workers_outdated": outdated_count,
                "queue_counts": counts,
                "rejected_duplicates_total": rej_total,
                "faiss_indexed": faiss_count,
                "ledger_valid": ledger_status["chain_valid"],
                "ledger_records": ledger_status["num_records"],
            },
            "team_roster": seat_roster,
            "workers": enriched_workers,
            "experiments": experiments_out,
            "rejected_proposals": rej_rows,
            "ledger_status": ledger_status,
            "ledger_records": ledger_preview,
            "events": events_out,
        }


def _make_handler(db: ClusterCoordinatorDB, static_dir: Path):
    class ClusterRequestHandler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
            return

        def _client_code_hash(self) -> str:
            return self.headers.get("X-Argon10-Client-Code-Hash", "").strip()

        def _send_common_headers(self, code_manifest: Dict[str, Any]) -> None:
            ch = self._client_code_hash()
            upd = "1" if (ch and ch != code_manifest["code_hash"]) else "0"
            self.send_header("X-Argon10-Code-Hash", code_manifest["code_hash"])
            self.send_header("X-Argon10-Code-Seq", str(code_manifest["version_seq"]))
            self.send_header("X-Argon10-Update-Available", upd)
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
            self.send_header(
                "Access-Control-Allow-Headers",
                "Content-Type, X-Argon10-Client-Code-Hash, X-Argon10-Client-Code-Seq",
            )
            self.send_header(
                "Access-Control-Expose-Headers",
                "X-Argon10-Code-Hash, X-Argon10-Code-Seq, X-Argon10-Update-Available",
            )

        def _send_json(self, status_code: int, data: Dict[str, Any]) -> None:
            body = json.dumps(data, sort_keys=False).encode("utf-8")
            manifest = db.manifest_watcher.get_manifest()
            self.send_response(status_code)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self._send_common_headers(manifest)
            self.end_headers()
            self.wfile.write(body)

        def _send_bytes(self, status_code: int, body: bytes, content_type: str, extra_headers: Optional[Dict[str, str]] = None) -> None:
            manifest = db.manifest_watcher.get_manifest()
            self.send_response(status_code)
            self.send_header("Content-Type", content_type)
            self.send_header("Content-Length", str(len(body)))
            if extra_headers:
                for k, v in extra_headers.items():
                    self.send_header(k, v)
            self._send_common_headers(manifest)
            self.end_headers()
            self.wfile.write(body)

        def _read_json(self) -> Dict[str, Any]:
            length = int(self.headers.get("Content-Length", "0"))
            raw = self.rfile.read(length) if length > 0 else b"{}"
            obj = json.loads(raw.decode("utf-8"))
            if not isinstance(obj, dict):
                raise ValueError("JSON body must be an object")
            return obj

        def do_OPTIONS(self) -> None:  # noqa: N802
            manifest = db.manifest_watcher.get_manifest()
            self.send_response(HTTPStatus.NO_CONTENT)
            self._send_common_headers(manifest)
            self.send_header("Content-Length", "0")
            self.end_headers()

        def do_GET(self) -> None:  # noqa: N802
            parsed = urlparse(self.path)
            path = parsed.path
            qs = parse_qs(parsed.query)
            try:
                if path in ("/", "/dashboard", "/dashboard.html"):
                    dash = static_dir / "dashboard.html"
                    if not dash.is_file():
                        self._send_json(404, {"error": "dashboard.html not found"})
                        return
                    self._send_bytes(200, dash.read_bytes(), "text/html; charset=utf-8")
                elif path == "/api/state":
                    limit = int(qs.get("event_limit", ["40"])[0])
                    self._send_json(200, db.get_state_snapshot(event_limit=limit))
                elif path == "/api/events":
                    limit = int(qs.get("limit", ["60"])[0])
                    snap = db.get_state_snapshot(event_limit=limit)
                    self._send_json(200, {"events": snap["events"]})
                elif path == "/api/code/manifest":
                    self._send_json(200, db.manifest_watcher.get_manifest())
                elif path == "/api/code/bundle.tar.gz":
                    blob = db.manifest_watcher.build_tar_gz_bundle()
                    seq = db.manifest_watcher.get_manifest()["version_seq"]
                    self._send_bytes(
                        200,
                        blob,
                        "application/gzip",
                        {"Content-Disposition": f'attachment; filename="argon10_bundle_v{seq}.tar.gz"'},
                    )
                else:
                    self._send_json(404, {"error": f"Unknown endpoint {path}"})
            except Exception as exc:
                self._send_json(500, {"error": str(exc)})

        def do_POST(self) -> None:  # noqa: N802
            path = urlparse(self.path).path
            try:
                body = self._read_json()
                if path == "/api/presence/heartbeat":
                    self._send_json(200, db.heartbeat_worker(body))
                elif path == "/api/experiments/propose":
                    sc, resp = db.propose_experiment(body)
                    self._send_json(sc, resp)
                elif path == "/api/experiments/claim":
                    sc, resp = db.claim_experiment(body)
                    self._send_json(sc, resp)
                elif path == "/api/code/rescan":
                    info = db.rescan_code_manifest(
                        note=str(body.get("note", "")),
                        force_bump=bool(body.get("force_bump", False)),
                    )
                    self._send_json(200, info)
                elif path == "/api/ledger/verify_or_heal":
                    tamper_idx = body.get("inject_tamper_idx")
                    heal = bool(body.get("auto_heal", True))
                    self._send_json(200, db.verify_or_heal_ledger(inject_tamper_idx=tamper_idx, auto_heal=heal))
                else:
                    m_hb = _LEASE_HB_RE.match(path)
                    if m_hb:
                        sc, resp = db.extend_lease(m_hb.group(1), body)
                        self._send_json(sc, resp)
                        return
                    m_cmp = _COMPLETE_RE.match(path)
                    if m_cmp:
                        sc, resp = db.complete_experiment(m_cmp.group(1), body)
                        self._send_json(sc, resp)
                        return
                    m_fl = _FAIL_RE.match(path)
                    if m_fl:
                        sc, resp = db.fail_experiment(m_fl.group(1), body)
                        self._send_json(sc, resp)
                        return
                    self._send_json(404, {"error": f"Unknown POST endpoint {path}"})
            except ProposalValidationError as exc:
                self._send_json(400, {"error": str(exc), "reason_code": "INVALID_PROPOSAL"})
            except ValueError as exc:
                self._send_json(400, {"error": str(exc)})
            except Exception as exc:
                self._send_json(500, {"error": str(exc)})

    return ClusterRequestHandler


class ClusterHTTPServer(ThreadingHTTPServer):
    """Multi-threaded HTTP coordinator server with clean socket reuse."""

    allow_reuse_address = True
    daemon_threads = True

    def __init__(
        self,
        server_address: Tuple[str, int],
        db: ClusterCoordinatorDB,
        static_dir: Optional[Path] = None,
    ) -> None:
        self.db = db
        self.static_dir = Path(static_dir or (Path(__file__).resolve().parent / "static"))
        handler_cls = _make_handler(db, self.static_dir)
        super().__init__(server_address, handler_cls)

    @property
    def base_url(self) -> str:
        host, port = self.server_address[:2]
        return f"http://{host}:{port}"
