"""CLI entrypoint for the 4-programmer Argon-10 distributed orchestrator cluster."""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

from .client import Argon10ClusterClient
from .protocol import CodeManifestWatcher
from .server import ClusterCoordinatorDB, ClusterHTTPServer
from .worker import Argon10ExperimentWorker


def _build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="argon10_distributed_cluster", description="4-Programmer Argon-10 Hodge Orchestrator Cluster")
    sub = p.add_subparsers(dest="cmd", required=True)

    sp_srv = sub.add_parser("serve", help="Start coordinator HTTP server + dashboard")
    sp_srv.add_argument("--host", default="0.0.0.0")
    sp_srv.add_argument("--port", type=int, default=8765)
    sp_srv.add_argument("--db", default="./argon10_cluster_state.sqlite")
    sp_srv.add_argument("--offline-timeout", type=float, default=15.0)
    sp_srv.add_argument("--no-strict-code-sync", action="store_true")

    sp_st = sub.add_parser("status", help="Show online team seats, queue counts, and Python version")
    sp_st.add_argument("--url", default="http://127.0.0.1:8765")

    sp_pr = sub.add_parser("propose", help="Submit a canonical experiment JSON proposal")
    sp_pr.add_argument("--url", default="http://127.0.0.1:8765")
    sp_pr.add_argument("--programmer", required=True)
    sp_pr.add_argument("--agent", default="cli-agent")
    sp_pr.add_argument("--json-file", required=True)

    sp_wk = sub.add_parser("worker", help="Run a concurrent-safe Argon-10 experiment worker")
    sp_wk.add_argument("--url", default="http://127.0.0.1:8765")
    sp_wk.add_argument("--programmer", required=True)
    sp_wk.add_argument("--agent", default="worker-1")
    sp_wk.add_argument("--device", default="cpu")
    sp_wk.add_argument("--poll-sec", type=float, default=1.0)
    sp_wk.add_argument("--once", action="store_true")
    sp_wk.add_argument("--auto-sync-dir", default=None)

    sp_sy = sub.add_parser("sync-code", help="Download latest Python/WASM bundle from coordinator")
    sp_sy.add_argument("--url", default="http://127.0.0.1:8765")
    sp_sy.add_argument("--dest", default="./argon10_synced_bundle")
    return p


def main(argv=None) -> int:
    args = _build_parser().parse_args(argv)
    if args.cmd == "serve":
        watcher = CodeManifestWatcher()
        db = ClusterCoordinatorDB(
            db_path=args.db,
            manifest_watcher=watcher,
            offline_timeout_sec=args.offline_timeout,
            strict_code_sync=not args.no_strict_code_sync,
        )
        srv = ClusterHTTPServer((args.host, args.port), db)
        print(f"Argon-10 Orchestrator Coordinator listening on {srv.base_url}")
        print(f"  Code manifest: v{watcher.get_manifest()['version_seq']} ({watcher.get_manifest()['code_hash'][:16]}...)")
        print(f"  Dashboard UI:  {srv.base_url}/")
        try:
            srv.serve_forever()
        except KeyboardInterrupt:
            print("\nShutting down coordinator...")
        finally:
            srv.server_close()
        return 0

    if args.cmd == "status":
        client = Argon10ClusterClient(args.url, programmer_id="observer", agent_id="status-cli")
        snap = client.get_state()
        print(json.dumps(snap["summary"], indent=2))
        for seat in snap["team_roster"]:
            flag = "ONLINE" if seat["online"] else "OFFLINE"
            upd = " [UPDATE AVAILABLE]" if seat["update_available"] else ""
            print(f"  [{flag:7s}] {seat['programmer_id']:6s} ({seat['role']}) agents={seat['online_agents']}/{seat['agent_count']} done={seat['jobs_completed']}{upd}")
        return 0

    if args.cmd == "propose":
        raw = json.loads(Path(args.json_file).read_text(encoding="utf-8"))
        m = CodeManifestWatcher().get_manifest()
        client = Argon10ClusterClient(args.url, args.programmer, args.agent, client_code_hash=m["code_hash"], client_code_seq=m["version_seq"])
        sc, resp = client.propose_experiment(raw)
        print(f"HTTP {sc}: {json.dumps(resp, indent=2)}")
        return 0 if sc == 201 else 1

    if args.cmd == "sync-code":
        client = Argon10ClusterClient(args.url, programmer_id="sync-cli", agent_id="sync")
        info = client.sync_code_bundle(args.dest)
        print(json.dumps(info, indent=2))
        return 0

    if args.cmd == "worker":
        m = CodeManifestWatcher().get_manifest()
        client = Argon10ClusterClient(
            args.url,
            args.programmer,
            args.agent,
            client_code_hash=m["code_hash"],
            client_code_seq=m["version_seq"],
            device_info=args.device,
            on_update_available=lambda n: print(f"[PYTHON UPDATE AVAILABLE] server v{n['server_code_seq']} != client v{n['client_code_seq']}"),
        )
        worker = Argon10ExperimentWorker(client, auto_sync_dir=Path(args.auto_sync_dir) if args.auto_sync_dir else None)
        while True:
            client.heartbeat()
            out = worker.run_once()
            if out["action"] != "IDLE":
                print(json.dumps(out, indent=2))
            if args.once:
                return 0
            time.sleep(args.poll_sec)

    return 1


if __name__ == "__main__":
    sys.exit(main())
