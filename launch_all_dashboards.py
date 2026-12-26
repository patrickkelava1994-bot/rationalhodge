#!/usr/bin/env python3
"""
launch_all_dashboards.py
========================
Launches all GLOVE / Hodge observatories in parallel on their dedicated ports
(:8085, :8086, :8087, :8088, :8089, :8500), verifies open TCP sockets, and
stops every process cleanly on Ctrl+C.
"""
import os
import signal
import socket
import subprocess
import sys
import time
from pathlib import Path

WS = Path("/home/pat/workspace/math")
LOG_DIR = WS / "dashboard_logs"
LOG_DIR.mkdir(exist_ok=True)

SERVICES = [
    (8085, "GPU Daemon",     WS / "glove_infinite_stream_daemon.py",        []),
    (8086, "MCP Auto-Loop",  WS / "glove_mcp_dashboard.py",                 ["--port", "8086"]),
    (8087, "2-Time PDE",     WS / "hodge_2time_exotic_observatory.py",      ["--port", "8087"]),
    (8088, "Spiral All-Ang", WS / "transfinite_spiral_loop_observatory.py", ["--port", "8088"]),
    (8089, "Sigmoid NN",     WS / "glove" / "sigmoid_rule_dashboard.py",    ["--port", "8089"]),
    (8500, "Gauge v2.0",     WS / "glove_gauge_search(1).py",               []),
]


def port_open(port: int) -> bool:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.settimeout(0.3)
        return s.connect_ex(("127.0.0.1", port)) == 0


def main():
    procs = []
    files = []
    print("=== LAUNCHING ALL GLOVE / HODGE OBSERVATORIES ===", flush=True)
    for port, label, script, extra_args in SERVICES:
        if not script.exists():
            print(f"  [SKIP] :{port} {label:15s} (missing {script.name})")
            continue
        if port_open(port):
            print(f"  [UP]   :{port} {label:15s} (already listening)")
            continue
        lf = (LOG_DIR / f"port_{port}.log").open("ab")
        files.append(lf)
        p = subprocess.Popen(
            [sys.executable, str(script), *extra_args],
            cwd=str(script.parent),
            stdout=lf, stderr=subprocess.STDOUT,
            start_new_session=True,
        )
        procs.append((port, label, p))
        print(f"  [BOOT] :{port} {label:15s} pid={p.pid} -> dashboard_logs/port_{port}.log", flush=True)

    time.sleep(2.5)
    print("\n=== LIVE PORT VERIFICATION ===")
    for port, label, script, _ in SERVICES:
        if script.exists():
            st = "OPEN -> http://127.0.0.1:" + str(port) if port_open(port) else "STARTING / CHECK LOG"
            print(f"  :{port} {label:15s} | {st}")
    print("\nAll dashboards running. Open http://127.0.0.1:8089 and use the top-bar links (Ctrl+C to stop all).", flush=True)

    try:
        while True:
            time.sleep(1.0)
    except KeyboardInterrupt:
        print("\n[STOPPING] Shutting down all spawned dashboards...", flush=True)
        for port, label, p in procs:
            try:
                os.killpg(os.getpgid(p.pid), signal.SIGTERM)
            except Exception:
                pass
        for lf in files:
            lf.close()
        print("[DONE] All dashboards stopped cleanly.")


if __name__ == "__main__":
    main()
