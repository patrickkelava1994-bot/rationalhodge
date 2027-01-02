#!/usr/bin/env python3
"""
mcp_call.py  —  call any GLOVE MCP tool from a plain terminal (or from another program).

Two transports:
  * default (stdio): spawns its own GLOVE server process for this call, using the launch
    command/env in .agents/plugins/glove/mcp_config.json. Every terminal is independent.
  * --tcp HOST:PORT: talks to ONE shared, long-running server exposed on a TCP port, e.g.
        socat TCP-LISTEN:8765,reuseaddr,fork EXEC:"python3 /home/pat/workspace/math/glove/glove_mcp_server.py"
    Then any number of other terminals can dispatch calls to it.

Usage:
  python3 mcp_call.py list
  python3 mcp_call.py call glove_wasm_symmetry_certify '{}'                       # builds the v5 WASM itself
  python3 mcp_call.py call glove_wasm_symmetry_certify '{"wasm_path": "/path/x.wasm"}'
  python3 mcp_call.py call glove_wasm_symmetry_certify --wasm-file /path/x.wasm  # sends the bytes (base64)
  echo '{"steps": 500}' | python3 mcp_call.py call glove_wasm_symmetry_certify -  # args from stdin (pipe)
  python3 mcp_call.py --tcp localhost:8765 call glove_wasm_symmetry_certify '{}'
"""
from __future__ import annotations

import argparse
import base64
import json
import os
import socket
import subprocess
import sys
from pathlib import Path

CONFIG = Path("/home/pat/workspace/weather9_balanced_depth_fork/.agents/plugins/glove/mcp_config.json")


def _messages(tool: str | None, args: dict | None):
    msgs = [
        {"jsonrpc": "2.0", "id": 1, "method": "initialize",
         "params": {"protocolVersion": "2025-03-26", "capabilities": {},
                    "clientInfo": {"name": "mcp_call", "version": "1.0"}}},
        {"jsonrpc": "2.0", "method": "notifications/initialized"},
    ]
    if tool is None:
        msgs.append({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
    else:
        msgs.append({"jsonrpc": "2.0", "id": 2, "method": "tools/call",
                     "params": {"name": tool, "arguments": args or {}}})
    return msgs


def _run_stdio(msgs):
    cfg = json.loads(CONFIG.read_text())["mcpServers"]["glove"]
    env = {**os.environ, **cfg.get("env", {})}
    payload = "".join(json.dumps(m) + "\n" for m in msgs)
    proc = subprocess.run([cfg["command"], *cfg["args"]], input=payload, text=True,
                          capture_output=True, env=env)
    if proc.returncode != 0 and not proc.stdout:
        sys.exit(f"server failed:\n{proc.stderr}")
    return [json.loads(l) for l in proc.stdout.splitlines() if l.strip()]


def _run_tcp(hostport, msgs):
    host, port = hostport.rsplit(":", 1)
    want = sum(1 for m in msgs if "id" in m)
    with socket.create_connection((host, int(port))) as s:
        s.sendall("".join(json.dumps(m) + "\n" for m in msgs).encode())
        f = s.makefile("r")
        out = []
        while len(out) < want:
            line = f.readline()
            if not line:
                break
            if line.strip():
                out.append(json.loads(line))
        return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Dispatch GLOVE MCP tool calls from a terminal")
    ap.add_argument("--tcp", help="HOST:PORT of a shared server (see docstring)")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("list")
    c = sub.add_parser("call")
    c.add_argument("tool")
    c.add_argument("args", nargs="?", default="{}", help="JSON object, or '-' to read it from stdin")
    c.add_argument("--wasm-file", help="send this .wasm file's bytes as wasm_base64")
    a = ap.parse_args()

    if a.cmd == "list":
        msgs = _messages(None, None)
    else:
        raw = sys.stdin.read() if a.args == "-" else a.args
        args = json.loads(raw or "{}")
        if a.wasm_file:
            args["wasm_base64"] = base64.b64encode(Path(a.wasm_file).read_bytes()).decode()
        msgs = _messages(a.tool, args)

    resps = _run_tcp(a.tcp, msgs) if a.tcp else _run_stdio(msgs)
    final = next((r for r in resps if r.get("id") == 2), None)
    if final is None:
        sys.exit(f"no response: {resps}")
    if "error" in final:
        sys.exit(json.dumps(final["error"], indent=2))
    res = final["result"]
    if a.cmd == "list":
        for t in res.get("tools", []):
            print(f"{t['name']}: {t.get('description', '')[:110]}")
        return 0
    for item in res.get("content", []):
        if item.get("type") == "text":
            try:
                print(json.dumps(json.loads(item["text"]), indent=2))
            except Exception:
                print(item["text"])
        else:
            print(json.dumps(item, indent=2))
    if not res.get("content"):
        print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
