"""
glove_mcp_extension.py
======================
Model Context Protocol (MCP) JSON-RPC 2.0 Stdio Server (supporting newline-delimited
and Content-Length framing) exposing Lean-to-WASM & B-Hypergraph verification tools.
"""
from __future__ import annotations

import json
import sys
from dataclasses import asdict
from typing import Any, Optional

if __name__ == "__main__" and not __package__:
    import sys as _sys
    from pathlib import Path as _Path
    _sys.path.insert(0, str(_Path(__file__).resolve().parent.parent))
    __package__ = "lean_wasm_suite"

from .argon10_triage_and_firewall import Argon10TriageEngine, ExactQFirewall
from .b_hypergraph_engine import BHypergraphEngine
from .lean_cert_emitter import emit_oma_lean_certificate, oma_lint_gate
from .lean_question_compiler import BHyperarcSpec, LeanQuestionCompiler
from .wasm_binary_toolchain import PurePythonWasmVM, build_layer1_module, build_layer2_module

TOOLS_MANIFEST = [
    {
        "name": "glove_symbolic_gradient",
        "description": (
            "Search or replay an exact sparse polynomial coefficient identity. "
            "Unresolved obligations and decimal period proposals cannot certify."
        ),
        "inputSchema": {
            "type": "object", "required": ["problem"], "additionalProperties": False,
            "properties": {
                "problem": {
                    "type": "object", "required": ["variables", "basis", "target"],
                    "properties": {
                        "variables": {"type": "array", "items": {"type": "string"}},
                        "basis": {"type": "array", "description": "Polynomials of [integer or n/d, powers] terms"},
                        "target": {"type": "array", "description": "Complete sparse term list"},
                    },
                },
                "training": {"type": "object"},
                "candidate_q": {"type": "array"},
                "degree_rung": {"type": "integer", "minimum": 0},
                "periods": {"type": "array", "items": {"type": "string"}},
                "period_digits": {"type": "integer", "minimum": 32, "maximum": 512},
                "unresolved_obligations": {"type": "array", "items": {"type": "string"}},
                "fuel": {"type": "integer", "minimum": 1, "maximum": 512},
            },
        },
    },
    {
        "name": "glove_compile_lean_to_wasm_questions",
        "description": "Compile Lean 4 (.lean) statements and reductions into LeanObligationIR, B-hyperarcs, and 4-polarity infinite-to-finite quotient stream bundles.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "lean_source": {"type": "string"},
                "module_name": {"type": "string", "default": "AdhocModule"},
                "attached_linear_tasks": {"type": "object"},
            },
            "required": ["lean_source"],
        },
    },
    {
        "name": "glove_argon10_triage_obligations",
        "description": "Run 16D feature extraction, Argon-10 Q16.16 spiking codebook, Layer-1 WASM quotient folding, and Exact-Q Firewall 3-way triage.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "lean_source": {"type": "string"},
                "module_name": {"type": "string", "default": "TriageTarget"},
                "triv_thresh_q16": {"type": "integer", "default": 24576},
                "attached_linear_tasks": {"type": "object"},
            },
            "required": ["lean_source"],
        },
    },
    {
        "name": "glove_wasm_csr_hypergraph_dijkstra",
        "description": "Execute uncapped WST exact B-hypergraph Dijkstra with fixpoint cross-check (legacy tool name).",
        "inputSchema": {
            "type": "object",
            "properties": {
                "nodes": {"type": "array", "items": {"type": "object"}},
                "arcs": {"type": "array", "items": {"type": "object"}},
                "cost_model": {"type": "integer", "enum": [0, 1], "default": 0},
                "root_id": {"type": "string"},
            },
            "required": ["nodes", "arcs"],
        },
    },
    {
        "name": "glove_end_to_end_lean_wasm_verify_and_emit",
        "description": "Execute full round-trip (.lean -> Quotient Stream -> Argon-10 Triage -> Dual WASM VM -> Exact-Q Firewall -> lint-clean OMA.solution / OMA.disproof).",
        "inputSchema": {
            "type": "object",
            "properties": {
                "lean_source": {"type": "string"},
                "module_name": {"type": "string", "default": "EndToEndTarget"},
                "attached_linear_tasks": {"type": "object"},
            },
            "required": ["lean_source"],
        },
    },
]

_L1_BYTES = build_layer1_module().to_wasm_bytes()
_L2_BYTES = build_layer2_module(memory_pages=32).to_wasm_bytes()


def _fresh_vms() -> tuple[PurePythonWasmVM, PurePythonWasmVM]:
    vm1, vm2 = PurePythonWasmVM(_L1_BYTES), PurePythonWasmVM(_L2_BYTES)
    for i in range(256):
        vm1.write_i32(0x1000 + 4 * i, (i - 128) * 512)
    for i in range(32):
        vm1.write_i32(0x1800 + 4 * i, 1000 + i)
    vm1.call_export("snapshot_baseline")
    vm1.call_export("init_quotient_router", 32, 32768, 24576, 10000)
    return vm1, vm2


def dispatch_tool(name: str, args: dict[str, Any]) -> dict[str, Any]:
    compiler = LeanQuestionCompiler()
    firewall = ExactQFirewall()

    if name == "glove_symbolic_gradient":
        return firewall.symbolic_gradient(*_fresh_vms(), **args)

    if name == "glove_compile_lean_to_wasm_questions":
        obs, arcs = compiler.compile_source(
            args["lean_source"], args.get("module_name", "AdhocModule"), args.get("attached_linear_tasks")
        )
        return {
            "obligations": [asdict(o) for o in obs],
            "b_hyperarcs": [asdict(a) for a in arcs],
        }

    if name == "glove_argon10_triage_obligations":
        vm1, vm2 = _fresh_vms()
        engine = Argon10TriageEngine(triv_thresh_q16=int(args.get("triv_thresh_q16", 24576)))
        obs, _ = compiler.compile_source(
            args["lean_source"], args.get("module_name", "TriageTarget"), args.get("attached_linear_tasks")
        )
        decisions = [
            asdict(engine.triage(o, vm1, vm2, firewall, quotient_slot=i)) for i, o in enumerate(obs)
        ]
        return {"neural_mode": engine.neural_mode, "decisions": decisions,
                "unresolved_obligations": [d["obligation_id"] for d in decisions if d["status_code"] == 3]}

    if name == "glove_wasm_csr_hypergraph_dijkstra":
        vm1, vm2 = _fresh_vms()
        hg = BHypergraphEngine(vm1, vm2)
        nodes = args["nodes"]
        if any(type(nd.get("status")) is not int or not isinstance(nd.get("id"), str)
               or not nd["id"] for nd in nodes):
            raise ValueError("Expected named nodes with integer statuses")
        arcs = [
            BHyperarcSpec(
                a.get("arc_id", f"arc_{i}"),
                list(a["tails"]),
                a["head"],
                a.get("weight", 1),
                a.get("source_module", "mcp"),
            )
            for i, a in enumerate(args["arcs"])
        ]
        if len({a.arc_id for a in arcs}) != len(arcs):
            raise ValueError("Duplicate arc id")
        model = args.get("cost_model", 0)
        if type(model) is not int or model not in (0, 1):
            raise ValueError("Use cost_model 0 or 1")
        res = hg.solve_and_verify(nodes, arcs, cost_model=model)
        res["backend"] = "wst_exact_fixpoint"
        if args.get("root_id"):
            res["frontier_ranking"] = hg.rank_open_frontier_bottlenecks(args["nodes"], arcs, args["root_id"])
        return res

    if name == "glove_end_to_end_lean_wasm_verify_and_emit":
        vm1, vm2 = _fresh_vms()
        engine = Argon10TriageEngine()
        obs, _ = compiler.compile_source(
            args["lean_source"], args.get("module_name", "EndToEndTarget"), args.get("attached_linear_tasks")
        )
        outputs = []
        for i, ob in enumerate(obs):
            dec = engine.triage(ob, vm1, vm2, firewall, quotient_slot=i)
            cert_code = None
            lint_res = None
            if dec.status_code in (1, 2):
                cert_code = emit_oma_lean_certificate(ob, dec)
                lint_res = oma_lint_gate(cert_code, require_oma_entry=True)
            outputs.append(
                {
                    "obligation_id": ob.obligation_id,
                    "triage": asdict(dec),
                    "emitted_lean_certificate": cert_code,
                    "oma_lint_gate": lint_res,
                }
            )
        return {"results": outputs, "lean_kernel_checked": False,
                "unresolved_obligations": [d["obligation_id"] for d in outputs
                                           if d["triage"]["status_code"] == 3]}

    raise ValueError(f"Unknown MCP tool: {name}")


def handle_jsonrpc_message(msg: dict[str, Any]) -> Optional[dict[str, Any]]:
    req_id = msg.get("id")
    if req_id is None:
        return None
    method = msg.get("method", "")
    params = msg.get("params") or {}
    if method == "initialize":
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "protocolVersion": params.get("protocolVersion", "2025-03-26"),
                "capabilities": {"tools": {"listChanged": False}},
                "serverInfo": {"name": "glove-lean-wasm-hypergraph-suite", "version": "3.1.0"},
            },
        }
    if method == "ping":
        return {"jsonrpc": "2.0", "id": req_id, "result": {}}
    if method == "tools/list":
        return {"jsonrpc": "2.0", "id": req_id, "result": {"tools": TOOLS_MANIFEST}}
    if method == "tools/call":
        tname = params.get("name", "")
        targs = params.get("arguments") or {}
        try:
            out = dispatch_tool(tname, targs)
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {"content": [{"type": "text", "text": json.dumps(out, indent=2)}], "isError": False},
            }
        except Exception as exc:
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "content": [{"type": "text", "text": f"Error ({tname}): {exc}"}],
                    "isError": True,
                },
            }
    return {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32601, "message": f"Method not found: {method}"}}


def serve_stdio() -> None:
    while True:
        line = sys.stdin.buffer.readline()
        if not line:
            break
        stripped = line.strip()
        if not stripped:
            continue
        framing = False
        if stripped.lower().startswith(b"content-length:"):
            framing = True
            nbytes = int(stripped.split(b":", 1)[1].strip())
            while True:
                hdr = sys.stdin.buffer.readline()
                if not hdr or hdr in (b"\r\n", b"\n"):
                    break
            msg = json.loads(sys.stdin.buffer.read(nbytes).decode("utf-8"))
        else:
            msg = json.loads(stripped.decode("utf-8"))
        resp = handle_jsonrpc_message(msg)
        if resp is not None:
            raw = json.dumps(resp).encode("utf-8")
            if framing:
                sys.stdout.buffer.write(f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii") + raw)
            else:
                sys.stdout.buffer.write(raw + b"\n")
            sys.stdout.buffer.flush()


if __name__ == "__main__":
    serve_stdio()
