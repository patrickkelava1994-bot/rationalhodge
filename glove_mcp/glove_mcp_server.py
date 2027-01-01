#!/usr/bin/env python3
"""
glove_mcp_server.py
===================
Model Context Protocol (MCP) JSON-RPC 2.0 Stdio Server for Project "GLOVE":
  Geometric Lock-in, Oracle-Vortex & Algebraic Verification Engine.

Exposes mathematical discovery, exact finite-degree certification, and verification tools to MCP clients:
  1. `glove_siegert_moe_lockin`:
     Argon-10 Spiking Dendritic Siegert Soma + Learnable-Window Conjunctive SoftMoE
     (learns window count, offsets, lengths; certifies `hodge116` hard conjunctive rational
     polynomial lock-in or detects irreducible Knowability Walls).
  2. `glove_harvest_lean_vortex_cert`:
     Locates complex polynomial / broken-symmetry sigmoid vortex roots, snaps to dyadic
     `z0 in (1/512) Z[i]`, verifies `Q[i]` Banach contraction `K < 1/2`, emits zero-`sorry`
     Lean 4 code, and optionally verifies it in the Lean 4 kernel.
  3. `glove_extract_algebraic_relations`:
     50-digit `mpmath` SVD + PSLQ polynomial & invariant relation extractor with strict
     out-of-sample verification.
  4. `glove_derive_infinite_hodge_rules`:
     Mines Shioda Hodge character tables `B_m^n`, extracts indecomposable semigroup generators
     up to `2(phi(m)-1)`, and synthesizes universal all-`m` infinite character families.
  5. `glove_verify_lean4_theorem`:
     Compiles arbitrary Lean 4 + Mathlib4 theorem snippets in `/home/pat/workspace/math`
     and audits `#print axioms` (`zero sorry`, `zero native_decide`).

Transport:
  Supports standard MCP newline-delimited JSON-RPC 2.0 over stdin/stdout (plus optional
  `Content-Length` framing). Use `--self-test` to execute an end-to-end protocol & discovery audit.
"""
import json
import sys
import traceback
from pathlib import Path
from typing import Any, Dict, Optional

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import glove_engine as ge
import exact_algebraicity as ea
import three_q_probe as tqp


TOOLS_MANIFEST = [
    {
        "name": "glove_symmetry_breaker_nn",
        "description": "Runs SymmetryBreakerSigmoidNet (5D sextic anchors -> 1D reflection-breaker -> toric amoeba interior) and emits Lean 4 lock-in certificate.",
        "inputSchema": {"type": "object", "properties": {}},
    },
    {
        "name": "glove_siegert_moe_lockin",
        "description": (
            "Run Argon-10 Spiking Dendritic Siegert Soma + Learnable-Window Conjunctive SoftMoE "
            "across clean and pole-poisoned manifold charts to learn optimal window count, offsets, "
            "and truncation lengths, then apply exact hard conjunctive intersection (hodge116) to "
            "lock in exact integer polynomial coefficients or detect an irreducible Knowability Wall."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "true_p_int": {
                    "type": "array",
                    "items": {"type": "integer"},
                    "description": "Target integer numerators of polynomial P(z) = sum (p_k / D) z^k.",
                    "default": [19, -27, 11, -5],
                },
                "denom_D": {
                    "type": "integer",
                    "description": "Rational denominator D (lock-in threshold 1/D).",
                    "default": 16,
                },
                "n_experts": {
                    "type": "integer",
                    "description": "Number of disjoint manifold chart experts.",
                    "default": 16,
                },
                "poisoned_fraction": {
                    "type": "number",
                    "description": "Fraction of charts poisoned by nearby singularities/poles.",
                    "default": 0.5,
                },
                "irreducible_floor": {
                    "type": "number",
                    "description": "Global irreducible obstruction floor (> 1/(2D) triggers Knowability Wall).",
                    "default": 0.0,
                },
                "steps": {
                    "type": "integer",
                    "description": "Optimization steps for learnable window parameters.",
                    "default": 420,
                },
                "spiking_mode": {
                    "type": "string",
                    "enum": ["proper_spiking", "continuous"],
                    "description": "Gate activation mode using standalone argon10_manifold.",
                    "default": "proper_spiking",
                },
            },
        },
    },
    {
        "name": "glove_harvest_lean_vortex_cert",
        "description": (
            "Automatically harvest an exact Q[i] Banach contraction certificate (K < 1/2) around a "
            "snapped dyadic center z0 in (1/512)Z[i] for a rational-coefficient polynomial or grafted "
            "vortex jet, emit a self-contained zero-sorry Lean 4 file, and optionally verify via lake."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "poly_coeffs_q": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Rational coefficients [c_0, c_1, ..., c_d] as exact integers or fractions.",
                    "default": ["3", "-5", "6", "-2", "1"],
                },
                "seed_re": {"type": "number", "default": 0.5},
                "seed_im": {"type": "number", "default": 1.65},
                "dyadic_denom": {"type": "integer", "default": 512},
                "radius_inv": {"type": "integer", "default": 512},
                "verify_in_lean": {"type": "boolean", "default": False},
            },
        },
    },
    {
        "name": "glove_exact_polynomial_matrix",
        "description": (
            "Build an exact rational evaluation matrix for homogeneous or total-degree-bounded "
            "polynomials, then return its rank, determinant when square, and an exact kernel basis. "
            "Certifies only relations or exclusions in the requested finite degree space."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "points": {
                    "type": "array",
                    "items": {"type": "array", "items": {"type": "string"}},
                    "description": "Exact rational coordinates, e.g. '5', '-2/3'; decimals are exact rationals as written.",
                },
                "degree": {"type": "integer", "minimum": 0, "maximum": 12},
                "homogeneous": {"type": "boolean", "default": True},
                "variable_names": {"type": "array", "items": {"type": "string"}},
                "include_matrix": {"type": "boolean", "default": True},
            },
            "required": ["points", "degree"],
        },
    },
    {
        "name": "glove_diagonal_lattice_certificate",
        "description": (
            "Verify the finite Cantor/Newton diagonalization certificate: the evaluation matrix of "
            "binom(X,a)binom(Y,b) on lattice points (i,j), ordered by total degree up to d, is unit "
            "lower triangular. This is not a transcendence test for an arbitrary number."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "degree": {"type": "integer", "minimum": 0, "maximum": 50},
            },
            "required": ["degree"],
        },
    },
    {
        "name": "glove_extract_algebraic_relations",
        "description": (
            "Run 50-digit mpmath SVD + PSLQ algebraic polynomial relation extraction on high-precision "
            "point clouds, separating true < 10^-35 algebraic relations from non-relations and verifying "
            "on independent out-of-sample points."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "train_points_str": {
                    "type": "array",
                    "items": {"type": "array", "items": {"type": "string"}},
                    "description": "List of high-precision decimal coordinate vectors (as strings).",
                },
                "test_points_str": {
                    "type": "array",
                    "items": {"type": "array", "items": {"type": "string"}},
                    "description": "Optional independent out-of-sample high-precision coordinate vectors.",
                },
                "max_degree": {"type": "integer", "default": 2},
                "homogeneous": {"type": "boolean", "default": True},
                "var_names": {"type": "array", "items": {"type": "string"}},
                "zero_tol_exp": {"type": "integer", "default": -35},
            },
            "required": ["train_points_str"],
        },
    },
    {
        "name": "glove_derive_infinite_hodge_rules",
        "description": (
            "Mine Shioda Fermat Hodge character tables B_m^n, extract pure-semigroup indecomposable "
            "generators up to Shioda's 2(phi(m)-1) bound, and synthesize universal all-m infinite "
            "parametric character rules."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "degrees": {
                    "type": "array",
                    "items": {"type": "integer"},
                    "default": [3, 4, 5, 6, 8, 9, 10],
                },
                "max_dim_n": {"type": "integer", "default": 4},
            },
        },
    },
    {
        "name": "glove_dual_k3_indep_backprop",
        "description": (
            "Run RTX 5070 CUDA Dual-Surface Algebraically Independent Backpropagation on S1 x S2 "
            "using the existing argon10 SpikingCascadeInterruptionAndDeltaCodebook + argon_neural_checkpoint.pt, "
            "with sharp 8/8 pole pruning, set-theoretic atlas ops, and 50-digit SVD gap."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "p1_int": {"type": "array", "items": {"type": "integer"}, "default": [19, -27, 11, -5]},
                "p2_int": {"type": "array", "items": {"type": "integer"}, "default": [19, -27, 11, 9]},
                "denom_D": {"type": "integer", "default": 16},
                "n_experts": {"type": "integer", "default": 16},
                "mode": {"type": "string", "enum": ["independent", "intersection"], "default": "independent"},
                "steps": {"type": "integer", "default": 320},
            },
        },
    },
    {
        "name": "glove_lean_cert_feedback_loop",
        "description": (
            "Closed-loop Lean 4 cert-generation & feedback compiler (GLOVE v1.2). "
            "Drains uncertified sporadic Fermat orbits and vortical polynomials from "
            "glove_infinite_stream.jsonl (mode='drain_stream'), certifies custom targets "
            "(mode='certify_custom'), or reports registry totals (mode='status'), compiling "
            "zero-sorry / zero-native_decide Lean 4 batches into auto_certs/ and updating "
            "glove_certified_registry.json for live daemon hot-reload."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "mode": {
                    "type": "string",
                    "enum": ["auto_frontier", "drain_stream", "certify_custom", "status"],
                    "default": "auto_frontier",
                },
                "max_orbits": {"type": "integer", "default": 12},
                "max_vortices": {"type": "integer", "default": 4},
                "orbits": {
                    "type": "array",
                    "items": {"type": "array", "items": {"type": "integer"}},
                    "description": "Custom [m, a, b, c, d] sporadic Hodge quads (mode='certify_custom').",
                },
                "vortex_polys": {
                    "type": "array",
                    "items": {"type": "array", "items": {"type": "string"}},
                    "description": "Custom rational coefficient lists ['c0','c1',...] (mode='certify_custom').",
                },
                "auto_escalate_vortex": {"type": "boolean", "default": True},
                "register_in_registry": {"type": "boolean", "default": True},
            },
        },
    },
    {
        "name": "glove_taylor_transcendence_graft_reconstruct",
        "description": (
            "GLOVE v1.4 Taylor + Transcendence-Graft Reconstructor. "
            "In mode='graft_strip', reconstructs P(x, y_obs, g_trans) = 0 from local Taylor series "
            "and strips the transcendence graft. In mode='picard_fuchs_dfinite', recovers exact "
            "global Picard-Fuchs ODEs L(u, theta) = 0 and exact singular discriminants Delta(u) "
            "from pure Taylor coefficients of transcendental Non-Kummer K3 periods."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "mode": {"type": "string", "enum": ["picard_fuchs_dfinite", "graft_strip"], "default": "picard_fuchs_dfinite"},
                "taylor_coeffs": {"type": "array", "items": {"type": "string"}},
                "graft_coeffs": {"type": "array", "items": {"type": "string"}},
                "max_order": {"type": "integer", "default": 4},
                "max_deg_u": {"type": "integer", "default": 4},
                "deg_x": {"type": "integer", "default": 1},
                "deg_yg": {"type": "integer", "default": 2},
            },
        },
    },
    {
        "name": "glove_verify_lean4_theorem",
        "description": (
            "Compile a self-contained Lean 4 + Mathlib4 snippet against /home/pat/workspace/math "
            "and verify exit code 0 with zero sorryAx and zero native_decide."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "lean_code": {
                    "type": "string",
                    "description": "Complete Lean 4 source code (e.g. starting with `import Mathlib`).",
                }
            },
            "required": ["lean_code"],
        },
    },
    {
        "name": "glove_taylor_to_algebraic_poly",
        "description": (
            "Reconstruct an exact global integer algebraic polynomial P(x, y) = 0 purely from local "
            "truncated high-precision Taylor polynomial coefficients T_N(x) via 65-digit Hermite-Pade "
            "SVD + PSLQ + out-of-order tail verification (separating < 10^-40 algebraic curves/cycles "
            "from transcendental series), OR recover P'(x) from exp(P(x)), tanh(P(x)), sin(P(x)) via "
            "differential-algebraic Riccati / log-derivative Taylor collapse."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "y_taylor_str": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "High-precision decimal Taylor coefficients [c_0, c_1, ..., c_N] of y(x).",
                },
                "x_taylor_str": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Optional Taylor coefficients of x(s) for parametric branches (x(s), y(s)).",
                },
                "deg_x": {"type": "integer", "default": 2},
                "deg_y": {"type": "integer", "default": 2},
                "n_fit": {"type": "integer"},
                "mode": {
                    "type": "string",
                    "enum": ["algebraic_hermite_pade", "diff_exp", "diff_tanh", "diff_sin"],
                    "default": "algebraic_hermite_pade",
                },
                "verify_in_lean": {"type": "boolean", "default": False},
            },
            "required": ["y_taylor_str"],
        },
    },
    {
        "name": "glove_three_q_argon_probe",
        "description": (
            "Run the uploaded 3-Q Pythagorean/LLL experiment on three decimal-string inputs and "
            "feed its report as context to an Argon10 forward pass. LLL matches are heuristic only; "
            "neither output certifies algebraicity, transcendence, algebraic independence, or Hodge."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "x_values": {
                    "type": "array",
                    "items": {"type": "string"},
                    "minItems": 3,
                    "maxItems": 3,
                    "description": "Three finite decimal strings [X1, X2, X3].",
                },
                "max_degree": {
                    "type": "integer",
                    "minimum": 1,
                    "maximum": 3,
                    "default": 2,
                    "description": "Maximum total degree for the heuristic monomial relation search.",
                },
                "query_text": {
                    "type": "string",
                    "default": "Summarize the supplied numerical relation-probe report without claiming a proof.",
                },
                "spiking_mode": {
                    "type": "string",
                    "enum": ["proper_spiking", "continuous"],
                    "default": "proper_spiking",
                },
                "n_graph_nodes": {"type": "integer", "default": 10},
            },
            "required": ["x_values"],
        },
    },
    {
        "name": "glove_argon10_manifold_forward",
        "description": (
            "Run a full offline forward pass through the standalone Argon10ManifoldNetwork "
            "(all 18 canonical submodules, 6D Clifford Hexeract Q_6, 4-PDE Graph Zoo, "
            "detached Fourier/Mellin hyperzoom, and proper {0,1} LIF-Siegert soma) with "
            "optional 199/199 legacy checkpoint hydration."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "query_text": {"type": "string", "description": "Offline query string to encode."},
                "context_texts": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Context window strings.",
                },
                "spiking_mode": {
                    "type": "string",
                    "enum": ["proper_spiking", "continuous"],
                    "default": "proper_spiking",
                },
                "n_graph_nodes": {"type": "integer", "default": 10},
            },
            "required": ["query_text"],
        },
    },
]


def dispatch_tool(name: str, args: Dict[str, Any]) -> Dict[str, Any]:
    if name == "glove_three_q_argon_probe":
        probe_report = tqp.run_three_q_probe(
            x_values=args["x_values"],
            max_degree=int(args.get("max_degree", 2)),
        )
        neural_report = ge.argon10_manifold_forward(
            query_text=str(args.get(
                "query_text",
                "Summarize the supplied numerical relation-probe report without claiming a proof.",
            )),
            context_texts=[
                "Numerical 3-Q report; relation candidates are not mathematical certificates.",
                json.dumps(probe_report, sort_keys=True),
            ],
            spiking_mode=str(args.get("spiking_mode", "proper_spiking")),
            n_graph_nodes=int(args.get("n_graph_nodes", 10)),
        )
        return {
            "arithmetic_probe": probe_report,
            "argon10_context_pass": neural_report,
            "integration_scope": (
                "The probe report is passed as text context to Argon10. The neural forward-pass "
                "metrics do not validate or certify any arithmetic or Hodge claim."
            ),
        }
    if name == "glove_exact_polynomial_matrix":
        return ea.exact_polynomial_matrix(
            points=args["points"],
            degree=args["degree"],
            homogeneous=args.get("homogeneous", True),
            variable_names=args.get("variable_names"),
            include_matrix=args.get("include_matrix", True),
        )
    if name == "glove_diagonal_lattice_certificate":
        return ea.diagonal_lattice_certificate(degree=args["degree"])
    if name == "glove_siegert_moe_lockin":
        return ge.siegert_moe_lockin(
            true_p_int=args.get("true_p_int", [19, -27, 11, -5]),
            denom_D=int(args.get("denom_D", 16)),
            n_experts=int(args.get("n_experts", 16)),
            poisoned_fraction=float(args.get("poisoned_fraction", 0.5)),
            irreducible_floor=float(args.get("irreducible_floor", 0.0)),
            steps=int(args.get("steps", 420)),
            spiking_mode=str(args.get("spiking_mode", "proper_spiking")),
        )
    if name == "glove_harvest_lean_vortex_cert":
        return ge.harvest_lean_polynomial_banach_cert(
            poly_coeffs_q=args.get("poly_coeffs_q", ["3", "-5", "6", "-2", "1"]),
            seed_re=float(args.get("seed_re", 0.5)),
            seed_im=float(args.get("seed_im", 1.65)),
            dyadic_denom=int(args.get("dyadic_denom", 512)),
            radius_inv=int(args.get("radius_inv", 512)),
            verify_in_lean=bool(args.get("verify_in_lean", False)),
        )
    if name == "glove_extract_algebraic_relations":
        return ge.extract_algebraic_relations(
            train_points_str=args["train_points_str"],
            test_points_str=args.get("test_points_str"),
            max_degree=int(args.get("max_degree", 2)),
            homogeneous=bool(args.get("homogeneous", True)),
            var_names=args.get("var_names"),
            zero_tol_exp=int(args.get("zero_tol_exp", -35)),
        )
    if name == "glove_derive_infinite_hodge_rules":
        return ge.derive_infinite_shioda_rules(
            degrees=args.get("degrees", [3, 4, 5, 6, 8, 9, 10]),
            max_dim_n=int(args.get("max_dim_n", 4)),
        )
    if name == "glove_dual_k3_indep_backprop":
        return ge.dual_k3_indep_backprop(
            p1_int=args.get("p1_int", [19, -27, 11, -5]),
            p2_int=args.get("p2_int", [19, -27, 11, 9]),
            denom_D=int(args.get("denom_D", 16)),
            n_experts=int(args.get("n_experts", 16)),
            mode=str(args.get("mode", "independent")),
            steps=int(args.get("steps", 320)),
        )
    if name == "glove_lean_cert_feedback_loop":
        return ge.lean_cert_feedback_loop(
            mode=str(args.get("mode", "drain_stream")),
            max_orbits=int(args.get("max_orbits", 12)),
            max_vortices=int(args.get("max_vortices", 4)),
            orbits=args.get("orbits"),
            vortex_polys=args.get("vortex_polys"),
            auto_escalate_vortex=bool(args.get("auto_escalate_vortex", True)),
            register_in_registry=bool(args.get("register_in_registry", True)),
        )
    if name == "glove_taylor_transcendence_graft_reconstruct":
        return ge.taylor_transcendence_graft_reconstruct(
            mode=str(args.get("mode", "picard_fuchs_dfinite")),
            taylor_coeffs=args.get("taylor_coeffs"),
            graft_coeffs=args.get("graft_coeffs"),
            max_order=int(args.get("max_order", 4)),
            max_deg_u=int(args.get("max_deg_u", 4)),
            deg_x=int(args.get("deg_x", 1)),
            deg_yg=int(args.get("deg_yg", 2)),
        )
    if name == "glove_verify_lean4_theorem":
        return ge.verify_lean4_snippet(lean_code=args["lean_code"])
    if name == "glove_taylor_to_algebraic_poly":
        return ge.taylor_to_algebraic_poly(
            y_taylor_str=args["y_taylor_str"],
            x_taylor_str=args.get("x_taylor_str"),
            deg_x=int(args.get("deg_x", 2)),
            deg_y=int(args.get("deg_y", 2)),
            n_fit=args.get("n_fit"),
            mode=str(args.get("mode", "algebraic_hermite_pade")),
            verify_in_lean=bool(args.get("verify_in_lean", False)),
        )
    if name == "glove_argon10_manifold_forward":
        return ge.argon10_manifold_forward(
            query_text=args["query_text"],
            context_texts=args.get("context_texts"),
            spiking_mode=str(args.get("spiking_mode", "proper_spiking")),
            n_graph_nodes=int(args.get("n_graph_nodes", 10)),
        )
    raise ValueError(f"Unknown GLOVE MCP tool: {name}")


def handle_jsonrpc_message(msg: Dict[str, Any]) -> Optional[Dict[str, Any]]:
    method = msg.get("method", "")
    req_id = msg.get("id", None)
    params = msg.get("params") or {}

    # Notifications carry no id and expect no response
    if req_id is None:
        return None

    try:
        if method == "initialize":
            client_proto = params.get("protocolVersion", "2024-11-05")
            res = {
                "protocolVersion": client_proto,
                "capabilities": {
                    "tools": {"listChanged": False},
                    "resources": {"listChanged": False},
                },
                "serverInfo": {
                    "name": "glove",
                    "version": "1.4.0",
                },
            }
        elif method == "ping":
            res = {}
        elif method == "tools/list":
            res = {"tools": TOOLS_MANIFEST}
        elif method == "tools/call":
            t_name = params.get("name", "")
            t_args = params.get("arguments") or {}
            try:
                out = dispatch_tool(t_name, t_args)
                res = {
                    "content": [{"type": "text", "text": json.dumps(out, indent=2)}],
                    "isError": False,
                }
            except Exception as tool_exc:
                res = {
                    "content": [
                        {
                            "type": "text",
                            "text": f"Tool execution error ({t_name}): {tool_exc}\n{traceback.format_exc()}",
                        }
                    ],
                    "isError": True,
                }
        elif method == "resources/list":
            res = {
                "resources": [
                    {
                        "uri": "glove://status/overview",
                        "name": "GLOVE Engine Architecture & Capabilities",
                        "mimeType": "application/json",
                    }
                ]
            }
        elif method == "resources/read":
            uri = params.get("uri", "")
            payload = {
                "uri": uri,
                "engine": "GLOVE v1.2.0",
                "math_workspace": str(ge.MATH_WS),
                "neural_workspace": str(ge.NEURAL_WS),
                "argon_checkpoint_present": ge.ARGON_CKPT.exists(),
                "lake_present": ge.LAKE_BIN.exists(),
                "tools": [t["name"] for t in TOOLS_MANIFEST],
            }
            res = {
                "contents": [
                    {
                        "uri": uri,
                        "mimeType": "application/json",
                        "text": json.dumps(payload, indent=2),
                    }
                ]
            }
        else:
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "error": {"code": -32601, "message": f"Method not found: {method}"},
            }
        return {"jsonrpc": "2.0", "id": req_id, "result": res}
    except Exception as exc:
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {"code": -32603, "message": str(exc)},
        }


def serve_stdio() -> None:
    """Main MCP stdio event loop supporting both newline-delimited JSON-RPC and Content-Length framing."""
    while True:
        line = sys.stdin.buffer.readline()
        if not line:
            break
        stripped = line.strip()
        if not stripped:
            continue
        use_framing = False
        if stripped.lower().startswith(b"content-length:"):
            use_framing = True
            length = int(stripped.split(b":", 1)[1].strip())
            # Consume remaining headers up to blank line
            while True:
                hline = sys.stdin.buffer.readline()
                if not hline or hline in (b"\r\n", b"\n"):
                    break
            body = sys.stdin.buffer.read(length)
            msg = json.loads(body.decode("utf-8"))
        else:
            msg = json.loads(stripped.decode("utf-8"))

        resp = handle_jsonrpc_message(msg)
        if resp is not None:
            raw = json.dumps(resp).encode("utf-8")
            if use_framing:
                sys.stdout.buffer.write(f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii") + raw)
            else:
                sys.stdout.buffer.write(raw + b"\n")
            sys.stdout.buffer.flush()


def run_protocol_self_test() -> Dict[str, Any]:
    """End-to-end JSON-RPC 2.0 MCP protocol self-test across all 5 GLOVE tools, saving
    `glove_discovery_report.json`."""
    import mpmath as mp
    mp.mp.dps = 65

    # 1. Initialize & tools/list
    init_resp = handle_jsonrpc_message(
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-03-26"}}
    )
    list_resp = handle_jsonrpc_message({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})

    # 2. Tool 1: Siegert-MoE exact lock-in (Task A) + Knowability-Wall detection (Task B)
    moe_lock_resp = handle_jsonrpc_message(
        {
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "glove_siegert_moe_lockin",
                "arguments": {"true_p_int": [19, -27, 11, -5], "denom_D": 16, "poisoned_fraction": 0.5},
            },
        }
    )
    moe_wall_resp = handle_jsonrpc_message(
        {
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "glove_siegert_moe_lockin",
                "arguments": {"true_p_int": [19, -27, 11, -5], "denom_D": 16, "irreducible_floor": 0.12},
            },
        }
    )

    # 3. Tool 2: Auto-harvest Banach contraction certificate for critical-line quartic Q4(s) = s^4 - 2s^3 + 6s^2 - 5s + 3
    cert_resp = handle_jsonrpc_message(
        {
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "glove_harvest_lean_vortex_cert",
                "arguments": {
                    "poly_coeffs_q": ["3", "-5", "6", "-2", "1"],
                    "seed_re": 0.5,
                    "seed_im": 1.65,
                    "verify_in_lean": True,
                },
            },
        }
    )

    # 4. Tool 3: 50-digit algebra extraction on unmarked Humbert H5 Miracle correspondence H_phi(V1, V2; p=3, q=5) = 0!
    # For (p=3, q=5): H_phi = 3*(V1 - 2)^2*V2^2 - 4*(3*V1^2 - 14*V1 + 6)*V2 + 12*V1*(V1 - 2) = 0
    # Wait: test on a 50-digit rational/algebraic curve: Poncelet difference quartic invariants (d0, d1, d3, d4)
    # satisfying d1^2 * d4 - d3^2 * d0 = 0 on V_3!
    tr_pts = []
    te_pts = []
    for idx in range(30):
        kv = mp.mpf(2) + mp.mpf(idx + 1) / mp.mpf(7)
        c_diff = mp.mpf(3) + mp.mpf((idx * 5) % 13) / mp.mpf(11)
        p_a = [kv**2 - 1, 2 * kv, mp.mpf(1)]
        p_b = [(kv**2 - 5) ** 2, 2 * kv * (kv**2 - 5), kv**2 - 1]
        d_c = [mp.mpf(0)] * 5
        for i in range(3):
            for j in range(3):
                d_c[i + j] += c_diff * p_a[i] * p_b[j]
        row_s = [mp.nstr(d_c[0], 58), mp.nstr(d_c[1], 58), mp.nstr(d_c[3], 58), mp.nstr(d_c[4], 58)]
        if idx < 24:
            tr_pts.append(row_s)
        else:
            te_pts.append(row_s)

    alg_resp = handle_jsonrpc_message(
        {
            "jsonrpc": "2.0",
            "id": 6,
            "method": "tools/call",
            "params": {
                "name": "glove_extract_algebraic_relations",
                "arguments": {
                    "train_points_str": tr_pts,
                    "test_points_str": te_pts,
                    "max_degree": 3,
                    "homogeneous": True,
                    "var_names": ["d0", "d1", "d3", "d4"],
                },
            },
        }
    )

    # 5. Tool 4: Derive infinite Shioda rules
    inf_resp = handle_jsonrpc_message(
        {
            "jsonrpc": "2.0",
            "id": 7,
            "method": "tools/call",
            "params": {
                "name": "glove_derive_infinite_hodge_rules",
                "arguments": {"degrees": [3, 4, 5, 6, 8, 9, 10], "max_dim_n": 4},
            },
        }
    )

    report = {
        "mcp_initialize": init_resp["result"],
        "n_tools_registered": len(list_resp["result"]["tools"]),
        "registered_tools": [t["name"] for t in list_resp["result"]["tools"]],
        "discovery_1_siegert_moe_lockin": json.loads(moe_lock_resp["result"]["content"][0]["text"]),
        "discovery_2_knowability_wall": json.loads(moe_wall_resp["result"]["content"][0]["text"]),
        "discovery_3_auto_lean_banach_cert": json.loads(cert_resp["result"]["content"][0]["text"]),
        "discovery_4_50digit_algebra_extractor": json.loads(alg_resp["result"]["content"][0]["text"]),
        "discovery_5_infinite_shioda_rules": json.loads(inf_resp["result"]["content"][0]["text"]),
    }
    out_path = THIS_DIR / "glove_discovery_report.json"
    out_path.write_text(json.dumps(report, indent=2))
    print(f"[OK] GLOVE MCP protocol self-test succeeded! Saved {out_path}")
    print("  Tools registered:", report["registered_tools"])
    print("  [Tool 1] Siegert-MoE exact lock-in:", report["discovery_1_siegert_moe_lockin"]["certified_integer_lockin"],
          report["discovery_1_siegert_moe_lockin"]["recovered_integers"],
          "| Knowability wall detected:", report["discovery_2_knowability_wall"]["knowability_wall_detected"])
    print("  [Tool 2] Auto-Lean Banach cert K_upper:", report["discovery_3_auto_lean_banach_cert"]["K_upper_rational"],
          "| Lean kernel verified:", report["discovery_3_auto_lean_banach_cert"]["lean_kernel_verified"])
    print("  [Tool 3] 50-digit algebra relations recovered:",
          [r["polynomial"] for r in report["discovery_4_50digit_algebra_extractor"]["recovered_relations"]])
    print("  [Tool 4] Derived infinite Shioda rules:",
          [r["rule_id"] for r in report["discovery_5_infinite_shioda_rules"]["derived_infinite_parametric_rules"]])
    return report


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        run_protocol_self_test()
    else:
        serve_stdio()
