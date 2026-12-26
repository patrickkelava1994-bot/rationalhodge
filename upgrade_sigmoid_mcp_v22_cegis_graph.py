#!/usr/bin/env python3
"""
upgrade_sigmoid_mcp_v22_cegis_graph.py
======================================
Upgrades `sigmoid_rule_mcp_server.py` -> v2.2.0 with:
  - Tool 8: `sigmoid_cegis_groebner_deflate` (persistent Groebner standard-monomial deflation + CEGIS)
  - Tool 9: `graph_next_frontier`            (LTS v11 dependency & dead-end router)
Then runs a live JSON-RPC 2.0 test across both new tools!
"""
import json
import subprocess
from pathlib import Path

SRV = Path("/home/pat/workspace/math/glove/sigmoid_rule_mcp_server.py")
txt = SRV.read_text()

v22_code = '''

# ==============================================================================
# TOOL 8: CEGIS + GROEBNER STANDARD-MONOMIAL QUOTIENT DEFLATION ENGINE
# TOOL 9: LTS v11 DEPENDENCY, REDUCTION & DEAD-END GRAPH ROUTER
# ==============================================================================

CEGIS_REG_PATH = MATH_WS / "cegis_ideal_registry.json"
GRAPH_V11_PATH = MATH_WS / "cert_hypergraph_v11_report.json"


def _load_cegis_registry() -> Dict[str, Any]:
    if CEGIS_REG_PATH.is_file():
        try:
            return json.loads(CEGIS_REG_PATH.read_text(encoding="utf-8"))
        except Exception:
            pass
    return {"targets": {}}


def _save_cegis_registry(reg: Dict[str, Any]):
    CEGIS_REG_PATH.write_text(json.dumps(reg, indent=2), encoding="utf-8")


def cegis_groebner_deflate_step(
    target: str = "pg2_wall2_section_4d",
    var_names: Optional[List[str]] = None,
    max_deg: int = 3,
    reset_ideal: bool = False,
    external_X_train: Optional[List[List[List[float]]]] = None,
    external_X_val: Optional[List[List[List[float]]]] = None,
    max_den: int = 500,
) -> Dict[str, Any]:
    """Run ONE closed-loop CEGIS + Groebner standard-monomial quotient deflation step.
    Persists discovered laws per target in `cegis_ideal_registry.json` so every call
    hunts a genuinely NEW relation orthogonal to the reduced Groebner basis of known laws."""
    import itertools as _it
    import sympy as _sp

    t0 = time.time()
    reg = _load_cegis_registry()
    if reset_ideal or target not in reg["targets"]:
        reg["targets"][target] = {"known_laws": [], "groebner_basis": [], "steps": 0}

    rng = np.random.default_rng(274 + int(reg["targets"][target]["steps"]))
    if external_X_train is not None and external_X_val is not None:
        X_tr = np.array([[complex(c[0], c[1]) for c in row] for row in external_X_train], dtype=np.complex128)
        X_va = np.array([[complex(c[0], c[1]) for c in row] for row in external_X_val], dtype=np.complex128)
        vnames = var_names or [f"x{i}" for i in range(X_tr.shape[1])]
    elif target == "f17_wall_3d":
        vnames = ["A", "B", "C"]
        def _gen(zs):
            u = split_sigmoid_np(zs)[0]
            B = 0.5 * (u - 3.0 / u)
            A = -0.5 * (u + 3.0 / u) - 2.0
            C = 4.0 * A + 8.0
            return np.column_stack([A, B, C])
        X_tr = _gen(rng.uniform(-2.0, 2.0, 48) + 0.75j)
        X_va = _gen(rng.uniform(-2.0, 2.0, 24) + 0.90j)
    elif target == "twisted_cubic_4d":
        vnames = ["x", "y", "z", "w"]
        def _gen(zs):
            t = split_sigmoid_np(zs)[0]
            x = t; y = t**2 - 1.0; z = x + 2.0 * y - 3.0; w = t**3 + t
            return np.column_stack([x, y, z, w])
        X_tr = _gen(rng.uniform(-1.8, 1.8, 60) + 0.75j)
        X_va = _gen(rng.uniform(-1.8, 1.8, 25) + 0.92j)
    else:
        target = "pg2_wall2_section_4d"
        vnames = ["k", "w", "x1", "y1"]
        def _gen2(z1, z2):
            kv = split_sigmoid_np(z1)[0]
            wv = split_sigmoid_np(z2)[0]
            return np.column_stack([kv, wv, kv**2, wv + 2.0 + kv**3])
        X_tr = _gen2(rng.uniform(-1.8, 1.8, 60) + 0.75j, rng.uniform(-1.8, 1.8, 60) + 0.85j)
        X_va = _gen2(rng.uniform(-1.8, 1.8, 25) + 0.90j, rng.uniform(-1.8, 1.8, 25) + 0.95j)

    n_vars = len(vnames)
    syms = _sp.symbols(" ".join(vnames))
    if n_vars == 1:
        syms = (syms,)
    sym_map = {nm: s for nm, s in zip(vnames, syms)}

    known_strs = list(reg["targets"][target]["known_laws"])
    known_polys = [_sp.sympify(s, locals=sym_map) for s in known_strs]
    gb = _sp.groebner(known_polys, *syms, order="grevlex") if known_polys else None
    leading_monoms = [_sp.Poly(g, *syms).LM(order="grevlex") for g in gb] if gb is not None else []

    def _std_monoms(deg: int):
        out = []
        for d in range(deg + 1):
            for comb in _it.combinations_with_replacement(range(n_vars), d):
                e = [0] * n_vars
                for idx in comb:
                    e[idx] += 1
                et = tuple(e)
                if not any(all(et[j] >= lm[j] for j in range(n_vars)) for lm in leading_monoms):
                    out.append(et)
        return out

    def _eval_V(X_pts, exps):
        V = np.ones((X_pts.shape[0], len(exps)), dtype=np.complex128)
        for idx, e in enumerate(exps):
            col = np.ones(X_pts.shape[0], dtype=np.complex128)
            for j, pw in enumerate(e):
                if pw:
                    col = col * (X_pts[:, j] ** pw)
            V[:, idx] = col
        return V

    reg["targets"][target]["steps"] += 1
    for d in range(1, max_deg + 1):
        exps = _std_monoms(d)
        if len(exps) <= 1:
            continue
        V_tr = _eval_V(X_tr, exps)
        A_real = np.vstack([V_tr.real, V_tr.imag])
        cn = np.linalg.norm(A_real, axis=0)
        cn = np.where(cn < 1e-14, 1.0, cn)
        _, sv, Vt = np.linalg.svd(A_real / cn[None, :], full_matrices=False)
        rel_sv = float(sv[-1] / max(sv[0], 1e-15))
        if rel_sv > 1e-8:
            continue

        null_m = sv <= max(1e-8, 100.0 * sv[-1]) * sv[0]
        R = (Vt[null_m, :] / cn[None, :])[:, ::-1].copy()
        row = 0
        for col in range(R.shape[1]):
            if row >= R.shape[0]:
                break
            piv = row + int(np.argmax(np.abs(R[row:, col])))
            if abs(R[piv, col]) < 1e-8:
                continue
            R[[row, piv]] = R[[piv, row]]
            R[row] /= R[row, col]
            for r2 in range(R.shape[0]):
                if r2 != row and abs(R[r2, col]) > 1e-12:
                    R[r2] -= R[r2, col] * R[row]
            row += 1

        for ri in range(R.shape[0] - 1, -1, -1):
            vec = R[ri, ::-1]
            nz = np.abs(vec) > 1e-5 * np.max(np.abs(vec))
            if not np.any(nz):
                continue
            vn = vec / vec[np.where(nz)[0][-1]]
            frs = [Fraction(float(x)).limit_denominator(max_den) if abs(x) > 1e-5 else Fraction(0) for x in vn]
            lcm_d = 1
            for f in frs:
                lcm_d = _sp.ilcm(lcm_d, f.denominator)
            ints = [int(f * lcm_d) for f in frs]
            g_cd = 0
            for iv in ints:
                if iv:
                    g_cd = math.gcd(g_cd, abs(iv))
            if g_cd > 1:
                ints = [iv // g_cd for iv in ints]
            expr = _sp.Integer(0)
            for iv, e in zip(ints, exps):
                if iv:
                    term = _sp.Integer(iv)
                    for sym, pw in zip(syms, e):
                        if pw:
                            term *= sym ** pw
                    expr += term
            vres = float(np.max(np.abs(_eval_V(X_va, exps) @ np.array(ints, dtype=np.float64))))
            is_nov = (gb is None) or (_sp.expand(gb.reduce(expr)[1]) != 0)
            if vres < 1e-6 and is_nov:
                known_polys.append(_sp.expand(expr))
                gb_new = _sp.groebner(known_polys, *syms, order="grevlex")
                reg["targets"][target]["known_laws"] = [str(p) for p in known_polys]
                reg["targets"][target]["groebner_basis"] = [str(g_el) for g_el in gb_new]
                _save_cegis_registry(reg)
                return {
                    "status": "NOVEL_LAW_DISCOVERED",
                    "target": target,
                    "vars": vnames,
                    "law": str(expr),
                    "degree": d,
                    "n_standard_monoms": len(exps),
                    "n_deflated_out": math.comb(n_vars + d, d) - len(exps),
                    "min_rel_sv": rel_sv,
                    "val_max_residual": vres,
                    "known_laws": reg["targets"][target]["known_laws"],
                    "groebner_basis": reg["targets"][target]["groebner_basis"],
                    "elapsed_sec": round(time.time() - t0, 4),
                }

    _save_cegis_registry(reg)
    return {
        "status": "IDEAL_COMPLETE_UP_TO_MAX_DEG",
        "target": target,
        "vars": vnames,
        "max_deg": max_deg,
        "known_laws": reg["targets"][target]["known_laws"],
        "groebner_basis": reg["targets"][target]["groebner_basis"],
        "elapsed_sec": round(time.time() - t0, 4),
    }


def graph_next_frontier_query(refresh: bool = False, top_k: int = 4) -> Dict[str, Any]:
    """Query the LTS v11 dependency, reduction, and dead-end obstruction graph."""
    if refresh or not GRAPH_V11_PATH.is_file():
        eng11 = MATH_WS / "cert_graph_engine11.py"
        if eng11.is_file():
            subprocess.run(["python3", str(eng11)], cwd=str(MATH_WS), capture_output=True, text=True, timeout=60)
    if not GRAPH_V11_PATH.is_file():
        return {"error": "cert_hypergraph_v11_report.json not found; run cert_graph_engine11.py first"}
    rep = json.loads(GRAPH_V11_PATH.read_text(encoding="utf-8"))
    return {
        "version": rep.get("version"),
        "counts": rep.get("counts"),
        "next_frontier_ranked": rep.get("next_frontier_ranked", [])[:top_k],
        "certified_dead_ends": rep.get("certified_dead_ends", []),
        "html_graph_path": str(MATH_WS / "cert_hypergraph_v11_graph.html"),
    }
'''

v22_manifest = '''    {
        "name": "sigmoid_cegis_groebner_deflate",
        "description": (
            "Closed-loop CEGIS + Groebner standard-monomial quotient deflation engine: "
            "persists discovered polynomial ideals per target, deflates all redundant multiples, "
            "and extracts genuinely NOVEL algebraic laws validated out-of-sample."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "target": {"type": "string", "default": "pg2_wall2_section_4d"},
                "var_names": {"type": "array", "items": {"type": "string"}},
                "max_deg": {"type": "integer", "default": 3},
                "reset_ideal": {"type": "boolean", "default": False},
                "external_X_train": {"type": "array"},
                "external_X_val": {"type": "array"},
            },
        },
    },
    {
        "name": "graph_next_frontier",
        "description": (
            "Query the LTS-style v11 Hodge dependency, reduction, and dead-end obstruction graph "
            "across all hodge2..hodge273+ Lean 4 modules to prioritize highest-fan-out open targets."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "refresh": {"type": "boolean", "default": False},
                "top_k": {"type": "integer", "default": 4},
            },
        },
    },
'''

if "def cegis_groebner_deflate_step" not in txt:
    txt = txt.replace("TOOLS_MANIFEST = [", v22_code + "\n\nTOOLS_MANIFEST = [", 1)
    txt = txt.replace("]\n\n\ndef dispatch(", v22_manifest + "]\n\n\ndef dispatch(", 1)
    txt = txt.replace(
        '    raise ValueError(f"Unknown tool: {name}")',
        '    if name == "sigmoid_cegis_groebner_deflate":\n'
        '        return cegis_groebner_deflate_step(**{k: v for k, v in args.items() if k in (\n'
        '            "target", "var_names", "max_deg", "reset_ideal", "external_X_train", "external_X_val", "max_den")})\n'
        '    if name == "graph_next_frontier":\n'
        '        return graph_next_frontier_query(bool(args.get("refresh", False)), int(args.get("top_k", 4)))\n'
        '    raise ValueError(f"Unknown tool: {name}")',
        1,
    )
    txt = txt.replace('"version": "2.1.0"', '"version": "2.2.0"')
    SRV.write_text(txt)
    print("[UPGRADED] sigmoid_rule_mcp_server.py -> v2.2.0 (9 MCP Tools incl. CEGIS Deflation + LTS Graph!)")
else:
    print("[ALREADY UPGRADED] sigmoid_rule_mcp_server.py v2.2.0")

def call_rpc(name, args, rid):
    req = {"jsonrpc": "2.0", "id": rid, "method": "tools/call", "params": {"name": name, "arguments": args}}
    proc = subprocess.run(["python3", str(SRV)], input=json.dumps(req) + "\n", capture_output=True, text=True, timeout=180)
    assert proc.returncode == 0, proc.stderr
    return json.loads(json.loads(proc.stdout.strip().splitlines()[-1])["result"]["content"][0]["text"])

print("\n=== LIVE JSON-RPC 2.0 TEST OF TOOL 8 (CEGIS DEFLATION) & TOOL 9 (LTS GRAPH v11) ===")
s1 = call_rpc("sigmoid_cegis_groebner_deflate", {"target": "pg2_wall2_section_4d", "reset_ideal": True}, 2741)
s2 = call_rpc("sigmoid_cegis_groebner_deflate", {"target": "pg2_wall2_section_4d"}, 2742)
s3 = call_rpc("sigmoid_cegis_groebner_deflate", {"target": "pg2_wall2_section_4d"}, 2743)
print(f"  [CEGIS Step 1] {s1['status']} -> {s1.get('law')} (deflated={s1.get('n_deflated_out')}, val={s1.get('val_max_residual')})")
print(f"  [CEGIS Step 2] {s2['status']} -> {s2.get('law')} (deflated={s2.get('n_deflated_out')}, GB={s2.get('groebner_basis')})")
print(f"  [CEGIS Step 3] {s3['status']} (GB size={len(s3.get('groebner_basis', []))})")
g9 = call_rpc("graph_next_frontier", {"refresh": True, "top_k": 3}, 2744)
print(f"  [LTS GRAPH v11] modules={g9['counts']['hodge_modules_scanned']} | clean={g9['counts']['clean_modules']} | dead_ends={g9['counts']['certified_dead_ends']} | top_target={g9['next_frontier_ranked'][0]['id']}")
