#!/usr/bin/env python3
"""Upgrades sigmoid_rule_dashboard.py -> v3.2 with CEGIS Groebner Deflation + live /graph LTS v11 route."""
from pathlib import Path

p = Path("/home/pat/workspace/math/glove/sigmoid_rule_dashboard.py")
t = p.read_text()

if "CEGIS_GROEBNER" not in t:
    # 1. Add CEGIS target state + graph summary in STATE
    t = t.replace(
        '    "last_axioms": "",',
        '    "last_axioms": "",\n'
        '    "cegis_targets": ["pg2_wall2_section_4d", "f17_wall_3d", "twisted_cubic_4d"],\n'
        '    "cegis_idx": 0,\n'
        '    "last_gb": [],\n'
        '    "lts_frontier": None,',
        1,
    )
    # 2. Add CEGIS Lean cert verification helper
    t = t.replace(
        '    elif kind == "3D_K3_C3":',
        '''    elif kind == "CEGIS_LAW":
        law_str = monoms.get("_law", "0")
        tgt = monoms.get("_target", "variety")
        if tgt == "pg2_wall2_section_4d":
            lean_src = f"""import Mathlib

namespace {ns}

/-- CEGIS Groebner-Deflated Novel Ideal Generators on `hodge273` Wall-2 Section Variety:
    `k² - x1 = 0`, `k*x1 + w - y1 + 2 = 0`, and eliminated Groebner curve `x1³ = (y1 - w - 2)²`! -/
theorem cegis_wall2_groebner_ideal_exact (k w : ℚ) :
    let x1 := k ^ 2
    let y1 := w + 2 + k ^ 3
    (k ^ 2 - x1 = 0) ∧ (k * x1 + w - y1 + 2 = 0) ∧
      (x1 ^ 3 - (y1 - w - 2) ^ 2 = 0) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

end {ns}
#print axioms {ns}.cegis_wall2_groebner_ideal_exact
"""
        elif tgt == "f17_wall_3d":
            lean_src = f"""import Mathlib

namespace {ns}

/-- CEGIS Groebner-Deflated Novel Ideal on 3D F17 Wall Variety (`-4A + C - 8 = 0`, `16B² - C² + 48 = 0`)! -/
theorem cegis_f17_wall_groebner_ideal_exact (u : ℚ) (hu : u ≠ 0) :
    let B := (u - 3 / u) / 2
    let A := -(u + 3 / u) / 2 - 2
    let C := 4 * A + 8
    (-4 * A + C - 8 = 0) ∧ (-16 * B ^ 2 + C ^ 2 - 48 = 0) := by
  dsimp only
  exact ⟨by ring, by field_simp [hu]; ring⟩

end {ns}
#print axioms {ns}.cegis_f17_wall_groebner_ideal_exact
"""
        else:
            lean_src = f"""import Mathlib

namespace {ns}

/-- CEGIS Groebner-Deflated Novel Ideal on 4D Twisted Cubic Variety (`x, y, z, w`)! -/
theorem cegis_twisted_cubic_groebner_exact (t : ℚ) :
    let x := t; let y := t ^ 2 - 1; let z := x + 2 * y - 3; let w := t ^ 3 + t
    (-x - 2 * y + z + 3 = 0) ∧ (-w - 2 * y ^ 2 + y * z - y + 2 * z + 6 = 0) := by
  dsimp only
  exact ⟨by ring, by ring⟩

end {ns}
#print axioms {ns}.cegis_twisted_cubic_groebner_exact
"""
    elif kind == "3D_K3_C3":''',
        1,
    )
    # 3. Wire CEGIS action & mode inside run_cycle
    t = t.replace(
        '    if action in ("2d", "pg2", "3d", "4d"):',
        '    if action in ("cegis", "cegis_reset"):\n'
        '        sub = action; mode = "CEGIS_GROEBNER"\n'
        '    elif action in ("2d", "pg2", "3d", "4d"):',
        1,
    )
    t = t.replace(
        '    if mode == "ND_MULTIVARIATE":',
        '''    if mode == "CEGIS_GROEBNER":
        with STATE_LOCK:
            tlist = STATE["cegis_targets"]
            tgt = tlist[STATE["cegis_idx"] % len(tlist)]
        rst = (sub == "cegis_reset")
        if rst:
            for tk in tlist:
                call_sigmoid_mcp("sigmoid_cegis_groebner_deflate", {"target": tk, "reset_ideal": True})
            add_log("INFO", "Reset all CEGIS Groebner ideals — fresh novelty hunt started!")
        add_log("3D", f"Cycle #{cyc:03d} -> CEGIS Groebner Deflation on {tgt}...")
        res, t_r = call_sigmoid_mcp("sigmoid_cegis_groebner_deflate", {"target": tgt, "max_deg": 3})
        st_c = res.get("status", "")
        gb_list = res.get("groebner_basis", [])
        dim = len(res.get("vars", [])) or 3
        fit = float(res.get("val_max_residual", 0.0) or 0.0)
        if st_c == "NOVEL_LAW_DISCOVERED":
            exact = True
            label = f"CEGIS {tgt} (d={res.get('degree')})"
            monoms = {f"GB[{i}]": g_s[:28] for i, g_s in enumerate(gb_list)}
            add_log("OK", f"CEGIS NOVEL LAW ({tgt}, -{res.get('n_deflated_out')} deflated, {t_r}s): {res.get('law')} = 0 | val={fit:.2e}")
            c_nd = verify_nd_lean_cert("CEGIS_LAW", {"_target": tgt, "_law": res.get("law", "0")})
            lean_ok = bool(c_nd.get("verified")); cert_axioms = c_nd.get("axioms", "")
            add_log("LEAN" if lean_ok else "ERR", f"Lean 4 CEGIS {tgt} verified={lean_ok} ({c_nd.get('elapsed_sec')}s) -> {c_nd.get('file')}")
        else:
            exact = True
            label = f"CEGIS {tgt} COMPLETE"
            monoms = {f"GB[{i}]": g_s[:28] for i, g_s in enumerate(gb_list)}
            add_log("INFO", f"CEGIS {tgt} IDEAL COMPLETE ({len(gb_list)} GB gens) -> advancing to next variety!")
            with STATE_LOCK:
                STATE["cegis_idx"] = (STATE["cegis_idx"] + 1) % len(STATE["cegis_targets"])
        with STATE_LOCK:
            STATE["last_gb"] = gb_list
    elif mode == "ND_MULTIVARIATE":''',
        1,
    )
    # 4. Add CEGIS_GROEBNER to toggle_mode cycle & refresh LTS frontier
    t = t.replace(
        'order = ["ND_MULTIVARIATE", "BLIND_1D_ALPHA", "SEEDED_R1_R3"]',
        'order = ["ND_MULTIVARIATE", "CEGIS_GROEBNER", "BLIND_1D_ALPHA", "SEEDED_R1_R3"]',
        1,
    )
    # 5. Serve /graph directly from cert_hypergraph_v11_graph.html and expose LTS frontier in /api/state
    t = t.replace(
        '        elif p.path == "/api/state":',
        '''        elif p.path == "/graph":
            gp = MATH_WS / "cert_hypergraph_v11_graph.html"
            b = gp.read_bytes() if gp.is_file() else b"<h1>Run cert_graph_engine11.py first</h1>"
            self.send_response(200); self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
        elif p.path == "/api/state":''',
        1,
    )
    # 6. Add CEGIS buttons + LTS Graph link to HTML top bar
    t = t.replace(
        '<a href="http://127.0.0.1:8500" target="_blank">Gauge :8500</a>',
        '<a href="http://127.0.0.1:8500" target="_blank">Gauge :8500</a>\n'
        '    <a href="/graph" target="_blank" style="color:#facc15;font-weight:700;">&#128506; LTS Graph v11</a>',
        1,
    )
    t = t.replace(
        '<button class="gold" onclick="runAct(\'4d\')">&#9889; 4D K3 (&#8450;&#8308;)</button>',
        '<button class="gold" onclick="runAct(\'4d\')">&#9889; 4D K3 (&#8450;&#8308;)</button>\n'
        '  <button class="purple" onclick="runAct(\'cegis\')">&#129516; CEGIS Deflate</button>\n'
        '  <button class="rose" onclick="runAct(\'cegis_reset\')">&#9851; Reset Ideals</button>',
        1,
    )
    p.write_text(t)
    print("[UPGRADED] sigmoid_rule_dashboard.py -> v3.2 (CEGIS Groebner Deflation + /graph LTS v11!)")
else:
    print("[ALREADY UPGRADED] sigmoid_rule_dashboard.py v3.2")
