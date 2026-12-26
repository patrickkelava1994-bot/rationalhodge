#!/usr/bin/env python3
"""
glove_mcp_dashboard.py (v1.3 — Continuous Unbounded Auto-Frontier + Live Animated Observatory)
=============================================================================================
Continuously invokes MCP Tool 7 (`glove_lean_cert_feedback_loop`, mode='auto_frontier') in
a background thread — certifying unbounded Fermat Fourfold B_m^4 6-tuples (m = 8, 10, 12..oo)
and unbounded vortical polynomials in Lean 4 — and streams live updates to http://127.0.0.1:8086!
"""
import argparse
import json
import subprocess
import threading
import time
from collections import Counter
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

MATH_WS = Path("/home/pat/workspace/math")
SRV_BIN = MATH_WS / "glove" / "glove_mcp_server.py"
if not SRV_BIN.exists():
    SRV_BIN = MATH_WS / "glove_mcp_server.py"

REGISTRY_FILE = MATH_WS / "glove_certified_registry.json"
STATUS_FILE = MATH_WS / "glove_infinite_live_status.json"
AUTO_DIR = MATH_WS / "auto_certs"

MCP_LOCK = threading.Lock()
AUTO_LOOP = {"running": True, "interval_sec": 2.0, "cycles": 0}
LAST_MCP_TRACE = {"request": None, "response": None, "elapsed_sec": 0.0, "ts": None}
REQ_COUNTER = {"id": 1000}


def call_mcp_tool(tool_name: str, arguments: dict) -> dict:
    with MCP_LOCK:
        REQ_COUNTER["id"] += 1
        rpc_req = {
            "jsonrpc": "2.0",
            "id": REQ_COUNTER["id"],
            "method": "tools/call",
            "params": {"name": tool_name, "arguments": arguments},
        }
        t0 = time.time()
        proc = subprocess.run(
            ["python3", str(SRV_BIN)],
            input=json.dumps(rpc_req) + "\n",
            capture_output=True, text=True, timeout=240,
        )
        elapsed = round(time.time() - t0, 3)
        if proc.returncode != 0:
            out = {"error": proc.stderr.strip() or f"exit {proc.returncode}"}
        else:
            lines = [ln for ln in proc.stdout.strip().splitlines() if ln.strip()]
            raw_resp = json.loads(lines[-1])
            if "result" in raw_resp and raw_resp["result"].get("content"):
                txt = raw_resp["result"]["content"][0]["text"]
                try: out = json.loads(txt)
                except Exception: out = {"raw_text": txt}
            else:
                out = raw_resp
        LAST_MCP_TRACE.update({"request": rpc_req, "response": out, "elapsed_sec": elapsed, "ts": time.strftime("%H:%M:%S")})
        return out


def auto_frontier_worker():
    """Continuously invokes MCP Tool 7 (mode='auto_frontier') whenever AUTO_LOOP['running'] is True."""
    while True:
        if AUTO_LOOP["running"]:
            try:
                res = call_mcp_tool("glove_lean_cert_feedback_loop", {
                    "mode": "auto_frontier", "max_orbits": 4, "max_vortices": 2,
                })
                AUTO_LOOP["cycles"] += 1
                tot = res.get("registry_totals", {})
                print(
                    f"[{time.strftime('%H:%M:%S')}][AUTO-MCP #{AUTO_LOOP['cycles']:03d}] "
                    f"verified={res.get('verified')} ({res.get('elapsed_sec')}s) | "
                    f"+{len(res.get('newly_certified_fourfolds', []))} B^4 hexes, +{len(res.get('newly_certified_vortices', []))} vortices | "
                    f"totals: B2={tot.get('certified_orbits')} B4={tot.get('certified_fourfolds')} V={tot.get('certified_vortices')} "
                    f"cursor={tot.get('frontier_cursor')}",
                    flush=True,
                )
            except Exception as exc:
                print(f"[AUTO-MCP][WARN] {exc}", flush=True)
        time.sleep(AUTO_LOOP["interval_sec"])


def read_json_safe(path: Path, default):
    if path.exists():
        try: return json.loads(path.read_text())
        except Exception: pass
    return default


def build_state_payload() -> dict:
    reg = read_json_safe(REGISTRY_FILE, {
        "certified_orbits": {}, "certified_fourfolds": {}, "certified_vortices": {},
        "batch_files_verified": [], "total_lean_compiles": 0, "total_lean_failures": 0,
        "frontier_cursor": {"fourfold_m": 8, "poly_step": 1},
    })
    daemon = read_json_safe(STATUS_FILE, {})
    orbits_map = reg.get("certified_orbits", {})
    fourfolds_map = reg.get("certified_fourfolds", {})
    vortices_map = reg.get("certified_vortices", {})

    by_m = Counter()
    all_polys = []
    for key, meta in orbits_map.items():
        m = int(meta.get("m", 0)); by_m[m] += 1
        all_polys.append({"key": key, "dim": "B2", "m": m, "orbit": meta.get("orbit", []), "file": meta.get("file", "")})
    for key, meta in fourfolds_map.items():
        m = int(meta.get("m", 0)); by_m[m] += 1
        all_polys.append({"key": key, "dim": "B4", "m": m, "orbit": meta.get("orbit", []), "file": meta.get("file", "")})
    all_polys.sort(key=lambda x: (x["dim"] == "B2", -x["m"]))

    vortex_list = [
        {"key": k, "coeffs": v.get("coeffs", []), "dyadic_z0": v.get("dyadic_z0", []),
         "K_upper": float(v.get("K_upper", 0.0)), "file": v.get("file", "")}
        for k, v in vortices_map.items()
    ]
    batches = reg.get("batch_files_verified", [])
    avg_sec = round(sum(float(b.get("elapsed_sec") or 0) for b in batches) / max(1, len(batches)), 3)

    return {
        "ok": True,
        "auto_loop": dict(AUTO_LOOP),
        "kpis": {
            "certified_b2": len(orbits_map),
            "certified_b4": len(fourfolds_map),
            "certified_vortices": len(vortices_map),
            "verified_batches": len(batches),
            "avg_compile_sec": avg_sec,
            "frontier_m": reg.get("frontier_cursor", {}).get("fourfold_m", 8),
            "frontier_poly_n": reg.get("frontier_cursor", {}).get("poly_step", 1),
            "daemon_cycles": int(daemon.get("cycles_completed", 0)),
        },
        "batches": batches[-35:],
        "orbits_by_m": sorted([[int(k), int(v)] for k, v in by_m.items()])[-18:],
        "polygons": all_polys[:120],
        "vortices": vortex_list[-60:],
        "last_mcp_trace": LAST_MCP_TRACE,
    }


DASHBOARD_HTML = r"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"/>
<title>GLOVE v1.3 — Unbounded MCP Auto-Frontier Observatory (:8086)</title>
<style>
  :root { --bg:#050811; --panel:#0b1222; --panel2:#060c18; --border:#1e293b;
          --cyan:#38bdf8; --green:#34d399; --gold:#facc15; --rose:#f43f5e; --purple:#a855f7;
          --text:#f8fafc; --muted:#94a3b8; }
  * { box-sizing:border-box; }
  body { margin:0; padding:16px; background:var(--bg); color:var(--text); font-family:ui-monospace,Menlo,monospace; font-size:12.5px; }
  h1 { margin:0 0 8px 0; font-size:17px; color:var(--cyan); display:flex; justify-content:space-between; flex-wrap:wrap; gap:8px; }
  .pill { font-size:11px; padding:3px 10px; border-radius:999px; background:#0f172a; border:1px solid #334155; color:var(--green); }
  .kpis { display:grid; grid-template-columns:repeat(auto-fit, minmax(145px, 1fr)); gap:10px; margin:10px 0; }
  .kpi { background:var(--panel); border:1px solid var(--border); border-radius:8px; padding:10px 12px; }
  .kpi .lbl { color:var(--muted); font-size:11px; }
  .kpi .val { font-size:19px; font-weight:700; margin-top:4px; }
  .controls { background:var(--panel); border:1px solid #334155; border-radius:8px; padding:10px 12px; margin-bottom:12px; display:flex; flex-wrap:wrap; gap:8px; align-items:center; }
  button { background:#0284c7; color:#fff; border:1px solid #38bdf8; padding:6px 12px; border-radius:6px; font-family:inherit; font-weight:700; font-size:12px; cursor:pointer; }
  button.green { background:#059669; border-color:#34d399; }
  button.rose { background:#be123c; border-color:#f43f5e; }
  button.purple { background:#7c3aed; border-color:#a855f7; }
  input { background:#04070e; color:var(--text); border:1px solid #334155; border-radius:6px; padding:5px 8px; font-family:inherit; font-size:12px; }
  .grid3 { display:grid; grid-template-columns:repeat(3, 1fr); gap:12px; margin-bottom:12px; }
  .grid2 { display:grid; grid-template-columns:1.1fr 1fr; gap:12px; }
  @media (max-width:1150px) { .grid3, .grid2 { grid-template-columns:1fr; } }
  .card { background:var(--panel); border:1px solid var(--border); border-radius:8px; padding:12px; }
  .card h3 { margin:0 0 8px 0; font-size:13px; color:var(--cyan); display:flex; justify-content:space-between; }
  canvas { width:100%; height:235px; background:var(--panel2); border:1px solid var(--border); border-radius:6px; display:block; }
  .scroll { max-height:235px; overflow-y:auto; border:1px solid var(--border); border-radius:6px; background:var(--panel2); }
  table { width:100%; border-collapse:collapse; font-size:11.5px; }
  th, td { padding:5px 8px; text-align:left; border-bottom:1px solid #131d31; }
  th { color:var(--muted); background:#0a1120; position:sticky; top:0; }
  tr.click:hover { background:#13213a; cursor:pointer; }
  pre { margin:0; padding:10px; background:#04070e; border:1px solid var(--border); border-radius:6px; max-height:245px; overflow:auto; font-size:11.5px; color:#cbd5e1; white-space:pre-wrap; }
</style></head><body>
<h1>
  <span>GLOVE v1.3 — Unbounded MCP Auto-Frontier Lean 4 Observatory</span>
  <span><span class="pill" id="loopPill">AUTO-LOOP: RUNNING</span>
  <a href="http://127.0.0.1:8085" target="_blank" style="color:#38bdf8;text-decoration:none;margin-left:8px;font-size:12px;">GPU Daemon (:8085) &rarr;</a></span>
</h1>
<div class="kpis" id="kpis"></div>
<div class="controls">
  <button id="btnToggle" class="rose" onclick="toggleLoop()">&#9208; Pause Auto-Frontier</button>
  <button class="green" onclick="invokeOnce('auto_frontier')">&#9889; Step Auto-Frontier Now</button>
  <button class="purple" onclick="invokeGpu()">&#127744; Tool 6: GPU Dual-K3</button>
  <span style="color:#475569;">|</span>
  <input id="inpPoly" value="11,-5,13,-2,1" style="width:120px;"/>
  <button onclick="invokeCustomPoly()">&#127919; Certify Custom Quartic</button>
  <span id="opStatus" style="color:#facc15;margin-left:auto;">Streaming unbounded B_m^4 + Vortices...</span>
</div>
<div class="grid3">
  <div class="card"><h3><span>1. Live Batch Throughput &amp; Compile Time</span><span style="color:#facc15;font-size:11px;">lake env lean</span></h3><canvas id="cvThroughput" width="520" height="235"></canvas></div>
  <div class="card"><h3><span>2. Certified Orbits by Modulus m (B2 + B4)</span><span style="color:#a855f7;font-size:11px;">climbing m &rarr; &infin;</span></h3><canvas id="cvByM" width="520" height="235"></canvas></div>
  <div class="card"><h3><span>3. Live Animated Polar Star-Polygon</span><span id="polarTitle" style="color:#34d399;font-size:11px;">auto-cycling</span></h3><canvas id="cvPolar" width="520" height="235"></canvas></div>
</div>
<div class="grid3">
  <div class="card"><h3><span>4. Vortical Polynomial Banach Margin (K &lt; 1/2)</span><span style="color:#34d399;font-size:11px;">log scale</span></h3><canvas id="cvVortex" width="520" height="235"></canvas></div>
  <div class="card"><h3><span>5. Live B2 &amp; B4 Fourfold Registry</span><span id="orbCntLbl" style="color:#94a3b8;font-size:11px;"></span></h3>
    <div class="scroll"><table><thead><tr><th>Dim</th><th>m</th><th>Certified Tuple</th></tr></thead><tbody id="tbOrbits"></tbody></table></div></div>
  <div class="card"><h3><span>6. Verified Lean 4 Batches (click to inspect)</span><span id="batchCntLbl" style="color:#94a3b8;font-size:11px;"></span></h3>
    <div class="scroll"><table><thead><tr><th>Batch</th><th>B2/B4</th><th>Vort</th><th>Sec</th></tr></thead><tbody id="tbBatches"></tbody></table></div></div>
</div>
<div class="grid2">
  <div class="card"><h3><span>Live JSON-RPC 2.0 MCP Trace</span><span id="traceTs" style="color:#facc15;font-size:11px;"></span></h3><pre id="preTrace">Loading...</pre></div>
  <div class="card"><h3><span>Generated Lean 4 Certificate Source</span><span id="leanFileLbl" style="color:#34d399;font-size:11px;">auto_certs/</span></h3><pre id="preLean">Click any batch in Panel 6 (or wait for next auto-batch).</pre></div>
</div>
<script>
let STATE = null, PINNED = null, ANIM_PHASE = 0, CYCLE_IDX = 0, LAST_BATCH_FILE = '';

async function refresh() {
  try {
    const r = await fetch('/api/state');
    STATE = await r.json();
    render();
  } catch (e) {}
}

function render() {
  if (!STATE) return;
  const k = STATE.kpis, al = STATE.auto_loop;
  const pill = document.getElementById('loopPill');
  const btn = document.getElementById('btnToggle');
  pill.textContent = al.running ? `AUTO-LOOP: RUNNING (#${al.cycles})` : 'AUTO-LOOP: PAUSED';
  pill.style.color = al.running ? '#34d399' : '#f43f5e';
  btn.textContent = al.running ? '⏸ Pause Auto-Frontier' : '▶ Resume Auto-Frontier';
  btn.className = al.running ? 'rose' : 'green';

  document.getElementById('kpis').innerHTML = [
    ['Surface B2 Orbits', k.certified_b2, '#38bdf8'],
    ['Fourfold B4 Hexes', k.certified_b4, '#a855f7'],
    ['Certified Vortices', k.certified_vortices, '#34d399'],
    ['Lean Batches', k.verified_batches, '#facc15'],
    ['Avg Compile', k.avg_compile_sec + 's', '#facc15'],
    ['Frontier Cursor', `m=${k.frontier_m} | P#${k.frontier_poly_n}`, '#38bdf8'],
  ].map(([l,v,c]) => `<div class="kpi"><div class="lbl">${l}</div><div class="val" style="color:${c}">${v}</div></div>`).join('');

  document.getElementById('orbCntLbl').textContent = `${STATE.polygons.length} shown`;
  document.getElementById('batchCntLbl').textContent = `${STATE.batches.length} recent`;

  document.getElementById('tbOrbits').innerHTML = STATE.polygons.slice(0, 60).map(o =>
    `<tr class="click" onclick='pinPoly(${JSON.stringify(o)})'><td style="color:${o.dim==='B4'?'#a855f7':'#38bdf8'}"><b>${o.dim}</b></td><td>${o.m}</td><td>[${o.orbit.join(', ')}]</td></tr>`
  ).join('');

  document.getElementById('tbBatches').innerHTML = STATE.batches.slice().reverse().map(b =>
    `<tr class="click" onclick="loadLean('${b.file}')"><td style="color:#34d399">${b.file}</td><td>${b.n_orbits}</td><td>${b.n_vortices}</td><td style="color:#facc15">${b.elapsed_sec}s</td></tr>`
  ).join('');

  if (STATE.batches.length) {
    const newest = STATE.batches[STATE.batches.length - 1].file;
    if (newest !== LAST_BATCH_FILE) { LAST_BATCH_FILE = newest; loadLean(newest); }
  }
  const tr = STATE.last_mcp_trace || {};
  if (tr.ts) {
    document.getElementById('traceTs').textContent = `${tr.ts} (${tr.elapsed_sec}s)`;
    document.getElementById('preTrace').textContent = JSON.stringify(tr, null, 2);
  }
  drawThroughput(); drawByM(); drawVortex();
}

function pinPoly(o) { PINNED = o; if (o.file) loadLean(o.file); }

async function loadLean(fn) {
  document.getElementById('leanFileLbl').textContent = 'auto_certs/' + fn;
  const r = await fetch('/api/lean?file=' + encodeURIComponent(fn));
  const d = await r.json();
  document.getElementById('preLean').textContent = d.code || d.error || '';
}

async function toggleLoop() {
  await fetch('/api/loop/toggle', {method:'POST'});
  refresh();
}

async function invokeOnce(mode) {
  document.getElementById('opStatus').textContent = `Running MCP Tool 7 (${mode})...`;
  const r = await fetch('/api/mcp/invoke', {
    method:'POST', headers:{'Content-Type':'application/json'},
    body: JSON.stringify({name:'glove_lean_cert_feedback_loop', arguments:{mode:mode, max_orbits:4, max_vortices:2}})
  });
  const d = await r.json();
  document.getElementById('opStatus').textContent = `Done (${d.elapsed_sec}s) | verified=${d.response.verified}`;
  refresh();
}

async function invokeCustomPoly() {
  const poly = document.getElementById('inpPoly').value.split(',').map(s => s.trim()).filter(Boolean);
  document.getElementById('opStatus').textContent = 'Certifying custom quartic in Lean 4...';
  const r = await fetch('/api/mcp/invoke', {
    method:'POST', headers:{'Content-Type':'application/json'},
    body: JSON.stringify({name:'glove_lean_cert_feedback_loop', arguments:{mode:'certify_custom', vortex_polys:[poly], register_in_registry:true}})
  });
  const d = await r.json();
  document.getElementById('opStatus').textContent = `Custom quartic verified=${d.response.verified} (${d.elapsed_sec}s)`;
  refresh();
}

async function invokeGpu() {
  document.getElementById('opStatus').textContent = 'Running RTX 5070 CUDA Dual-K3 Backprop...';
  const r = await fetch('/api/mcp/invoke', {
    method:'POST', headers:{'Content-Type':'application/json'},
    body: JSON.stringify({name:'glove_dual_k3_indep_backprop', arguments:{mode:'independent', steps:200}})
  });
  const d = await r.json();
  document.getElementById('opStatus').textContent = `GPU Dual-K3 done (${d.elapsed_sec}s) | |det J|=${d.response.coupled_k3_mean_abs_jacobian_det}`;
  refresh();
}

function drawThroughput() {
  const cv = document.getElementById('cvThroughput'), ctx = cv.getContext('2d');
  const W=cv.width, H=cv.height; ctx.clearRect(0,0,W,H);
  const bs = STATE.batches || []; if (!bs.length) return;
  let co=0, cvt=0; const cumO=[], cumV=[], secs=[];
  bs.forEach(b => { co+=(b.n_orbits||0); cvt+=(b.n_vortices||0); cumO.push(co); cumV.push(cvt); secs.push(b.elapsed_sec||0); });
  const padL=36, padR=18, padT=20, padB=22, pw=W-padL-padR, ph=H-padT-padB;
  const maxC=Math.max(10,...cumO,...cumV), maxS=Math.max(4,...secs), n=bs.length;
  secs.forEach((s,i)=>{ const x=padL+(n>1?(i/(n-1))*pw:pw/2)-4; const bh=(s/maxS)*ph; ctx.fillStyle='rgba(250,204,21,0.25)'; ctx.fillRect(x,padT+ph-bh,8,bh); });
  [[cumO,'#a855f7'],[cumV,'#34d399']].forEach(([arr,col])=>{
    ctx.strokeStyle=col; ctx.lineWidth=2.2; ctx.beginPath();
    arr.forEach((v,i)=>{ const x=padL+(n>1?(i/(n-1))*pw:pw/2), y=padT+ph-(v/maxC)*ph; i===0?ctx.moveTo(x,y):ctx.lineTo(x,y); });
    ctx.stroke();
  });
  ctx.fillStyle='#94a3b8'; ctx.font='10px monospace'; ctx.fillText(String(maxC),4,padT+8);
  ctx.fillStyle='#a855f7'; ctx.fillText('— B2+B4', padL+6, 14);
  ctx.fillStyle='#34d399'; ctx.fillText('— Vortices', padL+74, 14);
  ctx.fillStyle='#facc15'; ctx.fillText('■ Sec', padL+155, 14);
}

function drawByM() {
  const cv = document.getElementById('cvByM'), ctx = cv.getContext('2d');
  const W=cv.width, H=cv.height; ctx.clearRect(0,0,W,H);
  const data = STATE.orbits_by_m || []; if (!data.length) return;
  const padL=28, padR=12, padT=20, padB=26, pw=W-padL-padR, ph=H-padT-padB;
  const maxV=Math.max(2,...data.map(x=>x[1])), step=pw/data.length, bw=Math.max(8,Math.min(28,step-4));
  data.forEach(([m,cnt],i)=>{
    const x=padL+i*step+(step-bw)/2, bh=(cnt/maxV)*ph;
    ctx.fillStyle = m > 60 ? '#34d399' : (m===30||m===42||m===60 ? '#a855f7' : '#38bdf8');
    ctx.fillRect(x, padT+ph-bh, bw, bh);
    ctx.fillStyle='#f8fafc'; ctx.font='9.5px monospace'; ctx.textAlign='center';
    ctx.fillText(String(cnt), x+bw/2, padT+ph-bh-3);
    ctx.fillStyle='#94a3b8'; ctx.fillText('m'+m, x+bw/2, H-7);
  });
  ctx.textAlign='left';
}

function drawVortex() {
  const cv = document.getElementById('cvVortex'), ctx = cv.getContext('2d');
  const W=cv.width, H=cv.height; ctx.clearRect(0,0,W,H);
  const vs = STATE.vortices || []; if (!vs.length) return;
  const padL=42, padR=14, padT=18, padB=22, pw=W-padL-padR, ph=H-padT-padB;
  const yOf = k => padT + ph*(1 - (Math.log10(Math.max(1e-4, k)) + 3.6)/3.6);
  const yHalf = yOf(0.5);
  ctx.strokeStyle='#f43f5e'; ctx.setLineDash([5,4]); ctx.lineWidth=1.5;
  ctx.beginPath(); ctx.moveTo(padL,yHalf); ctx.lineTo(padL+pw,yHalf); ctx.stroke(); ctx.setLineDash([]);
  ctx.fillStyle='#f43f5e'; ctx.font='10px monospace'; ctx.fillText('K = 0.5 ceiling', padL+6, yHalf-4);
  ctx.strokeStyle='#34d399'; ctx.lineWidth=2.0; ctx.beginPath();
  vs.forEach((v,i)=>{ const x=padL+(vs.length>1?(i/(vs.length-1))*pw:pw/2), y=yOf(v.K_upper); i===0?ctx.moveTo(x,y):ctx.lineTo(x,y); });
  ctx.stroke();
  ctx.fillStyle='#94a3b8'; ctx.fillText('1e-1',4,yOf(0.1)+3); ctx.fillText('1e-2',4,yOf(0.01)+3); ctx.fillText('1e-3',4,yOf(0.001)+3);
}

function animatePolar() {
  ANIM_PHASE += 0.014;
  const cv = document.getElementById('cvPolar'), ctx = cv.getContext('2d');
  const W=cv.width, H=cv.height; ctx.clearRect(0,0,W,H);
  if (STATE && STATE.polygons && STATE.polygons.length) {
    const sel = PINNED || STATE.polygons[CYCLE_IDX % STATE.polygons.length];
    const m = sel.m, orb = sel.orbit, cx=W/2, cy=H/2, R=Math.min(W,H)*0.39;
    document.getElementById('polarTitle').textContent = `${sel.dim} m=${m} [${orb.join(',')}]${PINNED?' (pinned)':''}`;
    ctx.strokeStyle='#334155'; ctx.lineWidth=1.4; ctx.beginPath(); ctx.arc(cx,cy,R,0,Math.PI*2); ctx.stroke();
    const step = m > 48 ? 2 : 1;
    for (let j=0; j<m; j+=step) {
      const a = ANIM_PHASE + (2*Math.PI*j)/m;
      ctx.fillStyle='#475569'; ctx.beginPath(); ctx.arc(cx+R*Math.cos(a), cy-R*Math.sin(a), 2.0, 0, Math.PI*2); ctx.fill();
    }
    const col = sel.dim === 'B4' ? '#a855f7' : '#facc15';
    const pts = orb.map(v => { const a = ANIM_PHASE + (2*Math.PI*(v%m))/m; return [cx+R*Math.cos(a), cy-R*Math.sin(a)]; });
    ctx.fillStyle = sel.dim === 'B4' ? 'rgba(168,85,247,0.18)' : 'rgba(250,204,21,0.16)';
    ctx.strokeStyle = col; ctx.lineWidth = 2.3; ctx.beginPath();
    pts.forEach(([x,y],i)=> i===0 ? ctx.moveTo(x,y) : ctx.lineTo(x,y));
    ctx.closePath(); ctx.fill(); ctx.stroke();
    pts.forEach(([x,y],i)=>{
      ctx.fillStyle='#38bdf8'; ctx.beginPath(); ctx.arc(x,y,4.2,0,Math.PI*2); ctx.fill();
      ctx.fillStyle='#f8fafc'; ctx.font='10.5px monospace'; ctx.fillText(String(orb[i]), x+6, y-4);
    });
  }
  requestAnimationFrame(animatePolar);
}

setInterval(() => { if (!PINNED) CYCLE_IDX++; }, 2600);
refresh(); setInterval(refresh, 2500);
animatePolar();
</script></body></html>"""


class MCPDashHandler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *a): pass
    def _send_json(self, obj, code=200):
        b = json.dumps(obj).encode("utf-8")
        self.send_response(code); self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)

    def do_GET(self):
        parsed = urlparse(self.path)
        if parsed.path == "/":
            b = DASHBOARD_HTML.encode("utf-8")
            self.send_response(200); self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
        elif parsed.path == "/api/state":
            self._send_json(build_state_payload())
        elif parsed.path == "/api/lean":
            fn = Path(parse_qs(parsed.query).get("file", [""])[0]).name
            fp = AUTO_DIR / fn
            self._send_json({"file": fn, "code": fp.read_text(encoding="utf-8", errors="ignore")} if fn and fp.is_file() else {"error": "Not found"})
        else:
            self.send_response(404); self.end_headers()

    def do_POST(self):
        if self.path == "/api/loop/toggle":
            AUTO_LOOP["running"] = not AUTO_LOOP["running"]
            self._send_json({"ok": True, "auto_loop": dict(AUTO_LOOP)})
        elif self.path == "/api/mcp/invoke":
            ln = int(self.headers.get("Content-Length", "0") or "0")
            body = json.loads(self.rfile.read(ln).decode("utf-8")) if ln > 0 else {}
            resp = call_mcp_tool(str(body.get("name", "glove_lean_cert_feedback_loop")), body.get("arguments") or {})
            self._send_json({"ok": True, "elapsed_sec": LAST_MCP_TRACE["elapsed_sec"], "response": resp})
        else:
            self.send_response(404); self.end_headers()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--port", type=int, default=8086)
    args = ap.parse_args()

    threading.Thread(target=auto_frontier_worker, name="mcp-auto-frontier", daemon=True).start()
    srv = ThreadingHTTPServer(("127.0.0.1", args.port), MCPDashHandler)
    print(f"[LIVE] GLOVE v1.3 Unbounded MCP Auto-Frontier Observatory -> http://127.0.0.1:{args.port}", flush=True)
    print("       Continuously certifying B_m^4 fourfold 6-tuples (m -> oo) + unbounded vortices in Lean 4!", flush=True)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\n[STOPPED] Clean shutdown.")


if __name__ == "__main__":
    main()
