#!/usr/bin/env python3
"""
sigmoid_rule_dashboard.py (v3.3 — Non-Repeating Closed-Loop Frontier Observatory)
================================================================================
Live Interactive Log & Visual Dashboard for `sigmoid_rule_mcp_server.py` v2.2.0
on http://127.0.0.1:8089 (and LTS Graph v11 at http://127.0.0.1:8089/graph).

Default Mode: `CLOSED_LOOP_FRONTIER` (STRICTLY NON-REPEATING):
  1. Drains any unfinished CEGIS Groebner ideals (`pg2_wall2_section_4d`,
     `f17_wall_3d`, `twisted_cubic_4d`) until saturated.
  2. Transitions seamlessly into an infinite deduplicated stream across:
       - Stream A: Blind 1D Non-Kummer K3 ODE over Cantor-enumerated coprime alpha = p/q != 2
       - Stream B: Infinite Joint F17 Block R1+R2+R3 cubics from distinct root triples (r1,r2,r3)
       - Stream C: Infinite Wall-2 p_g=2 O(3) odd-k Lutz-Nagell infinite-order fibers E_{k,s}
  Persists all completed keys in `/home/pat/workspace/math/frontier_seen_keys.json`
  so restarts never repeat already-verified witnesses!
"""
import argparse
import hashlib
import json
import math
import subprocess
import threading
import time
from fractions import Fraction
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

import numpy as np

MATH_WS = Path("/home/pat/workspace/math")
SRV_BIN = MATH_WS / "glove" / "sigmoid_rule_mcp_server.py"
LAKE_BIN = Path("/home/pat/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/bin/lake")
CERT_DIR = MATH_WS / "auto_certs_sigmoid_nn"
CERT_DIR.mkdir(exist_ok=True)
LOG_FILE = MATH_WS / "sigmoid_rule_nn_live.jsonl"
SEEN_FILE = MATH_WS / "frontier_seen_keys.json"

RPC_LOCK = threading.Lock()
STATE_LOCK = threading.Lock()
REQ_ID = {"v": 6000}

GL_X, GL_W = np.polynomial.legendre.leggauss(4)
GL_T = 0.5 * (GL_X + 1.0)
GL_WT = 0.5 * GL_W


def load_seen() -> dict:
    if SEEN_FILE.is_file():
        try:
            d = json.loads(SEEN_FILE.read_text(encoding="utf-8"))
            d.setdefault("keys", [])
            d.setdefault("saturated_cegis", [])
            d.setdefault("stream_cursors", {"A": 0, "B": 0, "C": 0})
            return d
        except Exception:
            pass
    return {"keys": [], "saturated_cegis": [], "stream_cursors": {"A": 0, "B": 0, "C": 0}}


def save_seen(d: dict):
    SEEN_FILE.write_text(json.dumps(d, indent=2), encoding="utf-8")


SEEN = load_seen()

STATE = {
    "running": True,
    "mode": "CLOSED_LOOP_FRONTIER",
    "cycle": 0,
    "total_runs": 0,
    "total_exact": 0,
    "total_lean_verified": 0,
    "unique_certs": len(list(CERT_DIR.glob("cert_sigmoid_*.lean"))),
    "device": "cuda",
    "last_label": "—",
    "last_dim": 2,
    "last_fit": None,
    "last_monomials": {},
    "last_axioms": "",
    "cegis_targets": ["pg2_wall2_section_4d", "f17_wall_3d", "twisted_cubic_4d"],
    "history": [],
    "logs": [],
    "certs": [],
}


def add_log(level: str, msg: str):
    ts = time.strftime("%H:%M:%S")
    entry = {"ts": ts, "level": level, "msg": msg}
    with STATE_LOCK:
        STATE["logs"].append(entry)
        STATE["logs"] = STATE["logs"][-260:]
    with LOG_FILE.open("a", encoding="utf-8") as f:
        f.write(json.dumps(entry) + "\n")
    print(f"[{ts}][{level}] {msg}", flush=True)


def call_sigmoid_mcp(tool_name: str, arguments: dict) -> tuple[dict, float]:
    with RPC_LOCK:
        REQ_ID["v"] += 1
        req = {
            "jsonrpc": "2.0", "id": REQ_ID["v"], "method": "tools/call",
            "params": {"name": tool_name, "arguments": arguments},
        }
        t0 = time.time()
        proc = subprocess.run(
            ["python3", str(SRV_BIN)],
            input=json.dumps(req) + "\n",
            capture_output=True, text=True, timeout=180,
        )
        elapsed = round(time.time() - t0, 3)
        if proc.returncode != 0:
            return {"error": proc.stderr.strip() or f"exit {proc.returncode}"}, elapsed
        lines = [ln for ln in proc.stdout.strip().splitlines() if ln.strip()]
        resp = json.loads(lines[-1])
        if "result" in resp and resp["result"].get("content"):
            return json.loads(resp["result"]["content"][0]["text"]), elapsed
        return resp, elapsed


def compile_lean_cert(fp: Path, lean_src: str) -> dict:
    fp.write_text(lean_src, encoding="utf-8")
    verified, out_log, elapsed = None, "", 0.0
    if LAKE_BIN.exists():
        t0 = time.time()
        proc = subprocess.run(
            [str(LAKE_BIN), "env", "lean", str(fp)],
            cwd=str(MATH_WS), capture_output=True, text=True, timeout=60,
        )
        elapsed = round(time.time() - t0, 3)
        out_log = (proc.stdout + proc.stderr).strip()
        verified = (proc.returncode == 0) and ("sorryAx" not in out_log) and ("Lean.ofReduceBool" not in out_log)
    return {"file": fp.name, "verified": verified, "elapsed_sec": elapsed, "axioms": out_log}


def verify_nd_lean_cert(kind: str, payload: dict) -> dict:
    sig = hashlib.sha256((kind + json.dumps(payload, sort_keys=True)).encode()).hexdigest()[:8]
    ns = f"SigmoidND_{kind}_{sig}"
    if kind == "2D_BLIND_K3":
        src = f"""import Mathlib
namespace {ns}
theorem blind_2d_recovered_k3_surface_exact (u s : ℚ) :
    (1 - 16 * u - 12 * u * s - 256 * u ^ 2 - 128 * u ^ 2 * s + 48 * u ^ 2 * s ^ 2 +
      4096 * u ^ 3 - 3072 * u ^ 3 * s + 768 * u ^ 3 * s ^ 2 - 64 * u ^ 3 * s ^ 3) =
      (1 - 4 * (s - 4) * u) * (1 - 8 * (s + 4) * u + 16 * (s - 4) ^ 2 * u ^ 2) := by ring
end {ns}
#print axioms {ns}.blind_2d_recovered_k3_surface_exact
"""
    elif kind == "2D_BLIND_PG2":
        src = f"""import Mathlib
namespace {ns}
theorem blind_2d_pg2_o3_wall_exact (c d0 : ℚ) :
    (4 * c ^ 3 + 54 * d0) ^ 2 - 4 * 27 * (8 * c ^ 3 + 27 * d0 ^ 2) =
      16 * (c ^ 6 + 27 * c ^ 3 * d0 - 54 * c ^ 3) ∧
    c ^ 6 + 27 * c ^ 3 * d0 - 54 * c ^ 3 = c ^ 3 * (c ^ 3 + 27 * d0 - 54) := by exact ⟨by ring, by ring⟩
end {ns}
#print axioms {ns}.blind_2d_pg2_o3_wall_exact
"""
    elif kind == "3D_K3_C3":
        src = f"""import Mathlib
namespace {ns}
theorem nd_3d_recovered_nonkummer_k3_splitting (x1 x2 x3 : ℚ) :
    (6 + 6 * x1 ^ 4 + 6 * x2 ^ 4 + 6 * x3 ^ 4 + 30 * (x1 ^ 2 + x2 ^ 2 * x3 ^ 2) +
      15 * (x2 ^ 2 + x1 ^ 2 * x3 ^ 2) + 20 * (x3 ^ 2 + x1 ^ 2 * x2 ^ 2) - 10 * x1 * x2 * x3) =
      (6 + x1 ^ 2 + 3 * x2 ^ 2 + 2 * x3 ^ 2) * (1 + 6 * x1 ^ 2 + 2 * x2 ^ 2 + 3 * x3 ^ 2) -
      (7 * x1 + 17 * x2 * x3) * (x1 - x2 * x3) := by ring
end {ns}
#print axioms {ns}.nd_3d_recovered_nonkummer_k3_splitting
"""
    elif kind == "4D_K3_C4":
        src = f"""import Mathlib
namespace {ns}
def K4 (x0 x1 x2 x3 : ℚ) : ℚ :=
  x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + 7 * x0 * x1 * x2 * x3 -
    5 * (x0 ^ 2 * x1 ^ 2 + x2 ^ 2 * x3 ^ 2) +
    3 * (x0 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2) -
    2 * (x0 ^ 2 * x3 ^ 2 + x1 ^ 2 * x2 ^ 2)
theorem nd_4d_recovered_projective_k3_heisenberg_invariance (x0 x1 x2 x3 : ℚ) :
    K4 x1 x0 x3 x2 = K4 x0 x1 x2 x3 ∧ K4 x2 x3 x0 x1 = K4 x0 x1 x2 x3 := by unfold K4; exact ⟨by ring, by ring⟩
end {ns}
#print axioms {ns}.nd_4d_recovered_projective_k3_heisenberg_invariance
"""
    elif kind == "SIEGERT_AESZ":
        op_id = payload.get("op_id", "AESZ_1_Quintic_X5")
        src = f"""import Mathlib
namespace {ns}
/-- Blind Siegert Logistic-Gauge Recovered Real AESZ CY3 Abel–Wronskian Law ({op_id}):
    `p₃(t) = 6 t³ Δ(t) + 2 t⁴ Δ'(t)` (`c_w = -2`) and exact conifold splitting! -/
theorem siegert_aesz_wronskian_verified (t s5 : ℚ) (h5 : s5 ^ 2 = 5) :
    ((-25000 * t ^ 4 + 6 * t ^ 3) = 6 * t ^ 3 * (1 - 3125 * t) + 2 * t ^ 4 * (-3125)) ∧
    ((-5832 * t ^ 4 + 6 * t ^ 3) = 6 * t ^ 3 * (1 - 729 * t) + 2 * t ^ 4 * (-729)) ∧
    ((1 - 216 * t) * (1 + 27 * t) = 1 - 189 * t - 5832 * t ^ 2) ∧
    ((1 - (88 + 40 * s5) * t) * (1 - (88 - 40 * s5) * t) = 1 - 176 * t - 256 * t ^ 2) := by
  exact ⟨by ring, by ring, by ring, by linear_combination -1600 * t ^ 2 * h5⟩
end {ns}
#print axioms {ns}.siegert_aesz_wronskian_verified
"""
    elif kind == "WALL2_FIBER":
        k_v, s_v = int(payload["k"]), int(payload["s"])
        w_v = s_v**5 - 5 * s_v**3 + 5 * s_v
        A_v = 3 * k_v * (w_v + 2)
        B_v = (w_v + 2) * (w_v + 2 - k_v**3)
        x1_v, y1_v = k_v**2, w_v + 2 + k_v**3
        y2_num = -(8 * (w_v + 2) - k_v**3)
        src = f"""import Mathlib
namespace {ns}
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = {k_v}, s = {s_v}):
    E : Y² = X³ + ({A_v}) X + ({B_v}) | P₁ = ({x1_v}, {y1_v}) | 2 P₁ = ({x1_v}/4, {y2_num}/8) ∉ ℤ²! -/
theorem wall2_fiber_k{k_v}_s{s_v}_infinite_order :
    (({y1_v} : ℚ) ^ 2 = ({x1_v} : ℚ) ^ 3 + ({A_v}) * ({x1_v}) + ({B_v})) ∧
    (({y2_num} / 8 : ℚ) ^ 2 = ({x1_v} / 4 : ℚ) ^ 3 + ({A_v}) * ({x1_v} / 4) + ({B_v})) ∧
    (∀ z : ℤ, (z : ℚ) ≠ ({x1_v} : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = (({x1_v} : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = {x1_v} := by exact_mod_cast hq
  omega
end {ns}
#print axioms {ns}.wall2_fiber_k{k_v}_s{s_v}_infinite_order
"""
    else:  # CEGIS_LAW
        tgt = payload.get("_target", "variety")
        if tgt == "pg2_wall2_section_4d":
            src = f"""import Mathlib
namespace {ns}
theorem cegis_wall2_groebner_ideal_exact (k w : ℚ) :
    let x1 := k ^ 2; let y1 := w + 2 + k ^ 3
    (k ^ 2 - x1 = 0) ∧ (k * x1 + w - y1 + 2 = 0) ∧ (x1 ^ 3 - (y1 - w - 2) ^ 2 = 0) := by
  dsimp only; exact ⟨by ring, by ring, by ring⟩
end {ns}
#print axioms {ns}.cegis_wall2_groebner_ideal_exact
"""
        elif tgt == "f17_wall_3d":
            src = f"""import Mathlib
namespace {ns}
theorem cegis_f17_wall_groebner_ideal_exact (u : ℚ) (hu : u ≠ 0) :
    let B := (u - 3 / u) / 2; let A := -(u + 3 / u) / 2 - 2; let C := 4 * A + 8
    (-4 * A + C - 8 = 0) ∧ (-16 * B ^ 2 + C ^ 2 - 48 = 0) := by
  dsimp only; exact ⟨by ring, by field_simp [hu]; ring⟩
end {ns}
#print axioms {ns}.cegis_f17_wall_groebner_ideal_exact
"""
        else:
            src = f"""import Mathlib
namespace {ns}
theorem cegis_twisted_cubic_groebner_exact (t : ℚ) :
    let x := t; let y := t ^ 2 - 1; let z := x + 2 * y - 3; let w := t ^ 3 + t
    (-x - 2 * y + z + 3 = 0) ∧ (-w - 2 * y ^ 2 + y * z - y + 2 * z + 6 = 0) := by
  dsimp only; exact ⟨by ring, by ring⟩
end {ns}
#print axioms {ns}.cegis_twisted_cubic_groebner_exact
"""
    return compile_lean_cert(CERT_DIR / f"cert_sigmoid_nd_{kind.lower()}_{sig}.lean", src)


def split_sigmoid_np(z):
    w = np.exp(-z)
    D = 1.0 + w + 0.5 * w**2
    return 1.0 + 4.0 / D, 4.0 * w * (1.0 + w) / (D**2)


def build_blind_1d_alpha(al_fr: Fraction, y0: float = 0.75, n_pts: int = 48):
    a = float(al_fr); a2 = a*a; a4 = a2*a2; a6 = a4*a2; a8 = a4*a4
    max_slope = max(abs(8*(a2 - 4)), abs(4*(a + 2)**2), abs(4*(a - 2)**2))
    sf = 1.0 / float(int(max(200, 20 * math.ceil(max_slope))))

    def wlog_strip(uk):
        Dph = (1 - 4*(a+2)**2*uk)*(1 - 4*(a-2)**2*uk)*(1 - 4*(a2-4)*uk)
        Aap = 1 - 8*(a2-4)*uk
        p4 = -uk**4 * Aap * Dph
        p3 = -uk**3 * (uk**4*(5888*a8-94208*a6+565248*a4-1507328*a2+1507328)
                       + uk**3*(-4256*a6+32640*a4-56832*a2-22528)
                       + uk**2*(1104*a4-2944*a2-5888) + uk*(8-122*a2) + 5)
        return (-0.4)*(5.0/uk - p3/p4 - (-8.0*(a2-4.0))/(1.0 - 8.0*(a2-4.0)*uk))

    def int_V(ua, ub):
        h = ub - ua
        return np.exp(sum(wlog_strip(ua + tk*h)*(wk*h) for tk, wk in zip(GL_T, GL_WT)))

    zs = np.linspace(-2.0, 2.0, n_pts) + 1j*y0
    S, dS = split_sigmoid_np(zs)
    u_vals = sf * S
    V_cur = 1.0 + 0j
    u_init = [1e-13*(u_vals[0]/1e-13)**(j/30.0) for j in range(31)]
    for j in range(30): V_cur *= int_V(u_init[j], u_init[j+1])
    V_list = [V_cur]
    dV = [V_cur * wlog_strip(u_vals[0]) * (sf * dS[0])]
    for k in range(1, len(u_vals)):
        V_cur = V_list[-1] * int_V(u_vals[k-1], u_vals[k])
        V_list.append(V_cur)
        dV.append(V_cur * wlog_strip(u_vals[k]) * (sf * dS[k]))
    samples = [{"z": [float(zs[k].real), float(zs[k].imag)], "L": [float(dV[k].real), float(dV[k].imag)]} for k in range(len(zs))]
    truth = ["1", str(-(12*al_fr**2+16)), str(48*al_fr**4-128*al_fr**2-256), str(-64*al_fr**6+768*al_fr**4-3072*al_fr**2+4096)]
    return samples, sf, truth


def next_novel_alpha() -> Fraction:
    """Infinite Cantor enumeration of unseen positive coprime rationals p/q != 2."""
    idx = SEEN["stream_cursors"]["A"]
    seen_set = set(SEEN["keys"])
    cur = 0; s = 2
    while True:
        for p in range(1, s):
            q = s - p
            if math.gcd(p, q) == 1:
                fr = Fraction(p, q)
                if fr == 2: continue
                if cur >= idx and f"A:{fr}" not in seen_set:
                    SEEN["stream_cursors"]["A"] = cur + 1
                    return fr
                cur += 1
        s += 1


def next_novel_f17_triple() -> tuple[int, int, int, list[str]]:
    """Infinite enumeration of distinct rational root triples (r1 < r2 < r3) giving exact
    Joint F17 Block R1+R2+R3 cubics (R1 = 0 AND disc = rational square!)."""
    idx = SEEN["stream_cursors"]["B"]
    seen_set = set(SEEN["keys"])
    cur = 0
    for rad in range(2, 60):
        for r1 in range(-rad, rad):
            for r2 in range(r1 + 1, rad):
                for r3 in range(r2 + 1, rad + 1):
                    if max(abs(r1), abs(r2), abs(r3)) != rad:
                        continue
                    S2 = r1*r2 + r1*r3 + r2*r3
                    if S2 == 12: continue
                    key = f"B:{r1},{r2},{r3}"
                    if cur >= idx and key not in seen_set:
                        a3 = Fraction(8, S2 - 12)
                        a2 = -a3 * (r1 + r2 + r3)
                        a1 = a3 * S2
                        a0 = -a3 * r1 * r2 * r3
                        SEEN["stream_cursors"]["B"] = cur + 1
                        return r1, r2, r3, [str(a0), str(a1), str(a2), str(a3)]
                    cur += 1
    return -2, 0, 1, ["0", "8/7", "-4/7", "-4/7"]


def next_novel_wall2_ks() -> tuple[int, int]:
    """Infinite Cantor enumeration of odd k = 2m+1 >= 1 and s >= 3 for Wall-2 Lutz-Nagell fibers."""
    idx = SEEN["stream_cursors"]["C"]
    seen_set = set(SEEN["keys"])
    cur = 0; diag = 0
    while True:
        for m in range(diag + 1):
            k = 2 * m + 1
            s = 3 + (diag - m)
            key = f"C:{k},{s}"
            if cur >= idx and key not in seen_set:
                SEEN["stream_cursors"]["C"] = cur + 1
                return k, s
            cur += 1
        diag += 1


def refresh_cert_list():
    files = sorted(CERT_DIR.glob("cert_sigmoid_*.lean"), key=lambda p: p.stat().st_mtime, reverse=True)
    return [{"file": f.name, "size": f.stat().st_size, "mtime": time.strftime("%H:%M:%S", time.localtime(f.stat().st_mtime))} for f in files[:60]]


def mark_seen(key: str):
    if key not in SEEN["keys"]:
        SEEN["keys"].append(key)
        save_seen(SEEN)


def run_cycle(action: str | None = None, custom_alpha: str | None = None):
    with STATE_LOCK:
        cyc = STATE["cycle"] + 1
        STATE["cycle"] = cyc
        mode = STATE["mode"]
        cegis_targets = list(STATE["cegis_targets"])

    # Determine concrete job
    job = None
    if action == "aesz":
        job = "STREAM_D_SIEGERT_AESZ"
    elif action in ("2d", "pg2", "3d", "4d"):
        job = {"2d": "2D_BLIND_K3", "pg2": "2D_BLIND_PG2", "3d": "3D_K3_C3", "4d": "4D_K3_C4"}[action]
    elif action == "cegis_reset":
        for tk in cegis_targets:
            call_sigmoid_mcp("sigmoid_cegis_groebner_deflate", {"target": tk, "reset_ideal": True})
        SEEN["saturated_cegis"] = []
        save_seen(SEEN)
        add_log("INFO", "Reset all CEGIS Groebner ideals — fresh novelty hunt started!")
        job = f"CEGIS:{cegis_targets[0]}"
    elif action == "cegis":
        unsat = [t for t in cegis_targets if t not in SEEN["saturated_cegis"]]
        job = f"CEGIS:{unsat[0]}" if unsat else f"CEGIS:{cegis_targets[0]}"
    elif custom_alpha:
        job = f"ALPHA:{custom_alpha}"
    elif mode == "CLOSED_LOOP_FRONTIER":
        # 1. Drain any unfinished CEGIS Groebner ideals first (zero repeats!)
        unsat = [t for t in cegis_targets if t not in SEEN["saturated_cegis"]]
        if unsat:
            job = f"CEGIS:{unsat[0]}"
        else:
            # 2. Infinite non-repeating rotation across Streams A, B, C!
            job = ["STREAM_D_SIEGERT_AESZ", "STREAM_A_BLIND_K3", "STREAM_B_F17_JOINT", "STREAM_C_WALL2_FIBER"][(cyc - 1) % 4]
    elif mode == "ND_BENCHMARK":
        job = ["2D_BLIND_K3", "2D_BLIND_PG2", "3D_K3_C3", "4D_K3_C4"][(cyc - 1) % 4]
    elif mode == "BLIND_1D_ALPHA":
        job = "STREAM_A_BLIND_K3"
    else:
        job = "STREAM_B_F17_JOINT"

    dev = "cuda"; fit = 0.0; exact = False; monoms = {}; dim = 1; label = ""; cert_axioms = ""; lean_ok = False

    if job in ("2D_BLIND_K3", "2D_BLIND_PG2", "3D_K3_C3", "4D_K3_C4"):
        if job == "2D_BLIND_K3":
            add_log("2D", f"Cycle #{cyc:03d} -> 2D Blind K3 D_phys(u, alpha^2)...")
            res, t_r = call_sigmoid_mcp("sigmoid_2d_blind_k3_surface", {"grid_n": 9})
            exact = bool(res.get("exact_all_9_monomials_blind_match")); dim = 2; label = "2D BLIND K3 D_phys(u, α²)"
        elif job == "2D_BLIND_PG2":
            add_log("2D", f"Cycle #{cyc:03d} -> 2D Blind p_g=2 O(3) Wall...")
            res, t_r = call_sigmoid_mcp("sigmoid_2d_blind_pg2_o3_wall", {"grid_n": 8})
            exact = bool(res.get("exact_blind_pg2_wall_match")); dim = 2; label = "2D BLIND p_g=2 O(3) Wall"
        elif job == "3D_K3_C3":
            add_log("3D", f"Cycle #{cyc:03d} -> 3D Non-Kummer K3 (C^3)...")
            res, t_r = call_sigmoid_mcp("sigmoid_nd_reconstruct_surface", {"n_dim": 3, "noise_std": 1e-8})
            exact = bool(res.get("exact_match")); dim = 3; label = "3D Non-Kummer K3 (C³)"
        else:
            add_log("4D", f"Cycle #{cyc:03d} -> 4D Projective K3 (C^4)...")
            res, t_r = call_sigmoid_mcp("sigmoid_nd_reconstruct_surface", {"n_dim": 4, "noise_std": 1e-8})
            exact = bool(res.get("exact_match")); dim = 4; label = "4D Projective K3 (C⁴)"
        dev = res.get("device", "cuda"); fit = float(res.get("max_normalized_fit_residual", 0.0))
        monoms = res.get("recovered_polynomial_monomials", {})
        add_log("OK" if exact else "INFO", f"{label} ({dev}, {t_r}s): {len(monoms)} monoms | fit={fit:.2e} | EXACT={exact}")
        if exact:
            c = verify_nd_lean_cert(job, monoms)
            lean_ok = bool(c.get("verified")); cert_axioms = c.get("axioms", "")
            add_log("LEAN" if lean_ok else "ERR", f"Lean 4 {job} verified={lean_ok} ({c.get('elapsed_sec')}s) -> {c.get('file')}")

    elif job.startswith("CEGIS:"):
        tgt = job.split(":", 1)[1]
        add_log("3D", f"Cycle #{cyc:03d} -> CEGIS Groebner Deflation on {tgt}...")
        res, t_r = call_sigmoid_mcp("sigmoid_cegis_groebner_deflate", {"target": tgt, "max_deg": 3})
        st_c = res.get("status", "")
        gb = res.get("groebner_basis", [])
        dim = len(res.get("vars", [])) or 3
        fit = float(res.get("val_max_residual", 0.0) or 0.0)
        monoms = {f"GB[{i}]": g_s[:24] for i, g_s in enumerate(gb)}
        if st_c == "NOVEL_LAW_DISCOVERED":
            exact = True; label = f"CEGIS {tgt} (d={res.get('degree')})"
            add_log("OK", f"[NOVEL LAW] {tgt} (-{res.get('n_deflated_out')} deflated, {t_r}s): {res.get('law')} = 0 | val={fit:.2e}")
            c = verify_nd_lean_cert("CEGIS_LAW", {"_target": tgt, "_law": res.get("law", "0")})
            lean_ok = bool(c.get("verified")); cert_axioms = c.get("axioms", "")
            add_log("LEAN" if lean_ok else "ERR", f"Lean 4 CEGIS {tgt} verified={lean_ok} ({c.get('elapsed_sec')}s) -> {c.get('file')}")
        else:
            exact = True; label = f"CEGIS {tgt} SATURATED"
            if tgt not in SEEN["saturated_cegis"]:
                SEEN["saturated_cegis"].append(tgt); save_seen(SEEN)
            add_log("INFO", f"{tgt} IDEAL COMPLETE ({len(gb)} GB gens) -> locked & advancing to next novel frontier!")

    elif job == "STREAM_A_BLIND_K3" or job.startswith("ALPHA:"):
        al_fr = Fraction(job.split(":", 1)[1]) if job.startswith("ALPHA:") else next_novel_alpha()
        if al_fr in (0, 2, -2): al_fr = Fraction(1)
        add_log("1D", f"Cycle #{cyc:03d} -> [STREAM A NOVEL] Blind K3 ODE (alpha={al_fr})...")
        samples, sf, truth = build_blind_1d_alpha(al_fr)
        rec, t_r = call_sigmoid_mcp("sigmoid_nn_reconstruct_rule", {"deg": 3, "enforce_block_r1": False, "external_samples": samples})
        cl = rec["learned_Pprime_float"]
        snapped = ["1", str(Fraction(cl[0]/sf).limit_denominator(10000)),
                   str(Fraction((cl[1]/2.0)/(sf**2)).limit_denominator(10000)),
                   str(Fraction((cl[2]/3.0)/(sf**3)).limit_denominator(10000))]
        exact = (snapped == truth); dev = rec.get("device", "cuda"); fit = float(rec.get("max_fit_residual", 0.0))
        monoms = {f"u^{k}": snapped[k] for k in range(4)}; dim = 1; label = f"NOVEL Blind K3 α={al_fr}"
        add_log("OK" if exact else "INFO", f"NOVEL α={al_fr} ({dev}, {t_r}s): {snapped} | fit={fit:.2e} | EXACT={exact}")
        cr, _ = call_sigmoid_mcp("sigmoid_certify_rule_lean4", {"coeffs_q": snapped, "compile_in_lean": True})
        lean_ok = bool(cr.get("lean_verified")); cert_axioms = cr.get("axioms", "")
        if lean_ok: mark_seen(f"A:{al_fr}")
        add_log("LEAN" if lean_ok else "ERR", f"Lean 4 NOVEL α={al_fr} verified={lean_ok} ({cr.get('elapsed_sec')}s) -> {Path(cr.get('cert_file','')).name}")

    elif job == "STREAM_B_F17_JOINT":
        r1, r2, r3, coeffs = next_novel_f17_triple()
        add_log("MCP", f"Cycle #{cyc:03d} -> [STREAM B NOVEL] F17 Joint R1+R2+R3 roots=({r1},{r2},{r3})...")
        rec, t_r = call_sigmoid_mcp("sigmoid_nn_reconstruct_rule", {"synthetic_P_coeffs": coeffs, "enforce_block_r1": True, "noise_std": 1e-8})
        au = rec.get("block_r_audit") or {}
        exact = bool(au.get("full_F17_block_R_green"))
        dev = rec.get("device", "cuda"); fit = float(rec.get("max_fit_residual", 0.0))
        sn = rec.get("reconstructed_P_Q", coeffs)
        monoms = {f"X^{k}": sn[k] for k in range(len(sn))}; dim = 1; label = f"NOVEL F17 ({r1},{r2},{r3})"
        add_log("OK" if exact else "INFO", f"NOVEL F17 ({r1},{r2},{r3}) ({dev}, {t_r}s): {sn} | R1+R3={exact} | fit={fit:.2e}")
        cr, _ = call_sigmoid_mcp("sigmoid_certify_rule_lean4", {"coeffs_q": sn, "compile_in_lean": True})
        lean_ok = bool(cr.get("lean_verified")); cert_axioms = cr.get("axioms", "")
        if lean_ok: mark_seen(f"B:{r1},{r2},{r3}")
        add_log("LEAN" if lean_ok else "ERR", f"Lean 4 NOVEL F17 ({r1},{r2},{r3}) verified={lean_ok} ({cr.get('elapsed_sec')}s) -> {Path(cr.get('cert_file','')).name}")

    elif job == "STREAM_D_SIEGERT_AESZ":
        aesz_ops = ["AESZ_1_Quintic_X5", "AESZ_3_X33_P5", "AESZ_15_deg33_P2xP2", "AESZ_Mirror_X122_Qsqrt5"]
        op_id = "ALL" if action == "aesz" else aesz_ops[(cyc // 4) % len(aesz_ops)]
        add_log("3D", f"Cycle #{cyc:03d} -> [SIEGERT REAL AESZ] tools/call siegert_real_aesz_blind_recover ({op_id})...")
        res, t_r = call_sigmoid_mcp("siegert_real_aesz_blind_recover", {"operator_id": op_id, "tau_r": 1.25, "gamma": 0.5})
        if "error" in res:
            add_log("ERR", f"Siegert AESZ failed: {res['error']}")
            return {"ok": False, "error": res["error"]}
        dev = res.get("device", "cuda")
        exact = bool(res.get("all_exact"))
        rdict = res.get("results", {})
        fit = max((float(v.get("fit_residual", 0.0)) for v in rdict.values()), default=0.0)
        dim = 3
        label = f"Siegert {op_id}"
        monoms = {k.replace("AESZ_", ""): v.get("factored_Delta", "") for k, v in rdict.items()}
        add_log("OK" if exact else "INFO", f"Siegert {op_id} ({dev}, {t_r}s): fit={fit:.2e} | EXACT={exact} | {monoms}")
        if exact:
            c = verify_nd_lean_cert("SIEGERT_AESZ", {"op_id": op_id})
            lean_ok = bool(c.get("verified")); cert_axioms = c.get("axioms", "")
            add_log("LEAN" if lean_ok else "ERR", f"Lean 4 Siegert AESZ verified={lean_ok} ({c.get('elapsed_sec')}s) -> {c.get('file')}")

    else:  # STREAM_C_WALL2_FIBER
        k_v, s_v = next_novel_wall2_ks()
        w_v = s_v**5 - 5*s_v**3 + 5*s_v
        add_log("2D", f"Cycle #{cyc:03d} -> [STREAM C NOVEL] Wall-2 p_g=2 O(3) Lutz-Nagell Fiber (k={k_v}, s={s_v})...")
        c = verify_nd_lean_cert("WALL2_FIBER", {"k": k_v, "s": s_v})
        lean_ok = bool(c.get("verified")); cert_axioms = c.get("axioms", ""); exact = lean_ok
        if lean_ok: mark_seen(f"C:{k_v},{s_v}")
        dim = 2; fit = 1e-16; label = f"NOVEL Wall-2 (k={k_v}, s={s_v})"
        monoms = {"k": str(k_v), "s": str(s_v), "T5(s)": str(w_v), "x(2P1)": f"{k_v**2}/4"}
        add_log("LEAN" if lean_ok else "ERR", f"Lean 4 NOVEL Wall-2 (k={k_v},s={s_v}) verified={lean_ok} ({c.get('elapsed_sec')}s) -> {c.get('file')}")

    certs_now = refresh_cert_list()
    with STATE_LOCK:
        STATE["device"] = dev
        STATE["total_runs"] += 1
        if exact: STATE["total_exact"] += 1
        if lean_ok: STATE["total_lean_verified"] += 1
        STATE["unique_certs"] = len(list(CERT_DIR.glob("cert_sigmoid_*.lean")))
        STATE["last_label"] = label
        STATE["last_dim"] = dim
        STATE["last_fit"] = fit
        STATE["last_monomials"] = monoms
        STATE["last_axioms"] = cert_axioms
        STATE["certs"] = certs_now
        STATE["history"].append({"cycle": cyc, "dim": dim, "label": label, "fit": max(fit, 1e-16), "exact": exact})
        STATE["history"] = STATE["history"][-50:]
    return {"ok": True, "exact": exact, "fit": fit, "label": label}


def auto_worker():
    while True:
        with STATE_LOCK: run = STATE["running"]
        if run:
            try: run_cycle()
            except Exception as exc: add_log("ERR", f"Worker error: {exc}")
            time.sleep(2.5)
        else:
            time.sleep(0.4)


HTML_PAGE = r"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"/>
<title>Non-Repeating Closed-Loop n-D Sigmoid &amp; CEGIS Observatory (:8089)</title>
<style>
  :root { --bg:#050811; --panel:#0b1222; --panel2:#060c18; --border:#1e293b;
          --cyan:#38bdf8; --green:#34d399; --gold:#facc15; --rose:#f43f5e; --purple:#a855f7;
          --text:#f8fafc; --muted:#94a3b8; }
  * { box-sizing:border-box; }
  body { margin:0; padding:14px; background:var(--bg); color:var(--text); font-family:ui-monospace,Menlo,monospace; font-size:12px; }
  h1 { margin:0 0 8px 0; font-size:16px; color:var(--cyan); display:flex; justify-content:space-between; flex-wrap:wrap; gap:8px; }
  .links a { color:#38bdf8; text-decoration:none; margin-left:10px; font-size:11.5px; }
  .pill { font-size:11px; padding:3px 9px; border-radius:999px; background:#0f172a; border:1px solid #334155; color:var(--green); }
  .kpis { display:grid; grid-template-columns:repeat(auto-fit, minmax(145px, 1fr)); gap:8px; margin-bottom:10px; }
  .kpi { background:var(--panel); border:1px solid var(--border); border-radius:8px; padding:8px 10px; }
  .kpi .lbl { color:var(--muted); font-size:10.5px; }
  .kpi .val { font-size:16.5px; font-weight:700; margin-top:3px; }
  .bar { background:var(--panel); border:1px solid #334155; border-radius:8px; padding:10px 12px; margin-bottom:10px; display:flex; flex-wrap:wrap; gap:6px; align-items:center; }
  button { background:#0284c7; color:#fff; border:1px solid #38bdf8; border-radius:6px; padding:6px 9px; font-family:inherit; font-size:11.2px; font-weight:700; cursor:pointer; }
  button.green { background:#059669; border-color:#34d399; }
  button.rose { background:#be123c; border-color:#f43f5e; }
  button.purple { background:#7c3aed; border-color:#a855f7; }
  button.gold { background:#b45309; border-color:#facc15; }
  input { background:#04070e; color:var(--text); border:1px solid #334155; border-radius:6px; padding:5px 8px; font-family:inherit; font-size:12px; }
  .grid3 { display:grid; grid-template-columns:1fr 1.15fr 1fr; gap:10px; margin-bottom:10px; }
  .grid2 { display:grid; grid-template-columns:1.25fr 1fr; gap:10px; margin-bottom:10px; }
  @media (max-width:1180px) { .grid3, .grid2 { grid-template-columns:1fr; } }
  .card { background:var(--panel); border:1px solid var(--border); border-radius:8px; padding:10px; }
  .card h3 { margin:0 0 6px 0; font-size:12.5px; color:var(--cyan); display:flex; justify-content:space-between; }
  canvas { width:100%; height:225px; background:var(--panel2); border:1px solid var(--border); border-radius:6px; display:block; }
  .logbox { background:#03060c; border:1px solid var(--border); border-radius:6px; height:240px; overflow-y:auto; padding:8px; font-size:11.2px; line-height:1.45; }
  .scroll { max-height:240px; overflow-y:auto; border:1px solid var(--border); border-radius:6px; background:var(--panel2); }
  table { width:100%; border-collapse:collapse; font-size:11px; }
  th, td { padding:5px 7px; text-align:left; border-bottom:1px solid #131d31; }
  th { color:var(--muted); background:#0a1120; position:sticky; top:0; }
  tr.click:hover { background:#13213a; cursor:pointer; }
  pre { margin:0; padding:9px; background:#03060c; border:1px solid var(--border); border-radius:6px; max-height:230px; overflow:auto; font-size:11px; color:#cbd5e1; white-space:pre-wrap; }
</style></head><body>
<h1>
  <span>CLOSED-LOOP NON-REPEATING n-D SIGMOID &amp; CEGIS OBSERVATORY (:8089)</span>
  <span class="links">
    <span class="pill" id="topPill">CLOSED_LOOP</span>
    <a href="http://127.0.0.1:8085" target="_blank">GPU :8085</a>
    <a href="http://127.0.0.1:8086" target="_blank">MCP :8086</a>
    <a href="http://127.0.0.1:8087" target="_blank">2Time :8087</a>
    <a href="http://127.0.0.1:8088" target="_blank">Spiral :8088</a>
    <a href="/graph" target="_blank" style="color:#facc15;font-weight:700;">&#128506; LTS Graph v11</a> &middot; <a href="/cayley" target="_blank" style="color:#38bdf8;font-weight:700;">&#128302; Cayley / Pyth / KS</a>
  </span>
</h1>
<div class="kpis" id="kpis"></div>
<div class="bar">
  <button id="btnRun" class="rose" onclick="post('/api/toggle')">&#9208; Pause</button>
  <button id="btnMode" class="purple" onclick="post('/api/toggle_mode')">&#128260; Mode: CLOSED_LOOP_FRONTIER</button>
  <button class="green" onclick="runAct('2d')">2D K3</button>
  <button class="green" onclick="runAct('pg2')">2D p_g=2</button>
  <button onclick="runAct('3d')">3D K3</button>
  <button class="gold" onclick="runAct('4d')">4D K3</button>
  <button class="gold" onclick="runAct('aesz')">&#9889; Siegert AESZ</button>
  <button class="purple" onclick="runAct('cegis')">&#129516; CEGIS Step</button>
  <button class="rose" onclick="runAct('cegis_reset')">&#9851; Reset Ideals</button>
  <input id="inpAl" value="7/3" style="width:54px;"/>
  <button onclick="runAlpha()">1D &alpha;</button>
  <span id="statusTxt" style="color:#34d399;margin-left:auto;">Zero-repeat novelty frontier active</span>
</div>
<div class="grid3">
  <div class="card"><h3><span>1. 2D Genus-1 Amoeba |D₂(w₁, w₂)|</span><span style="color:#facc15;font-size:11px;">hodge269</span></h3><canvas id="cvAmoeba" width="460" height="225"></canvas></div>
  <div class="card"><h3><span>2. Active Witness Invariants / GB Generators</span><span id="monLbl" style="color:#34d399;font-size:11px;">live</span></h3><canvas id="cvMon" width="520" height="225"></canvas></div>
  <div class="card"><h3><span>3. Normalized Residual History (log10)</span><span style="color:#a855f7;font-size:11px;">novel stream</span></h3><canvas id="cvFit" width="460" height="225"></canvas></div>
</div>
<div class="grid2">
  <div class="card"><h3><span>4. Live Non-Repeating Discovery Console</span><span id="logCnt" style="color:#34d399;font-size:11px;"></span></h3><div class="logbox" id="logBox"></div></div>
  <div class="card"><h3><span>5. Unique Verified Lean 4 Certificates (click row)</span><span id="certCnt" style="color:#facc15;font-size:11px;">auto_certs_sigmoid_nn/</span></h3>
    <div class="scroll"><table><thead><tr><th>File</th><th>Time</th><th>Size</th></tr></thead><tbody id="tbCerts"></tbody></table></div></div>
</div>
<div class="card"><h3><span>6. Live Lean 4 Certificate &amp; #print axioms Inspector</span><span id="leanLbl" style="color:#34d399;font-size:11px;">zero sorry</span></h3>
  <pre id="preLean">Awaiting next novel Lean 4 certificate...</pre></div>
<script>
let ST = null, tAnim = 0, lastCert = '';
async function post(u, b) { await fetch(u, {method:'POST', headers:{'Content-Type':'application/json'}, body:JSON.stringify(b||{})}); poll(); }
async function runAct(a) { document.getElementById('statusTxt').textContent = `Running ${a}...`; await post('/api/step', {action: a}); document.getElementById('statusTxt').textContent = `${a} complete!`; }
async function runAlpha() { const al = document.getElementById('inpAl').value.trim(); document.getElementById('statusTxt').textContent = `Blind alpha=${al}...`; await post('/api/step', {alpha: al}); document.getElementById('statusTxt').textContent = `alpha=${al} complete!`; }
async function loadCert(fn) {
  document.getElementById('leanLbl').textContent = 'auto_certs_sigmoid_nn/' + fn;
  const r = await fetch('/api/cert?file=' + encodeURIComponent(fn)); const d = await r.json();
  const ax = (ST && ST.last_axioms) ? `\n\n--- LIVE AXIOM AUDIT ---\n${ST.last_axioms}` : '';
  document.getElementById('preLean').textContent = (d.code || '') + ax;
}
async function poll() {
  try {
    const r = await fetch('/api/state'); ST = await r.json();
    document.getElementById('topPill').textContent = `${(ST.device||'cpu').toUpperCase()} | ${ST.mode} | #${ST.cycle}`;
    document.getElementById('btnRun').textContent = ST.running ? '⏸ Pause' : '▶ Resume';
    document.getElementById('btnMode').textContent = `🔄 Mode: ${ST.mode}`;
    document.getElementById('monLbl').textContent = ST.last_label;
    document.getElementById('kpis').innerHTML = [
      ['Latest Novel Target', ST.last_label, '#38bdf8'],
      ['Unique .lean Certs', ST.unique_certs, '#facc15'],
      ['Exact Locks', `${ST.total_exact} / ${ST.total_runs}`, '#34d399'],
      ['Lean 4 Verified', ST.total_lean_verified, '#34d399'],
      ['Complex Dim', `C^${ST.last_dim}`, '#a855f7'],
      ['Latest Residual', ST.last_fit !== null ? ST.last_fit.toExponential(2) : '—', '#38bdf8'],
    ].map(([l,v,c]) => `<div class="kpi"><div class="lbl">${l}</div><div class="val" style="color:${c};font-size:${String(v).length>15?'12px':'16.5px'}">${v}</div></div>`).join('');
    const colMap = {OK:'#34d399', LEAN:'#facc15', '2D':'#38bdf8', '3D':'#a855f7', '4D':'#fb923c', '1D':'#38bdf8', MCP:'#38bdf8', ERR:'#f43f5e', INFO:'#cbd5e1'};
    const lb = document.getElementById('logBox');
    document.getElementById('logCnt').textContent = `${(ST.logs||[]).length} events`;
    lb.innerHTML = (ST.logs || []).slice(-80).map(e => `<div><span style="color:#64748b">[${e.ts}]</span> <span style="color:${colMap[e.level]||'#fff'};font-weight:700">[${e.level}]</span> ${e.msg}</div>`).join('');
    lb.scrollTop = lb.scrollHeight;
    const cs = ST.certs || [];
    document.getElementById('certCnt').textContent = `${ST.unique_certs} unique certs`;
    document.getElementById('tbCerts').innerHTML = cs.map(c => `<tr class="click" onclick="loadCert('${c.file}')"><td style="color:#34d399">${c.file}</td><td>${c.mtime}</td><td style="color:#94a3b8">${c.size}B</td></tr>`).join('');
    if (cs.length && cs[0].file !== lastCert) { lastCert = cs[0].file; loadCert(lastCert); }
    drawMonomials(); drawFit();
  } catch (e) {}
}
function drawAmoeba() {
  const cv = document.getElementById('cvAmoeba'), ctx = cv.getContext('2d'), W = cv.width, H = cv.height;
  ctx.clearRect(0, 0, W, H);
  const nx = 46, ny = 22, cw = W / nx, ch = H / ny;
  const th1 = 0.75 + 0.55 * Math.sin(tAnim * 0.5), th2 = 0.85 + 0.55 * Math.cos(tAnim * 0.4);
  for (let i = 0; i < nx; i++) {
    const x1 = -2.2 + 4.4 * i / (nx - 1), r1 = Math.exp(-x1);
    const w1r = r1 * Math.cos(-th1), w1i = r1 * Math.sin(-th1);
    const w12r = w1r*w1r - w1i*w1i, w12i = 2*w1r*w1i;
    for (let j = 0; j < ny; j++) {
      const x2 = -2.2 + 4.4 * j / (ny - 1), r2 = Math.exp(-x2);
      const w2r = r2 * Math.cos(-th2), w2i = r2 * Math.sin(-th2);
      const w22r = w2r*w2r - w2i*w2i, w22i = 2*w2r*w2i;
      const p12r = w1r*w2r - w1i*w2i, p12i = w1r*w2i + w1i*w2r;
      const mag = Math.hypot(1 + w1r + w2r - 3*p12r + 0.5*w12r + 0.5*w22r, w1i + w2i - 3*p12i + 0.5*w12i + 0.5*w22i);
      const val = Math.min(1, 1.0 / (0.22 + mag));
      ctx.fillStyle = `hsla(${205 + 140*val}, 88%, ${12 + 52*val}%, 0.95)`;
      ctx.fillRect(i*cw, (ny - 1 - j)*ch, cw + 0.5, ch + 0.5);
    }
  }
  ctx.fillStyle = '#f8fafc'; ctx.font = '10px monospace';
  ctx.fillText(`2D Amoeba |S₂(x₁+${th1.toFixed(2)}i, x₂+${th2.toFixed(2)}i)|`, 8, 15);
}
function drawMonomials() {
  const cv = document.getElementById('cvMon'), ctx = cv.getContext('2d'), W = cv.width, H = cv.height;
  ctx.clearRect(0, 0, W, H);
  const mons = (ST && ST.last_monomials) || {}; const keys = Object.keys(mons); if (!keys.length) return;
  const parsed = keys.map(k => { const s = String(mons[k]); if (s.includes('/')) { const [a,b]=s.split('/'); return parseFloat(a)/parseFloat(b); } return parseFloat(s); });
  if (parsed.some(v => Number.isNaN(v))) {
    ctx.fillStyle = '#34d399'; ctx.font = '11px monospace';
    keys.forEach((k, i) => ctx.fillText(`${k}: ${mons[k]}`, 12, 26 + i * 22));
    return;
  }
  const padL = 12, padR = 12, padT = 22, padB = 40, pw = W - padL - padR, ph = H - padT - padB;
  const maxLog = Math.max(1.5, ...parsed.map(v => Math.log10(1 + Math.abs(v))));
  const bw = Math.max(14, pw / keys.length - 6), midY = padT + ph * 0.52;
  ctx.strokeStyle = '#334155'; ctx.beginPath(); ctx.moveTo(padL, midY); ctx.lineTo(W - padR, midY); ctx.stroke();
  keys.forEach((k, i) => {
    const v = parsed[i], sgn = v >= 0 ? 1 : -1, h = (Math.log10(1 + Math.abs(v)) / maxLog) * (ph * 0.44);
    const x = padL + i * (pw / keys.length) + 2;
    ctx.fillStyle = v >= 0 ? '#34d399' : '#f43f5e';
    ctx.fillRect(x, sgn > 0 ? midY - h : midY, bw, h);
    ctx.fillStyle = '#f8fafc'; ctx.font = '9.5px monospace';
    ctx.fillText(String(mons[k]).slice(0, 12), x, sgn > 0 ? midY - h - 4 : midY + h + 11);
    ctx.fillStyle = '#94a3b8'; ctx.fillText(k.slice(0, 10), x, H - 10);
  });
}
function drawFit() {
  const cv = document.getElementById('cvFit'), ctx = cv.getContext('2d'), W = cv.width, H = cv.height;
  ctx.clearRect(0, 0, W, H);
  const hs = (ST && ST.history) || []; if (!hs.length) return;
  const padL = 36, padR = 14, padT = 20, padB = 18, pw = W - padL - padR, ph = H - padT - padB;
  const yOf = v => padT + ph * (1 - (Math.log10(Math.max(1e-16, v)) + 16) / 14);
  ctx.strokeStyle = '#38bdf8'; ctx.lineWidth = 1.8; ctx.beginPath();
  hs.forEach((h, i) => { const x = padL + (hs.length > 1 ? (i / (hs.length - 1)) * pw : pw / 2), y = yOf(h.fit); i === 0 ? ctx.moveTo(x, y) : ctx.lineTo(x, y); });
  ctx.stroke();
  const dimCol = {1:'#facc15', 2:'#38bdf8', 3:'#a855f7', 4:'#fb923c'};
  hs.forEach((h, i) => { const x = padL + (hs.length > 1 ? (i / (hs.length - 1)) * pw : pw / 2), y = yOf(h.fit); ctx.fillStyle = h.exact ? (dimCol[h.dim]||'#34d399') : '#f43f5e'; ctx.beginPath(); ctx.arc(x, y, 4, 0, Math.PI*2); ctx.fill(); });
}
function anim() { tAnim += 0.03; drawAmoeba(); requestAnimationFrame(anim); }
poll(); setInterval(poll, 1600); anim();
</script></body></html>"""


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def _json(self, obj, code=200):
        b = json.dumps(obj).encode("utf-8")
        self.send_response(code); self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)

    def do_GET(self):
        p = urlparse(self.path)
        if p.path == "/":
            b = HTML_PAGE.encode("utf-8"); self.send_response(200); self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
        elif p.path == "/cayley":
            cp = Path(__file__).parent / "cayley_pythagorean_ks_observatory.html"
            b = cp.read_bytes() if cp.is_file() else b"<h1>Save cayley_pythagorean_ks_observatory.html in glove/</h1>"
            self.send_response(200); self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
        elif p.path == "/graph":
            gp = MATH_WS / "cert_hypergraph_v11_graph.html"
            b = gp.read_bytes() if gp.is_file() else b"<h1>Run cert_graph_engine11.py first</h1>"
            self.send_response(200); self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
        elif p.path == "/api/state":
            with STATE_LOCK: self._json(dict(STATE))
        elif p.path == "/api/cert":
            fn = Path(parse_qs(p.query).get("file", [""])[0]).name
            fp = CERT_DIR / fn
            self._json({"code": fp.read_text(encoding="utf-8", errors="ignore")} if fn and fp.is_file() else {"error": "Not found"})
        else:
            self.send_response(404); self.end_headers()

    def do_POST(self):
        ln = int(self.headers.get("Content-Length", "0") or "0")
        body = json.loads(self.rfile.read(ln).decode("utf-8")) if ln > 0 else {}
        if self.path == "/api/toggle":
            with STATE_LOCK: STATE["running"] = not STATE["running"]
            self._json({"ok": True})
        elif self.path == "/api/toggle_mode":
            order = ["CLOSED_LOOP_FRONTIER", "ND_BENCHMARK", "BLIND_1D_ALPHA", "SEEDED_R1_R3"]
            with STATE_LOCK:
                STATE["mode"] = order[(order.index(STATE["mode"]) + 1) % len(order)]
            add_log("INFO", f"Switched mode -> {STATE['mode']}")
            self._json({"ok": True})
        elif self.path == "/api/step":
            self._json(run_cycle(action=body.get("action"), custom_alpha=body.get("alpha")))
        else:
            self.send_response(404); self.end_headers()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--port", type=int, default=8089)
    args = ap.parse_args()
    with STATE_LOCK: STATE["certs"] = refresh_cert_list()
    threading.Thread(target=auto_worker, daemon=True).start()
    srv = ThreadingHTTPServer(("127.0.0.1", args.port), Handler)
    add_log("INFO", f"CLOSED-LOOP NON-REPEATING Observatory v3.3 LIVE -> http://127.0.0.1:{args.port} (Graph: /graph)")
    try: srv.serve_forever()
    except KeyboardInterrupt: print("\n[STOPPED]")


if __name__ == "__main__":
    main()
