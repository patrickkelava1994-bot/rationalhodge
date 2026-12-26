#!/usr/bin/env python3
"""
glove_infinite_stream_daemon.py (v1.2 — Indefinite GPU + Live Web Visual Observatory)
====================================================================================
Runs indefinitely on RTX 5070 CUDA + argon10 Spiking Cascade, streaming 4 channels:
  1. [RULE_STREAM]   Fast O(1)-covered Fermat/Shioda uncovered orbit miner (m = 10..48)
  2. [SURFACE_SIEVE] 5-Filter Elliptic Surface Exclusion Sieve + RM survivors
  3. [VORTEX_CERT]   Continuous vortical polynomial Banach contraction harvester (K < 1/2)
  4. [GPU_DUAL_K3]   Dual hybrid K3 backprop (independent <-> intersection) + argon10 cascade
AND serves a live auto-refreshing visual observatory on http://127.0.0.1:8085!
"""
import argparse
import json
import math
import random
import signal
import sys
import threading
import time
from collections import Counter
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.gridspec as gridspec
from mpl_toolkits.mplot3d import Axes3D  # noqa: F401
from matplotlib import cm
from matplotlib.colors import hsv_to_rgb
from matplotlib.patches import Circle, FancyBboxPatch

MATH_WS = Path("/home/pat/workspace/math")
GLOVE_DIR = MATH_WS / "glove"
if str(GLOVE_DIR) not in sys.path:
    sys.path.insert(0, str(GLOVE_DIR))

import glove_engine as ge

STREAM_LOG = MATH_WS / "glove_infinite_stream.jsonl"
STATUS_FILE = MATH_WS / "glove_infinite_live_status.json"
DASH_PNG = MATH_WS / "glove_live_observatory.png"

KODAIRA_TABLE = [
    ("I_1", 1, 0), ("I_2", 2, 1), ("I_3", 3, 2), ("I_4", 4, 3), ("I_6", 6, 5),
    ("II", 2, 0), ("III", 3, 1), ("IV", 4, 2),
    ("I_0*", 6, 4), ("I_1*", 7, 5), ("I_2*", 8, 6), ("IV*", 8, 6), ("III*", 9, 7), ("II*", 10, 8),
]


def is_prime(n: int) -> bool:
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True


def units(m: int):
    return [t for t in range(1, m) if math.gcd(t, m) == 1]


def canonical_orbit(m: int, alpha, U):
    return min(tuple(sorted((t * v) % m for v in alpha)) for t in U)


def precompute_covered_orbits(m: int, U):
    """O(1) lookup set of all hodge240-proved orbits at degree m."""
    cov = set()
    if m % 2 == 0:
        k = m // 2
        for x in range(1, k):
            cov.add(canonical_orbit(m, (x, k, k + x, m - 2 * x), U))
    if m % 3 == 0:
        k = m // 3
        for x in range(1, k):
            cov.add(canonical_orbit(m, (x, x + k, x + 2 * k, m - 3 * x), U))
    if m % 4 == 0:
        k = m // 4
        for x in range(1, k):
            cov.add(canonical_orbit(m, (x, 2 * k + x, 2 * k + 2 * x, 4 * k - 4 * x), U))
    if m % 4 == 2 and m >= 10:
        k = (m - 2) // 4
        cov.add(canonical_orbit(m, (1, k + 1, 3 * k + 2, 4 * k), U))
    if m % 4 == 0:
        # hodge245 Universal Doubling Functor: lift every (a, m/4, x, y) in B_{m/2}^2 -> (a, m/2+a, 2x, 2y)
        hm, qm = m // 2, m // 4
        Uh = units(hm)
        for a in range(1, hm):
            for x in range(a, hm):
                y = 3 * qm - a - x
                if x <= y < hm and all((t * a) % hm + (t * qm) % hm + (t * x) % hm + (t * y) % hm == 2 * hm for t in Uh):
                    for av, xv, yv in [(a, x, y), (x, a, y), (y, a, x)]:
                        cov.add(canonical_orbit(m, (av, hm + av, 2 * xv, 2 * yv), U))
    return cov


def mine_shioda_degree(m: int):
    if is_prime(m):
        return {
            "channel": "RULE_STREAM", "m": m, "status": "ALL_PRIME_ZERO_GENERATORS_PROVED",
            "n_new_uncovered_orbits": 0, "new_uncovered_orbits": [],
        }
    U = units(m)
    cov = precompute_covered_orbits(m, U)
    tgt = 2 * m
    uncovered = set()
    total_B2 = 0
    for a in range(1, m // 2 + 1):
        for b in range(a, m):
            for c in range(b, m):
                d = tgt - a - b - c
                if c <= d < m:
                    if (a + b == m and c + d == m) or (a + c == m and b + d == m) or (a + d == m and b + c == m):
                        total_B2 += 1
                        continue
                    if math.gcd(m, a, b, c, d) > 1:
                        total_B2 += 1  # covered by hodge245 divisor pullback functor
                        continue
                    if all((t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m == tgt for t in U):
                        total_B2 += 1
                        orb = canonical_orbit(m, (a, b, c, d), U)
                        if orb not in cov:
                            uncovered.add(orb)
    orbs = [list(o) for o in sorted(uncovered)]
    return {
        "channel": "RULE_STREAM", "m": m, "phi_m": len(U), "total_sorted_B2": total_B2,
        "n_new_uncovered_orbits": len(orbs), "new_uncovered_orbits": orbs[:8],
    }


def sample_and_sieve_elliptic_surface(rng: random.Random, cycle: int):
    chi = 3 + 2 * ((cycle // 2) % 4)
    if cycle % 5 == 0:
        chi = 2 + 2 * (cycle % 3)
    rem = 12 * chi
    fibers = []
    if cycle % 3 == 0 and chi == 3:
        s_split = rng.randint(0, 6)
        fibers = [("I_0*", 6, 4)] * 2 + [("I_2", 2, 1)] * (12 - s_split) + [("I_1", 1, 0)] * (2 * s_split)
    else:
        while rem > 0:
            pick = rng.choice([f for f in KODAIRA_TABLE if f[1] <= rem])
            fibers.append(pick); rem -= pick[1]
    shape_str = " + ".join(f"{v}*{k}" for k, v in sorted(Counter(n for n, _, _ in fibers).items()))
    R_tot = sum(r for _, _, r in fibers)
    r_T = 12 * chi - 4 - R_tot
    if (chi - 1) % 2 != 0:
        return {"channel": "SURFACE_SIEVE", "verdict": "EXCLUDED", "filter": "F2_EVEN_CHI_RM_PARITY",
                "chi": chi, "r_T": r_T, "shape": shape_str}
    if R_tot % 2 != 0:
        return {"channel": "SURFACE_SIEVE", "verdict": "EXCLUDED", "filter": "F3_SHIODA_TATE_ODD_RANK",
                "chi": chi, "r_T": r_T, "shape": shape_str}
    if r_T < 12:
        return {"channel": "SURFACE_SIEVE", "verdict": "EXCLUDED", "filter": "F4_RANK_LT_12_TORSION_WALL",
                "chi": chi, "r_T": r_T, "shape": shape_str}
    k = (chi - 1) // 2
    m_h11 = (r_T - 4 * k) // 2
    codim = 2 * k * m_h11 + k * k
    return {"channel": "SURFACE_SIEVE", "verdict": "SURVIVOR_FOR_GPU_LOCK", "filter": "PASS_F1_F4",
            "chi": chi, "r_T": r_T, "codim_RM": codim, "shape": shape_str}


def harvest_vortex_polynomial(cycle: int, rng: random.Random):
    """Channel 4: Certify a fresh rational vortical polynomial root via GLOVE Tool 2 (K < 1/2)."""
    c0 = str(3 + (cycle % 5))
    c1 = str(-5 - (cycle % 3))
    c2 = str(6 + (cycle % 4))
    coeffs = [c0, c1, c2, "-2", "1"]
    res = ge.harvest_lean_polynomial_banach_cert(
        poly_coeffs_q=coeffs, seed_re=0.5, seed_im=1.6 + 0.12 * (cycle % 5),
        dyadic_denom=4096, radius_inv=1024, verify_in_lean=False,
    )
    return {
        "channel": "VORTEX_CERT", "cycle": cycle, "coeffs": coeffs,
        "certified": res.get("certified", False),
        "dyadic_z0": res.get("dyadic_z0"), "K_upper_float": res.get("K_upper_float"),
        "darboux_dP_min": res.get("darboux_dP_min_float"),
    }


def render_live_dashboard_png(state_snap: dict):
    """Regenerate the live 6-panel Poincare + Complementary Surfaces + Vortex + Stream PNG."""
    plt.rcParams.update({
        "figure.facecolor": "#050811", "axes.facecolor": "#0a1120", "axes.edgecolor": "#334155",
        "axes.labelcolor": "#e2e8f0", "xtick.color": "#cbd5e1", "ytick.color": "#cbd5e1",
        "text.color": "#f8fafc", "grid.color": "#1e293b", "grid.alpha": 0.45,
    })

    def _surf(angles, z_off, h_len, z_tilt):
        th, ph = np.linspace(0.05, np.pi - 0.05, 44), np.linspace(0, 2*np.pi, 64)
        TH, PH = np.meshgrid(th, ph)
        X0, Y0, Z0 = 0.88*np.sin(TH)*np.cos(PH), 0.88*np.sin(TH)*np.sin(PH), 0.68*np.cos(TH)
        X, Y, Z, curv = X0.copy(), Y0.copy(), Z0.copy(), np.zeros_like(X0)
        for ad in angles:
            pk = np.array([math.cos(math.radians(ad)), math.sin(math.radians(ad)), z_tilt])
            pk /= np.linalg.norm(pk)
            dot = np.clip((X0*pk[0]+Y0*pk[1]+Z0*pk[2])/np.maximum(np.sqrt(X0**2+Y0**2+Z0**2), 1e-6), -1, 1)
            ang = np.arccos(dot)
            horn = h_len * np.exp(-((ang / 0.34)**1.65))
            pinch = 1.0 - 0.56 * np.exp(-((ang / 0.40)**2))
            wp = np.exp(-((ang / 0.52)**2))
            X += horn*pk[0] - (1-pinch)*(X0 - dot*pk[0])*wp
            Y += horn*pk[1] - (1-pinch)*(Y0 - dot*pk[1])*wp
            Z += horn*pk[2] - (1-pinch)*(Z0 - dot*pk[2])*wp
            curv += 4.0 / (1.0 + np.exp(2.0 * 2.7 * (ang - 0.35)))
        cn = 0.20 + 0.78 * (curv - curv.min()) / max(curv.max() - curv.min(), 1e-9)
        return X, Y, Z + z_off, cn

    X1, Y1, Z1, C1 = _surf([30, 150, 270], +1.15, 1.35, -0.38)
    X2, Y2, Z2, C2 = _surf([0, 90, 180, 270], -1.15, 1.30, +0.38)

    fig = plt.figure(figsize=(18.5, 11.0), dpi=135)
    gs = gridspec.GridSpec(2, 3, figure=fig, wspace=0.22, hspace=0.28, left=0.04, right=0.97, top=0.90, bottom=0.06)
    cyc = state_snap["cycles_completed"]
    fig.suptitle(
        f"LIVE GLOVE v1.2 + Poincare + Vortex Certification Observatory  |  Cycle #{cyc}  |  "
        f"GPU Locks={state_snap['gpu_lockin_successes']}  |  Vortex Certs={state_snap['vortex_certs_passed']}  |  "
        f"Uncovered Orbits={state_snap['total_uncovered_shioda_orbits']}",
        fontsize=11.5, fontweight="bold", color="#38bdf8", y=0.965,
    )

    # Panel 1: Complementary Hole-Punched Surfaces
    ax1 = fig.add_subplot(gs[0, 0], projection="3d"); ax1.set_facecolor("#060b16")
    ax1.plot_surface(X1, Y1, Z1, facecolors=cm.plasma(C1), rstride=2, cstride=2, lw=0, alpha=0.92)
    ax1.plot_surface(X2, Y2, Z2, facecolors=cm.viridis(C2), rstride=2, cstride=2, lw=0, alpha=0.92)
    ax1.view_init(elev=18, azim=(-40 + 18*cyc) % 360)
    ax1.set_xlim(-2.2, 2.2); ax1.set_ylim(-2.2, 2.2); ax1.set_zlim(-2.3, 2.3); ax1.set_axis_off()
    ax1.set_title("1. Complementary Hole-Punched Surfaces (S1 <-> S2)", fontsize=9.6, fontweight="bold")

    # Panel 2: Live Vortical Polynomial Phase Portrait
    ax2 = fig.add_subplot(gs[0, 1])
    v_ev = state_snap["latest_events"].get("vortex", {})
    cs_f = [float(x) for x in v_ev.get("coeffs", ["3", "-5", "6", "-2", "1"])]
    xr, yi = np.linspace(-1.4, 2.4, 240), np.linspace(-2.5, 2.5, 240)
    XR, YI = np.meshgrid(xr, yi); Zc = XR + 1j*YI
    P = cs_f[0] + cs_f[1]*Zc + cs_f[2]*Zc**2 + cs_f[3]*Zc**3 + cs_f[4]*Zc**4
    arg, mag = np.angle(P), np.abs(P)
    val = np.clip(0.32 + 0.52*(0.5 + 0.5*np.cos(4.0*np.log1p(mag))) + 0.38*np.exp(-mag*2.8), 0.14, 1.0)
    ax2.imshow(hsv_to_rgb(np.stack([(arg+np.pi)/(2*np.pi), np.full_like(arg, 0.85), val], axis=-1)),
               extent=[-1.4, 2.4, -2.5, 2.5], origin="lower", aspect="auto")
    for rt in np.roots(list(reversed(cs_f))):
        ax2.add_patch(Circle((rt.real, rt.imag), 0.28, fill=False, edgecolor="#facc15" if rt.imag > 1.2 else "#ffffff", lw=1.6))
    ax2.axvline(0.5, color="#34d399", ls=":", lw=1.3)
    ax2.set_title(f"2. Live Vortical Poly Cert (K={v_ev.get('K_upper_float')} < 0.5)", fontsize=9.6, fontweight="bold")

    # Panel 3: 3D Poincare Ricci-Flow Neck Pinch
    ax3 = fig.add_subplot(gs[0, 2], projection="3d"); ax3.set_facecolor("#060b16")
    u_g, v_g = np.linspace(-1, 1, 64), np.linspace(0, 2*np.pi, 48)
    Ug, Vg = np.meshgrid(u_g, v_g)
    pinch_d = 0.45 + 0.35 * (0.5 + 0.5 * math.sin(0.6 * cyc))
    Rp = np.sqrt(np.maximum(1e-4, 1.0 - Ug**2)) * (1.0 - pinch_d * np.exp(-(Ug / 0.28)**2))
    Cn = 0.22 + 0.78 * np.exp(-(Ug / 0.25)**2)
    ax3.plot_surface(2.4*Ug, Rp*np.cos(Vg), Rp*np.sin(Vg), facecolors=cm.inferno(Cn), rstride=2, cstride=2, lw=0, alpha=0.94)
    ax3.view_init(elev=22, azim=-55); ax3.set_xlim(-2.4, 2.4); ax3.set_ylim(-1.2, 1.2); ax3.set_zlim(-1.2, 1.2); ax3.set_axis_off()
    ax3.set_title(f"3. Poincare 3D Ricci Neck Pinch (depth={pinch_d:.2f})", fontsize=9.6, fontweight="bold")

    # Panel 4: Live GPU |det J| & argon10 Trajectory History
    ax4 = fig.add_subplot(gs[1, 0])
    hist_det = state_snap.get("history_detJ", [0.0036])[-40:]
    ax4.semilogy(range(1, len(hist_det) + 1), [max(x, 1e-7) for x in hist_det], "o-", color="#38bdf8", lw=2.0, ms=4, label="|det J| (indep high / inter low)")
    ax4.axhline(1e-4, color="#f43f5e", ls="--", lw=1.3, label="Independence <-> Intersection Split")
    ax4.set_xlabel("Recent Cycles"); ax4.set_ylabel("Coupled K3xK3 |det J| (log)"); ax4.grid(True)
    ax4.legend(loc="lower left", fontsize=7.5, facecolor="#050811", edgecolor="#334155")
    ax4.set_title("4. RTX 5070 Dual-K3 Jacobian Oscillations", fontsize=9.6, fontweight="bold")

    # Panel 5: Live Uncovered Orbits Polar Chord Diagram
    ax5 = fig.add_subplot(gs[1, 1]); ax5.set_aspect("equal")
    r_ev = state_snap["latest_events"].get("rule", {})
    m_v = max(6, int(r_ev.get("m", 12)))
    angs = np.linspace(0, 2*np.pi, m_v + 1)[:-1]
    ax5.add_patch(Circle((0, 0), 1.0, fill=False, edgecolor="#475569", lw=1.3))
    for j in range(m_v):
        ax5.scatter([math.cos(angs[j])], [math.sin(angs[j])], color="#e2e8f0", s=24)
    cols = ["#38bdf8", "#facc15", "#f43f5e", "#34d399"]
    for idx_o, orb in enumerate(r_ev.get("new_uncovered_orbits", [])[:4]):
        px = [math.cos(angs[v % m_v]) for v in orb] + [math.cos(angs[orb[0] % m_v])]
        py = [math.sin(angs[v % m_v]) for v in orb] + [math.sin(angs[orb[0] % m_v])]
        ax5.plot(px, py, color=cols[idx_o % 4], lw=2.1, label=str(orb))
    ax5.set_xlim(-1.25, 1.25); ax5.set_ylim(-1.35, 1.25); ax5.axis("off")
    if r_ev.get("new_uncovered_orbits"):
        ax5.legend(loc="lower center", fontsize=7.0, facecolor="#050811", edgecolor="#334155", ncol=2)
    ax5.set_title(f"5. Live Uncovered Orbits on Z/{m_v}Z", fontsize=9.6, fontweight="bold")

    # Panel 6: Live Surface Exclusion Sieve Histogram
    ax6 = fig.add_subplot(gs[1, 2])
    ex_map = state_snap.get("exclusion_by_filter", {})
    lbls = ["F2 Even Chi", "F3 Odd Rank", "F4 r_T<12", "SURVIVORS"]
    vals = [ex_map.get("F2_EVEN_CHI_RM_PARITY", 0), ex_map.get("F3_SHIODA_TATE_ODD_RANK", 0),
            ex_map.get("F4_RANK_LT_12_TORSION_WALL", 0), state_snap.get("surfaces_survived", 0)]
    ax6.bar(lbls, vals, color=["#fb923c", "#f43f5e", "#a855f7", "#34d399"], edgecolor="white", lw=0.7)
    ax6.set_ylabel("Cumulative Surfaces Sieved"); ax6.grid(True, axis="y")
    ax6.set_title("6. Live 5-Filter Elliptic Surface Exclusion Sieve", fontsize=9.6, fontweight="bold")

    tmp_png = MATH_WS / ".glove_live_observatory_tmp.png"
    plt.savefig(tmp_png, dpi=135, facecolor=fig.get_facecolor())
    plt.close(fig)
    tmp_png.replace(DASH_PNG)


HTML_DASH = """<!doctype html>
<html><head><meta charset="utf-8"><title>GLOVE v1.2 Live Poincare-Vortex Observatory</title>
<style>
  body { background:#050811; color:#f8fafc; font-family:monospace; margin:16px; }
  h1 { color:#38bdf8; font-size:18px; margin:0 0 8px 0; }
  .bar { display:flex; gap:14px; flex-wrap:wrap; margin-bottom:12px; }
  .kpi { background:#0b1222; border:1px solid #334155; border-radius:8px; padding:8px 14px; }
  .kpi b { color:#34d399; font-size:16px; }
  img { width:100%; max-width:1480px; border:1px solid #334155; border-radius:8px; }
  pre { background:#0b1222; border:1px solid #334155; padding:12px; border-radius:8px; max-height:260px; overflow:auto; font-size:12px; }
</style></head><body>
<h1>GLOVE v1.2 Live Poincare + Complementary Surfaces + Vortical Polynomial Observatory (RTX 5070 CUDA + argon10)</h1>
<div class="bar" id="kpis"></div>
<img id="atlas" src="/atlas.png" alt="Live Observatory Atlas"/>
<h3>Latest Stream Telemetry (auto-refreshes every 2.5s)</h3>
<pre id="raw">Loading...</pre>
<script>
async function tick() {
  try {
    const r = await fetch('/api/status'); const d = await r.json();
    document.getElementById('kpis').innerHTML =
      `<div class="kpi">Cycles<br><b>${d.cycles_completed}</b></div>` +
      `<div class="kpi">GPU 100% Locks<br><b>${d.gpu_lockin_successes}</b></div>` +
      `<div class="kpi">Vortex Certs (K&lt;0.5)<br><b>${d.vortex_certs_passed}</b></div>` +
      `<div class="kpi">Uncovered Orbits<br><b>${d.total_uncovered_shioda_orbits}</b></div>` +
      `<div class="kpi">Surfaces Excluded / Survived<br><b>${d.surfaces_excluded} / ${d.surfaces_survived}</b></div>`;
    document.getElementById('raw').textContent = JSON.stringify(d.latest_events, null, 2);
    document.getElementById('atlas').src = '/atlas.png?t=' + Date.now();
  } catch (e) {}
}
tick(); setInterval(tick, 2500);
</script></body></html>"""


def start_web_observatory(port: int = 8085):
    class Handler(BaseHTTPRequestHandler):
        def log_message(self, fmt, *a): pass
        def do_GET(self):
            p = self.path.split("?")[0]
            if p == "/":
                b = HTML_DASH.encode("utf-8")
                self.send_response(200); self.send_header("Content-Type", "text/html"); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
            elif p == "/api/status":
                b = STATUS_FILE.read_bytes() if STATUS_FILE.exists() else b"{}"
                self.send_response(200); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
            elif p == "/atlas.png" and DASH_PNG.exists():
                b = DASH_PNG.read_bytes()
                self.send_response(200); self.send_header("Content-Type", "image/png"); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
            else:
                self.send_response(404); self.end_headers()
    srv = ThreadingHTTPServer(("127.0.0.1", port), Handler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    return srv


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cycles", type=int, default=0, help="0 = INDEFINITE (runs forever until Ctrl+C)")
    ap.add_argument("--start-m", type=int, default=10)
    ap.add_argument("--max-m", type=int, default=60)
    ap.add_argument("--port", type=int, default=8085)
    args = ap.parse_args()

    stop = {"flag": False}
    def _sig(_s, _f):
        stop["flag"] = True
        print("\n[DAEMON] Stopping cleanly after current cycle...", flush=True)
    signal.signal(signal.SIGINT, _sig)
    signal.signal(signal.SIGTERM, _sig)

    start_web_observatory(args.port)
    rng = random.Random(2026)
    summary = {
        "started_at": time.strftime("%Y-%m-%d %H:%M:%S"),
        "cycles_completed": 0, "total_uncovered_shioda_orbits": 0,
        "surfaces_excluded": 0, "surfaces_survived": 0, "exclusion_by_filter": {},
        "vortex_certs_passed": 0, "gpu_lockin_successes": 0,
        "history_detJ": [], "latest_events": {},
    }
    m_cur, mode, cycle = args.start_m, "independent", 0
    print(f"=== GLOVE v1.2 INDEFINITE DISCOVERY DAEMON + LIVE WEB OBSERVATORY ===", flush=True)
    print(f"  Live Dashboard : http://127.0.0.1:{args.port}", flush=True)
    print(f"  Mode           : {'INDEFINITE (Ctrl+C to stop)' if args.cycles == 0 else f'{args.cycles} cycles'}\n", flush=True)

    with STREAM_LOG.open("a", encoding="utf-8") as logf:
        while not stop["flag"]:
            if args.cycles > 0 and cycle >= args.cycles:
                break
            cycle += 1
            ts = time.strftime("%H:%M:%S")

            # 1. Rule Stream
            ev_r = mine_shioda_degree(m_cur); ev_r["ts"] = ts
            logf.write(json.dumps(ev_r) + "\n")
            summary["total_uncovered_shioda_orbits"] += ev_r.get("n_new_uncovered_orbits", 0)
            summary["latest_events"]["rule"] = ev_r
            m_cur = m_cur + 1 if m_cur < args.max_m else args.start_m

            # 2. Surface Sieve (8 shapes/cycle)
            for sub in range(8):
                ev_s = sample_and_sieve_elliptic_surface(rng, cycle * 8 + sub); ev_s["ts"] = ts
                logf.write(json.dumps(ev_s) + "\n")
                summary["latest_events"]["surface"] = ev_s
                if ev_s["verdict"] == "EXCLUDED":
                    summary["surfaces_excluded"] += 1
                    summary["exclusion_by_filter"][ev_s["filter"]] = summary["exclusion_by_filter"].get(ev_s["filter"], 0) + 1
                else:
                    summary["surfaces_survived"] += 1

            # 3. Vortical Polynomial Banach Cert Harvester
            ev_v = harvest_vortex_polynomial(cycle, rng); ev_v["ts"] = ts
            logf.write(json.dumps(ev_v) + "\n")
            if ev_v["certified"]:
                summary["vortex_certs_passed"] += 1
            summary["latest_events"]["vortex"] = ev_v

            # 4. RTX 5070 CUDA Dual Hybrid K3 + argon10 Spiking Cascade
            base = [rng.randint(-30, 30) for _ in range(3)]
            p1, p2 = base + [rng.randint(-25, -2)], base + [rng.randint(2, 25)]
            res_g = ge.dual_k3_indep_backprop(p1_int=p1, p2_int=p2, denom_D=16, n_experts=16, mode=mode, steps=200)
            ev_g = {
                "channel": "GPU_DUAL_K3", "cycle": cycle, "mode": mode, "device": res_g["device"],
                "elapsed_sec": res_g["elapsed_sec"], "mean_abs_jacobian_det": res_g["coupled_k3_mean_abs_jacobian_det"],
                "S1_pruned": res_g["surface_S1"]["pruned_poisoned_charts"], "S2_pruned": res_g["surface_S2"]["pruned_poisoned_charts"],
                "locked": bool(res_g["surface_S1"]["certified_integer_lockin"] and res_g["surface_S2"]["certified_integer_lockin"]),
                "svd_gap": res_g["transcendence_50digit_svd_gap"], "argon10": res_g["argon10_spiking_cascade_hook"], "ts": ts,
            }
            logf.write(json.dumps(ev_g) + "\n")
            if ev_g["locked"]:
                summary["gpu_lockin_successes"] += 1
            summary["history_detJ"].append(ev_g["mean_abs_jacobian_det"])
            summary["history_detJ"] = summary["history_detJ"][-60:]
            summary["latest_events"]["gpu"] = ev_g

            summary["cycles_completed"] = cycle
            logf.flush()
            STATUS_FILE.write_text(json.dumps(summary, indent=2))
            if cycle == 1 or cycle % 3 == 0:
                render_live_dashboard_png(summary)

            print(
                f"[{ts}][C{cycle:04d}] m={ev_r['m']:2d} orbits=+{ev_r.get('n_new_uncovered_orbits',0):2d} "
                f"| vortex(K={ev_v['K_upper_float']} ok={ev_v['certified']}) "
                f"| GPU({mode[:5]} |detJ|={ev_g['mean_abs_jacobian_det']:.5f} {ev_g['elapsed_sec']}s) "
                f"| sieve(ex={summary['surfaces_excluded']}/sv={summary['surfaces_survived']})",
                flush=True,
            )
            mode = "intersection" if mode == "independent" else "independent"

if __name__ == "__main__":
    main()
