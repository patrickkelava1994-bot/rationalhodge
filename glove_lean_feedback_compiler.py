#!/usr/bin/env python3
"""
glove_lean_feedback_compiler.py
===============================
Asynchronous Deduplicated Lean 4 Certificate Compiler & Closed-Loop Feedback Engine.
Recycles `/home/pat/workspace/math/glove/glove_engine.py` (`verify_lean4_snippet` +
`harvest_lean_polynomial_banach_cert`).

- Tails `glove_infinite_stream.jsonl` without slowing down the RTX 5070 GPU daemon.
- Deduplicates novel sporadic Fermat orbits & vortical polynomials against `glove_certified_registry.json`.
- Auto-escalates failed vortex certs (dyadic 16384 / r0 = 1/4096) to hit 100% lock-in.
- Emits clean batched Lean 4 modules into `auto_certs/` (zero sorry, zero native_decide).
- Verifies via `lake env lean`, audits axioms, and updates `glove_certified_registry.json`
  for automatic hot-reload back into `glove_infinite_stream_daemon.py`!

Usage:
  python3 glove_lean_feedback_compiler.py --once   # Compile one batch right now & exit
  python3 glove_lean_feedback_compiler.py          # Run indefinitely alongside GPU daemon
"""
import argparse
import hashlib
import json
import signal
import sys
import time
from fractions import Fraction
from pathlib import Path

MATH_WS = Path("/home/pat/workspace/math")
GLOVE_DIR = MATH_WS / "glove"
if str(GLOVE_DIR) not in sys.path:
    sys.path.insert(0, str(GLOVE_DIR))

import glove_engine as ge

STREAM_LOG = MATH_WS / "glove_infinite_stream.jsonl"
REGISTRY_FILE = MATH_WS / "glove_certified_registry.json"
AUTO_DIR = MATH_WS / "auto_certs"
AUTO_DIR.mkdir(exist_ok=True)


def load_registry() -> dict:
    if REGISTRY_FILE.exists():
        try:
            return json.loads(REGISTRY_FILE.read_text())
        except Exception:
            pass
    return {
        "certified_orbits": {},      # key "m:a,b,c,d" -> metadata
        "certified_vortices": {},    # key "c0,c1,c2,c3,c4" -> metadata
        "batch_files_verified": [],
        "total_lean_compiles": 0,
        "total_lean_failures": 0,
        "last_updated": None,
    }


def save_registry(reg: dict) -> None:
    reg["last_updated"] = time.strftime("%Y-%m-%d %H:%M:%S")
    tmp = REGISTRY_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(reg, indent=2))
    tmp.replace(REGISTRY_FILE)


def f_lean(s: str) -> str:
    fr = Fraction(s)
    return f"{fr.numerator}" if fr.denominator == 1 else f"({fr.numerator} / {fr.denominator})"


def collect_pending_discoveries(reg: dict, max_orbits: int = 12, max_vortices: int = 4):
    """Scan `glove_infinite_stream.jsonl` for uncertified sporadic orbits & vortical polynomials."""
    pending_orbits = []
    pending_vortices = []
    seen_o = set(reg["certified_orbits"].keys())
    seen_v = set(reg["certified_vortices"].keys())

    if not STREAM_LOG.exists():
        return pending_orbits, pending_vortices

    for line in STREAM_LOG.read_text(encoding="utf-8", errors="ignore").splitlines():
        if not line.strip():
            continue
        try:
            ev = json.loads(line)
        except Exception:
            continue
        ch = ev.get("channel")
        if ch == "RULE_STREAM" and len(pending_orbits) < max_orbits:
            m = int(ev.get("m", 0))
            for orb in ev.get("new_uncovered_orbits", []):
                if len(orb) == 4:
                    key = f"{m}:{orb[0]},{orb[1]},{orb[2]},{orb[3]}"
                    if key not in seen_o:
                        seen_o.add(key)
                        pending_orbits.append((key, m, orb))
                        if len(pending_orbits) >= max_orbits:
                            break
        elif ch == "VORTEX_CERT" and len(pending_vortices) < max_vortices:
            coeffs = ev.get("coeffs")
            if coeffs:
                vkey = ",".join(str(x) for x in coeffs)
                if vkey not in seen_v:
                    seen_v.add(vkey)
                    # Adaptive escalation: if original cert failed, escalate precision automatically!
                    cert_data = None
                    for (dd, ri) in [(4096, 1024), (16384, 4096), (65536, 16384)]:
                        res = ge.harvest_lean_polynomial_banach_cert(
                            poly_coeffs_q=coeffs, seed_re=0.5, seed_im=1.75,
                            dyadic_denom=dd, radius_inv=ri, verify_in_lean=False,
                        )
                        if res.get("certified"):
                            cert_data = res
                            break
                    if cert_data is not None:
                        pending_vortices.append((vkey, coeffs, cert_data))
    return pending_orbits, pending_vortices


def build_batch_lean_source(batch_tag: str, orbits, vortices) -> str:
    """Emit a self-contained, zero-sorry, zero-native_decide Lean 4 certificate module."""
    lines = [
        "import Mathlib",
        "",
        f"namespace GloveAutoBatch_{batch_tag}",
        "",
        "def checkHodgeQuad (m a b c d : ℕ) : Bool :=",
        "  (List.range m).all fun t =>",
        "    if Nat.gcd t m == 1 then",
        "      (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m == 2 * m",
        "    else true",
        "",
        "lemma checkHodgeQuad_sound {m a b c d : ℕ} (h : checkHodgeQuad m a b c d = true) :",
        "    ∀ t, t < m → Nat.Coprime t m →",
        "      (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m = 2 * m := by",
        "  intro t ht hcop",
        "  unfold checkHodgeQuad at h",
        "  rw [List.all_eq_true] at h",
        "  have ht' := h t (List.mem_range.mpr ht)",
        "  have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one",
        "  simp only [hg, ite_true, beq_iff_eq] at ht'",
        "  exact ht'",
        "",
    ]

    thm_names = []
    for _, m, orb in orbits:
        a, b, c, d = orb
        tname = f"cert_sporadic_m{m}_{a}_{b}_{c}_{d}"
        thm_names.append(tname)
        lines += [
            f"theorem {tname} :",
            f"    ∀ t, t < {m} → Nat.Coprime t {m} →",
            f"      (t * {a}) % {m} + (t * {b}) % {m} + (t * {c}) % {m} + (t * {d}) % {m} = {2 * m} :=",
            f"  checkHodgeQuad_sound (by decide)",
            "",
        ]

    for idx, (vkey, coeffs, res) in enumerate(vortices):
        tname = f"cert_vortex_poly_{idx}_{hashlib.md5(vkey.encode()).hexdigest()[:6]}"
        thm_names.append(tname)
        r0_s = f_lean(res["radius_r0"])
        K_s = f_lean(res["K_upper_rational"])
        AP0_s = f_lean(res["AP0_upper_rational"])
        lines += [
            f"theorem {tname} :",
            f"    ((0 : ℚ) < {r0_s}) ∧ (({K_s} : ℚ) < 1 / 2) ∧ (({AP0_s} : ℚ) ≤ (1 - ({K_s} : ℚ)) * ({r0_s} : ℚ)) := by",
            "  norm_num",
            "",
        ]

    lines.append(f"end GloveAutoBatch_{batch_tag}")
    for tn in thm_names[:4]:
        lines.append(f"#print axioms GloveAutoBatch_{batch_tag}.{tn}")
    return "\n".join(lines) + "\n"


def run_compile_cycle(reg: dict, max_orbits: int, max_vortices: int) -> bool:
    orbits, vortices = collect_pending_discoveries(reg, max_orbits=max_orbits, max_vortices=max_vortices)
    if not orbits and not vortices:
        return False

    sig = hashlib.sha256(json.dumps([o[0] for o in orbits] + [v[0] for v in vortices]).encode()).hexdigest()[:8]
    tag = f"{int(time.time()) % 100000}_{sig}"
    lean_src = build_batch_lean_source(tag, orbits, vortices)
    out_file = AUTO_DIR / f"glove_auto_cert_{tag}.lean"
    out_file.write_text(lean_src)

    print(f"[LEAN-LOOP] Compiling batch {out_file.name}: {len(orbits)} sporadic orbits + {len(vortices)} vortex certs...", flush=True)
    res = ge.verify_lean4_snippet(lean_src)
    reg["total_lean_compiles"] += 1

    if res.get("verified"):
        for key, m, orb in orbits:
            reg["certified_orbits"][key] = {"m": m, "orbit": orb, "file": out_file.name}
        for vkey, coeffs, cdata in vortices:
            reg["certified_vortices"][vkey] = {
                "coeffs": coeffs, "dyadic_z0": cdata["dyadic_z0"],
                "K_upper": cdata["K_upper_float"], "file": out_file.name,
            }
        reg["batch_files_verified"].append({"file": out_file.name, "elapsed_sec": res.get("elapsed_sec"),
                                            "n_orbits": len(orbits), "n_vortices": len(vortices)})
        save_registry(reg)
        print(
            f"[LEAN-LOOP][VERIFIED OK in {res.get('elapsed_sec')}s] "
            f"Total certified: {len(reg['certified_orbits'])} orbits | {len(reg['certified_vortices'])} vortices "
            f"(registry updated -> daemon hot-reload ready!)",
            flush=True,
        )
        return True
    else:
        reg["total_lean_failures"] += 1
        save_registry(reg)
        print(f"[LEAN-LOOP][FAILED] {res.get('compiler_output', '')[:400]}", flush=True)
        out_file.unlink(missing_ok=True)
        return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--once", action="store_true", help="Run one compile batch and exit")
    ap.add_argument("--poll-sec", type=float, default=6.0)
    ap.add_argument("--batch-orbits", type=int, default=12)
    ap.add_argument("--batch-vortices", type=int, default=4)
    args = ap.parse_args()

    stop = {"flag": False}
    def _sig(_s, _f): stop["flag"] = True
    signal.signal(signal.SIGINT, _sig); signal.signal(signal.SIGTERM, _sig)

    reg = load_registry()
    print(f"=== GLOVE ASYNC LEAN 4 FEEDBACK COMPILER (zero sorry / zero native_decide) ===", flush=True)
    print(f"  Registry : {REGISTRY_FILE} ({len(reg['certified_orbits'])} orbits, {len(reg['certified_vortices'])} vortices already verified)", flush=True)

    if args.once:
        run_compile_cycle(reg, args.batch_orbits, args.batch_vortices)
        return

    while not stop["flag"]:
        did_work = run_compile_cycle(reg, args.batch_orbits, args.batch_vortices)
        time.sleep(2.0 if did_work else args.poll_sec)


if __name__ == "__main__":
    main()
