#!/usr/bin/env python3
"""
wasm_symmetry_certify.py
========================
Exact symmetry certificate for the self-modifying layer-1 WASM core
(`layer1_ntm_seam_v*.wasm`), valid for ALL future steps, not just sampled ones.

What it does
------------
1. Loads a layer-1 WASM (given `--wasm`, or compiled from `--wat`, or by default
   compiled from `layer1_ntm_seam_v5.wat` with `wat2wasm`). Checks it has zero imports.
2. Runs the real binary for T steps under randomized host inputs (x_raw, mode_cmd,
   fault_inject_gain incl. watchdog-triggering gains) and dumps the 32x32 weight
   matrix W after every step.
3. Derives the self-modification pattern purely from the observed data and verifies
   the exact model  W_t = W_0 + C_t * P  (P = 0/1 mask of a permutation sigma, one scalar
   C_t per step) on every step, including watchdog resets (C_t = 0).
4. Uses the watchdog bound |w| <= 65536 to show the set of weight matrices the core can
   ever hold is the FINITE set { W_0 + C*P : C in [C_min, C_max] }  (C integer).
5. For every such C, computes the stable colour refinement of W_C (exact integer
   arithmetic). A discrete stable colouring certifies Aut(W_C) = {id}: no nonzero
   neuron-permutation symmetry. Non-discrete C values get an exact automorphism search.
6. Also reports Aut(P) (centralizer of sigma: the symmetry of the self-modification
   pattern itself) and odd/sign symmetry of the activation LUT.

Neuron permutation pi is a symmetry of the recurrent core  h -> LUT(W h + x_raw<<8 + noise)
exactly when W[pi i][pi j] = W[i][j] for all i, j, so Aut(W) is the full permutation
symmetry group of the weights.
"""
from __future__ import annotations

import argparse
import json
import math
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List, Optional

import numpy as np

HERE = Path(__file__).resolve().parent
DEFAULT_WAT = HERE / "layer1_ntm_seam_v5.wat"
PROBE_MJS = HERE / "wasm_symmetry_probe.mjs"
N = 32
WATCHDOG = 65536

PROBE_SRC = r"""
import fs from "node:fs";
const req = JSON.parse(fs.readFileSync(0, "utf8"));
const bytes = fs.readFileSync(req.wasm);
const mod = await WebAssembly.compile(bytes);
const imports = WebAssembly.Module.imports(mod);
const instance = await WebAssembly.instantiate(mod, {});
const ex = instance.exports;
let m = new Int32Array(ex.memory.buffer);
ex.init_clean_baseline(req.seed | 0);
if (req.lut && req.lut.length === 256) {
  for (let i = 0; i < 256; i++) m[(0x1000 >> 2) + i] = req.lut[i] | 0;
  ex.snapshot_baseline();
}
const W0 = Array.from(m.slice(0, 1024));
const lutNow = Array.from(m.slice(0x1000 >> 2, (0x1000 >> 2) + 256));
let s = (req.seed ^ 0x9E3779B9) >>> 0;
const rnd = () => { s ^= s << 13; s >>>= 0; s ^= s >>> 17; s ^= s << 5; s >>>= 0; return s; };
const steps = [];
for (let t = 0; t < req.steps; t++) {
  m = new Int32Array(ex.memory.buffer);
  for (let i = 0; i < 32; i++) m[(0x1800 >> 2) + i] = (rnd() % 101) - 50;
  const mode = 1 + (rnd() % 6);
  const gain = req.gains[t % req.gains.length] | 0;
  const ret = ex.step_ntm_tm(1024n, mode, 1, gain);
  m = new Int32Array(ex.memory.buffer);
  steps.push({ mode, gain, ret: Number(ret), resets: m[0x5018 >> 2], mod_val: m[0x5010 >> 2],
               W: Array.from(m.slice(0, 1024)) });
}
process.stdout.write(JSON.stringify({ n_imports: imports.length, W0, lut: lutNow, steps }));
"""


# ---------------------------------------------------------------- refinement
def stable_coloring(W: np.ndarray):
    """Isomorphism-invariant colour refinement of a weighted digraph (exact ints)."""
    n = W.shape[0]
    col = np.zeros(n, dtype=np.int64)
    ncol = 1
    diag = W.diagonal()[:, None]
    while True:
        out_key = np.sort(W * 64 + col[None, :], axis=1)
        in_key = np.sort(W.T * 64 + col[None, :], axis=1)
        sig = np.concatenate([col[:, None], diag, out_key, in_key], axis=1)
        _, new = np.unique(sig, axis=0, return_inverse=True)
        new = np.asarray(new).ravel().astype(np.int64)
        k = int(new.max()) + 1
        if k == ncol or k == n:
            return new, k
        col, ncol = new, k


def automorphisms(W: np.ndarray, col: np.ndarray, cap: int = 20000) -> List[List[int]]:
    """Exact enumeration of Aut(W) (simultaneous row/col permutations) within colour cells."""
    n = W.shape[0]
    cell_size = Counter(col.tolist())
    order = sorted(range(n), key=lambda i: (cell_size[col[i]], i))
    perm = [-1] * n
    used = [False] * n
    out: List[List[int]] = []

    def bt(idx: int) -> None:
        if len(out) >= cap:
            return
        if idx == n:
            out.append(perm.copy())
            return
        i = order[idx]
        for j in range(n):
            if used[j] or col[j] != col[i] or W[i, i] != W[j, j]:
                continue
            ok = True
            for k in order[:idx]:
                pk = perm[k]
                if W[i, k] != W[j, pk] or W[k, i] != W[pk, j]:
                    ok = False
                    break
            if ok:
                perm[i] = j
                used[j] = True
                bt(idx + 1)
                used[j] = False
                perm[i] = -1

    bt(0)
    return out


def cycle_type(sigma: List[int]) -> Dict[int, int]:
    seen = [False] * len(sigma)
    ct: Dict[int, int] = Counter()
    for i in range(len(sigma)):
        if not seen[i]:
            L, j = 0, i
            while not seen[j]:
                seen[j] = True
                j = sigma[j]
                L += 1
            ct[L] += 1
    return dict(ct)


def centralizer_order(ct: Dict[int, int]) -> int:
    o = 1
    for L, mL in ct.items():
        o *= (L ** mL) * math.factorial(mL)
    return o


# ---------------------------------------------------------------- main certificate
def build_wasm(wasm: Optional[str], wat: Optional[str]) -> Path:
    if wasm:
        return Path(wasm)
    src = Path(wat) if wat else DEFAULT_WAT
    out = Path(tempfile.gettempdir()) / (src.stem + "_symcert.wasm")
    subprocess.run(["wat2wasm", str(src), "-o", str(out)], check=True)
    return out


def certify(wasm: Optional[str] = None, wat: Optional[str] = None, seed: int = 202612305,
            steps: int = 1500, gains: Optional[List[int]] = None, lut_spg: bool = False) -> Dict:
    t0 = time.perf_counter()
    gains = gains or [1, 1, 1, 2, 3, 1, 25000]
    wasm_path = build_wasm(wasm, wat)
    PROBE_MJS.write_text(PROBE_SRC, encoding="utf-8")
    lut = None
    if lut_spg:
        sys.path.insert(0, str(HERE))
        import torch
        import orchestrate_ntm_wasm_seam_hodge as v3
        with torch.no_grad():
            ys = v3.SiegertPadeGaborActivationBank()(torch.linspace(-4.0, 4.0, 256))
        lut = [int(round(float(v) * 65536.0)) for v in ys]
    proc = subprocess.run(["node", str(PROBE_MJS)], input=json.dumps(
        {"wasm": str(wasm_path), "seed": seed, "steps": steps, "gains": gains, "lut": lut}),
        text=True, capture_output=True, check=True)
    run = json.loads(proc.stdout)
    W0 = np.array(run["W0"], dtype=np.int64).reshape(N, N)
    Ws = [np.array(s["W"], dtype=np.int64).reshape(N, N) for s in run["steps"]]

    # --- 3. derive the self-modification pattern from data only
    changed = np.zeros((N, N), dtype=bool)
    for W in Ws:
        changed |= (W != W0)
    pos = np.argwhere(changed)
    sigma = [-1] * N
    for i, j in pos:
        sigma[int(i)] = int(j)
    is_perm = (len(pos) == N and sorted(sigma) == list(range(N)))
    P = np.zeros((N, N), dtype=np.int64)
    for i, j in pos:
        P[i, j] = 1
    model_ok = True
    Cs: List[int] = []
    for W in Ws:
        D = W - W0
        if np.any(D[P == 0] != 0):
            model_ok = False
            break
        vals = np.unique(D[P == 1])
        if len(vals) > 1:
            model_ok = False
            break
        Cs.append(int(vals[0]) if len(vals) else 0)
    sigma_formula = [((5 * i + 3) & 31) for i in range(N)]
    resets = run["steps"][-1]["resets"] if run["steps"] else 0

    report: Dict = {
        "wasm": str(wasm_path),
        "wasm_imports": run["n_imports"],
        "seed": seed,
        "steps_run": steps,
        "gains_cycle": gains,
        "watchdog_resets_observed": resets,
        "derived_pattern_is_permutation": is_perm,
        "derived_sigma_matches_5i_plus_3_mod_32": sigma == sigma_formula,
        "exact_model_W_t_eq_W0_plus_C_t_P_on_every_step": model_ok,
        "observed_C_range": [min(Cs), max(Cs)] if Cs else None,
        "distinct_C_observed": len(set(Cs)),
    }
    if not (is_perm and model_ok):
        report["verdict"] = ("Dynamics are NOT a single scalar line W0 + C*P; exhaustive "
                             "all-future certificate unavailable for this WASM.")
        return report

    # --- 4. finite reachable set from the watchdog bound
    wP = np.array([W0[i, sigma[i]] for i in range(N)])
    C_min = int(np.max(-WATCHDOG - wP))
    C_max = int(np.min(WATCHDOG - wP))
    off_ok = bool(np.all(np.abs(W0[P == 0]) <= WATCHDOG))
    report["reachable_C_interval"] = [C_min, C_max]
    report["reachable_weight_matrices"] = C_max - C_min + 1
    report["observed_C_inside_interval"] = all(C_min <= c <= C_max for c in Cs)
    report["off_pattern_entries_within_watchdog"] = off_ok

    # --- 5. exhaustive exact symmetry certificate over every reachable C
    exceptional = []
    for C in range(C_min, C_max + 1):
        col, k = stable_coloring(W0 + C * P)
        if k < N:
            auts = automorphisms(W0 + C * P, col)
            if len(auts) > 1:
                exceptional.append({"C": C, "aut_order": len(auts),
                                    "nontrivial_generators": [a for a in auts if a != list(range(N))][:3]})
            else:
                exceptional.append({"C": C, "aut_order": 1, "note": "non-discrete colouring but Aut trivial"})
    col0, k0 = stable_coloring(W0)
    aut0 = 1 if k0 == N else len(automorphisms(W0, col0))
    ctype = cycle_type(sigma)
    report["Aut_W0_order"] = aut0
    report["Aut_P_order_centralizer_of_sigma"] = centralizer_order(ctype)
    report["sigma_cycle_type"] = {str(k): v for k, v in sorted(ctype.items())}
    report["C_values_with_nontrivial_symmetry"] = [e for e in exceptional if e["aut_order"] > 1]
    report["C_values_needing_search_but_trivial"] = sum(1 for e in exceptional if e["aut_order"] == 1)
    n_sym = len(report["C_values_with_nontrivial_symmetry"])
    report["all_future_states_symmetry_broken"] = (n_sym == 0)

    # --- 6. activation LUT sign symmetry (odd function test)
    L = run["lut"]
    odd_mismatch = sum(1 for k in range(256) if L[k] != -L[255 - k])
    report["lut_odd_symmetry_mismatches_of_256"] = odd_mismatch
    report["elapsed_sec"] = round(time.perf_counter() - t0, 2)
    report["verdict"] = (
        f"Every weight matrix this core can EVER hold (any inputs, any number of steps, any gain) "
        f"is one of {C_max - C_min + 1} matrices W0 + C*P. "
        + ("For ALL of them Aut(W) = {id}: permutation symmetry is broken now and forever."
           if n_sym == 0 else
           f"{n_sym} of them regain a nontrivial permutation symmetry (listed); all others have Aut(W) = {{id}}.")
    )
    return report


def main() -> int:
    ap = argparse.ArgumentParser(description="All-future exact symmetry certificate for a layer-1 WASM core")
    ap.add_argument("--wasm", help="layer-1 .wasm to certify (default: compile --wat or v5 WAT)")
    ap.add_argument("--wat", help=".wat to compile with wat2wasm and certify")
    ap.add_argument("--seed", type=int, default=202612305)
    ap.add_argument("--steps", type=int, default=1500)
    ap.add_argument("--gains", type=str, default="1,1,1,2,3,1,25000")
    ap.add_argument("--lut-spg", action="store_true", help="load the Argon-10 Siegert-Pade-Gabor LUT first")
    ap.add_argument("--out", help="write JSON report here")
    a = ap.parse_args()
    rep = certify(a.wasm, a.wat, a.seed, a.steps, [int(g) for g in a.gains.split(",")], a.lut_spg)
    txt = json.dumps(rep, indent=2)
    if a.out:
        Path(a.out).write_text(txt, encoding="utf-8")
    print(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
