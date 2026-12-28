# RUNBOOK — Fermat fourfold certificate search on your box

Everything here was produced by an engine that **mirrors `FermatFourfoldHodge.lean`
bit-for-bit** and refuses to run unless it reproduces the shipped audit exactly
(all multiset counts, indecomposable counts, Galois orbits, and the Lean table
representatives for m = 3..22, plus `genIndec6`'s exact enumeration semantics).
Validation runs automatically at the start of every invocation; if it ever
prints `MISMATCH`, trust nothing after it.

## Package contents

| File | What it is |
|---|---|
| `fermat_cert_atlas.py` | The search engine (pure Python 3, stdlib only, single file) |
| `fermat_cert_atlas_3_53.json` | Full census m = 3..53 (minus 50), every orbit with its witness |
| `fermat_cert_atlas_24_36.json` | Earlier 24..36 census (same data, kept for continuity) |
| `census_log_3_53.txt` | Raw run log of the 3..53 sweep **including m = 50** |
| `FermatFourfoldHodgeNext.lean` | Generated Lean fragment: tables + theorems for m = 24..53 (not yet compiled) |
| `CertGrammarExtension.draft.lean` | Proposed `Cert`-grammar extension (twopair / glue / aoki / ascent) |
| `PROOF_APPROACHES.md` | The strategy memo: what the census says and how to aim it at a proof |

## Quick start

```bash
# 0. sanity: engine self-validation only (~1 min)
python3 fermat_cert_atlas.py --validate-only

# 1. reproduce the shipped audit range fast
python3 fermat_cert_atlas.py --min-deg 3 --max-deg 23 --emit-lean out.lean

# 2. the sweep you want to own — 8 workers, hours not days
python3 fermat_cert_atlas.py --degrees 50,54-100 \
    --workers 8 --time-budget 1800 --twopair-max-deg 400 \
    --json-out atlas_50_100.json --emit-lean Next_50_100.lean
```

## Knobs

| Flag | Meaning | Guidance |
|---|---|---|
| `--degrees` | `50` or `3-49,51-53` style lists | target stubborn degrees or resume ranges |
| `--workers N` | processes across degrees | one degree per core; heavy degrees dominate |
| `--lifts 2,3,5,7` | ascent lift factors | widen for stubborn orbits |
| `--lift-depth 3` | nested lifts allowed | each level multiplies cost; 2 is default |
| `--twopair-depth K` | nesting levels for the recursive two-pair rule | **1 closes the m = 50 witness shape** (two-pair → two-pair → aoki); validated against the repo's `FermatFourfoldHodgeNext_50_WST_augmented.lean` (exact same witness found independently in 48 s); each level multiplies failing-search cost |
| `--twopair-max-deg K` | two-pair search only at levels ≤ K | the dominant cost; 400 covers lifts of m ≤ 100 by 2 and 3 |
| `--time-budget S` | per-degree seconds before marking `UNSEARCHED` | make it large for a batch you'll leave running |
| `--no-cancel2` | skip the cancel2 rule | rarely wanted |

Per-degree cost warning: the two-pair rule is O((m/2)² · 210 · units) per orbit
member — that's why m = 50 took 234 s here and anything ≥ 100 is minutes-per-orbit.
`--twopair-max-deg` exists precisely so you can run wide ranges cheaply and
then re-attack only the OPEN orbits with the budget raised.

## Status legend (in the JSON and log)

- `cancel1`, `cancel2`, `vp`, `zst` — shipped-grammar certificates (kernel-checkable
  via `checkCert_sound`; emitted as table entries).
- `aoki` — standard sextuple δ_{m,5}/δ_{m,4} (emitted as explicit term proof).
- `glue` — Shioda Case-2 gluing (term proof).
- `twopair` — α ⊎ two pairs = grade-2 quad + recursively certified sextuple
  (Jumagulov's Thm 1.3 shape; this closed the level-66 lift of the m = 33 witness).
- `ascent` — certified at level d·m and pulled back (this closed m = 33 itself).
- `descent` — imprimitive character reduced to degree m/gcd.
- `OPEN` — searched the full configured calculus, nothing closed it.
- `UNSEARCHED` — per-degree time budget ran out first (not a math fact).

## Where the search stands (as delivered)

- **m ≤ 49, 51, 52: every primitive indecomposable orbit closes.** Nothing survived.
- **m = 50: 16 of 17 close**; the survivor is `[1, 7, 27, 30, 41, 44]`
  (log line in `census_log_3_53.txt`). It exhausted direct rules + two-pair at 50,
  lifts {2, 3} to depth 2 with two-pair at level 100. First suggested attack:
  `--degrees 50 --lifts 2,3,5 --lift-depth 3 --twopair-max-deg 400 --time-budget 7200`.
- **m = 53 and every prime checked (29, 31, 37, 41, 43, 47, 53) plus 49 = 7²
  have zero indecomposable orbits at all** — every Hodge character decomposes.
- **m = 33 closed** by the engine's own search, reproducing Jumagulov's published
  construction verbatim (lift 2w to 66; `2w ⊎ {1,65} ⊎ {25,41} = (1,25,44,62) ⊎
  (2,8,32,41,50,65)`; the sextuple closes by `.cancel1 33` with the self-pair
  `{33,33}`). The full `@IsAlgCert` term chain is in `FermatFourfoldHodgeNext.lean`.

## Reading the JSON

`degrees[i].orbits[j]` has `rep` (canonical sorted orbit rep), `status`,
`orbit_size`, and `witness` — the witness dict carries everything a Lean
reconstruction needs: `cancel1` → `x, b1, b2`; `twopair` → `x, y, quad, sext, sub`;
`ascent` → `d, lifted, sub`; `aoki` → `d, a, unit, delta`; etc.

## Lean side (your lane's discipline applies)

- `FermatFourfoldHodgeNext.lean` is a **fragment**: paste into
  `FermatFourfoldHodge.lean` before `end FermatFourfoldHodge`, or import-safe
  as its own namespace-internal section. Degrees 3..22 are deliberately not
  re-emitted (already certified by the shipped file).
- It contains **no `sorry`, no `native_decide`, no new axioms** — but it is
  *not yet kernel-verified*. Every lemma is either a `by decide` on literals
  (pre-checked by the exact Python mirror `simulate_check_all_indec6` /
  `my_check_cert`, so a `decide` failure means a toolchain/heartbeat problem,
  not a data problem) or a machine-generated constructor chain ending in
  `checkCert_sound` / `checkPerm_sound` / `checkIsHodge_sound`.
- The exhaustive `checkAllIndec6 m tbl = true` lemmas at larger m may need
  raised `maxHeartbeats` (set_options are pre-inserted) or splitting by first
  entry — if a `decide` times out, split `genIndec6` by `a0` and decide per slice.
- `CertGrammarExtension.draft.lean` makes `twopair`/`glue`/`aoki`/`ascent`
  first-class grammar constructors; landing it removes the need for the long
  term chains and makes the whole census kernel-checkable through one
  `checkCert_sound`.

## What to look for as you push higher

1. **More OPEN orbits like m = 50's.** Each one is either (a) closable by a
   wider lift/two-pair budget — try before believing otherwise — or (b) a genuinely
   new construction, i.e., the next "degree-33 moment". Record witnesses either way.
2. **Prime-degree zeros.** If the zero-indecomposable pattern holds at every prime
   you reach, T1 in `PROOF_APPROACHES.md` (a Lam–Leung-style one-pager) is likely true.
3. **The 2-adic collapse (T3).** Compare primitive indecomposable sets across
   m = u, 2u, 4u, 8u for odd u — the JSON gives you the exact rep lists to diff.
4. **49 = 7² has zero orbits while 25 = 5² has one (Aoki) and 121 = 11² is untested.**
   Squares of primes are cheap to run (`--degrees 121,169,289`) and directly probe
   the Aoki-family boundary.
