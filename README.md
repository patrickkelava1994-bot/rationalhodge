# Hodge Frontier + Aoki Lean/Python Overlay

This bundle is an **overlay** for the public repository:

- Repository: `https://github.com/patrickkelava1994-bot/rationalhodge`
- Branch: `main`
- Snapshot inspected: 2026-12-28
- Latest source declarations used: `FermatFourfoldHodge.lean` and `FermatHodgeBridgeCore.lean`

It does not replace the repository's source files. Copy the two source files in this bundle into the repository root (or keep them in a separate folder added to the Lake search path).

## Files

- `HodgeFrontierAokiAudit.lean` — Lean overlay. It exposes the existing Aoki odd/even standard elements and their closure under permutation/Galois scaling; replays the degree-33 exceptional character's level-66 arithmetic lift and the other degree-33 quasi-decomposition in the repo's `IsAlgCert` calculus; records the existing finite fourfold lanes and degree-35 sixfold witness; and states the actual cycle-class bridge only conditionally.
- `hodge_frontier_aoki.py` — independent finite scanner for length-six Fermat-fourfold Shioda Hodge characters. It checks every unit modulo each selected degree and classifies characters by vanishing pairs, zero-sum triples, Aoki d=4/d=5 standard orbits, and one-pair quasi-decompositions. It can compare the pre-Aoki/quasi primitive orbit set with the tables in `FermatFourfoldHodge.lean`.
- `test_frontier.py` — regression tests for the degree-33 scan and lift identities.
- `HodgeFrontierScan_3_35.json` and `.csv` — the executed finite scan for degrees 3 through 35 (without a local Lean-table comparison).
- `DEGREE33_RESEARCH_NOTE.md` — explains the da Silva degree-33 witness and the 2026 level-lifted route found in the literature.
- `SOURCE_SNAPSHOT.md` — provenance and mathematical scope.
- `run_overlay.sh` — one-shot scanner, Lean build, and Lean audit from the repository root.

## Run the Lean overlay

From the repository root, after copying the overlay files there:

```bash
lake build FermatFourfoldHodge FermatHodgeBridgeCore
lake env lean HodgeFrontierAokiAudit.lean
```

Or run `./run_overlay.sh` to execute the scanner, compare the loaded primitive-orbit tables, build the two Lean modules, and elaborate the audit. The repository must already have its normal Lean/Mathlib dependencies and local Stacks/Weil paths configured. This bundle does not vendor the full repository.

## Run the Python scanner

Check the existing finite degree range and cross-check orbit tables:

```bash
python3 hodge_frontier_aoki.py \
  --degrees 3-22 \
  --lean-file FermatFourfoldHodge.lean \
  --json-out hodge_frontier_3_22.json
```

Explore new degrees, including the degree-33 neighborhood:

```bash
python3 hodge_frontier_aoki.py \
  --degrees 23-35 \
  --json-out hodge_frontier_23_35.json
```

Inspect candidate residual characters for degree 33:

```bash
python3 hodge_frontier_aoki.py --degrees 33 --show-residual 50
```

The script has a per-degree fixed-sum enumeration cap of 5,000,000 candidates by default. Raise it explicitly with `--max-candidates` if a larger degree needs it.

## How to read the scanner

The script enumerates sorted tuples

\[
  1 \le a_i < m,\qquad \sum_i a_i=3m,
\]

and checks the Shioda type-(2,2) condition

\[
  \sum_i (t a_i\bmod m)=3m
  \quad\text{for every }t\in(\mathbb Z/m\mathbb Z)^\times.
\]

It classifies certificate patterns:

- a vanishing pair `a_i + a_j = m`;
- a zero-sum triple modulo `m`;
- an Aoki standard element with `d=4` (even) or `d=5` (odd), up to permutation and Galois scaling;
- a da Silva-style quasi-decomposition: after adjoining one vanishing pair, the eight entries split into two grade-2 Hodge quadruples.

A residual is **not** a counterexample and is **not** known to be non-algebraic. It only means the character was not recognized by these implemented patterns. The repository's full `IsAlgCert` calculus also has join, gluing, cancellation, descent and ascent constructors; Python deliberately does not pretend to implement or prove the geometric correspondences.

## Mathematical boundary

The source Lean file proves the arithmetic Hodge property of Aoki standard elements for all admissible `m,d,a`, and provides `IsAlgCert` constructors for them. The finite fourfold results include all Hodge characters for `3 ≤ m ≤ 18`, plus the listed primitive orbit tables at `m=20` and `m=22`. The overlay now also formalizes the two degree-33 residual-orbit reductions inside the certificate calculus: one via the `m=66` level lift, the other via the `(12,21)` quasi-decomposition. The degree-35 object `xi35` is an eight-entry Hodge `(3,3)` character with a zero-sum triple; the source theorem does not state it as a fourfold certificate.

The key missing step is still geometric: the abstract `FermatHodgeBridge.FermatCohomologyBridge` must be instantiated with genuine cohomology, genuine rational algebraic-cycle classes, and a real Chow-to-Betti cycle-class map. The added conditional theorems make these identifications explicit; they do not supply them. For the degree-33 result, the correspondences, level-66 cycle construction, and finite pull-push/descent maps also remain external geometric inputs. See `DEGREE33_RESEARCH_NOTE.md`.

No claim is made here that the general rational Hodge conjecture has been proved.
