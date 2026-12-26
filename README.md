# RationalHodge

**Lean 4 and computational research for algebraic geometry, Hodge theory, arithmetic surfaces, and certified identities.**

This repository is a large, flat research workspace rather than a single finished package. It combines exact Lean formalizations, generated Lean certificates, numerical experiments, reports, and visualizations. The central themes are explicit rational constructions, character-theoretic Hodge calculations, elliptic and K3 geometry, period and monodromy data, and polynomial or analytic certificates.

> **Status:** These sources do not establish the classical Hodge conjecture merely by their presence. A Lean theorem proves exactly the proposition in its statement and under its hypotheses. Numerical agreement, a generated report, or a geometric interpretation may motivate further work but is not itself a formal proof.

## Geometry abstract

The geometric work studies algebraic varieties and their cycle/cohomology structure. The main objects include:

- **Fermat hypersurfaces:** character decompositions, Hodge conditions, Galois unit actions, vanishing pairs, joins, descent/ascent rules, and cycle certificates.
- **Fermat fourfolds:** rational Hodge-type `(2,2)` characters, Shioda character sums, and an arithmetic certificate calculus for algebraic-cycle subspaces.
- **K3 surfaces:** quartic and non-Kummer models, rational curves and quadric splittings, elliptic fibrations, Picard lattices, isogenies, and CM/Weil-class constructions.
- **Elliptic curves and higher-dimensional fibrations:** rational 2-sections, torsion and infinite-order witnesses, Weierstrass discriminant collisions, Lutz-Nagell checks, and moduli walls.
- **Curves and Belyi-style arithmetic:** genus formulas, involutions, quotient Jacobians, Frobenius fields, modular equations, and non-CM witnesses.
- **Period, monodromy, and wall-crossing phenomena:** rational and real period identities, degenerations, branching, transversality, and algebraic versus unipotent behavior.

The geometric link is especially visible in the Fermat and elliptic/K3 modules. An exact algebraic identity, however, is not automatically a construction of an algebraic cycle: the relevant geometric bridge must be supplied and its hypotheses checked.

## Mathematics abstract

The formal mathematics is organized around several interlocking layers:

1. **Modular arithmetic:** residues, coprimality, unit groups, weight sums, permutations, and exact divisibility.
2. **Shioda character theory:** Hodge characters are checked against the condition

   $$\sum_{a\in\alpha}(t a\bmod m)=\frac{|\alpha|}{2}m$$

   for every unit \(t\in(\mathbb Z/m\mathbb Z)^\times\). The repository provides exact Boolean verifiers and inductive closure lemmas.
3. **Inductive cycle certificates:** permutations, Galois scaling, vanishing pairs, zero-sum triples, Aoki standard elements, joins, gluing, cancellation, descent, and ascent encode possible algebraicity arguments.
4. **Polynomial algebra:** rational identities, discriminants, factorization, Sylvester-type constructions, tangent slopes, doubling formulas, and elimination identities are proved over rings or fields.
5. **Real and complex analysis:** derivatives, intermediate-value arguments, strict monotonicity, complex mean-value estimates, closed-ball contractions, exponential bounds, and interval-style root/uniqueness certificates.
6. **Finite and exact arithmetic:** rational points, integer lattices, determinant or Smith-normal-form calculations, modular checks, and kernel-verifiable `decide` statements.

## Lean certificates abstract

The repository contains several kinds of Lean artifacts:

| Family | Abstract | Representative files |
| --- | --- | --- |
| Fermat/Hodge calculus | Defines Shioda characters, Hodge conditions, cycle-certificate rules, and proofs for Fermat fourfold character families. | [`FermatFourfoldHodge.lean`](./FermatFourfoldHodge.lean), [`FermatHodgeBridgeCore.lean`](./FermatHodgeBridgeCore.lean), [`bridge_lemmas.lean`](./bridge_lemmas.lean) |
| Elliptic/K3/Wall constructions | Certifies rational sections, discriminant factorization, isogenies, quotient identities, CM/Weil atoms, and wall collisions. | [`hodge265.lean`](./hodge265.lean), [`hodge272.lean`](./hodge272.lean), [`hodge273.lean`](./hodge273.lean) |
| Sigmoid and analytic transversality | Formalizes sigmoid intersections, derivatives, fixed-point uniqueness, Darboux gaps, complex neighborhoods, and root certificates. | [`hodge22.lean`](./hodge22.lean), [`hodge32.lean`](./hodge32.lean), [`hodge43.lean`](./hodge43.lean) |
| Transfinite and spiral structures | Certifies transseries identities, loop/scale hierarchies, homogeneity skips, telescoping bounds, and Plemelj-style two-time identities. | [`hodge252.lean`](./hodge252.lean), [`hodge253.lean`](./hodge253.lean), `cert_2time_*.lean`, `cert_spiral_*.lean` |
| Generated all-angle certificates | Finite certificates for K3, Kuga-Satake, Griffiths, sweeping-divisor, and Riemann-branch families. | `cert_all_angle_*.lean` |
| Search-generated regression certificates | Machine-generated polynomial, modular, sigmoid, wall-fiber, and vortex certificates with hash-derived filenames. | `glove_auto_cert_*.lean`, `cert_sigmoid_*.lean`, `cert_taylor_hermite_pade_83129.lean` |

Representative formal statements include:

- `FermatFourfoldHodge.checkIsHodge` and `FermatFourfoldHodge.checkPerm` give exact decidable checks for character and permutation conditions.
- `FermatFourfoldHodge.IsAlgCert` defines the inductive algebraic-cycle certificate calculus.
- `FermatFourfoldHodge.fermat_fourfold_hodge_all_m_3_to_18` certifies all Hodge `(2,2)` characters for \(3\le m\le18\), subject to the repository's definitions.
- `FermatHodgeBridge.isAlgCert_le_algCycles` maps arithmetic certificates into a supplied cycle subspace.
- `Pg2O3Wall2UniversalInfiniteOrderBisectionBridge.pg2_o3_wall2_all_k_explicit_bisections_and_doubling` proves universal rational-section identities over commutative rings.
- `Pg2O3Wall2UniversalInfiniteOrderBisectionBridge.pg2_o3_wall2_fiber_s3_nonintegral_double_infinite_order` proves a rational double whose nonintegral coordinate contradicts Lutz-Nagell integrality for torsion on an elliptic curve.
- `SigmoidF52IntervalCert.T_F52_R1_interval_verified` and the related certificates give isolated real or complex intersection locations and Darboux transversality gaps.
- `Full4ParamNonKummerK3AndIndex2CMWeilBridge` contains rational quadric splitting and universal index-2 character/CM atom identities.

### Certificate evidence levels

1. **Lean theorem:** the theorem type is checked under Lean, Mathlib, imports, and listed hypotheses.
2. **Exact finite certificate:** `ring`, `omega`, `decide`, polynomial identities, or rational arithmetic may be exact while still encoding only part of a geometric theorem.
3. **Generated report:** JSON, CSV, and diagnostic output can support a numerical or symbolic discovery; it is not proof by itself.
4. **Geometric interpretation:** a correspondence with a surface, cycle, quotient, period, or Hodge class requires the corresponding object and bridge to be constructed explicitly.

Before relying on a result, inspect the exact theorem statement and assumptions and run `#print axioms` on the central theorem. Distinguish `ring`/`omega` certificates for polynomial or arithmetic identities from constructions that prove algebraic-cycle, morphism, or covering properties.

## Repository map

| Path pattern | Contents |
| --- | --- |
| `hodge*.lean`, `Hodge43.lean`, `hedge79.lean` | Numbered Lean developments. The numbering is historical and is not a dependency or strength ranking. |
| `FermatFourfoldHodge.lean`, `FermatHodgeBridgeCore*.lean`, `fermat*.lean` | Fermat character, Hodge, Aoki, Shioda, and algebraic-cycle certificate modules. |
| `cert*.lean`, `glove_auto_cert*.lean` | Generated finite certificates and targeted named statements. |
| `*_lab.py`, `*_observatory.py`, `*_visualizer.py` | Numerical or symbolic scans, searches, reconstructions, and visual diagnostics. |
| `*_report.json`, `*.csv`, `*.jsonl`, `*.sqlite3` | Machine-readable results, registries, telemetry, and intermediate data. |
| `*.png`, `*.gif`, `*.html` | Generated plots and dashboards. Check the generating script and report for inputs and interpretation. |
| `*.pdf` | Research summaries and equation-oriented notes. PDF conclusions should be checked against the current source commit. |

At this checkout snapshot, the root contains 415 `.lean` files and 166 files whose names begin with `cert`. The repository also contains 1,694 theorem declarations and 116 lemma declarations according to a direct source scan. These counts are not an audit of correctness or compilation and change with later commits.

## Working with the Lean sources

The repository uses Lean 4 and Mathlib 4. `lakefile.toml` also contains absolute local paths for `Stacks` and `Weil`, so the checkout is not yet reproducible on a new machine without replacing or declaring those dependencies.

Check one file once Lake dependencies are configured:

```bash
lake env lean hodge273.lean
```

Useful audit commands inside Lean:

```lean
#print axioms FermatFourfoldHodge.checkIsHodge_sound
#print axioms FermatFourfoldHodge.fermat_fourfold_hodge_all_m_3_to_18
```

Lean source should be judged from the theorem and its imported environment, not only from comments or filenames. A direct source scan finds `sorry` text in many historical modules; a module should not be described as complete unless a fresh compile, axiom audit, and review of the exact claim say so.

## Running Python experiments

There is no repository-wide `requirements.txt` or `pyproject.toml`. Requirements vary by script and may include NumPy, SymPy, Matplotlib, PyTorch, and local services or data.

A basic environment for many small experiments is:

```bash
python3 -m venv .venv
source .venv/bin/activate
python -m pip install --upgrade pip
python -m pip install numpy sympy matplotlib
```

Read each script's imports and command-line arguments before running it. Record package versions, parameters, seeds, and the emitted report for reproducible work.

## Contributor guidance

- State the exact geometric object and formal proposition.
- Keep exact algebraic identities, analytic estimates, numerical observations, and geometric conclusions separate.
- Put all assumptions and denominator restrictions in the theorem.
- Avoid `sorry` and `native_decide` in new proof contributions.
- Add `#print axioms` output for central results.
- Cite the Lean file, namespace, theorem name, script, report, and commit SHA for a result.
- Generate machine-readable output and a concise reproduction command for numerical discoveries.

## Important limitations

- The workspace is mostly flat and still evolving.
- Lean dependencies and toolchain setup are not yet portable.
- Python dependencies are script-specific.
- Generated reports and PDFs are snapshots; verify them against source code and commit history.
- The repository currently has no root `LICENSE`; reuse and redistribution terms remain unspecified until one is added.

The source files, theorem statements, and their exact hypotheses remain authoritative over summaries in this README.
