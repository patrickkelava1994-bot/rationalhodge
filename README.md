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
| `merger/` | Non-proof integration map for the Fermat certificate layer and the external `hodge-computer` complex-geometry/GHC interfaces. |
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

## Mathematical guide: equations and pictures

This section collects the central mathematical patterns in a more visual, equation-first form. The SVG schematics are conceptual; the PNG atlases are generated from project scripts and visualize sampled data or low-dimensional slices, not entire high-dimensional varieties.

### 1. Fermat geometry and Hodge characters

The Fermat \(n\)-fold of degree \(m\) is the projective hypersurface

$$
X_m^n=\{[x_0:\cdots:x_{n+1}]\in\mathbb P^{n+1}(\mathbb C):
\sum_{j=0}^{n+1}x_j^m=0\}.
$$

For the fourfold case, there are six coordinates in \(\mathbb P^5\). Its character data are tuples \(\alpha=(a_0,\ldots,a_{n+1})\) with \(0<a_j<m\) and \(\sum_j a_j\equiv0\pmod m\). The formal Hodge test checks every unit \(t\) modulo \(m\):

$$
\operatorname{wt}_t(\alpha)=\sum_j(ta_j\bmod m)
=\frac{|\alpha|}{2}m.
$$

In the fourfold \((2,2)\) case, \(|\alpha|=6\), so the right side is \(3m\). This is the finite arithmetic layer; it does not by itself construct an algebraic cycle.

The classical Hodge-conjecture shape that motivates part of the work is

$$
H^{2p}(X,\mathbb Q)\cap H^{p,p}(X)
\stackrel{?}{=}
\operatorname{im}(
\mathrm{cl}:\mathrm{CH}^{p}(X)\otimes_{\mathbb Z}\mathbb Q
\longrightarrow H^{2p}(X,\mathbb Q)).
$$

In the Fermat development, an `IsAlgCert` is an inductive arithmetic certificate. The bridge file then proves a **conditional** implication of the form

$$
\text{character certificate}
\xrightarrow{\ B\ }
\text{algebraic-cycle subspace},
$$

where \(B\) must provide genuine geometric cycle and cohomology data. The theorem does not conjure that geometric bridge from arithmetic alone.

### 2. Elliptic fibers, walls, and K3 surfaces

An elliptic fibration can be studied fiber by fiber using a Weierstrass equation

$$
E_s:\quad y^2=x^3+A(s)x+B(s).
$$

Its singular fibers occur where the cubic discriminant expression vanishes:

$$
4A(s)^3+27B(s)^2=0.
$$

For the wall family in `hodge273.lean`, an exact factorization is

$$
4A^3+27B^2
=27(s-2)^6(s+2)^2(s^2-s-1)^4
\bigl(T_5(s)+2+k^3\bigr)^2,
\qquad T_5(s)=s^5-5s^3+5s.
$$

The square factor records a collision pattern algebraically. The file also proves explicit section and doubling identities; for a point \(P=(x,y)\) on \(y^2=x^3+Ax+B\), the tangent formulas are

$$
\lambda=\frac{3x^2+A}{2y},\qquad
x(2P)=\lambda^2-2x,\qquad
y(2P)=\lambda\bigl(x-x(2P)\bigr)-y.
$$

These are exact algebraic formulas. Interpreting their factors as named geometric fibers requires the corresponding geometric model and fiber hypotheses.

### 3. Complex analysis and certified roots

Several files study intersections of a polynomial with the logistic sigmoid

$$
S(z)=1+\frac{4}{1+e^{-z}},\qquad
S'(z)=\frac{4e^{-z}}{(1+e^{-z})^2}.
$$

For example, `hodge43.lean` uses

$$
P(z)=\frac{105}{8}z^2(1-z)^2(15-50z+39z^2)
$$

and proves uniqueness of an intersection \(P(z)=S(z)\) inside the complex disk

$$
D=\{z\in\mathbb C:
|z-(\frac{29}{128}+\frac{7}{64}i)|
\leq\frac{1}{128}\}.
$$

The method is a computer-checkable analytic argument: establish derivative bounds on a closed disk, construct a contraction \(T\), and prove

$$
T(D)\subseteq D,\qquad
|T(z)-T(w)|\leq\frac13|z-w|.
$$

Banach's fixed-point theorem gives exactly one fixed point in \(D\); the construction connects that fixed point to the desired root. Related real certificates use endpoint sign changes and strict monotonicity on rational intervals. A nonzero derivative gap at the root certifies transversality: the two curves cross with distinct tangent slopes rather than merely touching.

### 4. Bounded geometry from an unbounded space

The conformal-cap map formalized in `hodge253.lean` is

$$
C_c(p)=\frac{p}{\|p\|^2+c},\qquad p\in\mathbb R^3,\ c>0.
$$

It sends arbitrarily distant points toward the origin, and its image has the sharp radial bound

$$
\|C_c(p)\|=\frac{r}{r^2+c}\leq\frac{1}{2\sqrt c},
\qquad r=\|p\|.
$$

The maximum occurs at \(r=\sqrt c\). This is a simple geometric model of compactifying an open end into a bounded region.

### 5. Pictures

**Geometry:** the Fermat panel is a low-dimensional slice schematic; the elliptic-fiber panel depicts the factor-collision idea; the radial panel shows how the conformal cap bounds an unbounded direction.

![Schematic of Fermat geometry, elliptic-fiber wall collisions, and conformal capping](./docs/geometry-and-fibration.svg)

**Complex analysis:** the highlighted disk is the certified region for the example above. Its apparent size and location are schematic; the stated center and radius are exact.

![Complex root isolation disk and contraction estimate](./docs/complex-root-certificate.svg)

**Certification method:** discovery, exact statement, formal proof, and geometric interpretation are separate stages. In particular, a certificate validates the Lean proposition it proves, not every informal claim attached to it.

![Workflow from mathematical candidate to Lean-checked certificate](./docs/certificate-workflow.svg)

### 6. Plot-style PNG atlases

These are actual repository-generated raster visualizations, rather than hand-drawn mathematical cartoons. They show sampled phase portraits, parameter spaces, curves, surfaces, approximation errors, and certified regions. Treat colored landscapes and sampled trajectories as visual aids: the Lean theorem and the script's exact assumptions remain the evidence.

**Complex sigmoid and contraction atlas** — phase portraits, a Taylor-graft loop, a sigmoid root neighborhood, and dense-versus-sparse jet comparison. Generated by [`tensor_graft_sigmoid_vortex_lab.py`](./tensor_graft_sigmoid_vortex_lab.py).

![Four-panel complex sigmoid and contraction atlas](./tensor_graft_sigmoid_vortex_atlas.png)

**Meromorphic amoeba and phase atlas** — sampled noncompact/compact phase shadows, a three-dimensional slice, and a polynomial certificate landscape. Generated by [`tensor_graft_vortex_engine.py`](./tensor_graft_vortex_engine.py).

![Meromorphic sigmoid amoeba atlas](./meromorphic_sigmoid_amoeba_pg2_atlas.png)

**Complex analysis and Rouché atlas** — Taylor convergence, excluded disks, root-count transfer margins, and sigmoid approximations. Generated by [`swiss_cheese_rouche_hunter.py`](./swiss_cheese_rouche_hunter.py).

![Rouché and root-isolation atlas](./swiss_cheese_rouche_atlas.png)

**Algebraic geometry atlas** — Poncelet tangencies, a real slice of a genus-2 surface family, a complex discriminant portrait, and a pinching path. Generated by [`poncelet_humbert_surface_visualizer.py`](./poncelet_humbert_surface_visualizer.py).

![Poncelet-Humbert surface atlas](./poncelet_humbert_surface_atlas.png)

### 7. Overlapping chart regions and the conjunctive certificate

The overlapping shapes in a chart sketch can be modeled as admissible coefficient regions. For example, if chart \(e\) gives an interval for each of \(N+1\) coefficients, its box is

$$
A_e=\prod_{j=0}^{N}[L_{e,j},U_{e,j}]\subseteq\mathbb R^{N+1}.
$$

For a nonempty set of active charts \(E\), the hard intersection is coordinatewise:

$$
A_{\cap}=\bigcap_{e\in E}A_e
=\prod_{j=0}^{N}
[\max_{e\in E}L_{e,j},\ \min_{e\in E}U_{e,j}].
$$

This is the precise sense in which the Lean bracket theorem relates to overlapping regions: each region must first be encoded by coefficient bounds. It does **not** formalize arbitrary overlapping manifolds or shapes just because they appear in a drawing.

If a coefficient is known to be an integer multiple \(p_j/D\), and two candidates \(p_j/D\) and \(q_j/D\) both lie in the common interval of width less than \(1/D\), then

$$
|\frac{p_j}{D}-\frac{q_j}{D}|<\frac1D
\quad\Longrightarrow\quad
|p_j-q_j|<1
\quad\Longrightarrow\quad
p_j=q_j,
\qquad D\in\mathbb N,\ D>0.
$$

![Overlapping chart regions become coefficient intervals and an integer lock-in condition](./docs/conjunctive-chart-certificate.svg)

| Source | Exact connection |
| --- | --- |
| [`hodge259.lean`](./hodge259.lean) | `hasDerivAt_splitSigmoidC` and `hasDerivAt_exp_cubic_sigmoid` prove the complex derivative route for \(S_{\beta,\gamma}(z)\) and \(E(z)=\exp(P(S(z)))\). `phase_log_deriv_uniquely_determines_cubic_Pprime` recovers the three coefficients of \(P'\) from three distinct sigmoid values with nonzero slopes. Its rational-map theorems prove a real trapping interval and contraction bound; they do not certify plotted pixels or prove a general complex Julia-set portrait. |
| [`hodge269.lean`](./hodge269.lean) | Extends the sigmoid calculations to a coupled two-variable map, proves bivariate quadratic uniqueness on a \(3\times3\) grid, and gives a coordinatewise \(n\)-dimensional trapping/contraction result. It is not a theorem about arbitrary chart overlaps. |
| [`hodge116.lean`](./hodge116.lean) | `conjunctive_fuzzy_bracket_discrete_separation_lock_in` proves finite interval intersection and unique integer lock-in when the shared interval is narrower than \(1/D\). |
| [`hodge118_tower_hodge_bridges.lean`](./hodge118_tower_hodge_bridges.lean) | `wiggling_taylor_chain_inverse_recenter_and_conjunctive_poly_lock_in` combines exact arbitrary-order Taylor recentering with coefficientwise lock-in across \(M+1\) segments. It includes \(P(z)=(19-27z+11z^2-5z^3)/16\), the same coefficient vector used by the Python MoE demo. |
| [`hodge100_graft.lean`](./hodge100_graft.lean) | `taylor_graft_recenter_exact` is a standalone arbitrary-order exact recentering identity, useful background for shifted charts. |
| [`hodge238.lean`](./hodge238.lean) | `duotronics_cigar_gate_exclusion_and_glove_uniqueness_lockin` uses a conjunctive unique-integer lock-in as one gate in a larger witness contract; it is an adjacent application, not the MoE training proof. |

The learnable offsets, lengths, and expert gates live in [`learnable_window_conjunctive_moe.py`](./learnable_window_conjunctive_moe.py), not in these Lean files. Its smooth LogSumExp intersection is an optimization surrogate; the script then thresholds gates and computes hard max/min bounds. The experiment constructs its local brackets using the supplied `true_coeffs`, and the implementation uses floating-point tensors, so it is a demonstration—not a Lean proof of learning, blind recovery, or exact arithmetic. The Lean lock-in theorems prove the conclusion **if** exact interval containment and width hypotheses are supplied. These files are complementary standalone developments; there is no Lean theorem currently composing Hodge259's analytic recovery with the MoE or the interval-lock-in theorem.

### 8. From candidate to theorem: certificate layers

A typical formal proof separates the work into layers:

$$
\boxed{\text{candidate / data}}
\longrightarrow
\boxed{\text{exact definitions and hypotheses}}
\longrightarrow
\boxed{\text{algebraic or analytic lemmas}}
\longrightarrow
\boxed{\text{Lean kernel checks the theorem}}
\longrightarrow
\boxed{\text{geometric bridge, if claimed}}.
$$

`ring` proves polynomial identities, `norm_num` and `omega` settle many concrete arithmetic goals, `decide` checks finite decidable propositions, and analysis lemmas establish limits, derivative bounds, or contraction hypotheses. `#print axioms` audits the theorem's dependencies. None of these steps removes the need to inspect the theorem type and verify that it matches the intended geometry.
