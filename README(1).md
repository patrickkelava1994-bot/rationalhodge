# rationalhodge

**A Lean 4 and computational research workbench for Hodge theory, algebraic geometry, and related constructions.**

This repository collects formal Lean developments, symbolic and numerical experiments, generated certificates, plots, data tables, and research notes. The work ranges across special varieties and families, Fermat-type constructions, K3 and elliptic geometry, curves and Belyi maps, period/monodromy calculations, and sigmoid-based reconstruction experiments.

It is an evolving research workspace rather than a polished software package. File names and theorem comments often record the current research interpretation; the precise statement proved by Lean is always the theorem type and its assumptions.

> **Research-status note:** This repository does not, by its existence or by any individual computational experiment, claim to have resolved the classical Hodge conjecture. Treat proposed geometric consequences and novelty claims as research claims to be checked independently. The distinction between an exact algebraic identity, a formalized geometric theorem, and a numerical lead matters throughout this project.

## Mathematical scope

For a smooth projective complex variety \(X\), the classical Hodge conjecture predicts that every rational cohomology class of Hodge type \((p,p)\) is a rational linear combination of classes of algebraic cycles:

\[
H^{2p}(X,\mathbb Q)\cap H^{p,p}(X)
=\operatorname{im}\!\left(\mathrm{cl}:\mathrm{CH}^{p}(X)\otimes_{\mathbb Z}\mathbb Q\to H^{2p}(X,\mathbb Q)\right).
\]

The repository explores explicit settings and auxiliary structures relevant to this broad area. Depending on the module, that can mean constructing candidate cycles or parametrizations, studying special algebraic varieties, extracting exact relations from period data, or formalizing finite algebraic certificates. These are complementary lines of attack, not interchangeable forms of proof.

## Repository map

The repository is currently arranged mostly as a **flat research workspace**. The following map is thematic rather than an exhaustive file catalogue.

| Files / patterns | Typical contents |
| --- | --- |
| `hodge*.lean` | Numbered Lean 4 developments. The numbering tracks the history of the work; it is not a dependency order or a statement of relative strength. |
| `fermat*.lean`, `FermatFourfoldHodge.lean` | Fermat-type varieties, explicit algebraic constructions, and Generalized Hodge / coniveau experiments. |
| `*sigmoid*.py`, `tensor_graft_*.py`, `nested_sigmoidal_*.py` | Numerical and symbolic experiments involving sigmoid coordinates, differential identities, Taylor data, phase/monodromy information, and candidate reconstruction bridges. |
| `*_lab.py`, `*_observatory.py`, `*_visualizer.py` | Focused computational experiments, scans, reconstruction tools, and visual diagnostics. Read the script header for its exact inputs and assumptions. |
| `*_report.json`, `*.csv` | Machine-readable reports, numerical summaries, census data, and intermediate outputs. These are evidence or diagnostics, not automatically formal proofs. |
| `*.png`, `*.gif`, `*.html` | Generated visualizations and dashboards. Use the generating script and report to understand how a figure was produced. |
| `*.pdf` | Research notes, manuscript-style summaries, and equation-oriented documentation. Check each document against the current source files before relying on it. |
| `MANIFEST.md` | A snapshot manifest for one bundled session. Its timestamp matters: it may not describe later commits. |

### A few entry points

These are examples to help a new collaborator find their way around; they are not a claim that the listed modules form one finished proof pipeline.

- **Fermat / Generalized Hodge experiments:** [`fermat.lean`](./fermat.lean), [`FermatFourfoldHodge.lean`](./FermatFourfoldHodge.lean), and [`double_infinite_fermat3_ghc_lab.py`](./double_infinite_fermat3_ghc_lab.py).
- **Sigmoid and differential-algebraic bridge:** [`hodge259.lean`](./hodge259.lean), [`hodge270.lean`](./hodge270.lean), and [`tensor_graft_sigmoid_vortex_lab.py`](./tensor_graft_sigmoid_vortex_lab.py).
- **K3 / arithmetic and period-data experiments:** [`hodge265.lean`](./hodge265.lean) and [`blind_nonkummer_k3_sigmoid_mcp_bridge.py`](./blind_nonkummer_k3_sigmoid_mcp_bridge.py).
- **Curves, Belyi structures, and related arithmetic:** [`hodge268.lean`](./hodge268.lean), [`hodge271.lean`](./hodge271.lean), [`hodge272.lean`](./hodge272.lean), [`hodge273.lean`](./hodge273.lean), and [`hodge274.lean`](./hodge274.lean).

Start with the module's opening docstring, then read the definitions and theorem statements. For a Python experiment, read the header, arguments, and emitted report before interpreting its plots.

## What counts as evidence here?

The project intentionally combines tools with different evidentiary roles. Keep these levels separate when reading, reviewing, or citing a result.

1. **Lean theorem:** Lean checks that the supplied proof term has the stated type under the imports, assumptions, and axioms in scope. This is strong evidence for that exact proposition. It does not silently prove a stronger geometric interpretation written in a comment.
2. **Exact symbolic or arithmetic certificate:** A polynomial identity, rational calculation, discriminant factorization, or finite certificate can be exact and valuable. Its mathematical meaning still depends on the definitions and hypotheses connecting it to the geometric object of interest.
3. **Numerical experiment:** A fitted coefficient, approximate period, sampled orbit, or small residual is a discovery lead. Numerical agreement alone is not an exact identity or a proof of a universal statement.
4. **Geometric interpretation:** Claims about a variety, morphism, quotient, branch divisor, genus, group action, cohomology class, or algebraic cycle require the relevant geometric objects and maps to be constructed and the claimed properties to be established. A numerical equality encoding part of a formula is not a substitute for those bridges.

For example, `ring` can prove a polynomial identity exactly, and `omega` can prove an arithmetic equality. Neither tactic, by itself, constructs a curve or proves that a proposed map is a covering map. Likewise, a Python routine can discover a plausible exact relation, but the relation must be stated with the right hypotheses and independently certified before it is treated as a theorem.

When assessing a result, check:

- the exact Lean theorem statement, not only its docstring;
- all hypotheses, side conditions, coercions, and denominator restrictions;
- the axioms reported by `#print axioms` for central theorems;
- whether the formalized object is actually the intended geometric object;
- whether a numerical input, fit, truncation, or finite search is being used to motivate a broader claim.

The preferred standard for new central results is **no `sorry`, no `native_decide`, explicit hypotheses, and an accompanying `#print axioms` audit**. A clean axiom report is useful, but it does not replace checking that the theorem says what the mathematical argument needs.

## Getting started

### Clone

```bash
git clone https://github.com/patrickkelava1994-bot/rationalhodge.git
cd rationalhodge
```

### Python experiments

Python requirements are currently script-specific; there is not yet a repository-wide `requirements.txt` or `pyproject.toml`. Several experiments use NumPy, SymPy, and Matplotlib. Some specialized scripts require additional packages (for example, PyTorch) or external local services.

A basic environment for many of the smaller experiments is:

```bash
python3 -m venv .venv
source .venv/bin/activate
python -m pip install --upgrade pip
python -m pip install numpy sympy matplotlib
```

Examples:

```bash
python3 double_infinite_fermat3_ghc_lab.py
python3 tensor_graft_sigmoid_vortex_lab.py --beta -1.0 --gamma 0.25 --order 6
```

These are examples, not a guarantee that every script runs with only the packages above. Check the imports and usage notes at the top of the specific script. Record the Python and package versions when contributing reproducible results.

### Lean 4

Lean files generally import `Mathlib`. The root `lakefile.toml` defines many libraries, but the current configuration also refers to `Stacks` and `Weil` through **absolute paths on the original development machine**. At the time this README was written, the repository root did not contain a `lean-toolchain` file or a Lake manifest. Consequently, a fresh clone is **not yet a portable, one-command Lean build**.

Before running Lean on another machine, the project dependencies and toolchain need to be pinned and the local `Stacks` / `Weil` paths need to be replaced with portable dependency declarations or documented setup steps. Once the Lake environment is configured, a single file can be checked with:

```bash
lake env lean hodge274.lean
```

Use the corresponding filename for the module under review. Do not report a module as compiled merely because it appears in `lakefile.toml` or because a previous session's manifest says it passed.

## Contributing

Contributions from algebraic geometers, geometers, number theorists, Lean users, and computational researchers are welcome. A useful contribution may be a new construction, a missing lemma, a counterexample, an independent verification, a sharper hypothesis, a reproducible numerical experiment, or a correction to an existing interpretation.

### Suggested workflow

1. Open an issue or discussion describing the target statement, the relevant existing files, and what is not yet established.
2. Work on a focused branch. Prefer a small, reviewable module or script over a large unrelated upload.
3. In a pull request, identify the exact definitions and theorem names, list assumptions, give the command used to check the Lean file, and include relevant output or logs.
4. For computational work, include inputs, parameters, versions, seeds where relevant, and the generated report. Explain which outputs are approximate and which are exact.
5. State explicitly what the contribution proves and what remains conjectural or dependent on an unformalized geometric argument.

### Lean contribution checklist

- Give definitions mathematical names and document the intended objects.
- Put all material assumptions in theorem statements; avoid relying on unstated side conditions.
- Keep algebraic identities, analytic estimates, and geometric conclusions as distinct lemmas when that makes the logical bridge visible.
- Avoid `sorry` and `native_decide` in proof contributions.
- Add `#print axioms` for important theorems and report the exact Lean / Mathlib environment used.
- Include a short explanation of how the formal statement corresponds to the intended mathematical claim.

### Python contribution checklist

- Make parameters and assumptions explicit; avoid silently hard-coding the target answer in a purported blind reconstruction.
- Distinguish exact rational/algebraic calculations from floating-point approximations.
- Save a machine-readable report alongside plots where practical.
- Include enough information to reproduce the experiment, including random seeds and package versions when applicable.
- Explain how a numerical discovery becomes an exact candidate, and where the Lean certificate enters.

### Attribution and collaboration

Credit should reflect the mathematical and technical substance of contributions, not just the number of commits. Record substantial ideas, constructions, proofs, counterexamples, implementation work, and independent reviews in issues or pull requests so that the project history preserves who contributed what.

Any bounty, prize, or reward arrangement should be discussed transparently and agreed separately by the relevant participants before a claim is submitted. The existence of a repository contribution or a merged commit does not, by itself, determine eligibility under an external prize programme or its rules.

## Current limitations and housekeeping

- The repository is a large, mostly flat workspace; the filename map above is thematic, not exhaustive.
- Lean dependency and toolchain setup needs to be made portable.
- Python dependencies are not yet centralized in a requirements file or project metadata.
- Generated reports and session manifests are snapshots. Check their timestamps and source commit before treating them as current.
- No `LICENSE` file was present at the repository root when this README was prepared. Until a license is added, do not assume that the repository grants permission to reuse or redistribute its contents.

## How to cite or discuss a result

When referring to a result, give the file path, namespace, theorem name, and commit SHA where possible. For computational findings, also cite the script and report that generated them. This makes it possible for another researcher to locate the exact version and distinguish a Lean-checked proposition from an exploratory result.

---

This README is an orientation guide for collaborators. The source files and their exact statements remain authoritative.
