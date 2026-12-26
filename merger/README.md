# Complex-geometry bridge groundwork

**Status: planning and interfaces only. No Hodge or Generalized Hodge Conjecture proof is claimed here.**

This folder records a conservative route for relating this repository's arithmetic character certificates to the complex-geometric Hodge/GHC interfaces in [`hodge-computer/statement`](https://github.com/hodge-computer/statement) and the polynomial-certificate experiments in [`hodge-computer/sextics`](https://github.com/hodge-computer/sextics). It does not copy or import code from those projects.

## Chosen first test case

Use the degree-six Fermat fourfold

```text
X₆⁴ = { [x₀:…:x₅] ∈ ℙ⁵(ℂ) : x₀⁶ + … + x₅⁶ = 0 }
```

as an **interface test only**, at cohomological degree `k = 4` and coniveau `c = 2`. This is a natural overlap with the local arithmetic layer: `FermatFourfoldHodge.fermat_fourfold_hodge_all_m_3_to_18` includes `m = 6`. It is not asserted to be one of the fixed involution-symmetric targets in `hodge-computer/sextics`.

The north-star statement is `HodgeStatement.GeneralizedHodgeConjecture`. In the upstream formulation, a proof for a fixed case must ultimately provide a Zariski-closed support `Z ⊆ X`, its codimension bound, and vanishing of the relevant rational Betti classes after restriction to `X \ Z`.

## Existing building blocks and their boundaries

| Building block | What it supplies | What remains missing |
| --- | --- | --- |
| [`FermatFourfoldHodge.lean`](../FermatFourfoldHodge.lean) | `IsHodge`, the inductive `IsAlgCert` calculus, `isAlgCert_isHodge`, and a finite-range theorem giving certificates for Hodge characters, including degree six. | The certificate is combinatorial character data; it is not by itself an element of `BettiQ`, a geometric cycle, or a support subset. |
| [`FermatHodgeBridgeCore.lean`](../FermatHodgeBridgeCore.lean) | `FermatCohomologyBridge` and `fermat_fourfold_hodge_conjecture_3_to_18` show how certificates would imply an algebraic-cycle-subspace inclusion. | The bridge's cohomology spaces, eigenspaces, cycle-class image, decomposition, and geometric preservation rules are fields supplied by the caller. This is a conditional adapter theorem, not their construction. |
| [`statement/HodgeStatement/Statement.lean`](https://github.com/hodge-computer/statement/blob/f65f5af0876447afc7007b0bb75a8d4bc52c262d/HodgeStatement/Statement.lean) | Defines smooth projective varieties, Betti cohomology, Hodge coniveau, geometric coniveau by excision, and the GHC/ordinary-HC propositions. | It does not expose the local Fermat `IsAlgCert` calculus or its `AlgCycles` interface. The upstream README says the formalization proves definitions and sanity checks; the equivalence argument is in a paper document. |
| [`sextics/formal/README.md`](https://github.com/hodge-computer/sextics/blob/b826328aace73d9c9ca07ad43daee56d9f6a9155/formal/README.md) and [`Verify.lean`](https://github.com/hodge-computer/sextics/blob/b826328aace73d9c9ca07ad43daee56d9f6a9155/formal/lean/HodgeComputer/Verify.lean) | For each catalogue entry, a fixed sextic target and an exact rational-vector-field certificate: homogeneity, denominator admissibility, and a cleared polynomial identity. | `HodgeComputer.HasCertificate` is not a cohomology class or a cycle/support witness. No theorem currently maps it to `HasGeometricConiveau` in the statement project. |
| [`hodge259.lean`](../hodge259.lean) | Complex sigmoid derivatives, phase-log-derivative coefficient uniqueness, and a separate real rational-map contraction result. | These analytic statements do not supply the cohomology, cycle, or excision data required by the GHC target, so they are not on this first proof path. |

The two upstream repositories are Apache-2.0 licensed. This folder links to pinned source revisions rather than vendoring either project; preserve attribution and license notices if code is ever reused.

## Proof-shaped integration plan

1. **Make the environment reproducible.** Pin a Lean toolchain and dependencies in an isolated adapter package. The upstream projects pin Lean 4.36.0; this checkout currently has no `lean-toolchain`, and its `lakefile.toml` contains machine-specific absolute dependency paths.
2. **Build the geometric object.** Represent `X₆⁴` as a `HodgeStatement.SmoothProjectiveVariety 5 4` and prove the degree, projective, and smoothness obligations. Keep the target polynomial and coordinate order explicit.
3. **Realize the arithmetic data.** Construct the map from each relevant Shioda character/eigenspace into rational Betti cohomology. Prove that the selected subspace has Hodge coniveau `(k,c) = (4,2)`.
4. **Supply actual support.** Construct a closed algebraic subset `Z ⊆ X₆⁴` with `zariskiDim Z + 2 ≤ 4`; prove the chosen Hodge subspace lies in the kernel of `bettiQRestrict` to `X₆⁴ \ Z`. If using the local cycle-class route, also prove that the realized cycles are supported on this `Z` and that their classes restrict to zero.
5. **Compose only after the bridge exists.** Apply the fixed-instance GHC target only once the same `Z` works for the full subspace. For an ordinary Hodge class, specialize to `k = 2p` and `c = p`.
6. **Evaluate the sextic certificate route separately.** For a selected catalogue target `(F,q,A)`, first prove what geometric object its `HasCertificate` output represents. Until a theorem connects that output to a Hodge subspace and an admissible support, treat it as a polynomial certificate, not as progress that closes the GHC implication.

The crucial missing arrow is therefore

```text
local arithmetic certificate
    → actual rational Betti/Hodge class
    → explicit closed support of the required codimension
    → vanishing under restriction to the complement
```

Each arrow is a separate theorem obligation. A numerical experiment, a character certificate, or a conditional abstract bridge cannot replace any of them.

## Explicit non-goals for this groundwork

- Do not claim the Hodge conjecture or GHC is proved.
- Do not treat a theorem named “Hodge conjecture” as unconditional without reading its parameters and hypotheses.
- Do not equate `FermatCohomologyBridge.AlgCycles` with the statement project's excision-defined geometric coniveau without a proved comparison.
- Do not equate the sextics rational-vector-field certificate with algebraicity of a cohomology class.
- Do not add either upstream repository as a dependency until the isolated package builds against pinned revisions.

## Current next milestone

Implement and verify one small adapter theorem for `X₆⁴`: turn a concrete local character certificate into a named rational Betti class, then exhibit one actual codimension-two support and prove the restriction vanishes. Only after this vertical slice works should the adapter be generalized or applied to a `hodge-computer/sextics` target.
