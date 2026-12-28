# Degree 33: the exceptional character is now a concrete target

## Literature boundary

Genival da Silva Jr.'s 2021 paper, *Notes on the Hodge conjecture for Fermat varieties*, discusses the degree-33 Fermat case as an exceptional Hodge character beyond the induced-structure method. The paper says Shioda's program fails at degree 33 and raises the candidate-cycle question.

A later arXiv preprint by Rifat Jumagulov, *The Hodge conjecture for Fermat fourfolds of odd degree at most 199* (posted 28 July 2026), makes a much stronger claim: its Theorem 1.1 states that the Hodge conjecture holds for every odd-degree Fermat fourfold through degree 199. The preprint's Theorem 1.4 treats the degree-33 character by lifting it to level 66, constructing the lifted algebraic class using grade-2 factors and Aoki/da Silva operations, then descending along

\[
X_{66}^{4}\longrightarrow X_{33}^{4},\qquad
(x_0:\cdots:x_5)\longmapsto(x_0^2:\cdots:x_5^2).
\]

This note treats that work as an arXiv preprint claim; it does not assert a journal-publication status or independently validate the paper's complete odd-degree census.

References:

- da Silva Jr., *Notes on the Hodge conjecture for Fermat varieties* (2021): <https://doi.org/10.1017/exp.2021.14>
- Jumagulov, *The Hodge conjecture for Fermat fourfolds of odd degree at most 199* (2026): <https://arxiv.org/abs/2608.18134>

## What the Python scanner finds at m = 33

The included scanner checked all 20 units modulo 33 and enumerated all sorted length-six tuples with total sum 99. Its output:

- 990 Hodge-character multisets;
- 104 permutation-plus-Galois orbits;
- 976 multisets contain a vanishing pair;
- 10 multisets are caught by a one-pair quasi-decomposition into two grade-2 quadruples;
- 4 multisets remain after those tests, but they form just one Galois orbit.

The unique remaining orbit has representative

\[
w=(1,4,16,22,25,31).
\]

The second pair-free orbit is not a second exception: the scanner finds the quasi-decomposition obtained by adjoining \((12,21)\):

\[
(1,4,15,23,26,30)+(12,21)
\]

is partitioned into the two grade-2 quadruples

\[
(1,12,23,30),\qquad (4,15,21,26).
\]

This is exactly the distinction that the smaller scanner (which only removed vanishing pairs and zero-sum triples) missed. The four remaining sorted tuples are Galois conjugates in the single orbit of \(w\), not four independent obstructions.

## The level-66 arithmetic replay added to the Lean overlay

Set

\[
a=2w\pmod {66}=(2,8,32,44,50,62),
\]

and define

\[
\begin{aligned}
\delta&=(1,65,25,41),\\
S&=(2,8,32,41,50,65),\\
Q&=(1,25,44,62),\\
\beta&=(2,32,65,33),\\
\gamma&=(8,41,50,33).
\end{aligned}
\]

The scanner checks the exact multiset identities

\[
a\uplus\delta=S\uplus Q,
\qquad
S\uplus(33,33)=\beta\uplus\gamma,
\]

and the grade conditions:

- `a` and `S` are grade 3 at level 66;
- `delta`, `Q`, `beta`, and `gamma` are grade 2 at level 66.

The Lean overlay turns these arithmetic identities into a derivation in the repo's existing `IsAlgCert` calculus:

1. `beta` and `gamma` receive the `surface` constructor from their grade-2 Hodge conditions.
2. `glueNonzero` constructs a certificate for `S` along the common self-pair `33`.
3. `joinZero` combines `S` with the grade-2 surface certificate `Q`.
4. A permutation identifies that join with `a` plus the two vanishing pairs in `delta`.
5. Two `cancelVP` steps remove those pairs.
6. `ascent` transfers the certificate from level 66 back to `w` at level 33.

The Lean declarations added for this are `degree66_s_is_certificate`, `degree66_lift_is_certificate`, and `degree33_exceptional_witness_is_certificate`. The second degree-33 residual has its own `degree33_quasi_residual_is_certificate` theorem using `glueNonzero` directly.

## The important qualification

These Lean theorems prove membership in the repository's *formal certificate calculus*. The calculus is not, by itself, the construction of the geometric objects it is intended to encode. In particular, `FermatHodgeBridgeCore.lean` still requires an instantiated `FermatCohomologyBridge` whose `HodgeSpace`, eigenspaces, and `AlgCycles` genuinely come from the relevant cohomology and algebraic-cycle geometry.

The overlay therefore adds conditional theorems mapping the two degree-33 eigenspaces into a genuine cycle-class range **if** the abstract `AlgCycles` submodule is identified with that range. It does not construct this identification, the Chow-to-Betti map, the level-66 correspondences, or the pushforward/pullback maps.

The scan also leaves one residual orbit at degree 32 after its implemented patterns. That is a separate even-degree lead, not a counterexample and not treated by the odd-degree preprint theorem.
