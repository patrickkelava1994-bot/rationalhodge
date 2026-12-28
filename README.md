# Prime symmetry: two parallel tracks

This package tests two different prime-modulus reductions against the current
`rationalhodge` Shioda character checker.

## Result at a glance

The exact scanner was run over every odd prime through 43. All checks passed.

| prime range | Hodge six-multisets | pair-free Hodge cases | pair-orbits | Burnside count |
|---|---:|---:|---:|---:|
| 3 through 43 | checked individually | 0 at every prime | checked individually | exact match |

The counts are not random. Put `h = (p-1)/2`. The number of pair-symmetric
six-multisets is

\[
  \binom{h+2}{3},
\]

because a six-character is three complementary pairs, with repetition,
chosen from the `h` classes `{a,-a}`.

The number of Galois-scaling orbits among these pair-multisets is

\[
  \frac{1}{h}\left(\binom{h+2}{3} +
  \begin{cases}
     2h/3,&3\mid h,\\
     0,&3\nmid h.
  \end{cases}\right).
\]

The correction term comes from the two nonidentity elements of order three
in a cyclic group of order divisible by three. Such a translation fixes a
three-multiset exactly when it is one full orbit of length three.

## Track A — centred-residue odd operator

For a prime `p`, define

\[
  K_p(t,a)=2(ta\bmod p)-p.
\]

If `m_a` is the multiplicity of `a` in a six-character `alpha`, then the
Shioda equations say

\[
  \sum_{a\in\mathbf F_p^\times}m_aK_p(t,a)=0
  \qquad(t\in\mathbf F_p^\times).
\]

Also `K_p(t,-a)=-K_p(t,a)`. Thus only the odd multiplicity component
`m_a-m_{-a}` is visible. Multiplicative Fourier transform diagonalizes this
operator. On an odd multiplicative character `chi`, its eigenvalue is
proportional to

\[
  \sum_{a=1}^{p-1}a\,\chi(a),
\]

which is a nonzero multiple of the generalized Bernoulli value
`B_{1,chi}` (equivalently `L(0,chi)`). For prime modulus, every nontrivial
character is primitive; the standard nonvanishing theorem for odd primitive
Dirichlet characters gives a nonzero eigenvalue. Consequently the odd part
of the multiplicity function must vanish:

\[
  m_a=m_{p-a}\quad\text{for every }a.
\]

That would prove that every prime-degree Hodge six-character is made of
three vanishing pairs. Removing one pair leaves a surface Hodge character;
the repository's `IsAlgCert.surface`, `IsAlgCert.vp`, and `joinZero`
constructors then certify the original six-character.

The Python script independently checks the finite-dimensional operator by
computing an exact determinant of the square minor with row/column indices
`1..(p-1)/2`. This is a prime-by-prime exact check, not a proof that the
determinant is nonzero for every prime. The uniform proof should be written
using the character-sum / `L(0,chi)` nonvanishing theorem, not by extrapolating
the determinant data.

## Track B — projective pair-label orbit map

Assuming (or computationally verifying) pair symmetry, encode each pair
`{a,p-a}` by the projective label `[a]` in

\[
  Q_p=\mathbf F_p^\times/\{+1,-1\},\qquad |Q_p|=h.
\]

A six-character becomes an unordered three-multiset in `Q_p`. Galois scaling
acts on `Q_p` by translation in its cyclic group structure. This yields the
Burnside formula above and a much smaller canonical orbit problem than
scanning all six-tuples.

This is the surviving combinatorial mapping even if the analytic proof in
Track A needs further work. It also suggests the composite-modulus extension:
stratify residues by `gcd(a,m)` first, then perform the projective scaling
quotient inside each GCD layer. That aligns with the existing GCD-layer and
stabilizer computations in `POLYGAMMA_SHELL_THEOREM.md`.

## Files

- `prime_symmetry_tracks.py`: standard-library exact enumeration, Bareiss
  determinant, and Galois-orbit census.
- `prime_parallel_report.json`: machine-readable results for all odd primes
  through 43.
- `PrimeSymmetryTracks.lean`: Lean overlay. It extracts the centred-weight
  zero equation from the repository's existing `IsHodge` predicate, proves
  the pair-tail certificate bridge, and checks the initial Burnside counts.

Run the Python audit:

```bash
python3 prime_symmetry_tracks.py --max-prime 43 --show-orbits 5 \
  --json-out prime_parallel_report.json
```

Run the Lean overlay from the `rationalhodge` repository root:

```bash
lake env lean PrimeSymmetryTracks.lean
```

I could not run Lean in the artifact-building environment, so the Lean source
is supplied for local compilation and should not yet be treated as a verified
build. The Python script and report were executed successfully.

## Scope warning

This is a prime-modulus strategy for the six-entry `(2,2)` Shioda condition.
It does not establish a uniform finite cutoff for all moduli, and it does not
solve composite degrees. Composite moduli are precisely where imprimitive
characters, vanishing Euler factors, and distinct GCD layers may leave an
odd kernel that Track A does not see. Track B is the natural place to study
that residual structure.

## Composite-modulus result: the operator becomes a shell map

The composite audit extends the matrix beyond prime moduli. For every tested
`m = 3,...,120`, modular row reduction found rank exactly `phi(m)/2` for the
full centred operator. This is an exact rational-rank certificate for each
individual tested `m`: the modular rank supplies a nonzero minor, while
`t -> -t` gives the matching upper bound `phi(m)/2`.

The dimensions therefore fit the formula

\[
  \dim\ker T_m = \left\lfloor\frac{m-1}{2}\right\rfloor
                 -\frac{\varphi(m)}2.
\]

For prime `p`, the right-hand side is zero. For composite `m`, it counts the
non-self-opposite nonunit residue-pair labels. (When `m` is even, the special
residue `m/2` is self-opposite and has centred weight zero; it is kept as a
separate token rather than included in this odd operator.)

This suggests a uniform conductor proof. If `chi` is an odd character of
`U_m` with primitive conductor `f`, look at the GCD shell `d=m/f`, consisting
of residues `a=d*u` with `u` a unit modulo `f`. The identity

\[
  K_m(tdu)=d K_f(tu)
\]

reduces that shell to the centred convolution modulo `f`. On the primitive
odd character `chi*` of conductor `f`, its Fourier eigenvalue is
proportional to

\[
  \sum_{u\in U_f}u\,\overline{\chi^*(u)}
  = -f L(0,\overline{\chi^*}),
\]

which is nonzero for primitive odd characters. Therefore the exact-conductor
shell supplies that character mode. Taking all divisors/conductor shells
should give the full odd output space, of dimension `phi(m)/2`. This is the
analytic explanation for the maximal rank observed in the finite scan.

The distinction is now sharp:

- At prime degree there is only one nontrivial GCD shell. The operator is
  square and injective, so every Hodge six-character is three vanishing
  pairs.
- At composite degree, several GCD shells feed the same odd output space.
  The map is surjective but has a nontrivial integer kernel. Pair-free Hodge
  characters are small integral points in that kernel.

## Degree 33: the shell map separates the two residual orbits

The exact scan found 14 pair-free, zero-sum-triple-free Hodge six-tuples at
`m=33`, but they form exactly **two** Galois-scaling orbits. Their shell
profiles are distinct:

1. `degree33Witness = [1,4,16,22,25,31]` has one token at reduced modulus
   `3` and five at modulus `33`.
2. `degree33QuasiRep = [1,4,15,23,26,30]` has two tokens at reduced modulus
   `11` and four at modulus `33`.

These are precisely the two degree-33 residual representatives already
present in `HodgeFrontierAokiAudit.lean`: the first is handled by the level-66
lift, and the second by the `(12,21)` gluing of two surface characters. The
GCD-shell signature distinguishes them without special-casing their lists.

This is the bridge I would pursue next: compute the integer kernel lattice
of `T_m` shell-by-shell, then enumerate its vectors with the six-entry
`\ell^1` budget and test which are covered by vanishing pairs, zero-sum
triples, Aoki families, or quasi-decomposition. That is a more informative
search space than brute-forcing all six-tuples.

## References for the analytic input

The identity between generalized Bernoulli values and `L(0,chi)`, together
with nonvanishing for odd characters, is recorded in these lecture notes:
[generalized Bernoulli special values](https://sites.lsa.umich.edu/kartikp/wp-content/uploads/sites/1326/2024/07/L3.pdf)
and [the `L(0,chi)` special-value formula](https://math-sites.uncg.edu/number-theory/wp-content/uploads/sites/6/2018/01/special-values.pdf).
The classical Maillet determinant / relative cyclotomic class-number connection
is also relevant background: [Endō, *On the Maillet determinant associated
with a Dirichlet character*](https://www.sci.kumamoto-u.ac.jp/~kjm/BKI/kjmpdf/KJM-21/v21-1-endo.pdf).

These are sources for the number-theoretic input, not a claim that the full
conductor-shell theorem has already been formalized in Lean. The current Lean
overlay formalizes the centered-weight extraction and the certificate bridge;
the Fourier/conductor argument remains the main theorem to formalize.
