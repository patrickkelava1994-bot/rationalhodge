# Polygamma / gcd-shell diagnostic

This is a small exact diagnostic for the three Fermat fourfold residuals from
`rationalhodge`. It explores whether a rational Shioda character splits into
unit-group layers that carry hidden quotient symmetries.

## Analytic identity

For `r >= 1`, the polygamma function satisfies

\[
\psi^{(r)}(x)=(-1)^{r+1}r!\,\zeta(r+1,x).
\]

For a Dirichlet character `chi` modulo `q`,

\[
\sum_{u\in(\mathbb Z/q\mathbb Z)^*}\overline{\chi(u)}\,
\psi^{(r)}(u/q)
=(-1)^{r+1}r!q^{r+1}L(r+1,\overline\chi).
\]

The eigenvalue is nonzero because `r+1 > 1` and the Dirichlet Euler product
converges absolutely. Therefore multiplicative convolution with this
polygamma kernel is invertible on the finite unit-group algebra. In
particular, its profile factors through a quotient `U_q -> U_d` exactly when
the input multiplicity multiset is invariant under the kernel of that
reduction.

The reflection-odd kernel

\[
\psi^{(r)}(x)-\psi^{(r)}(1-x)
\]
has nonzero eigenvalues on odd characters and zero eigenvalues on even
characters. Its profile is identically zero exactly when the multiplicity
function is invariant under `b -> -b`, i.e. when that gcd layer consists of
complementary pairs.

## The gcd-shell decomposition

For an entry `a` in a character modulo `m`, let `g = gcd(a,m)`, `q=m/g`, and
`b=a/g`. Then `b` is a unit modulo `q`, and

\[
\sum_i (t a_i\bmod m)
=\sum_{q\mid m}\frac{m}{q}\sum_{b\in B_q}(t b\bmod q).
\]

The script computes these layers, checks the Hodge residue identity exactly,
and determines exact invariance under kernels of all divisor reductions. It
does not evaluate special functions numerically; the analytic theorem tells
us what the corresponding polygamma profiles would detect.

## Run

```bash
python3 -m unittest -v test_polygamma_shell_probe.py
python3 polygamma_shell_probe.py --json-out polygamma_shell_report.json
```

This is a diagnostic / search-organization aid. It is not a Lean theorem, not
an `IsAlgCert` constructor, and not a geometric cycle-class construction.


## What the three residuals show

- **Degree 32**: the unit layer at `q=32` is `[1,9,17,25]`, which is exactly
  the kernel coset of `U(32) -> U(8)`. Its polygamma profile therefore descends
  to `U(8)` (and also `U(16)`). This is a genuine hidden quotient symmetry in
  the residual's unit layer. The other layers are `q=8: [5]` and `q=4: [3]`.
- **Degree 33**: the unit layer `[1,4,16,25,31]` is not invariant under the
  kernel of either proper divisor reduction `U(33) -> U(3)` or
  `U(33) -> U(11)`. It does have a separate setwise stabilizer
  `{1,4,16,25,31}` of order 5 in `U(33)`; that subgroup is not either
  reduction kernel. So this layer has a symmetry, but not the quotient
  symmetry this shell test is designed to exploit. Its polygamma profile
  does not descend to a proper divisor modulus, consistent with the level-66
  construction rather than a simple lower-modulus quotient.
- **Degree 50**: for the residual, `U(50) -> U(25)` has trivial kernel, so
  apparent descent from 50 to 25 gives no symmetry compression. But the
  terminal Aoki sextuple `[4,14,24,30,34,44]` has a much cleaner pattern:
  its `q=25` layer is `[2,7,12,17,22]`, a full coset of the size-5 kernel of
  `U(25) -> U(5)`, plus the `q=5` layer `[3]`. The polygamma profile of this
  Aoki layer descends to `U(5)`. This is a concrete structural fingerprint of
  the nested Aoki block used by the degree-50 certificate.

These are exact finite-group invariance checks. The analytic implication from
multiplicity invariance to a polygamma-profile symmetry is supplied by the
nonvanishing Fourier eigenvalues above; no floating-point polygamma evaluation
is used as evidence.
