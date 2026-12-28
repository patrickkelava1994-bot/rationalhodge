# Polygamma spectral shells on Fermat Hodge characters

## 1. Setup

Let `q >= 2`, let `U_q = (Z/qZ)^×`, and let `B` be a finite multiset in
`U_q`. Write `f(b)` for its multiplicity function. For an integer order
`r >= 1`, define

\[
K_r(u)=\psi^{(r)}(u/q),\qquad
P_r(t)=\sum_{b\in U_q}f(b)K_r(tb),\quad t\in U_q,
\]

where `\psi^(r)` is the order-r polygamma function and all products are
reduced modulo `q`.

The decisive identity is

\[
\psi^{(r)}(x)=(-1)^{r+1}r!\,\zeta(r+1,x).
\]

For every Dirichlet character `chi` modulo `q`, the multiplicative Fourier
coefficient of the kernel is

\[
\begin{aligned}
\widehat K_r(\chi)
&=\sum_{u\in U_q}\overline{\chi(u)}\,\psi^{(r)}(u/q)\\
&=(-1)^{r+1}r!q^{r+1}
  \sum_{\substack{n\ge1\\(n,q)=1}}\frac{\overline{\chi(n)}}{n^{r+1}}\\
&=(-1)^{r+1}r!q^{r+1}L(r+1,\overline\chi).
\end{aligned}
\]

Since `r+1 > 1`, the Dirichlet Euler product converges absolutely and has
no zero factors. Hence every `\widehat K_r(chi)` is nonzero. The associated
multiplicative convolution operator is therefore invertible on the finite
group algebra of `U_q`.

## 2. Quotient-symmetry theorem

Let `d | q` and let

\[
\pi_{q,d}:U_q\longrightarrow U_d,\qquad
K_{q,d}=\ker(\pi_{q,d}).
\]

Then

\[
P_r(tk)=P_r(t)\quad\text{for all }t\in U_q,\ k\in K_{q,d}
\]

if and only if

\[
f(kb)=f(b)\quad\text{for all }b\in U_q,\ k\in K_{q,d}.
\]

**Reason.** Multiplication by `k` on the argument of `P_r` corresponds to
multiplication by `k` on the input multiplicity function `f`. The
polygamma convolution is invertible, so it cannot create or erase an
invariance under a subgroup action. In particular, the polygamma profile
factors through `U_q -> U_d` exactly when the original multiset is a union
of full `K_{q,d}`-cosets, with multiplicities constant on each coset.

This is the finite-group version of the proposed shell picture: the quotient
coordinate is the visible projection, while the kernel is the fibre hidden
inside that projection.

## 3. Reflection-breaking theorem

Define

\[
D_r(t)=\sum_b f(b)\left[
  \psi^{(r)}(\langle tb\rangle_q/q)
 -\psi^{(r)}(1-\langle tb\rangle_q/q)\right].
\]

Its character eigenvalue is

\[
(1-\overline{\chi(-1)})\widehat K_r(\chi).
\]

Thus it vanishes on even characters and is nonzero on every odd character.
Consequently,

\[
D_r\equiv0\quad\Longleftrightarrow\quad f(b)=f(-b)\text{ for all }b.
\]

So the reflection-odd polygamma signal vanishes exactly when the layer is
built from complementary pairs. For a Fermat character, such a pair in the
`q`-layer lifts to an original vanishing pair `a+(m-a)=m`.

For the residuals below, every listed unit layer is reflection-asymmetric;
therefore its reflection-odd profile is nonzero.

## 4. GCD-shell decomposition of the Shioda weight

For an entry `a_i` modulo `m`, put

\[
g_i=\gcd(a_i,m),\qquad q_i=m/g_i,\qquad b_i=a_i/g_i\in U_{q_i}.
\]

Let `B_q` be the multiset of all normalized `b_i` with `q_i=q`. Then for
every `t in U_m`,

\[
\boxed{\displaystyle
\sum_i (t a_i\bmod m)
=\sum_{q\mid m}\frac{m}{q}
  \sum_{b\in B_q}(tb\bmod q).}
\]

This decomposes the Hodge residue-sum condition into divisor-indexed layers.
The script `polygamma_shell_probe.py` computes this decomposition, exact
Shioda residue sums, multiplicative stabilizers, quotient-kernel invariances,
and exact kernel-coset matches using integer arithmetic only.

## 5. What the current residuals show

### Degree 32

For `alpha = [1,9,17,20,24,25]`, the exact layers are

- `q=32`: `[1,9,17,25]`;
- `q=8`: `[5]`;
- `q=4`: `[3]`.

The `q=32` layer is exactly `ker(U_32 -> U_8)`, of size 4, and is also
invariant under `ker(U_32 -> U_16)`. Its polygamma profile descends to both
`U_8` and `U_16`, while its reflection-odd profile is nonzero. That is a
particularly clean hidden-fibre / broken-reflection signature. The Hodge
residue sum is exactly 96 for every unit modulo 32. The character is already
closed by the shipped `.cancel2` constructor, so this is a search fingerprint,
not a missing proof rule.

### Degree 33

For `alpha = [1,4,16,22,25,31]`, the layers are

- `q=33`: `[1,4,16,25,31]`;
- `q=3`: `[2]`.

The `q=33` multiset has a setwise multiplicative stabilizer of order 5,
namely `{1,4,16,25,31}`. However, that stabilizer is not the kernel of either
proper divisor reduction `U_33 -> U_3` or `U_33 -> U_11`. The layer does not
factor through either smaller modulus. Its Hodge residue sum is exactly 99
for every unit modulo 33. This is a symmetry, but not the quotient-fibre
symmetry that would directly simplify the residual to a lower modulus.

### Degree 50 residual and terminal Aoki block

For the residual `alpha = [1,7,27,30,41,44]`, the layers are

- `q=50`: `[1,7,27,41]`;
- `q=25`: `[22]`;
- `q=5`: `[3]`.

The reduction `U_50 -> U_25` has trivial kernel, so it supplies no shell
compression for the residual itself. The nested certificate terminates at the
Aoki sextuple `[4,14,24,30,34,44]`. That terminal block has

- `q=25`: `[2,7,12,17,22]`, which is the coset `2 ker(U_25 -> U_5)`;
- `q=5`: `[3]`.

The kernel has size 5. Its polygamma profile descends to `U_5`; this gives a
clear spectral fingerprint of the Aoki terminal block in the nested
(two-pair, two-pair, Aoki) certificate.

The all-`5k` family in `hodge118_tower_hodge_bridges.lean`,
`(a,k+a,2k+a,3k+a,4k+a,5(k-a))`, is exactly the same list as the existing
Aoki `d=5` standard element at modulus `m=5k`. It is an alternate derivation
of the known family, not a new certificate constructor.

## 6. What this does and does not buy

It buys an exact **spectral symmetry pre-pass** for the atlas:

1. split a candidate by gcd layers;
2. compute each layer's unit-group stabilizer and divisor-kernel symmetries;
3. flag full kernel cosets as possible Aoki/standard-element terminal blocks;
4. use the reflection-odd signature to detect complement-pair structure;
5. pass promising candidates to the existing exact `IsAlgCert` witness search.

It does not itself yield an `IsAlgCert`, an algebraic cycle, or the geometric
Chow-to-Betti bridge. The tests verify finite integer/group claims. The Fourier
identity supplies the analytic connection to polygamma, but no polygamma
values are numerically approximated in the tests.
