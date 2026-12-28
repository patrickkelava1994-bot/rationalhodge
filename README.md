# Euler-totient-weighted Kalmár K3 prototype

This bundle tests a concrete way to turn multiplicative combinatorics into an explicitly algebraic complex surface.

## 1. Weighted Kalmár data

Let `K_phi(1)=1`, and for `n>1` define

\[
K_\varphi(n)=\sum_{\substack{d\mid n\\d>1}}\varphi(d)K_\varphi(n/d).
\]

Equivalently, sum over all ordered factorizations `n=a_1...a_r` with every `a_i>1`, weighting each factorization by `prod_i phi(a_i)`. The unweighted Kalmár function counts ordered factorizations; this is one explicit, natural totient-weighted variant.

For `Re(s)` sufficiently large, its Dirichlet series is

\[
\sum_{n\ge1}\frac{K_\varphi(n)}{n^s}
=\sum_{r\ge0}\left(\sum_{n\ge2}\frac{\varphi(n)}{n^s}\right)^r
=\frac{1}{2-\zeta(s-1)/\zeta(s)}
=\frac{\zeta(s)}{2\zeta(s)-\zeta(s-1)}.
\]

This is useful arithmetic structure, but it is not itself an algebraic function of `s`.

## 2. Finite combinatorics gives a branch polynomial

Take `n=2^i 3^j`, with `0<=i,j<=4`, and set `c_ij=K_phi(2^i 3^j)`. The exact table is:

```text
[1, 2, 10, 50, 250]
[1, 6, 38, 230, 1350]
[3, 22, 158, 1062, 6830]
[9, 78, 622, 4558, 31598]
[27, 270, 2358, 18622, 137766]
```

Form

\[
F(x,y)=\sum_{i,j=0}^4 c_{ij}x^iy^j.
\]

Its homogenization has bidegree `(4,4)` on `B=P^1 x P^1`:

\[
F_h=\sum_{i,j=0}^4c_{ij}X_1^iX_0^{4-i}Y_1^jY_0^{4-j}.
\]

Use it as a branch section of `L^2=O(4,4)`, where `L=O(2,2)`. The double cover

\[
S\longrightarrow P^1\times P^1,\qquad w^2=F_h,
\]

is then a candidate K3 surface.

## 3. Exact smoothness certificate

A singular point of the branch curve in an affine chart would satisfy `G=G_s=G_t=0`. Eliminating `t` gives two univariate resultants

\[
R_t(s)=\operatorname{Res}_t(G,G_t),\qquad
R_s(s)=\operatorname{Res}_t(G,G_s).
\]

A singular point would force a common root of both. In each of the four standard charts of `P^1 x P^1`, the script computes exact rational resultants and an explicit Bezout identity

\[
A(s)R_t(s)+B(s)R_s(s)=1.
\]

Thus the branch divisor has no singular point in any chart. The four charts cover the projective base, so the branch curve is smooth.

For a smooth double cover branched in a smooth `(4,4)` divisor, the double-cover formula gives

\[
K_S=\pi^*(K_B\otimes L)=\pi^*O_B=O_S,
\]

and `pi_* O_S = O_B plus O_B(-2,-2)` gives `h^1(O_S)=0`. Hence this is a K3 surface.

## 4. Run

```bash
python3 -m pip install sympy
python3 euler_totient_kalmar_k3.py --out euler_totient_kalmar_k3_report.json
```

All recurrence, polynomial, resultant, gcd, and Bezout arithmetic is exact integer/rational arithmetic. The JSON report records the coefficient table, all four local smoothness checks, and the Bezout polynomials.

## 5. What this does not prove

It proves that the finite weighted-Kalmár coefficient table defines a smooth algebraic K3 model. It does **not** prove that this K3 realizes any rational Hodge class on the Fermat varieties in `rationalhodge`, nor that its periods are the same as a target Taylor-graft series.

The natural next Taylor-graft experiment is a one-parameter deformation `F_h(lambda)=F_h+lambda*G_h`, followed by a local period expansion. Hermite-Pade can suggest an algebraic relation, but the relation must then be certified by an exact Picard-Fuchs/algebraic de Rham identity; finite jet agreement alone is not a proof.
