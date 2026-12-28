# Kalmár–totient bivariate generating-function certificate

This small package is a standard-library-only exact arithmetic check for the
combinatorial input to the Euler-totient-weighted Kalmár surface.

## Run

```bash
python3 kalmar_totient_generating_function.py
python3 -m unittest -v
```

To cross-check the 5×5 table embedded in the K3 report:

```bash
python3 kalmar_totient_generating_function.py \
  --p 2 --q 3 --imax 4 --jmax 4 \
  --report euler_totient_kalmar_k3_report.json \
  --json-out kalmar_totient_gf_certificate.json
```

The report path above is the K3 construction report, not the Picard–Fuchs
report. Shell-quote paths containing parentheses, for example
`"kalmar_picard_fuchs_report(2).json"`.

## Exact identity

For distinct primes \(p,q\),

\[
C_{p,q}(X,Y)=
\frac{(1-pX)(1-qY)}
{2(1-pX)(1-qY)-(1-X)(1-Y)}.
\]

Equivalently,

\[
C_{p,q}(X,Y)=
\frac{1-pX-qY+pqXY}
{1+(1-2p)X+(1-2q)Y+(2pq-1)XY}.
\]

For \(p=2,q=3\),

\[
C_{2,3}(X,Y)=\frac{1-2X-3Y+6XY}{1-3X-5Y+11XY}.
\]

The corresponding one-variable Dirichlet series is

\[
\sum_{n\ge1}K_\varphi(n)n^{-s}=\frac{\zeta(s)}{2\zeta(s)-\zeta(s-1)},
\]
initially in a sufficiently far-right half-plane where the geometric
Dirichlet-series expansion converges absolutely.

The script computes the coefficient table in two independent ways:
(1) the defining weighted Kalmár recurrence and (2) the coefficient recurrence
obtained by multiplying by the displayed denominator. It asserts exact integer
equality of every coefficient.

## Scope

This package certifies the finite arithmetic table and its rational bivariate
generating-function recurrence. It does not certify smoothness of the branch
divisor, K3 geometry, the Gauss–Manin connection, the Picard–Fuchs operator,
the period gauge, or a Chow/Betti correspondence. It is not a Lean proof.

The repository's current Jacobian self-test is the un-suffixed
`kalmar_pf_jacobian_selftest.py`; the older `kalmar_pf_jacobian_selftest(1).py`
is a legacy duplicate with a positional report argument. Use the current file
when passing `--report`.
