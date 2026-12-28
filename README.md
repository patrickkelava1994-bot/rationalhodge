# Kalmár matched-cycle period check

This package numerically checks the quartic-to-Jacobian bridge on **two
independent homology cycles** at several regular fibers of the Kalmár model.

For a chosen root \(\alpha\) of the quartic, write

\[
F(x,\alpha+t)=a_4t^4+Bt^3+Ct^2+Dt,
\]

where \(D=F_y(x,\alpha)\). The root-based map is

\[
U=\frac{9D}{y-\alpha}+3C,\qquad
V=\frac{27D w}{(y-\alpha)^2},
\]

and the fiber identities are

\[
V^2=U^3-27I(x)U-27J(x),\qquad
\frac{dU}{V}=-\frac13\frac{dy}{w}.
\]

## What the script tests

At each selected real \(x\), it chooses the lower-left quartic branch point
as \(\alpha\), then maps two quartic cycles:

- the right lower-to-upper conjugate pair, mapped to the upper/middle real
  roots of the Jacobian cubic;
- the upper-left-to-upper-right pair, mapped to the lower/middle real roots.

Those adjacent branch-arc cycles give a rank-two basis of \(H_1\) on the
smooth genus-one fiber. The script independently integrates the quartic and
cubic paths, checks the cubic equation and differential identity, continues
the square-root sheet along the mapped path, and compares the two closed-cycle
periods with the factor \(-3\).

The continuation is important: the mapped path crosses the principal
square-root branch cut in the cubic coordinate. Resetting `sqrt` to its
principal value independently at every point can flip the sheet and produce
misleading period values.

## Requirements

```bash
python3 -m pip install sympy mpmath
```

## Run

From the directory containing the script:

```bash
python3 kalmar_matched_cycle_check.py \
  --report "../kalmar_picard_fuchs_report(2).json" \
  --x-values 0.01 0.02 0.05 0.10 0.20 0.30 \
  --dps 60 \
  --tol 1e-25 \
  --json-out kalmar_matched_cycle_report.json
```

The `--report` argument is optional. When supplied, the script checks that
the report's exact `I(x)` and `J(x)` agree with the invariants recomputed from
the Kalmár quartic.

## Scope

The output is high-precision numerical corroboration at the listed fibers. It
is not a formal proof of the Picard–Fuchs derivation, global monodromy, or
pointwise descent over \(\mathbb Q(x)\). Keep this report alongside, not in
place of, the exact algebraic bridge and the exact scalar-ODE coefficient
checks.
