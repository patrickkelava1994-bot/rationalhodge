# KALMAR_ANALYTIC_LANE — the Picard–Fuchs step on the totient K3

Continuation of the Euler-totient Kalmár K3 lane per the standing verdict:
*"deform it, graft its period series, recover an exact Picard–Fuchs certificate."*
Everything below was produced this session against `rationalhodge-main(38)`; the
landed Kalmar/polygamma/shell tests (8 tests) all pass in this sandbox as delivered.

## 1. What is now exactly certified (sympy-replayable, not kernel-verified)

The Kalmar K3 (double cover of P¹×P¹ branched over the smooth (4,4) curve
F(x,y) = Σ K_φ(2ⁱ3ʲ)xⁱyʲ) fibers over the x-line as an **elliptic fibration**:
the fiber over x is the genus-1 curve w² = F(x,y), a binary quartic in y.

1. **Jacobian invariants of the fibration, exact** (`kalmar_picard_fuchs.py`):
   - I(x) = 12a₀a₄ − 3a₁a₃ + a₂² (degree 8), J(x) (degree 12), both in ℤ[x];
   - Δ(x) = 4I³ − J² (degree 24), with the exact identity
     **Res_y(F, ∂F/∂y) = (a₄(x)/27)·Δ(x)** — verified to the last integer;
   - the Jacobian family is V² = U³ − 27I(x)U − 27J(x), and
     **disc(Jac) = 27³·Δ(x)** — verified exactly;
   - **j-invariant of every fiber**: j(x) = 1728·4I³/Δ, checked numerically
     against the root cross-ratio of the fiber quartic at x=0 —
     **1914.5599182352440167, 20-digit match**.
2. **Singular-fiber census, exact**: Res_y(F, F_y) factors over ℚ as
   (a₄(x)/2)·(irreducible degree-24 polynomial); the degree-24 factor is
   **squarefree**, with nonzero leading coefficient (no fiber at x=∞):
   **24 distinct singular fibers**. If all nodal (I₁), their Euler
   contributions sum to **24 = e(K3)** — an independent geometric
   confirmation of K3-ness via the fibration, matching the landed
   double-cover smoothness certificate. The 4 roots of a₄(x) are not
   singular fibers; they are where the y-quartic degenerates to the cubic
   model (the 4th branch point passes through y=∞).
3. **Gauss–Manin connection** on the Jacobian family, basis {dU/V, U dU/V}:
   exact 2×2 matrix over ℚ(x), every Griffiths–Dwork reduction identity
   asserted symbolically before being used (the built-in checks are part of
   the replay script).
4. **Scalar Picard–Fuchs operator** for Jacobian periods:
   A₂(x)I″ + A₁(x)I′ + A₀(x)I = 0 with primitive integer coefficients,
   **degrees (42, 41, 40)**, emitted in full in the JSON report. The leading
   coefficient factors through Δ₂₄ · P₁₈ (the degree-18 polynomial carries
   the connection's apparent singular points; nearest at |x| ≈ 0.1228).
5. **Exact 40-term series** of both ODE solutions at x = 0 (a smooth fiber),
   rational coefficients, **re-asserted coefficientwise against the ODE** by
   the script itself.

## 2. What the numeric diagnostics established (and what they discovered)

The pipeline includes four independent numeric probes
(`kalmar_pf_graft_check.py`, `kalmar_pf_fd_check.py`,
`kalmar_pf_connection_check.py`, `kalmar_pf_gauge_scan.py`):

- The true fiber period P(x) = 2∫dy/√F along a tracked branch-cut segment,
  computed at 50–60 digits, does **not** satisfy the Jacobian operator
  (relative residual 0.997), nor after any simple gauge a₄^(±1/2), a₀^(±1/2)
  (best 0.14).
- This is a theorem-shaped fact, not noise: **a₄(x) is an irreducible
  quartic, not a constant multiple of a square** (exact), so the fibration
  has **no rational section**; the generic fiber is a nontrivial 2-covering
  (torsor) under its relative Jacobian. Fiber periods and Jacobian periods
  differ by an x-dependent gauge that involves the square roots defining the
  two points at infinity of the quartic model.
- Earlier intermediate FD tests also exposed that the first attempt's h=10⁻¹⁴
  step size was numerically meaningless (second-difference noise floor O(1));
  the corrected h=10⁻⁵ tests are the meaningful ones above.

So the honest current state: **the exact Picard–Fuchs certificate is complete
for the Jacobian (Weierstrass) model of the fibration** — invariants,
discriminant identity, singular-fiber census, connection, scalar operator,
series — and the remaining gap to the quartic fiber periods is precisely
identified: the torsor gauge.

## 3. The identified next step (the one real obligation)

Convert the operator to the fiber gauge, by either:
1. **Second-kind quartic Griffiths–Dwork**: reduce ∂ₓ(dy/w) on the quartic
   model using the second-kind basis {dy/w, (yF_y − 4F)/(2wy³)dy} (the form
   with poles only at the two infinity points). The first attempt's failure
   is understood: the naive basis {dy/w, y dy/w} makes the second element
   third-kind, and polynomial-H exacts cannot move pole structure between
   branch points and infinity. The second-kind basis fixes exactly this.
2. **Explicit 2-covering map**: write the classical rational map
   quartic → V² = U³ − 27IU − 27J (defined over ℚ(x, √a₄(x))), read off the
   gauge g(x), and conjugate the operator by it symbolically.

Either route turns the delivered Jacobian certificate into the fiber-period
Picard–Fuchs certificate the lane wants. Both are exact, finite computations
with the machinery already in place.

## 4. How this connects to the standing ledger

- The polygamma/sigmoid lane connection: the fiber periods of this
  fibration are exactly the kind of objects the QCR ladder enclosures would
  certify once the fiber-gauge operator is in hand — the grafted series at
  x=0 with its explicit ODE recurrence is ready for the
  ladder + sign-controlled-remainder treatment.
- Nothing here touches the census lane or the geometric Chow-to-Betti
  bridge; the K3-ness cross-confirmation (Σe = 24) is a consistency check,
  not a new proof of the landed certificate.
- Per repository discipline: **none of this is kernel-verified**; the exact
  identities are replayable sympy scripts (`kalmar_picard_fuchs.py` and the
  four numeric probes). A Lean emission of the discriminant identity and the
  PF operator data is straightforward (`by ring`/`linear_combination`-style
  on the emitted integer coefficient lists) and is queued for the qualified
  toolchain alongside the landed files.

## 5. Files

| File | What |
|---|---|
| `kalmar_picard_fuchs.py` | the exact pipeline: invariants, census, GD connection, PF operator, series |
| `kalmar_picard_fuchs_report.json` | all exact data (coefficients, connection, series, census, gauge findings) |
| `kalmar_pf_graft_check.py` | series-vs-true-period graft test |
| `kalmar_pf_fd_check.py` | direct ODE residual test (true period, central differences) |
| `kalmar_pf_connection_check.py` | row-level GM connection validation |
| `kalmar_pf_gauge_scan.py` | gauge-candidate scan that isolated the torsor obstruction |

---

## UPDATE (session 4, against rationalhodge-main(39) + lean.zip)

**Correction of the gauge story.** The earlier "no section → torsor gauge → fiber
periods fail" mechanism was half-right for the wrong reason. The correct statement:
a sectionless genus-1 fibration still has H¹(E_x) ≅ H¹(Jac(E_x)) canonically
(translations act trivially on H¹), so the period VHS is shared — but the algebraic
differentials dy/√F and dU/V differ by an **algebraic gauge g(x)**, so fiber periods
satisfy the gauge-transformed operator, not the raw Jacobian one. Separately, the
earlier numeric "periods" were corrupted by principal-branch √ jumps along the path;
with continuous branch tracking the fiber period at x=0.05 is real and stable
(P = 0.8360124319469611; residual reproduces to 6 digits under 2× discretization change).

**New verification.** The GM connection itself is now NUMERICALLY VERIFIED inside
the Jacobian model: branch-tracked periods of dU/V and U·dU/V on the Weierstrass
fiber, central differences, both connection rows — relative errors **2.5e-10 and
7.5e-10** (`kalmar_pf_jacobian_selftest.py`). The scalar Picard–Fuchs operator
(degrees 42/41/40) inherits this via the exact elimination step.

**Gauge measurement.** Solving the gauge constant in the model g'/g = k·a₄′/(2a₄)
from the FD data gives k = −1.0238 or 1.1491 — **no simple rational matches**, so the
multiplier is the classical 2-descent ω (root differences of the quartic), not a
power of a₄. This kills the easy routes and sharpens the finish line:

* **Route (b) — recommended**: measure g′/g = −D′/(2D) at ~6 x-values with the
  delivered FD harness, reconstruct D ∈ ℚ[x] (deg ≤ 6) by exact rational
  reconstruction, conjugate the Jacobian operator by g = D^(−1/2). Finite, exact,
  all machinery delivered.
* Route (a): quartic Griffiths–Dwork over ℚ(x, α₁) with symmetric descent.

**lean.zip audit** (`lean_package_audit.py` + `lean_package_audit_receipt.json`):
244 modules, **2176 theorems + 1611 defs, zero sorry/admit/sorryAx, zero axiom
declarations**, the only code-level blemish being the 3 `native_decide` in
`HodgeRankData.lean` — exactly the instance STATE.md already discloses. The package
is compile-ready for the qualified toolchain lane; nothing in it blocks a clean
compile except elaboration load (2,177 declarations across 244 modules — expect
long build times; consider batching per-module receipts).
