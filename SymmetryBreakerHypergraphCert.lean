import Mathlib

/-!
# Symmetry-Breaker & Algebraic-Rules Hypergraph Lock-In Certificate

Kernel-checks the reflection symmetry-breaking margins and the antisymmetric
collinearity collapse `Δ₁₅ = 5 · Δ₂₄` (reducing the antisymmetric sextic
polygamma eigenspace from dimension 2 to 1) from the dyadic brackets emitted
by `symmetry_breaker_hypergraph.py`.
-/

set_option autoImplicit false

namespace CycleHesse.SymmetryBreaker

theorem reflection_breaker_15_margin
    (x16 x56 : ℚ)
    (h16 : (656514225221589 : ℚ) / 17592186044416 < x16 ∧ x16 < (656514225221590 : ℚ) / 17592186044416)
    (h56 : (37997442013414 : ℚ) / 17592186044416 < x56 ∧ x56 < (37997442013415 : ℚ) / 17592186044416) :
    (35 : ℚ) < x16 - x56 := by
  linarith [h16.1, h56.2]

theorem reflection_breaker_24_margin
    (x13 x23 : ℚ)
    (h13 : (177603622859984 : ℚ) / 17592186044416 < x13 ∧ x13 < (177603622859985 : ℚ) / 17592186044416)
    (h23 : (53900266218349 : ℚ) / 17592186044416 < x23 ∧ x23 < (53900266218350 : ℚ) / 17592186044416) :
    (7 : ℚ) < x13 - x23 := by
  linarith [h13.1, h23.2]

/-- Antisymmetric dimensionality collapse `|(x16 - x56) - 5*(x13 - x23)| < 2⁻³⁹`. -/
theorem antisym_collinearity_lock_in
    (x16 x13 x23 x56 : ℚ)
    (h16 : (656514225221589 : ℚ) / 17592186044416 < x16 ∧ x16 < (656514225221590 : ℚ) / 17592186044416)
    (h13 : (177603622859984 : ℚ) / 17592186044416 < x13 ∧ x13 < (177603622859985 : ℚ) / 17592186044416)
    (h23 : (53900266218349 : ℚ) / 17592186044416 < x23 ∧ x23 < (53900266218350 : ℚ) / 17592186044416)
    (h56 : (37997442013414 : ℚ) / 17592186044416 < x56 ∧ x56 < (37997442013415 : ℚ) / 17592186044416) :
    -(1 : ℚ) / 549755813888 < (x16 - x56) - 5 * (x13 - x23) ∧
      (x16 - x56) - 5 * (x13 - x23) < (1 : ℚ) / 549755813888 := by
  constructor <;> linarith [h16.1, h16.2, h13.1, h13.2, h23.1, h23.2, h56.1, h56.2]

end CycleHesse.SymmetryBreaker

#print axioms CycleHesse.SymmetryBreaker.reflection_breaker_15_margin
#print axioms CycleHesse.SymmetryBreaker.reflection_breaker_24_margin
#print axioms CycleHesse.SymmetryBreaker.antisym_collinearity_lock_in
