/-
  hodge22.lean (ConformalSigmoidAndTransversality)

  Self-contained Lean 4 + Mathlib4 formalization of the algebraic core of
  conformal sigmoid geometry, polar-opposite antisurface symmetry, and
  exponential-polynomial intersection transversality:

    1. Logistic sigmoid f₁(z) = 1 + 4/(1 + w) in exponential coordinate w = e⁻ᶻ,
       polar-opposite antisurface f₁_anti(z) = 6 - f₁(z) = 1 + 4/(1 + w⁻¹),
       and exact signed difference f₁ - f₁_anti = 4 (1 - w) / (1 + w).
    2. Exact derivative f₁'(z) = (f₁ - 1)(5 - f₁) / 4 and logarithmic-derivative
       identity (f₁'' / f₁') = -(f₁ - f₁_anti) / 4 = (w - 1) / (w + 1).
    3. Exact equivalence P = f₁ ↔ g = (P - 1) w + (P - 5) = 0, exact general
       derivative decomposition g' = (1 + w)(dP - f₁') - (w / (1 + w)) g, and
       exact Darboux transversality equivalence g' ≠ 0 ↔ dP ≠ f₁' at any root.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib

namespace ConformalSigmoidAndTransversality

section FieldAlgebra

variable {K : Type*} [Field K]

/-- Logistic sigmoid `1 + 4 / (1 + w)` where `w` stands for `exp(-z)`. -/
def sigW (w : K) : K := 1 + 4 / (1 + w)

/-- Polar-opposite antisurface `6 - sigW(w) = 1 + 4 / (1 + w⁻¹)`. -/
def antiSigW (w : K) : K := 6 - sigW w

/-- Entire exponential-polynomial intersection function `(P - 1) w + (P - 5)`. -/
def interEntire (P w : K) : K := (P - 1) * w + (P - 5)

/-- **Signed Antisurface Difference (`sigW - antiSigW = 4 (1 - w) / (1 + w)`):**
    Exact cleared-denominator identity showing the polar-opposite gap is odd
    under `w ↔ w⁻¹` and vanishes at the midpoint `w = 1` (`sigW(1) = 3`). -/
theorem sigW_minus_antiSigW {w : K} (hw1 : 1 + w ≠ 0) :
    sigW w - antiSigW w = 4 * (1 - w) / (1 + w) := by
  unfold antiSigW sigW
  field_simp [hw1]
  ring

/-- **Polar-Opposite Symmetry Under Reciprocal `w ↦ w⁻¹`:**
    Whenever `w ≠ 0` and `1 + w ≠ 0`, `antiSigW w = sigW w⁻¹` and
    `sigW w - antiSigW w = -(sigW w⁻¹ - antiSigW w⁻¹)`. -/
theorem antiSig_reciprocal_symmetry {w : K} (hw0 : w ≠ 0) (hw1 : 1 + w ≠ 0) :
    antiSigW w = sigW w⁻¹ ∧
    sigW w - antiSigW w = -(sigW w⁻¹ - antiSigW w⁻¹) := by
  have hinv : 1 + w⁻¹ = (1 + w) / w := by
    field_simp [hw0]
    ring
  unfold antiSigW sigW
  rw [hinv]
  constructor
  · field_simp [hw0, hw1]
    ring
  · field_simp [hw0, hw1]
    ring

/-- **Logistic Derivative & Logarithmic-Derivative / Antisurface Identity:**
    In exponential coordinate `w` (`dw/dz = -w`), over any field of `char ≠ 2`,
    `df₁/dz = 4 w / (1 + w)² = (sigW(w) - 1)(5 - sigW(w)) / 4`, and
    `f₁'' / f₁' = (w - 1) / (w + 1) = -(sigW(w) - antiSigW(w)) / 4`. -/
theorem logistic_deriv_and_logderiv (h2 : (2 : K) ≠ 0) {w : K} (hw1 : 1 + w ≠ 0) :
    let f1 := sigW w
    let df1 := 4 * w / (1 + w) ^ 2
    let logD := (w - 1) / (w + 1)
    df1 = (f1 - 1) * (5 - f1) / 4 ∧
    logD = -(sigW w - antiSigW w) / 4 := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]
    exact pow_ne_zero 2 h2
  have hw1' : w + 1 ≠ 0 := by rwa [add_comm]
  dsimp only [sigW, antiSigW]
  constructor
  · field_simp [hw1, h4]
    ring
  · field_simp [hw1, hw1', h4]
    ring

/-- **Intersection Equivalence & Exact Darboux Transversality Theorem:**
    Let `g(z) = (P(z) - 1) w + (P(z) - 5)` (`w = e⁻ᶻ`, `dw/dz = -w`), with derivative
    `g'(z) = (1 + w) dP - (P - 1) w`. Whenever `1 + w ≠ 0`:
    1. `P = sigW w ↔ interEntire P w = 0`.
    2. Exact off-root identity: `g' = (1 + w)(dP - f₁') - (w / (1 + w)) · g`.
    3. At any intersection `g = 0`: `g' = (1 + w)(dP - f₁')`.
    4. **Darboux Transversality:** at any intersection `g = 0`, `g' ≠ 0 ↔ dP ≠ f₁'`. -/
theorem intersection_equiv_and_transversality {P dP w : K} (hw1 : 1 + w ≠ 0) :
    let df1 := 4 * w / (1 + w) ^ 2
    let dg := (1 + w) * dP - (P - 1) * w
    (P = sigW w ↔ interEntire P w = 0) ∧
    (dg = (1 + w) * (dP - df1) - w / (1 + w) * interEntire P w) ∧
    (interEntire P w = 0 → dg = (1 + w) * (dP - df1)) ∧
    (interEntire P w = 0 → (dg ≠ 0 ↔ dP ≠ df1)) := by
  dsimp only
  have hgen :
      (1 + w) * dP - (P - 1) * w =
        (1 + w) * (dP - 4 * w / (1 + w) ^ 2) - w / (1 + w) * interEntire P w := by
    unfold interEntire
    field_simp [hw1]
    ring
  have hat : interEntire P w = 0 →
      (1 + w) * dP - (P - 1) * w = (1 + w) * (dP - 4 * w / (1 + w) ^ 2) := by
    intro hg
    rw [hgen, hg, mul_zero, sub_zero]
  refine ⟨?_, hgen, hat, ?_⟩
  · constructor
    · intro hP
      rw [hP]
      unfold sigW interEntire
      field_simp [hw1]
      ring
    · intro hg
      unfold sigW
      unfold interEntire at hg
      have h1 : (P - 1) * (1 + w) = 4 := by linear_combination hg
      have h2 : P - 1 = 4 / (1 + w) := (eq_div_iff hw1).mpr h1
      linear_combination h2
  · intro hg
    rw [hat hg, mul_ne_zero_iff, and_iff_right hw1, sub_ne_zero]

end FieldAlgebra

end ConformalSigmoidAndTransversality

#print axioms ConformalSigmoidAndTransversality.sigW_minus_antiSigW
#print axioms ConformalSigmoidAndTransversality.antiSig_reciprocal_symmetry
#print axioms ConformalSigmoidAndTransversality.logistic_deriv_and_logderiv
#print axioms ConformalSigmoidAndTransversality.intersection_equiv_and_transversality
