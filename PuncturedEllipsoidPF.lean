import Mathlib

/-!
# Punctured 3-Ellipsoid Picard–Fuchs / Gauss–Manin Certificate

For the 3-ellipsoid period curve `y² = (t - a)(t - b)(t - c)` with basis
`ω₀ = dt / y`, `ω₁ = t dt / y`:
1. `griffiths_dwork_reduction_a`: exact polynomial identity showing
   `2(a-b)(a-c) ∇_a ω₀ = ω₁ - a ω₀` modulo exact differentials.
2. `gauss_manin_traceless`: `tr(A_a) = 0` (`sl₂`-valued connection).
3. `gauss_manin_det`: `det(A_a) = -1 / (4(a - b)(a - c))`.
4. `gauss_manin_flatness`: exact zero-curvature / integrability
   `∂_a A_b - ∂_b A_a + [A_b, A_a] = 0` away from `(a - b)(b - c)(c - a) = 0`.
-/

set_option autoImplicit false

namespace CycleHesse.PuncturedEllipsoid

theorem griffiths_dwork_reduction_a (t a b c : ℚ) :
    (2 * t - b - c) * (t - a) - (1 / 2 : ℚ) * ((t - b) * (t - c) + (t - a) * (t - c) + (t - a) * (t - b))
      = (1 / 2 : ℚ) * (t - a) ^ 2 - (1 / 2 : ℚ) * (a - b) * (a - c) := by
  ring

def A_mat (x y z : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let d := 2 * (x - y) * (x - z)
  !![-x / d, 1 / d; (y * z - x * y - x * z) / d, x / d]

theorem gauss_manin_traceless (a b c : ℚ) :
    Matrix.trace (A_mat a b c) = 0 := by
  simp [A_mat, Matrix.trace, Fin.sum_univ_two]; ring

theorem gauss_manin_det (a b c : ℚ) (hab : a - b ≠ 0) (hac : a - c ≠ 0) :
    Matrix.det (A_mat a b c) = -1 / (4 * (a - b) * (a - c)) := by
  simp only [A_mat, Matrix.det_fin_two_of]
  field_simp [hab, hac]
  ring

theorem gauss_manin_flatness (a b c : ℚ)
    (hab : a - b ≠ 0) (hac : a - c ≠ 0) (hbc : b - c ≠ 0) :
    let dAb00 := -b / (2 * (a - b) ^ 2 * (b - c))
    let dAb01 := 1 / (2 * (a - b) ^ 2 * (b - c))
    let dAb10 := -(b ^ 2) / (2 * (a - b) ^ 2 * (b - c))
    let dAb11 := b / (2 * (a - b) ^ 2 * (b - c))
    let dAa00 := -a / (2 * (a - b) ^ 2 * (a - c))
    let dAa01 := 1 / (2 * (a - b) ^ 2 * (a - c))
    let dAa10 := -(a ^ 2) / (2 * (a - b) ^ 2 * (a - c))
    let dAa11 := a / (2 * (a - b) ^ 2 * (a - c))
    let Aa := A_mat a b c
    let Ab := A_mat b c a
    (dAb00 - dAa00 + (Ab * Aa - Aa * Ab) 0 0 = 0) ∧
    (dAb01 - dAa01 + (Ab * Aa - Aa * Ab) 0 1 = 0) ∧
    (dAb10 - dAa10 + (Ab * Aa - Aa * Ab) 1 0 = 0) ∧
    (dAb11 - dAa11 + (Ab * Aa - Aa * Ab) 1 1 = 0) := by
  have hba : b - a ≠ 0 := by intro h; apply hab; linarith
  simp only [A_mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp [hab, hba, hac, hbc]; ring)

end CycleHesse.PuncturedEllipsoid

#print axioms CycleHesse.PuncturedEllipsoid.griffiths_dwork_reduction_a
#print axioms CycleHesse.PuncturedEllipsoid.gauss_manin_traceless
#print axioms CycleHesse.PuncturedEllipsoid.gauss_manin_det
#print axioms CycleHesse.PuncturedEllipsoid.gauss_manin_flatness
