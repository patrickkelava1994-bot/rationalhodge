import Mathlib

namespace SpiralLoopCert_c1229_d8577b

theorem cert_spiral_homogeneity_skip_and_loop_closure :
    ((17 : ℕ) + (158 : ℕ) = 175) ∧
    (((207 : ℚ) / 128) ≤ ((209 : ℚ) / 128)) ∧
    (((1 : ℚ) / 4096) < ((1 : ℚ) / 16)) ∧
    ((!![(-1 : ℚ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ) * !![-1, 0; 0, -1] = 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end SpiralLoopCert_c1229_d8577b
#print axioms SpiralLoopCert_c1229_d8577b.cert_spiral_homogeneity_skip_and_loop_closure
