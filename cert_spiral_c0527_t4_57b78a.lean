import Mathlib

namespace SpiralLoopCert_c527_57b78a

theorem cert_spiral_homogeneity_skip_and_loop_closure :
    ((15 : ℕ) + (166 : ℕ) = 181) ∧
    (((2695 : ℚ) / 2048) ≤ ((2727 : ℚ) / 2048)) ∧
    (((1 : ℚ) / 4096) < ((1 : ℚ) / 16)) ∧
    ((!![(-1 : ℚ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ) * !![-1, 0; 0, -1] = 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end SpiralLoopCert_c527_57b78a
#print axioms SpiralLoopCert_c527_57b78a.cert_spiral_homogeneity_skip_and_loop_closure
