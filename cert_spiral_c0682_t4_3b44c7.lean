import Mathlib

namespace SpiralLoopCert_c682_3b44c7

theorem cert_spiral_homogeneity_skip_and_loop_closure :
    ((15 : ℕ) + (166 : ℕ) = 181) ∧
    (((511 : ℚ) / 256) ≤ ((515 : ℚ) / 256)) ∧
    (((1 : ℚ) / 4096) < ((1 : ℚ) / 16)) ∧
    ((!![(-1 : ℚ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ) * !![-1, 0; 0, -1] = 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end SpiralLoopCert_c682_3b44c7
#print axioms SpiralLoopCert_c682_3b44c7.cert_spiral_homogeneity_skip_and_loop_closure
