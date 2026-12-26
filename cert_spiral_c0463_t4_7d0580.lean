import Mathlib

namespace SpiralLoopCert_c463_7d0580

theorem cert_spiral_homogeneity_skip_and_loop_closure :
    ((18 : ℕ) + (154 : ℕ) = 172) ∧
    (((3737 : ℚ) / 2048) ≤ ((3769 : ℚ) / 2048)) ∧
    (((1 : ℚ) / 4096) < ((1 : ℚ) / 16)) ∧
    ((!![(-1 : ℚ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ) * !![-1, 0; 0, -1] = 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end SpiralLoopCert_c463_7d0580
#print axioms SpiralLoopCert_c463_7d0580.cert_spiral_homogeneity_skip_and_loop_closure
