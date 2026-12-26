import Mathlib

namespace SpiralLoopCert_c51_9c86ac

theorem cert_spiral_homogeneity_skip_and_loop_closure :
    ((14 : ℕ) + (170 : ℕ) = 184) ∧
    (((1687 : ℚ) / 1024) ≤ ((1703 : ℚ) / 1024)) ∧
    (((7 : ℚ) / 4096) < ((1 : ℚ) / 16)) ∧
    ((!![(-1 : ℚ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ) * !![-1, 0; 0, -1] = 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end SpiralLoopCert_c51_9c86ac
#print axioms SpiralLoopCert_c51_9c86ac.cert_spiral_homogeneity_skip_and_loop_closure
