import Mathlib

namespace SpiralLoopCert_c239_bb6c0d

theorem cert_spiral_homogeneity_skip_and_loop_closure :
    ((16 : ℕ) + (162 : ℕ) = 178) ∧
    (((3721 : ℚ) / 2048) ≤ ((3753 : ℚ) / 2048)) ∧
    (((1 : ℚ) / 2048) < ((1 : ℚ) / 16)) ∧
    ((!![(-1 : ℚ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ) * !![-1, 0; 0, -1] = 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end SpiralLoopCert_c239_bb6c0d
#print axioms SpiralLoopCert_c239_bb6c0d.cert_spiral_homogeneity_skip_and_loop_closure
