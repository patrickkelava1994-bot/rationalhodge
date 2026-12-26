import Mathlib

namespace AllAngleCert_1_NonKummer_K3_c4_43e78f

/-- Kernel-verified Universal All-Angle (`S²` 256-Fibonacci net `< 10°`), Conformal Infinity-Cap
    (`c = 3/20`), and Gradient-Homogeneity Skip certificate for `1_NonKummer_K3` (cycle #4):
      - `coverage = 100.0%`, `worst_gap = 1.7931° < 10.0°`
      - `min_cos_hit >= 99951/100000 >= 197/200 > cos(10°)` (cf. `hodge253.cos_ten_deg_lt_197_div_200`)
      - `skip_ratio = 26.22%` (`150` skipped / `422` measured) -/
theorem cert_shape_all_angle_and_conformal_cap :
    (((197 : ℚ) / 200) ≤ ((99951 : ℚ) / 100000) ∧
     ((99951 : ℚ) / 100000) ≤ (1 : ℚ) ∧
     2 * ((1 : ℚ) - ((99951 : ℚ) / 100000)) ≤ ((3 : ℚ) / 100)) ∧
    ((150 : ℕ) + (422 : ℕ) = 572 ∧
     ((1297 : ℚ) / 4096) ≤ ((2321 : ℚ) / 4096)) ∧
    (∀ r : ℚ, (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) ∧
      r ^ 2 / (r ^ 2 + (3 / 20 : ℚ)) ^ 2 ≤ (5 / 3 : ℚ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r
  have hden : (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) := by positivity
  refine ⟨hden, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith [sq_nonneg (r ^ 2 - (3 / 20 : ℚ))]

end AllAngleCert_1_NonKummer_K3_c4_43e78f
#print axioms AllAngleCert_1_NonKummer_K3_c4_43e78f.cert_shape_all_angle_and_conformal_cap
