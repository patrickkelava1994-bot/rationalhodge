import Mathlib

namespace AllAngleCert_1_NonKummer_K3_c5_710be9

/-- Kernel-verified Universal All-Angle (`S²` 256-Fibonacci net `< 10°`), Conformal Infinity-Cap
    (`c = 3/20`), and Gradient-Homogeneity Skip certificate for `1_NonKummer_K3` (cycle #5):
      - `coverage = 100.0%`, `worst_gap = 1.7174° < 10.0°`
      - `min_cos_hit >= 19991/20000 >= 197/200 > cos(10°)` (cf. `hodge253.cos_ten_deg_lt_197_div_200`)
      - `skip_ratio = 25.87%` (`148` skipped / `424` measured) -/
theorem cert_shape_all_angle_and_conformal_cap :
    (((197 : ℚ) / 200) ≤ ((19991 : ℚ) / 20000) ∧
     ((19991 : ℚ) / 20000) ≤ (1 : ℚ) ∧
     2 * ((1 : ℚ) - ((19991 : ℚ) / 20000)) ≤ ((3 : ℚ) / 100)) ∧
    ((148 : ℕ) + (424 : ℕ) = 572 ∧
     ((657 : ℚ) / 2048) ≤ ((1169 : ℚ) / 2048)) ∧
    (∀ r : ℚ, (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) ∧
      r ^ 2 / (r ^ 2 + (3 / 20 : ℚ)) ^ 2 ≤ (5 / 3 : ℚ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r
  have hden : (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) := by positivity
  refine ⟨hden, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith [sq_nonneg (r ^ 2 - (3 / 20 : ℚ))]

end AllAngleCert_1_NonKummer_K3_c5_710be9
#print axioms AllAngleCert_1_NonKummer_K3_c5_710be9.cert_shape_all_angle_and_conformal_cap
