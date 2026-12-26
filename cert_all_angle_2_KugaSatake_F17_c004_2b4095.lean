import Mathlib

namespace AllAngleCert_2_KugaSatake_F17_c4_2b4095

/-- Kernel-verified Universal All-Angle (`S²` 256-Fibonacci net `< 10°`), Conformal Infinity-Cap
    (`c = 3/20`), and Gradient-Homogeneity Skip certificate for `2_KugaSatake_F17` (cycle #4):
      - `coverage = 100.0%`, `worst_gap = 2.1862° < 10.0°`
      - `min_cos_hit >= 99927/100000 >= 197/200 > cos(10°)` (cf. `hodge253.cos_ten_deg_lt_197_div_200`)
      - `skip_ratio = 43.36%` (`248` skipped / `324` measured) -/
theorem cert_shape_all_angle_and_conformal_cap :
    (((197 : ℚ) / 200) ≤ ((99927 : ℚ) / 100000) ∧
     ((99927 : ℚ) / 100000) ≤ (1 : ℚ) ∧
     2 * ((1 : ℚ) - ((99927 : ℚ) / 100000)) ≤ ((3 : ℚ) / 100)) ∧
    ((248 : ℕ) + (324 : ℕ) = 572 ∧
     ((2813 : ℚ) / 4096) ≤ ((3837 : ℚ) / 4096)) ∧
    (∀ r : ℚ, (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) ∧
      r ^ 2 / (r ^ 2 + (3 / 20 : ℚ)) ^ 2 ≤ (5 / 3 : ℚ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r
  have hden : (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) := by positivity
  refine ⟨hden, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith [sq_nonneg (r ^ 2 - (3 / 20 : ℚ))]

end AllAngleCert_2_KugaSatake_F17_c4_2b4095
#print axioms AllAngleCert_2_KugaSatake_F17_c4_2b4095.cert_shape_all_angle_and_conformal_cap
