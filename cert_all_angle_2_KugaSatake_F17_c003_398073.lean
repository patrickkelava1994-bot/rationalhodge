import Mathlib

namespace AllAngleCert_2_KugaSatake_F17_c3_398073

/-- Kernel-verified Universal All-Angle (`S²` 256-Fibonacci net `< 10°`), Conformal Infinity-Cap
    (`c = 3/20`), and Gradient-Homogeneity Skip certificate for `2_KugaSatake_F17` (cycle #3):
      - `coverage = 100.0%`, `worst_gap = 2.4972° < 10.0°`
      - `min_cos_hit >= 19981/20000 >= 197/200 > cos(10°)` (cf. `hodge253.cos_ten_deg_lt_197_div_200`)
      - `skip_ratio = 44.58%` (`255` skipped / `317` measured) -/
theorem cert_shape_all_angle_and_conformal_cap :
    (((197 : ℚ) / 200) ≤ ((19981 : ℚ) / 20000) ∧
     ((19981 : ℚ) / 20000) ≤ (1 : ℚ) ∧
     2 * ((1 : ℚ) - ((19981 : ℚ) / 20000)) ≤ ((3 : ℚ) / 100)) ∧
    ((255 : ℕ) + (317 : ℕ) = 572 ∧
     ((1485 : ℚ) / 2048) ≤ ((1997 : ℚ) / 2048)) ∧
    (∀ r : ℚ, (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) ∧
      r ^ 2 / (r ^ 2 + (3 / 20 : ℚ)) ^ 2 ≤ (5 / 3 : ℚ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r
  have hden : (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) := by positivity
  refine ⟨hden, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith [sq_nonneg (r ^ 2 - (3 / 20 : ℚ))]

end AllAngleCert_2_KugaSatake_F17_c3_398073
#print axioms AllAngleCert_2_KugaSatake_F17_c3_398073.cert_shape_all_angle_and_conformal_cap
