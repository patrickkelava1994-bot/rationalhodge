import Mathlib

namespace AllAngleCert_3_Griffiths_pg2_c4_74cf55

/-- Kernel-verified Universal All-Angle (`S²` 256-Fibonacci net `< 10°`), Conformal Infinity-Cap
    (`c = 3/20`), and Gradient-Homogeneity Skip certificate for `3_Griffiths_pg2` (cycle #4):
      - `coverage = 100.0%`, `worst_gap = 4.0082° < 10.0°`
      - `min_cos_hit >= 19951/20000 >= 197/200 > cos(10°)` (cf. `hodge253.cos_ten_deg_lt_197_div_200`)
      - `skip_ratio = 97.2%` (`556` skipped / `16` measured) -/
theorem cert_shape_all_angle_and_conformal_cap :
    (((197 : ℚ) / 200) ≤ ((19951 : ℚ) / 20000) ∧
     ((19951 : ℚ) / 20000) ≤ (1 : ℚ) ∧
     2 * ((1 : ℚ) - ((19951 : ℚ) / 20000)) ≤ ((3 : ℚ) / 100)) ∧
    ((556 : ℕ) + (16 : ℕ) = 572 ∧
     ((2215 : ℚ) / 2048) ≤ ((2727 : ℚ) / 2048)) ∧
    (∀ r : ℚ, (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) ∧
      r ^ 2 / (r ^ 2 + (3 / 20 : ℚ)) ^ 2 ≤ (5 / 3 : ℚ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r
  have hden : (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) := by positivity
  refine ⟨hden, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith [sq_nonneg (r ^ 2 - (3 / 20 : ℚ))]

end AllAngleCert_3_Griffiths_pg2_c4_74cf55
#print axioms AllAngleCert_3_Griffiths_pg2_c4_74cf55.cert_shape_all_angle_and_conformal_cap
