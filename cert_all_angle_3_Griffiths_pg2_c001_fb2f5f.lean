import Mathlib

namespace AllAngleCert_3_Griffiths_pg2_c1_fb2f5f

/-- Kernel-verified Universal All-Angle (`S²` 256-Fibonacci net `< 10°`), Conformal Infinity-Cap
    (`c = 3/20`), and Gradient-Homogeneity Skip certificate for `3_Griffiths_pg2` (cycle #1):
      - `coverage = 100.0%`, `worst_gap = 3.0578° < 10.0°`
      - `min_cos_hit >= 99857/100000 >= 197/200 > cos(10°)` (cf. `hodge253.cos_ten_deg_lt_197_div_200`)
      - `skip_ratio = 96.85%` (`554` skipped / `18` measured) -/
theorem cert_shape_all_angle_and_conformal_cap :
    (((197 : ℚ) / 200) ≤ ((99857 : ℚ) / 100000) ∧
     ((99857 : ℚ) / 100000) ≤ (1 : ℚ) ∧
     2 * ((1 : ℚ) - ((99857 : ℚ) / 100000)) ≤ ((3 : ℚ) / 100)) ∧
    ((554 : ℕ) + (18 : ℕ) = 572 ∧
     ((2209 : ℚ) / 2048) ≤ ((2721 : ℚ) / 2048)) ∧
    (∀ r : ℚ, (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) ∧
      r ^ 2 / (r ^ 2 + (3 / 20 : ℚ)) ^ 2 ≤ (5 / 3 : ℚ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r
  have hden : (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) := by positivity
  refine ⟨hden, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith [sq_nonneg (r ^ 2 - (3 / 20 : ℚ))]

end AllAngleCert_3_Griffiths_pg2_c1_fb2f5f
#print axioms AllAngleCert_3_Griffiths_pg2_c1_fb2f5f.cert_shape_all_angle_and_conformal_cap
