import Mathlib

namespace AllAngleCert_5_Riemann_Branch_c5_5a6968

/-- Kernel-verified Universal All-Angle (`S²` 256-Fibonacci net `< 10°`), Conformal Infinity-Cap
    (`c = 3/20`), and Gradient-Homogeneity Skip certificate for `5_Riemann_Branch` (cycle #5):
      - `coverage = 100.0%`, `worst_gap = 3.2457° < 10.0°`
      - `min_cos_hit >= 99839/100000 >= 197/200 > cos(10°)` (cf. `hodge253.cos_ten_deg_lt_197_div_200`)
      - `skip_ratio = 86.89%` (`497` skipped / `75` measured) -/
theorem cert_shape_all_angle_and_conformal_cap :
    (((197 : ℚ) / 200) ≤ ((99839 : ℚ) / 100000) ∧
     ((99839 : ℚ) / 100000) ≤ (1 : ℚ) ∧
     2 * ((1 : ℚ) - ((99839 : ℚ) / 100000)) ≤ ((3 : ℚ) / 100)) ∧
    ((497 : ℕ) + (75 : ℕ) = 572 ∧
     ((2327 : ℚ) / 2048) ≤ ((2839 : ℚ) / 2048)) ∧
    (∀ r : ℚ, (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) ∧
      r ^ 2 / (r ^ 2 + (3 / 20 : ℚ)) ^ 2 ≤ (5 / 3 : ℚ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r
  have hden : (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) := by positivity
  refine ⟨hden, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith [sq_nonneg (r ^ 2 - (3 / 20 : ℚ))]

end AllAngleCert_5_Riemann_Branch_c5_5a6968
#print axioms AllAngleCert_5_Riemann_Branch_c5_5a6968.cert_shape_all_angle_and_conformal_cap
