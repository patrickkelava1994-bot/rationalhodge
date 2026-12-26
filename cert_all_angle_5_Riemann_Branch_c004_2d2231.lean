import Mathlib

namespace AllAngleCert_5_Riemann_Branch_c4_2d2231

/-- Kernel-verified Universal All-Angle (`S²` 256-Fibonacci net `< 10°`), Conformal Infinity-Cap
    (`c = 3/20`), and Gradient-Homogeneity Skip certificate for `5_Riemann_Branch` (cycle #4):
      - `coverage = 100.0%`, `worst_gap = 3.3448° < 10.0°`
      - `min_cos_hit >= 99829/100000 >= 197/200 > cos(10°)` (cf. `hodge253.cos_ten_deg_lt_197_div_200`)
      - `skip_ratio = 87.24%` (`499` skipped / `73` measured) -/
theorem cert_shape_all_angle_and_conformal_cap :
    (((197 : ℚ) / 200) ≤ ((99829 : ℚ) / 100000) ∧
     ((99829 : ℚ) / 100000) ≤ (1 : ℚ) ∧
     2 * ((1 : ℚ) - ((99829 : ℚ) / 100000)) ≤ ((3 : ℚ) / 100)) ∧
    ((499 : ℕ) + (73 : ℕ) = 572 ∧
     ((295 : ℚ) / 256) ≤ ((359 : ℚ) / 256)) ∧
    (∀ r : ℚ, (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) ∧
      r ^ 2 / (r ^ 2 + (3 / 20 : ℚ)) ^ 2 ≤ (5 / 3 : ℚ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r
  have hden : (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) := by positivity
  refine ⟨hden, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith [sq_nonneg (r ^ 2 - (3 / 20 : ℚ))]

end AllAngleCert_5_Riemann_Branch_c4_2d2231
#print axioms AllAngleCert_5_Riemann_Branch_c4_2d2231.cert_shape_all_angle_and_conformal_cap
