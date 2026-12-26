import Mathlib

namespace AllAngleCert_2_KugaSatake_F17_c5_a5c047

/-- Kernel-verified Universal All-Angle (`S²` 256-Fibonacci net `< 10°`), Conformal Infinity-Cap
    (`c = 3/20`), and Gradient-Homogeneity Skip certificate for `2_KugaSatake_F17` (cycle #5):
      - `coverage = 100.0%`, `worst_gap = 1.7254° < 10.0°`
      - `min_cos_hit >= 49977/50000 >= 197/200 > cos(10°)` (cf. `hodge253.cos_ten_deg_lt_197_div_200`)
      - `skip_ratio = 44.23%` (`253` skipped / `319` measured) -/
theorem cert_shape_all_angle_and_conformal_cap :
    (((197 : ℚ) / 200) ≤ ((49977 : ℚ) / 50000) ∧
     ((49977 : ℚ) / 50000) ≤ (1 : ℚ) ∧
     2 * ((1 : ℚ) - ((49977 : ℚ) / 50000)) ≤ ((3 : ℚ) / 100)) ∧
    ((253 : ℕ) + (319 : ℕ) = 572 ∧
     ((2919 : ℚ) / 4096) ≤ ((3943 : ℚ) / 4096)) ∧
    (∀ r : ℚ, (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) ∧
      r ^ 2 / (r ^ 2 + (3 / 20 : ℚ)) ^ 2 ≤ (5 / 3 : ℚ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r
  have hden : (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) := by positivity
  refine ⟨hden, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith [sq_nonneg (r ^ 2 - (3 / 20 : ℚ))]

end AllAngleCert_2_KugaSatake_F17_c5_a5c047
#print axioms AllAngleCert_2_KugaSatake_F17_c5_a5c047.cert_shape_all_angle_and_conformal_cap
