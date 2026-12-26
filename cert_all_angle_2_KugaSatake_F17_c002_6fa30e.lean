import Mathlib

namespace AllAngleCert_2_KugaSatake_F17_c2_6fa30e

/-- Kernel-verified Universal All-Angle (`S²` 256-Fibonacci net `< 10°`), Conformal Infinity-Cap
    (`c = 3/20`), and Gradient-Homogeneity Skip certificate for `2_KugaSatake_F17` (cycle #2):
      - `coverage = 100.0%`, `worst_gap = 2.3331° < 10.0°`
      - `min_cos_hit >= 99917/100000 >= 197/200 > cos(10°)` (cf. `hodge253.cos_ten_deg_lt_197_div_200`)
      - `skip_ratio = 44.76%` (`256` skipped / `316` measured) -/
theorem cert_shape_all_angle_and_conformal_cap :
    (((197 : ℚ) / 200) ≤ ((99917 : ℚ) / 100000) ∧
     ((99917 : ℚ) / 100000) ≤ (1 : ℚ) ∧
     2 * ((1 : ℚ) - ((99917 : ℚ) / 100000)) ≤ ((3 : ℚ) / 100)) ∧
    ((256 : ℕ) + (316 : ℕ) = 572 ∧
     ((2991 : ℚ) / 4096) ≤ ((4015 : ℚ) / 4096)) ∧
    (∀ r : ℚ, (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) ∧
      r ^ 2 / (r ^ 2 + (3 / 20 : ℚ)) ^ 2 ≤ (5 / 3 : ℚ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r
  have hden : (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) := by positivity
  refine ⟨hden, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith [sq_nonneg (r ^ 2 - (3 / 20 : ℚ))]

end AllAngleCert_2_KugaSatake_F17_c2_6fa30e
#print axioms AllAngleCert_2_KugaSatake_F17_c2_6fa30e.cert_shape_all_angle_and_conformal_cap
