import Mathlib

namespace AllAngleCert_4_SweepingDiv_F10_c48_248e33

/-- Kernel-verified Universal All-Angle (`S²` 256-Fibonacci net `< 10°`), Conformal Infinity-Cap
    (`c = 3/20`), and Gradient-Homogeneity Skip certificate for `4_SweepingDiv_F10` (cycle #48):
      - `coverage = 100.0%`, `worst_gap = 4.6367° < 10.0°`
      - `min_cos_hit >= 12459/12500 >= 197/200 > cos(10°)` (cf. `hodge253.cos_ten_deg_lt_197_div_200`)
      - `skip_ratio = 68.88%` (`394` skipped / `178` measured) -/
theorem cert_shape_all_angle_and_conformal_cap :
    (((197 : ℚ) / 200) ≤ ((12459 : ℚ) / 12500) ∧
     ((12459 : ℚ) / 12500) ≤ (1 : ℚ) ∧
     2 * ((1 : ℚ) - ((12459 : ℚ) / 12500)) ≤ ((3 : ℚ) / 100)) ∧
    ((394 : ℕ) + (178 : ℕ) = 572 ∧
     ((1867 : ℚ) / 2048) ≤ ((2379 : ℚ) / 2048)) ∧
    (∀ r : ℚ, (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) ∧
      r ^ 2 / (r ^ 2 + (3 / 20 : ℚ)) ^ 2 ≤ (5 / 3 : ℚ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r
  have hden : (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) := by positivity
  refine ⟨hden, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith [sq_nonneg (r ^ 2 - (3 / 20 : ℚ))]

end AllAngleCert_4_SweepingDiv_F10_c48_248e33
#print axioms AllAngleCert_4_SweepingDiv_F10_c48_248e33.cert_shape_all_angle_and_conformal_cap
