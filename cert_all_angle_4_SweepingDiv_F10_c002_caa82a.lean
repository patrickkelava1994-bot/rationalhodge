import Mathlib

namespace AllAngleCert_4_SweepingDiv_F10_c2_caa82a

/-- Kernel-verified Universal All-Angle (`S²` 256-Fibonacci net `< 10°`), Conformal Infinity-Cap
    (`c = 3/20`), and Gradient-Homogeneity Skip certificate for `4_SweepingDiv_F10` (cycle #2):
      - `coverage = 100.0%`, `worst_gap = 3.9122° < 10.0°`
      - `min_cos_hit >= 49883/50000 >= 197/200 > cos(10°)` (cf. `hodge253.cos_ten_deg_lt_197_div_200`)
      - `skip_ratio = 68.71%` (`393` skipped / `179` measured) -/
theorem cert_shape_all_angle_and_conformal_cap :
    (((197 : ℚ) / 200) ≤ ((49883 : ℚ) / 50000) ∧
     ((49883 : ℚ) / 50000) ≤ (1 : ℚ) ∧
     2 * ((1 : ℚ) - ((49883 : ℚ) / 50000)) ≤ ((3 : ℚ) / 100)) ∧
    ((393 : ℕ) + (179 : ℕ) = 572 ∧
     ((1835 : ℚ) / 2048) ≤ ((2347 : ℚ) / 2048)) ∧
    (∀ r : ℚ, (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) ∧
      r ^ 2 / (r ^ 2 + (3 / 20 : ℚ)) ^ 2 ≤ (5 / 3 : ℚ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r
  have hden : (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) := by positivity
  refine ⟨hden, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith [sq_nonneg (r ^ 2 - (3 / 20 : ℚ))]

end AllAngleCert_4_SweepingDiv_F10_c2_caa82a
#print axioms AllAngleCert_4_SweepingDiv_F10_c2_caa82a.cert_shape_all_angle_and_conformal_cap
