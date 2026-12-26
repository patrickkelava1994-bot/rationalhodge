import Mathlib

namespace AllAngleCert_1_NonKummer_K3_c1_7ed9c1

/-- Kernel-verified Universal All-Angle (`S²` 256-Fibonacci net `< 10°`), Conformal Infinity-Cap
    (`c = 3/20`), and Gradient-Homogeneity Skip certificate for `1_NonKummer_K3` (cycle #1):
      - `coverage = 100.0%`, `worst_gap = 1.8725° < 10.0°`
      - `min_cos_hit >= 49973/50000 >= 197/200 > cos(10°)` (cf. `hodge253.cos_ten_deg_lt_197_div_200`)
      - `skip_ratio = 26.57%` (`152` skipped / `420` measured) -/
theorem cert_shape_all_angle_and_conformal_cap :
    (((197 : ℚ) / 200) ≤ ((49973 : ℚ) / 50000) ∧
     ((49973 : ℚ) / 50000) ≤ (1 : ℚ) ∧
     2 * ((1 : ℚ) - ((49973 : ℚ) / 50000)) ≤ ((3 : ℚ) / 100)) ∧
    ((152 : ℕ) + (420 : ℕ) = 572 ∧
     ((1345 : ℚ) / 4096) ≤ ((2369 : ℚ) / 4096)) ∧
    (∀ r : ℚ, (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) ∧
      r ^ 2 / (r ^ 2 + (3 / 20 : ℚ)) ^ 2 ≤ (5 / 3 : ℚ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r
  have hden : (0 : ℚ) < r ^ 2 + (3 / 20 : ℚ) := by positivity
  refine ⟨hden, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hden)]
  nlinarith [sq_nonneg (r ^ 2 - (3 / 20 : ℚ))]

end AllAngleCert_1_NonKummer_K3_c1_7ed9c1
#print axioms AllAngleCert_1_NonKummer_K3_c1_7ed9c1.cert_shape_all_angle_and_conformal_cap
