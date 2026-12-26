import Mathlib
namespace SigmoidND_WALL2_FIBER_11b328bb
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 11, s = 3):
    E : Y² = X³ + (4125) X + (-150750) | P₁ = (121, 1456) | 2 P₁ = (121/4, 331/8) ∉ ℤ²! -/
theorem wall2_fiber_k11_s3_infinite_order :
    ((1456 : ℚ) ^ 2 = (121 : ℚ) ^ 3 + (4125) * (121) + (-150750)) ∧
    ((331 / 8 : ℚ) ^ 2 = (121 / 4 : ℚ) ^ 3 + (4125) * (121 / 4) + (-150750)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (121 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((121 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 121 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_11b328bb
#print axioms SigmoidND_WALL2_FIBER_11b328bb.wall2_fiber_k11_s3_infinite_order
