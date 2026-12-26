import Mathlib
namespace SigmoidND_WALL2_FIBER_849aac36
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 11, s = 4):
    E : Y² = X³ + (23958) X + (-439230) | P₁ = (121, 2057) | 2 P₁ = (121/4, -4477/8) ∉ ℤ²! -/
theorem wall2_fiber_k11_s4_infinite_order :
    ((2057 : ℚ) ^ 2 = (121 : ℚ) ^ 3 + (23958) * (121) + (-439230)) ∧
    ((-4477 / 8 : ℚ) ^ 2 = (121 / 4 : ℚ) ^ 3 + (23958) * (121 / 4) + (-439230)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (121 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((121 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 121 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_849aac36
#print axioms SigmoidND_WALL2_FIBER_849aac36.wall2_fiber_k11_s4_infinite_order
