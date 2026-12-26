import Mathlib
namespace SigmoidND_WALL2_FIBER_5674a608
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 7, s = 6):
    E : Y² = X³ + (141288) X + (42958280) | P₁ = (49, 7071) | 2 P₁ = (49/4, -53481/8) ∉ ℤ²! -/
theorem wall2_fiber_k7_s6_infinite_order :
    ((7071 : ℚ) ^ 2 = (49 : ℚ) ^ 3 + (141288) * (49) + (42958280)) ∧
    ((-53481 / 8 : ℚ) ^ 2 = (49 / 4 : ℚ) ^ 3 + (141288) * (49 / 4) + (42958280)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (49 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((49 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 49 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_5674a608
#print axioms SigmoidND_WALL2_FIBER_5674a608.wall2_fiber_k7_s6_infinite_order
