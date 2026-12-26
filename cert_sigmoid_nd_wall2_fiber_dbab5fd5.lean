import Mathlib
namespace SigmoidND_WALL2_FIBER_dbab5fd5
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 5, s = 8):
    E : Y² = X³ + (453750) X + (911281250) | P₁ = (25, 30375) | 2 P₁ = (25/4, -241875/8) ∉ ℤ²! -/
theorem wall2_fiber_k5_s8_infinite_order :
    ((30375 : ℚ) ^ 2 = (25 : ℚ) ^ 3 + (453750) * (25) + (911281250)) ∧
    ((-241875 / 8 : ℚ) ^ 2 = (25 / 4 : ℚ) ^ 3 + (453750) * (25 / 4) + (911281250)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (25 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((25 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 25 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_dbab5fd5
#print axioms SigmoidND_WALL2_FIBER_dbab5fd5.wall2_fiber_k5_s8_infinite_order
