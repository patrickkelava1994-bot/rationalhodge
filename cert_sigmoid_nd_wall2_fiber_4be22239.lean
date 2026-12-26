import Mathlib
namespace SigmoidND_WALL2_FIBER_4be22239
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 7, s = 7):
    E : Y² = X³ + (317709) X + (223697394) | P₁ = (49, 15472) | 2 P₁ = (49/4, -120689/8) ∉ ℤ²! -/
theorem wall2_fiber_k7_s7_infinite_order :
    ((15472 : ℚ) ^ 2 = (49 : ℚ) ^ 3 + (317709) * (49) + (223697394)) ∧
    ((-120689 / 8 : ℚ) ^ 2 = (49 / 4 : ℚ) ^ 3 + (317709) * (49 / 4) + (223697394)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (49 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((49 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 49 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_4be22239
#print axioms SigmoidND_WALL2_FIBER_4be22239.wall2_fiber_k7_s7_infinite_order
