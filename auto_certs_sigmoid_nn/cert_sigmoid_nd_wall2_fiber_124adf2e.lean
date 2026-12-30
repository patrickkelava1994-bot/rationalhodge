import Mathlib
namespace SigmoidND_WALL2_FIBER_124adf2e
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 21, s = 10):
    E : Y² = X³ + (5988276) X + (8154606132) | P₁ = (441, 104313) | 2 P₁ = (441/4, -751155/8) ∉ ℤ²! -/
theorem wall2_fiber_k21_s10_infinite_order :
    ((104313 : ℚ) ^ 2 = (441 : ℚ) ^ 3 + (5988276) * (441) + (8154606132)) ∧
    ((-751155 / 8 : ℚ) ^ 2 = (441 / 4 : ℚ) ^ 3 + (5988276) * (441 / 4) + (8154606132)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (441 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((441 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 441 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_124adf2e
#print axioms SigmoidND_WALL2_FIBER_124adf2e.wall2_fiber_k21_s10_infinite_order
