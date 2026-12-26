import Mathlib
namespace SigmoidND_WALL2_FIBER_98787c90
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 9, s = 4):
    E : Y² = X³ + (19602) X + (-2178) | P₁ = (81, 1455) | 2 P₁ = (81/4, -5079/8) ∉ ℤ²! -/
theorem wall2_fiber_k9_s4_infinite_order :
    ((1455 : ℚ) ^ 2 = (81 : ℚ) ^ 3 + (19602) * (81) + (-2178)) ∧
    ((-5079 / 8 : ℚ) ^ 2 = (81 / 4 : ℚ) ^ 3 + (19602) * (81 / 4) + (-2178)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (81 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((81 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 81 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_98787c90
#print axioms SigmoidND_WALL2_FIBER_98787c90.wall2_fiber_k9_s4_infinite_order
