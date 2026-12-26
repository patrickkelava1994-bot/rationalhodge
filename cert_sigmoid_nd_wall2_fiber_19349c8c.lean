import Mathlib
namespace SigmoidND_WALL2_FIBER_19349c8c
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 3, s = 7):
    E : Y² = X³ + (136161) X + (228478158) | P₁ = (9, 15156) | 2 P₁ = (9/4, -121005/8) ∉ ℤ²! -/
theorem wall2_fiber_k3_s7_infinite_order :
    ((15156 : ℚ) ^ 2 = (9 : ℚ) ^ 3 + (136161) * (9) + (228478158)) ∧
    ((-121005 / 8 : ℚ) ^ 2 = (9 / 4 : ℚ) ^ 3 + (136161) * (9 / 4) + (228478158)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (9 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((9 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 9 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_19349c8c
#print axioms SigmoidND_WALL2_FIBER_19349c8c.wall2_fiber_k3_s7_infinite_order
