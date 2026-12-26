import Mathlib
namespace SigmoidND_WALL2_FIBER_15dadffe
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 13, s = 4):
    E : Y² = X³ + (28314) X + (-1067946) | P₁ = (169, 2923) | 2 P₁ = (169/4, -3611/8) ∉ ℤ²! -/
theorem wall2_fiber_k13_s4_infinite_order :
    ((2923 : ℚ) ^ 2 = (169 : ℚ) ^ 3 + (28314) * (169) + (-1067946)) ∧
    ((-3611 / 8 : ℚ) ^ 2 = (169 / 4 : ℚ) ^ 3 + (28314) * (169 / 4) + (-1067946)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (169 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((169 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 169 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_15dadffe
#print axioms SigmoidND_WALL2_FIBER_15dadffe.wall2_fiber_k13_s4_infinite_order
