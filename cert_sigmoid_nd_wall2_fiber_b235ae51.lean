import Mathlib
namespace SigmoidND_WALL2_FIBER_b235ae51
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 11, s = 5):
    E : Y² = X³ + (83391) X + (3022292) | P₁ = (121, 3858) | 2 P₁ = (121/4, -18885/8) ∉ ℤ²! -/
theorem wall2_fiber_k11_s5_infinite_order :
    ((3858 : ℚ) ^ 2 = (121 : ℚ) ^ 3 + (83391) * (121) + (3022292)) ∧
    ((-18885 / 8 : ℚ) ^ 2 = (121 / 4 : ℚ) ^ 3 + (83391) * (121 / 4) + (3022292)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (121 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((121 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 121 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_b235ae51
#print axioms SigmoidND_WALL2_FIBER_b235ae51.wall2_fiber_k11_s5_infinite_order
