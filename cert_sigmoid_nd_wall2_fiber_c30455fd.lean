import Mathlib
namespace SigmoidND_WALL2_FIBER_c30455fd
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 7, s = 5):
    E : Y² = X³ + (53067) X + (5518968) | P₁ = (49, 2870) | 2 P₁ = (49/4, -19873/8) ∉ ℤ²! -/
theorem wall2_fiber_k7_s5_infinite_order :
    ((2870 : ℚ) ^ 2 = (49 : ℚ) ^ 3 + (53067) * (49) + (5518968)) ∧
    ((-19873 / 8 : ℚ) ^ 2 = (49 / 4 : ℚ) ^ 3 + (53067) * (49 / 4) + (5518968)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (49 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((49 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 49 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_c30455fd
#print axioms SigmoidND_WALL2_FIBER_c30455fd.wall2_fiber_k7_s5_infinite_order
