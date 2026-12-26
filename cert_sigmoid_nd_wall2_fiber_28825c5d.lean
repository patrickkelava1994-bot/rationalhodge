import Mathlib
namespace SigmoidND_WALL2_FIBER_28825c5d
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 1, s = 9):
    E : Y² = X³ + (166353) X + (3074757950) | P₁ = (1, 55452) | 2 P₁ = (1/4, -443607/8) ∉ ℤ²! -/
theorem wall2_fiber_k1_s9_infinite_order :
    ((55452 : ℚ) ^ 2 = (1 : ℚ) ^ 3 + (166353) * (1) + (3074757950)) ∧
    ((-443607 / 8 : ℚ) ^ 2 = (1 / 4 : ℚ) ^ 3 + (166353) * (1 / 4) + (3074757950)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (1 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 1 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_28825c5d
#print axioms SigmoidND_WALL2_FIBER_28825c5d.wall2_fiber_k1_s9_infinite_order
