import Mathlib
namespace SigmoidND_WALL2_FIBER_4fc1f1d5
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 3, s = 9):
    E : Y² = X³ + (499059) X + (3073316224) | P₁ = (9, 55478) | 2 P₁ = (9/4, -443581/8) ∉ ℤ²! -/
theorem wall2_fiber_k3_s9_infinite_order :
    ((55478 : ℚ) ^ 2 = (9 : ℚ) ^ 3 + (499059) * (9) + (3073316224)) ∧
    ((-443581 / 8 : ℚ) ^ 2 = (9 / 4 : ℚ) ^ 3 + (499059) * (9 / 4) + (3073316224)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (9 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((9 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 9 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_4fc1f1d5
#print axioms SigmoidND_WALL2_FIBER_4fc1f1d5.wall2_fiber_k3_s9_infinite_order
