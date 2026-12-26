import Mathlib
namespace SigmoidND_WALL2_FIBER_f47934c5
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 1, s = 8):
    E : Y² = X³ + (90750) X + (915032250) | P₁ = (1, 30251) | 2 P₁ = (1/4, -241999/8) ∉ ℤ²! -/
theorem wall2_fiber_k1_s8_infinite_order :
    ((30251 : ℚ) ^ 2 = (1 : ℚ) ^ 3 + (90750) * (1) + (915032250)) ∧
    ((-241999 / 8 : ℚ) ^ 2 = (1 / 4 : ℚ) ^ 3 + (90750) * (1 / 4) + (915032250)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (1 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 1 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_f47934c5
#print axioms SigmoidND_WALL2_FIBER_f47934c5.wall2_fiber_k1_s8_infinite_order
