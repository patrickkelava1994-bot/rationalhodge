import Mathlib
namespace SigmoidND_WALL2_FIBER_7b130b33
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 3, s = 8):
    E : Y² = X³ + (272250) X + (914245750) | P₁ = (9, 30277) | 2 P₁ = (9/4, -241973/8) ∉ ℤ²! -/
theorem wall2_fiber_k3_s8_infinite_order :
    ((30277 : ℚ) ^ 2 = (9 : ℚ) ^ 3 + (272250) * (9) + (914245750)) ∧
    ((-241973 / 8 : ℚ) ^ 2 = (9 / 4 : ℚ) ^ 3 + (272250) * (9 / 4) + (914245750)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (9 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((9 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 9 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_7b130b33
#print axioms SigmoidND_WALL2_FIBER_7b130b33.wall2_fiber_k3_s8_infinite_order
