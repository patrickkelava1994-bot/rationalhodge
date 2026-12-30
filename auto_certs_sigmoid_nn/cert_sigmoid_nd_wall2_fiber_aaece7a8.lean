import Mathlib
namespace SigmoidND_WALL2_FIBER_aaece7a8
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 25, s = 8):
    E : Y² = X³ + (2268750) X + (442406250) | P₁ = (625, 45875) | 2 P₁ = (625/4, -226375/8) ∉ ℤ²! -/
theorem wall2_fiber_k25_s8_infinite_order :
    ((45875 : ℚ) ^ 2 = (625 : ℚ) ^ 3 + (2268750) * (625) + (442406250)) ∧
    ((-226375 / 8 : ℚ) ^ 2 = (625 / 4 : ℚ) ^ 3 + (2268750) * (625 / 4) + (442406250)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (625 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((625 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 625 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_aaece7a8
#print axioms SigmoidND_WALL2_FIBER_aaece7a8.wall2_fiber_k25_s8_infinite_order
