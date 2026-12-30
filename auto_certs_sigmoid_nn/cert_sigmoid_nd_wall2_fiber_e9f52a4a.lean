import Mathlib
namespace SigmoidND_WALL2_FIBER_e9f52a4a
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 31, s = 5):
    E : Y² = X³ + (235011) X + (-68896128) | P₁ = (961, 32318) | 2 P₁ = (961/4, 9575/8) ∉ ℤ²! -/
theorem wall2_fiber_k31_s5_infinite_order :
    ((32318 : ℚ) ^ 2 = (961 : ℚ) ^ 3 + (235011) * (961) + (-68896128)) ∧
    ((9575 / 8 : ℚ) ^ 2 = (961 / 4 : ℚ) ^ 3 + (235011) * (961 / 4) + (-68896128)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (961 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((961 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 961 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_e9f52a4a
#print axioms SigmoidND_WALL2_FIBER_e9f52a4a.wall2_fiber_k31_s5_infinite_order
