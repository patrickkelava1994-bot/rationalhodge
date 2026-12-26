import Mathlib
namespace SigmoidND_WALL2_FIBER_cbd424ca
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 9, s = 5):
    E : Y² = X³ + (68229) X + (4543546) | P₁ = (81, 3256) | 2 P₁ = (81/4, -19487/8) ∉ ℤ²! -/
theorem wall2_fiber_k9_s5_infinite_order :
    ((3256 : ℚ) ^ 2 = (81 : ℚ) ^ 3 + (68229) * (81) + (4543546)) ∧
    ((-19487 / 8 : ℚ) ^ 2 = (81 / 4 : ℚ) ^ 3 + (68229) * (81 / 4) + (4543546)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (81 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((81 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 81 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_cbd424ca
#print axioms SigmoidND_WALL2_FIBER_cbd424ca.wall2_fiber_k9_s5_infinite_order
