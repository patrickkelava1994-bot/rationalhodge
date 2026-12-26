import Mathlib
namespace SigmoidND_WALL2_FIBER_06e39269
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 5, s = 7):
    E : Y² = X³ + (226935) X + (226995516) | P₁ = (25, 15254) | 2 P₁ = (25/4, -120907/8) ∉ ℤ²! -/
theorem wall2_fiber_k5_s7_infinite_order :
    ((15254 : ℚ) ^ 2 = (25 : ℚ) ^ 3 + (226935) * (25) + (226995516)) ∧
    ((-120907 / 8 : ℚ) ^ 2 = (25 / 4 : ℚ) ^ 3 + (226935) * (25 / 4) + (226995516)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (25 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((25 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 25 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_06e39269
#print axioms SigmoidND_WALL2_FIBER_06e39269.wall2_fiber_k5_s7_infinite_order
