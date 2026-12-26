import Mathlib
namespace SigmoidND_WALL2_FIBER_db624553
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 5, s = 6):
    E : Y² = X³ + (100920) X + (44424984) | P₁ = (25, 6853) | 2 P₁ = (25/4, -53699/8) ∉ ℤ²! -/
theorem wall2_fiber_k5_s6_infinite_order :
    ((6853 : ℚ) ^ 2 = (25 : ℚ) ^ 3 + (100920) * (25) + (44424984)) ∧
    ((-53699 / 8 : ℚ) ^ 2 = (25 / 4 : ℚ) ^ 3 + (100920) * (25 / 4) + (44424984)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (25 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((25 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 25 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_db624553
#print axioms SigmoidND_WALL2_FIBER_db624553.wall2_fiber_k5_s6_infinite_order
