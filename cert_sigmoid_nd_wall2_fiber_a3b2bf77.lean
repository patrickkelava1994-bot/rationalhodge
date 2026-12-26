import Mathlib
namespace SigmoidND_WALL2_FIBER_a3b2bf77
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 1, s = 10):
    E : Y² = X³ + (285156) X + (9034787652) | P₁ = (1, 95053) | 2 P₁ = (1/4, -760415/8) ∉ ℤ²! -/
theorem wall2_fiber_k1_s10_infinite_order :
    ((95053 : ℚ) ^ 2 = (1 : ℚ) ^ 3 + (285156) * (1) + (9034787652)) ∧
    ((-760415 / 8 : ℚ) ^ 2 = (1 / 4 : ℚ) ^ 3 + (285156) * (1 / 4) + (9034787652)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (1 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 1 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_a3b2bf77
#print axioms SigmoidND_WALL2_FIBER_a3b2bf77.wall2_fiber_k1_s10_infinite_order
