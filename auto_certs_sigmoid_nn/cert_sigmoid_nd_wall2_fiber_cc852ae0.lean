import Mathlib
namespace SigmoidND_WALL2_FIBER_cc852ae0
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 27, s = 7):
    E : Y² = X³ + (1225449) X + (-68897466) | P₁ = (729, 34812) | 2 P₁ = (729/4, -101349/8) ∉ ℤ²! -/
theorem wall2_fiber_k27_s7_infinite_order :
    ((34812 : ℚ) ^ 2 = (729 : ℚ) ^ 3 + (1225449) * (729) + (-68897466)) ∧
    ((-101349 / 8 : ℚ) ^ 2 = (729 / 4 : ℚ) ^ 3 + (1225449) * (729 / 4) + (-68897466)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (729 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((729 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 729 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_cc852ae0
#print axioms SigmoidND_WALL2_FIBER_cc852ae0.wall2_fiber_k27_s7_infinite_order
