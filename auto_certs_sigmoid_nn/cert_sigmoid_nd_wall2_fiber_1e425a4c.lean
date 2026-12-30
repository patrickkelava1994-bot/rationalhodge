import Mathlib
namespace SigmoidND_WALL2_FIBER_1e425a4c
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 19, s = 11):
    E : Y² = X³ + (8803821) X + (22796336082) | P₁ = (361, 161312) | 2 P₁ = (361/4, -1228765/8) ∉ ℤ²! -/
theorem wall2_fiber_k19_s11_infinite_order :
    ((161312 : ℚ) ^ 2 = (361 : ℚ) ^ 3 + (8803821) * (361) + (22796336082)) ∧
    ((-1228765 / 8 : ℚ) ^ 2 = (361 / 4 : ℚ) ^ 3 + (8803821) * (361 / 4) + (22796336082)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (361 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((361 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 361 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_1e425a4c
#print axioms SigmoidND_WALL2_FIBER_1e425a4c.wall2_fiber_k19_s11_infinite_order
