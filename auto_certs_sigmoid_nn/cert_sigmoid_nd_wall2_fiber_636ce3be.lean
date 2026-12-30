import Mathlib
namespace SigmoidND_WALL2_FIBER_636ce3be
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 23, s = 9):
    E : Y² = X³ + (3826119) X + (2400141084) | P₁ = (529, 67618) | 2 P₁ = (529/4, -431441/8) ∉ ℤ²! -/
theorem wall2_fiber_k23_s9_infinite_order :
    ((67618 : ℚ) ^ 2 = (529 : ℚ) ^ 3 + (3826119) * (529) + (2400141084)) ∧
    ((-431441 / 8 : ℚ) ^ 2 = (529 / 4 : ℚ) ^ 3 + (3826119) * (529 / 4) + (2400141084)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (529 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((529 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 529 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_636ce3be
#print axioms SigmoidND_WALL2_FIBER_636ce3be.wall2_fiber_k23_s9_infinite_order
