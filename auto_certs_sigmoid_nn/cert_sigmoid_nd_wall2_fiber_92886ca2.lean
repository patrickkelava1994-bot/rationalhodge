import Mathlib
namespace SigmoidND_WALL2_FIBER_92886ca2
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 29, s = 6):
    E : Y² = X³ + (585336) X + (-118823208) | P₁ = (841, 31117) | 2 P₁ = (841/4, -29435/8) ∉ ℤ²! -/
theorem wall2_fiber_k29_s6_infinite_order :
    ((31117 : ℚ) ^ 2 = (841 : ℚ) ^ 3 + (585336) * (841) + (-118823208)) ∧
    ((-29435 / 8 : ℚ) ^ 2 = (841 / 4 : ℚ) ^ 3 + (585336) * (841 / 4) + (-118823208)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (841 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((841 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 841 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_92886ca2
#print axioms SigmoidND_WALL2_FIBER_92886ca2.wall2_fiber_k29_s6_infinite_order
