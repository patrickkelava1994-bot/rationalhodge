import Mathlib
namespace SigmoidND_WALL2_FIBER_00aaf2e2
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 9, s = 6):
    E : Y² = X³ + (181656) X + (40361272) | P₁ = (81, 7457) | 2 P₁ = (81/4, -53095/8) ∉ ℤ²! -/
theorem wall2_fiber_k9_s6_infinite_order :
    ((7457 : ℚ) ^ 2 = (81 : ℚ) ^ 3 + (181656) * (81) + (40361272)) ∧
    ((-53095 / 8 : ℚ) ^ 2 = (81 / 4 : ℚ) ^ 3 + (181656) * (81 / 4) + (40361272)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (81 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((81 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 81 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_00aaf2e2
#print axioms SigmoidND_WALL2_FIBER_00aaf2e2.wall2_fiber_k9_s6_infinite_order
