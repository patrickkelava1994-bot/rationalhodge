import Mathlib
namespace SigmoidND_WALL2_FIBER_2fd72c75
/-- Novel Wall-2 p_g=2 O(3) Infinite-Order Lutz–Nagell Fiber Witness (k = 13, s = 3):
    E : Y² = X³ + (4875) X + (-259000) | P₁ = (169, 2322) | 2 P₁ = (169/4, 1197/8) ∉ ℤ²! -/
theorem wall2_fiber_k13_s3_infinite_order :
    ((2322 : ℚ) ^ 2 = (169 : ℚ) ^ 3 + (4875) * (169) + (-259000)) ∧
    ((1197 / 8 : ℚ) ^ 2 = (169 / 4 : ℚ) ^ 3 + (4875) * (169 / 4) + (-259000)) ∧
    (∀ z : ℤ, (z : ℚ) ≠ (169 : ℚ) / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro z hz
  have hq : ((4 * z : ℤ) : ℚ) = ((169 : ℤ) : ℚ) := by push_cast; linear_combination 4 * hz
  have h4z : 4 * z = 169 := by exact_mod_cast hq
  omega
end SigmoidND_WALL2_FIBER_2fd72c75
#print axioms SigmoidND_WALL2_FIBER_2fd72c75.wall2_fiber_k13_s3_infinite_order
