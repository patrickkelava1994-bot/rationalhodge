import Mathlib

namespace SigmoidND_4D_K3_C4_1b098b7f

/-- 4D C⁴ Projective Sigmoid-NN Recovered Hudson Quartic K3:
    Certified Heisenberg V₄-invariance under `(x0,x1,x2,x3) ↦ (x1,x0,x3,x2)` and `(x2,x3,x0,x1)`. -/
def K4 (x0 x1 x2 x3 : ℚ) : ℚ :=
  x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + 7 * x0 * x1 * x2 * x3 -
    5 * (x0 ^ 2 * x1 ^ 2 + x2 ^ 2 * x3 ^ 2) +
    3 * (x0 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2) -
    2 * (x0 ^ 2 * x3 ^ 2 + x1 ^ 2 * x2 ^ 2)

theorem nd_4d_recovered_projective_k3_heisenberg_invariance (x0 x1 x2 x3 : ℚ) :
    K4 x1 x0 x3 x2 = K4 x0 x1 x2 x3 ∧ K4 x2 x3 x0 x1 = K4 x0 x1 x2 x3 := by
  unfold K4
  exact ⟨by ring, by ring⟩

end SigmoidND_4D_K3_C4_1b098b7f
#print axioms SigmoidND_4D_K3_C4_1b098b7f.nd_4d_recovered_projective_k3_heisenberg_invariance
