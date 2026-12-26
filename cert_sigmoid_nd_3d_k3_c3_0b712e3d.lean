import Mathlib

namespace SigmoidND_3D_K3_C3_0b712e3d

/-- 3D C³ Sigmoid-NN Recovered Smooth 4-Parameter Non-Kummer K3 Affine Slice (`hodge265`):
    Splits 100% over ℚ into `Q_A · Q_B - L₁ · L₂`! -/
theorem nd_3d_recovered_nonkummer_k3_splitting (x1 x2 x3 : ℚ) :
    (6 + 6 * x1 ^ 4 + 6 * x2 ^ 4 + 6 * x3 ^ 4 + 30 * (x1 ^ 2 + x2 ^ 2 * x3 ^ 2) +
      15 * (x2 ^ 2 + x1 ^ 2 * x3 ^ 2) + 20 * (x3 ^ 2 + x1 ^ 2 * x2 ^ 2) - 10 * x1 * x2 * x3) =
      (6 + x1 ^ 2 + 3 * x2 ^ 2 + 2 * x3 ^ 2) * (1 + 6 * x1 ^ 2 + 2 * x2 ^ 2 + 3 * x3 ^ 2) -
      (7 * x1 + 17 * x2 * x3) * (x1 - x2 * x3) := by
  ring

end SigmoidND_3D_K3_C3_0b712e3d
#print axioms SigmoidND_3D_K3_C3_0b712e3d.nd_3d_recovered_nonkummer_k3_splitting
