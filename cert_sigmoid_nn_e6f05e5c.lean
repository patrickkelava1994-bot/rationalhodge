import Mathlib

namespace SigmoidNNRuleCert_e6f05e5c

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-892/49)*X + (-1660398/5975)*X^2 + (15200205/4273)*X^3
    Block R1 residual = -8943207072/209377 | disc(P) = 82259321930754627003654344405403/458213367320724187484375. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-892 : ℚ) / 49) - 4 * (3 * ((15200205 : ℚ) / 4273) + 2) = ((-8943207072 : ℚ) / 209377)) ∧ (((-1660398 : ℚ) / 5975) ^ 2 * ((-892 : ℚ) / 49) ^ 2 - 4 * ((15200205 : ℚ) / 4273) * ((-892 : ℚ) / 49) ^ 3 - 4 * ((-1660398 : ℚ) / 5975) ^ 3 * (1 : ℚ) - 27 * ((15200205 : ℚ) / 4273) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((15200205 : ℚ) / 4273) * ((-1660398 : ℚ) / 5975) * ((-892 : ℚ) / 49) * (1 : ℚ) = ((82259321930754627003654344405403 : ℚ) / 458213367320724187484375)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_e6f05e5c
#print axioms SigmoidNNRuleCert_e6f05e5c.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_e6f05e5c.cert_sigmoid_nn_block_R2_universal
