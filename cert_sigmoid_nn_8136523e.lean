import Mathlib

namespace SigmoidNNRuleCert_8136523e

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 24/7 + (24/7)*X + (-8/21)*X^2 + (-8/21)*X^3
    Block R1 residual = 0 | disc(P) = 1048576/21609. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((24 : ℚ) / 7) - 4 * (3 * ((-8 : ℚ) / 21) + 2) = (0 : ℚ)) ∧ (((-8 : ℚ) / 21) ^ 2 * ((24 : ℚ) / 7) ^ 2 - 4 * ((-8 : ℚ) / 21) * ((24 : ℚ) / 7) ^ 3 - 4 * ((-8 : ℚ) / 21) ^ 3 * ((24 : ℚ) / 7) - 27 * ((-8 : ℚ) / 21) ^ 2 * ((24 : ℚ) / 7) ^ 2 + 18 * ((-8 : ℚ) / 21) * ((-8 : ℚ) / 21) * ((24 : ℚ) / 7) * ((24 : ℚ) / 7) = (((1024 : ℚ) / 147) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_8136523e
#print axioms SigmoidNNRuleCert_8136523e.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_8136523e.cert_sigmoid_nn_block_R2_universal
