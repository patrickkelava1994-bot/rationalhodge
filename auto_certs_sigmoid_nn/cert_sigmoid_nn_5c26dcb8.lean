import Mathlib

namespace SigmoidNNRuleCert_5c26dcb8

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 120 + (-16)*X + (-18)*X^2 + (-2)*X^3
    Block R1 residual = 0 | disc(P) = 50176. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    ((-16 : ℚ) - 4 * (3 * (-2 : ℚ) + 2) = (0 : ℚ)) ∧ ((-18 : ℚ) ^ 2 * (-16 : ℚ) ^ 2 - 4 * (-2 : ℚ) * (-16 : ℚ) ^ 3 - 4 * (-18 : ℚ) ^ 3 * (120 : ℚ) - 27 * (-2 : ℚ) ^ 2 * (120 : ℚ) ^ 2 + 18 * (-2 : ℚ) * (-18 : ℚ) * (-16 : ℚ) * (120 : ℚ) = ((224 : ℚ) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_5c26dcb8
#print axioms SigmoidNNRuleCert_5c26dcb8.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_5c26dcb8.cert_sigmoid_nn_block_R2_universal
