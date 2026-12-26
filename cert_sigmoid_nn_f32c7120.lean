import Mathlib

namespace SigmoidNNRuleCert_f32c7120

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = -48/19 + (56/19)*X + (0)*X^2 + (-8/19)*X^3
    Block R1 residual = 0 | disc(P) = 1638400/130321. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((56 : ℚ) / 19) - 4 * (3 * ((-8 : ℚ) / 19) + 2) = (0 : ℚ)) ∧ ((0 : ℚ) ^ 2 * ((56 : ℚ) / 19) ^ 2 - 4 * ((-8 : ℚ) / 19) * ((56 : ℚ) / 19) ^ 3 - 4 * (0 : ℚ) ^ 3 * ((-48 : ℚ) / 19) - 27 * ((-8 : ℚ) / 19) ^ 2 * ((-48 : ℚ) / 19) ^ 2 + 18 * ((-8 : ℚ) / 19) * (0 : ℚ) * ((56 : ℚ) / 19) * ((-48 : ℚ) / 19) = (((1280 : ℚ) / 361) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_f32c7120
#print axioms SigmoidNNRuleCert_f32c7120.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_f32c7120.cert_sigmoid_nn_block_R2_universal
