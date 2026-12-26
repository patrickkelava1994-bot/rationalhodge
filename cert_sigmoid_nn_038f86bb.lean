import Mathlib

namespace SigmoidNNRuleCert_038f86bb

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = -48/7 + (24/7)*X + (16/21)*X^2 + (-8/21)*X^3
    Block R1 residual = 0 | disc(P) = 409600/21609. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((24 : ℚ) / 7) - 4 * (3 * ((-8 : ℚ) / 21) + 2) = (0 : ℚ)) ∧ (((16 : ℚ) / 21) ^ 2 * ((24 : ℚ) / 7) ^ 2 - 4 * ((-8 : ℚ) / 21) * ((24 : ℚ) / 7) ^ 3 - 4 * ((16 : ℚ) / 21) ^ 3 * ((-48 : ℚ) / 7) - 27 * ((-8 : ℚ) / 21) ^ 2 * ((-48 : ℚ) / 7) ^ 2 + 18 * ((-8 : ℚ) / 21) * ((16 : ℚ) / 21) * ((24 : ℚ) / 7) * ((-48 : ℚ) / 7) = (((640 : ℚ) / 147) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_038f86bb
#print axioms SigmoidNNRuleCert_038f86bb.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_038f86bb.cert_sigmoid_nn_block_R2_universal
