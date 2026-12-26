import Mathlib

namespace SigmoidNNRuleCert_b0b99321

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 24/13 + (8/13)*X + (-24/13)*X^2 + (-8/13)*X^3
    Block R1 residual = 0 | disc(P) = 1048576/28561. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((8 : ℚ) / 13) - 4 * (3 * ((-8 : ℚ) / 13) + 2) = (0 : ℚ)) ∧ (((-24 : ℚ) / 13) ^ 2 * ((8 : ℚ) / 13) ^ 2 - 4 * ((-8 : ℚ) / 13) * ((8 : ℚ) / 13) ^ 3 - 4 * ((-24 : ℚ) / 13) ^ 3 * ((24 : ℚ) / 13) - 27 * ((-8 : ℚ) / 13) ^ 2 * ((24 : ℚ) / 13) ^ 2 + 18 * ((-8 : ℚ) / 13) * ((-24 : ℚ) / 13) * ((8 : ℚ) / 13) * ((24 : ℚ) / 13) = (((1024 : ℚ) / 169) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_b0b99321
#print axioms SigmoidNNRuleCert_b0b99321.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_b0b99321.cert_sigmoid_nn_block_R2_universal
