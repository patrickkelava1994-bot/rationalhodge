import Mathlib

namespace SigmoidNNRuleCert_a8dab4bc

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 0 + (-8)*X + (20/3)*X^2 + (-4/3)*X^3
    Block R1 residual = 0 | disc(P) = 1024/9. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    ((-8 : ℚ) - 4 * (3 * ((-4 : ℚ) / 3) + 2) = (0 : ℚ)) ∧ (((20 : ℚ) / 3) ^ 2 * (-8 : ℚ) ^ 2 - 4 * ((-4 : ℚ) / 3) * (-8 : ℚ) ^ 3 - 4 * ((20 : ℚ) / 3) ^ 3 * (0 : ℚ) - 27 * ((-4 : ℚ) / 3) ^ 2 * (0 : ℚ) ^ 2 + 18 * ((-4 : ℚ) / 3) * ((20 : ℚ) / 3) * (-8 : ℚ) * (0 : ℚ) = (((32 : ℚ) / 3) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_a8dab4bc
#print axioms SigmoidNNRuleCert_a8dab4bc.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_a8dab4bc.cert_sigmoid_nn_block_R2_universal
