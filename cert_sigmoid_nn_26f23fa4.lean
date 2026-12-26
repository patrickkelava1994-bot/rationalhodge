import Mathlib

namespace SigmoidNNRuleCert_26f23fa4

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 48/17 + (40/17)*X + (-16/17)*X^2 + (-8/17)*X^3
    Block R1 residual = 0 | disc(P) = 3686400/83521. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((40 : ℚ) / 17) - 4 * (3 * ((-8 : ℚ) / 17) + 2) = (0 : ℚ)) ∧ (((-16 : ℚ) / 17) ^ 2 * ((40 : ℚ) / 17) ^ 2 - 4 * ((-8 : ℚ) / 17) * ((40 : ℚ) / 17) ^ 3 - 4 * ((-16 : ℚ) / 17) ^ 3 * ((48 : ℚ) / 17) - 27 * ((-8 : ℚ) / 17) ^ 2 * ((48 : ℚ) / 17) ^ 2 + 18 * ((-8 : ℚ) / 17) * ((-16 : ℚ) / 17) * ((40 : ℚ) / 17) * ((48 : ℚ) / 17) = (((1920 : ℚ) / 289) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_26f23fa4
#print axioms SigmoidNNRuleCert_26f23fa4.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_26f23fa4.cert_sigmoid_nn_block_R2_universal
