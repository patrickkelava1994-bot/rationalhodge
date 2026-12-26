import Mathlib

namespace SigmoidNNRuleCert_11783d09

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 0 + (-8/3)*X + (-32/9)*X^2 + (-8/9)*X^3
    Block R1 residual = 0 | disc(P) = 16384/729. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-8 : ℚ) / 3) - 4 * (3 * ((-8 : ℚ) / 9) + 2) = (0 : ℚ)) ∧ (((-32 : ℚ) / 9) ^ 2 * ((-8 : ℚ) / 3) ^ 2 - 4 * ((-8 : ℚ) / 9) * ((-8 : ℚ) / 3) ^ 3 - 4 * ((-32 : ℚ) / 9) ^ 3 * (0 : ℚ) - 27 * ((-8 : ℚ) / 9) ^ 2 * (0 : ℚ) ^ 2 + 18 * ((-8 : ℚ) / 9) * ((-32 : ℚ) / 9) * ((-8 : ℚ) / 3) * (0 : ℚ) = (((128 : ℚ) / 27) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_11783d09
#print axioms SigmoidNNRuleCert_11783d09.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_11783d09.cert_sigmoid_nn_block_R2_universal
