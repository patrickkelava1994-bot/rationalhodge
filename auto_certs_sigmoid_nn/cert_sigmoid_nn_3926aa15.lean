import Mathlib

namespace SigmoidNNRuleCert_3926aa15

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 480/31 + (296/31)*X + (60/31)*X^2 + (4/31)*X^3
    Block R1 residual = 0 | disc(P) = 1024/923521. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((296 : ℚ) / 31) - 4 * (3 * ((4 : ℚ) / 31) + 2) = (0 : ℚ)) ∧ (((60 : ℚ) / 31) ^ 2 * ((296 : ℚ) / 31) ^ 2 - 4 * ((4 : ℚ) / 31) * ((296 : ℚ) / 31) ^ 3 - 4 * ((60 : ℚ) / 31) ^ 3 * ((480 : ℚ) / 31) - 27 * ((4 : ℚ) / 31) ^ 2 * ((480 : ℚ) / 31) ^ 2 + 18 * ((4 : ℚ) / 31) * ((60 : ℚ) / 31) * ((296 : ℚ) / 31) * ((480 : ℚ) / 31) = (((32 : ℚ) / 961) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_3926aa15
#print axioms SigmoidNNRuleCert_3926aa15.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_3926aa15.cert_sigmoid_nn_block_R2_universal
