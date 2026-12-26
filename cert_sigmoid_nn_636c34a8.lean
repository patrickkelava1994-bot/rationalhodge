import Mathlib

namespace SigmoidNNRuleCert_636c34a8

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-259/16)*X + (-66045/256)*X^2 + (37012576/9143)*X^3
    Block R1 residual = -7109952933/146288 | disc(P) = 23346280041611594524661/1402482127273984. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-259 : ℚ) / 16) - 4 * (3 * ((37012576 : ℚ) / 9143) + 2) = ((-7109952933 : ℚ) / 146288)) ∧ (((-66045 : ℚ) / 256) ^ 2 * ((-259 : ℚ) / 16) ^ 2 - 4 * ((37012576 : ℚ) / 9143) * ((-259 : ℚ) / 16) ^ 3 - 4 * ((-66045 : ℚ) / 256) ^ 3 * (1 : ℚ) - 27 * ((37012576 : ℚ) / 9143) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((37012576 : ℚ) / 9143) * ((-66045 : ℚ) / 256) * ((-259 : ℚ) / 16) * (1 : ℚ) = ((23346280041611594524661 : ℚ) / 1402482127273984)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_636c34a8
#print axioms SigmoidNNRuleCert_636c34a8.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_636c34a8.cert_sigmoid_nn_block_R2_universal
