import Mathlib

namespace SigmoidNNRuleCert_69586053

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 240/29 + (328/29)*X + (96/29)*X^2 + (8/29)*X^3
    Block R1 residual = 0 | disc(P) = 1638400/707281. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((328 : ℚ) / 29) - 4 * (3 * ((8 : ℚ) / 29) + 2) = (0 : ℚ)) ∧ (((96 : ℚ) / 29) ^ 2 * ((328 : ℚ) / 29) ^ 2 - 4 * ((8 : ℚ) / 29) * ((328 : ℚ) / 29) ^ 3 - 4 * ((96 : ℚ) / 29) ^ 3 * ((240 : ℚ) / 29) - 27 * ((8 : ℚ) / 29) ^ 2 * ((240 : ℚ) / 29) ^ 2 + 18 * ((8 : ℚ) / 29) * ((96 : ℚ) / 29) * ((328 : ℚ) / 29) * ((240 : ℚ) / 29) = (((1280 : ℚ) / 841) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_69586053
#print axioms SigmoidNNRuleCert_69586053.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_69586053.cert_sigmoid_nn_block_R2_universal
