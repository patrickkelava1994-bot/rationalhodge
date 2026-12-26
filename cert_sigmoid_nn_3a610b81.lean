import Mathlib

namespace SigmoidNNRuleCert_3a610b81

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-448)*X + (57344)*X^2 + (-17874026497/8523)*X^3
    Block R1 residual = 71494810492/2841 | disc(P) = 19967551438801862653/8071281. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    ((-448 : ℚ) - 4 * (3 * ((-17874026497 : ℚ) / 8523) + 2) = ((71494810492 : ℚ) / 2841)) ∧ ((57344 : ℚ) ^ 2 * (-448 : ℚ) ^ 2 - 4 * ((-17874026497 : ℚ) / 8523) * (-448 : ℚ) ^ 3 - 4 * (57344 : ℚ) ^ 3 * (1 : ℚ) - 27 * ((-17874026497 : ℚ) / 8523) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((-17874026497 : ℚ) / 8523) * (57344 : ℚ) * (-448 : ℚ) * (1 : ℚ) = ((19967551438801862653 : ℚ) / 8071281)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_3a610b81
#print axioms SigmoidNNRuleCert_3a610b81.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_3a610b81.cert_sigmoid_nn_block_R2_universal
