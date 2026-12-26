import Mathlib

namespace SigmoidNNRuleCert_fee30b6d

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-163)*X + (5379)*X^2 + (-35937)*X^3
    Block R1 residual = 431073 | disc(P) = 55953063936. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    ((-163 : ℚ) - 4 * (3 * (-35937 : ℚ) + 2) = (431073 : ℚ)) ∧ ((5379 : ℚ) ^ 2 * (-163 : ℚ) ^ 2 - 4 * (-35937 : ℚ) * (-163 : ℚ) ^ 3 - 4 * (5379 : ℚ) ^ 3 * (1 : ℚ) - 27 * (-35937 : ℚ) ^ 2 * (1 : ℚ) ^ 2 + 18 * (-35937 : ℚ) * (5379 : ℚ) * (-163 : ℚ) * (1 : ℚ) = ((236544 : ℚ) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_fee30b6d
#print axioms SigmoidNNRuleCert_fee30b6d.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_fee30b6d.cert_sigmoid_nn_block_R2_universal
