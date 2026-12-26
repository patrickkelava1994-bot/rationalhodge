import Mathlib

namespace SigmoidNNRuleCert_0d58b819

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = -6 + (2)*X + (3/2)*X^2 + (-1/2)*X^3
    Block R1 residual = 0 | disc(P) = 25. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    ((2 : ℚ) - 4 * (3 * ((-1 : ℚ) / 2) + 2) = (0 : ℚ)) ∧ (((3 : ℚ) / 2) ^ 2 * (2 : ℚ) ^ 2 - 4 * ((-1 : ℚ) / 2) * (2 : ℚ) ^ 3 - 4 * ((3 : ℚ) / 2) ^ 3 * (-6 : ℚ) - 27 * ((-1 : ℚ) / 2) ^ 2 * (-6 : ℚ) ^ 2 + 18 * ((-1 : ℚ) / 2) * ((3 : ℚ) / 2) * (2 : ℚ) * (-6 : ℚ) = ((5 : ℚ) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_0d58b819
#print axioms SigmoidNNRuleCert_0d58b819.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_0d58b819.cert_sigmoid_nn_block_R2_universal
