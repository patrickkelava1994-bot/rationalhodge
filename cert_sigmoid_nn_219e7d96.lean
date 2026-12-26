import Mathlib

namespace SigmoidNNRuleCert_219e7d96

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = -48/11 + (-8/11)*X + (32/11)*X^2 + (-8/11)*X^3
    Block R1 residual = 0 | disc(P) = 589824/14641. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-8 : ℚ) / 11) - 4 * (3 * ((-8 : ℚ) / 11) + 2) = (0 : ℚ)) ∧ (((32 : ℚ) / 11) ^ 2 * ((-8 : ℚ) / 11) ^ 2 - 4 * ((-8 : ℚ) / 11) * ((-8 : ℚ) / 11) ^ 3 - 4 * ((32 : ℚ) / 11) ^ 3 * ((-48 : ℚ) / 11) - 27 * ((-8 : ℚ) / 11) ^ 2 * ((-48 : ℚ) / 11) ^ 2 + 18 * ((-8 : ℚ) / 11) * ((32 : ℚ) / 11) * ((-8 : ℚ) / 11) * ((-48 : ℚ) / 11) = (((768 : ℚ) / 121) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_219e7d96
#print axioms SigmoidNNRuleCert_219e7d96.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_219e7d96.cert_sigmoid_nn_block_R2_universal
