import Mathlib

namespace SigmoidNNRuleCert_ce59ebb9

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-784)*X + (188160)*X^2 + (-79031808007/5717)*X^3
    Block R1 residual = 948377168220/5717 | disc(P) = 505357535326304074453/32684089. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    ((-784 : ℚ) - 4 * (3 * ((-79031808007 : ℚ) / 5717) + 2) = ((948377168220 : ℚ) / 5717)) ∧ ((188160 : ℚ) ^ 2 * (-784 : ℚ) ^ 2 - 4 * ((-79031808007 : ℚ) / 5717) * (-784 : ℚ) ^ 3 - 4 * (188160 : ℚ) ^ 3 * (1 : ℚ) - 27 * ((-79031808007 : ℚ) / 5717) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((-79031808007 : ℚ) / 5717) * (188160 : ℚ) * (-784 : ℚ) * (1 : ℚ) = ((505357535326304074453 : ℚ) / 32684089)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_ce59ebb9
#print axioms SigmoidNNRuleCert_ce59ebb9.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_ce59ebb9.cert_sigmoid_nn_block_R2_universal
