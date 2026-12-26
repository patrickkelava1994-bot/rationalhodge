import Mathlib

namespace SigmoidNNRuleCert_1b3c9fe2

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-148/3)*X + (-6512/27)*X^2 + (182871/1565)*X^3
    Block R1 residual = -6852536/4695 | disc(P) = 13424487450301071359/48208095675. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-148 : ℚ) / 3) - 4 * (3 * ((182871 : ℚ) / 1565) + 2) = ((-6852536 : ℚ) / 4695)) ∧ (((-6512 : ℚ) / 27) ^ 2 * ((-148 : ℚ) / 3) ^ 2 - 4 * ((182871 : ℚ) / 1565) * ((-148 : ℚ) / 3) ^ 3 - 4 * ((-6512 : ℚ) / 27) ^ 3 * (1 : ℚ) - 27 * ((182871 : ℚ) / 1565) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((182871 : ℚ) / 1565) * ((-6512 : ℚ) / 27) * ((-148 : ℚ) / 3) * (1 : ℚ) = ((13424487450301071359 : ℚ) / 48208095675)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_1b3c9fe2
#print axioms SigmoidNNRuleCert_1b3c9fe2.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_1b3c9fe2.cert_sigmoid_nn_block_R2_universal
