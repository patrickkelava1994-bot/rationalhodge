import Mathlib

namespace SigmoidNNRuleCert_450f031f

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 12 + (52/5)*X + (13/5)*X^2 + (1/5)*X^3
    Block R1 residual = 0 | disc(P) = 144/625. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((52 : ℚ) / 5) - 4 * (3 * ((1 : ℚ) / 5) + 2) = (0 : ℚ)) ∧ (((13 : ℚ) / 5) ^ 2 * ((52 : ℚ) / 5) ^ 2 - 4 * ((1 : ℚ) / 5) * ((52 : ℚ) / 5) ^ 3 - 4 * ((13 : ℚ) / 5) ^ 3 * (12 : ℚ) - 27 * ((1 : ℚ) / 5) ^ 2 * (12 : ℚ) ^ 2 + 18 * ((1 : ℚ) / 5) * ((13 : ℚ) / 5) * ((52 : ℚ) / 5) * (12 : ℚ) = (((12 : ℚ) / 25) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_450f031f
#print axioms SigmoidNNRuleCert_450f031f.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_450f031f.cert_sigmoid_nn_block_R2_universal
