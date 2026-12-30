import Mathlib

namespace SigmoidNNRuleCert_3a1d86bd

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-5824)*X + (109796843584/9819)*X^2 + (-21226586124560/2999)*X^3
    Block R1 residual = 254719016004552/2999 | disc(P) = 63718043967231642703698482962673408/8514412987606346259. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    ((-5824 : ℚ) - 4 * (3 * ((-21226586124560 : ℚ) / 2999) + 2) = ((254719016004552 : ℚ) / 2999)) ∧ (((109796843584 : ℚ) / 9819) ^ 2 * (-5824 : ℚ) ^ 2 - 4 * ((-21226586124560 : ℚ) / 2999) * (-5824 : ℚ) ^ 3 - 4 * ((109796843584 : ℚ) / 9819) ^ 3 * (1 : ℚ) - 27 * ((-21226586124560 : ℚ) / 2999) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((-21226586124560 : ℚ) / 2999) * ((109796843584 : ℚ) / 9819) * (-5824 : ℚ) * (1 : ℚ) = ((63718043967231642703698482962673408 : ℚ) / 8514412987606346259)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_3a1d86bd
#print axioms SigmoidNNRuleCert_3a1d86bd.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_3a1d86bd.cert_sigmoid_nn_block_R2_universal
