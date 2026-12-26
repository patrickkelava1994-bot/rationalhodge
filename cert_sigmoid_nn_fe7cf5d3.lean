import Mathlib

namespace SigmoidNNRuleCert_fe7cf5d3

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-283/16)*X + (-69901/256)*X^2 + (36742268/9987)*X^3
    Block R1 residual = -2352873371/53264 | disc(P) = 78405246539648725738687/557787453063168. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-283 : ℚ) / 16) - 4 * (3 * ((36742268 : ℚ) / 9987) + 2) = ((-2352873371 : ℚ) / 53264)) ∧ (((-69901 : ℚ) / 256) ^ 2 * ((-283 : ℚ) / 16) ^ 2 - 4 * ((36742268 : ℚ) / 9987) * ((-283 : ℚ) / 16) ^ 3 - 4 * ((-69901 : ℚ) / 256) ^ 3 * (1 : ℚ) - 27 * ((36742268 : ℚ) / 9987) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((36742268 : ℚ) / 9987) * ((-69901 : ℚ) / 256) * ((-283 : ℚ) / 16) * (1 : ℚ) = ((78405246539648725738687 : ℚ) / 557787453063168)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_fe7cf5d3
#print axioms SigmoidNNRuleCert_fe7cf5d3.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_fe7cf5d3.cert_sigmoid_nn_block_R2_universal
