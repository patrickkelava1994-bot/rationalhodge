import Mathlib

namespace SigmoidNNRuleCert_0def6b1c

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 0 + (8/5)*X + (-16/15)*X^2 + (-8/15)*X^3
    Block R1 residual = 0 | disc(P) = 65536/5625. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((8 : ℚ) / 5) - 4 * (3 * ((-8 : ℚ) / 15) + 2) = (0 : ℚ)) ∧ (((-16 : ℚ) / 15) ^ 2 * ((8 : ℚ) / 5) ^ 2 - 4 * ((-8 : ℚ) / 15) * ((8 : ℚ) / 5) ^ 3 - 4 * ((-16 : ℚ) / 15) ^ 3 * (0 : ℚ) - 27 * ((-8 : ℚ) / 15) ^ 2 * (0 : ℚ) ^ 2 + 18 * ((-8 : ℚ) / 15) * ((-16 : ℚ) / 15) * ((8 : ℚ) / 5) * (0 : ℚ) = (((256 : ℚ) / 75) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_0def6b1c
#print axioms SigmoidNNRuleCert_0def6b1c.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_0def6b1c.cert_sigmoid_nn_block_R2_universal
