import Mathlib

namespace SigmoidNNRuleCert_b5bc03ef

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 240/17 + (168/17)*X + (112/51)*X^2 + (8/51)*X^3
    Block R1 residual = 0 | disc(P) = 16384/751689. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((168 : ℚ) / 17) - 4 * (3 * ((8 : ℚ) / 51) + 2) = (0 : ℚ)) ∧ (((112 : ℚ) / 51) ^ 2 * ((168 : ℚ) / 17) ^ 2 - 4 * ((8 : ℚ) / 51) * ((168 : ℚ) / 17) ^ 3 - 4 * ((112 : ℚ) / 51) ^ 3 * ((240 : ℚ) / 17) - 27 * ((8 : ℚ) / 51) ^ 2 * ((240 : ℚ) / 17) ^ 2 + 18 * ((8 : ℚ) / 51) * ((112 : ℚ) / 51) * ((168 : ℚ) / 17) * ((240 : ℚ) / 17) = (((128 : ℚ) / 867) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_b5bc03ef
#print axioms SigmoidNNRuleCert_b5bc03ef.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_b5bc03ef.cert_sigmoid_nn_block_R2_universal
