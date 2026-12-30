import Mathlib

namespace SigmoidNNRuleCert_c6465c09

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-1147/4)*X + (340659/16)*X^2 + (-2672612791/6529)*X^3
    Block R1 residual = 128277716277/26116 | disc(P) = 91094745095419167111893/174603636736. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-1147 : ℚ) / 4) - 4 * (3 * ((-2672612791 : ℚ) / 6529) + 2) = ((128277716277 : ℚ) / 26116)) ∧ (((340659 : ℚ) / 16) ^ 2 * ((-1147 : ℚ) / 4) ^ 2 - 4 * ((-2672612791 : ℚ) / 6529) * ((-1147 : ℚ) / 4) ^ 3 - 4 * ((340659 : ℚ) / 16) ^ 3 * (1 : ℚ) - 27 * ((-2672612791 : ℚ) / 6529) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((-2672612791 : ℚ) / 6529) * ((340659 : ℚ) / 16) * ((-1147 : ℚ) / 4) * (1 : ℚ) = ((91094745095419167111893 : ℚ) / 174603636736)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_c6465c09
#print axioms SigmoidNNRuleCert_c6465c09.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_c6465c09.cert_sigmoid_nn_block_R2_universal
