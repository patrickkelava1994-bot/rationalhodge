import Mathlib

namespace SigmoidNNRuleCert_9fd4c735

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-1648/3)*X + (668301843/7520)*X^2 + (-14645599667/3459)*X^3
    Block R1 residual = 175745268188/3459 | disc(P) = 55853742886063182294754879687877/11448198839467008000. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-1648 : ℚ) / 3) - 4 * (3 * ((-14645599667 : ℚ) / 3459) + 2) = ((175745268188 : ℚ) / 3459)) ∧ (((668301843 : ℚ) / 7520) ^ 2 * ((-1648 : ℚ) / 3) ^ 2 - 4 * ((-14645599667 : ℚ) / 3459) * ((-1648 : ℚ) / 3) ^ 3 - 4 * ((668301843 : ℚ) / 7520) ^ 3 * (1 : ℚ) - 27 * ((-14645599667 : ℚ) / 3459) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((-14645599667 : ℚ) / 3459) * ((668301843 : ℚ) / 7520) * ((-1648 : ℚ) / 3) * (1 : ℚ) = ((55853742886063182294754879687877 : ℚ) / 11448198839467008000)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_9fd4c735
#print axioms SigmoidNNRuleCert_9fd4c735.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_9fd4c735.cert_sigmoid_nn_block_R2_universal
