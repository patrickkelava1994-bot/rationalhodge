import Mathlib

namespace SigmoidNNRuleCert_034e8a49

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-8476/529)*X + (-234205/914)*X^2 + (15080551/3687)*X^3
    Block R1 residual = -31926064048/650141 | disc(P) = 259659626542575110547720141205/128047361057182147419942. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-8476 : ℚ) / 529) - 4 * (3 * ((15080551 : ℚ) / 3687) + 2) = ((-31926064048 : ℚ) / 650141)) ∧ (((-234205 : ℚ) / 914) ^ 2 * ((-8476 : ℚ) / 529) ^ 2 - 4 * ((15080551 : ℚ) / 3687) * ((-8476 : ℚ) / 529) ^ 3 - 4 * ((-234205 : ℚ) / 914) ^ 3 * (1 : ℚ) - 27 * ((15080551 : ℚ) / 3687) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((15080551 : ℚ) / 3687) * ((-234205 : ℚ) / 914) * ((-8476 : ℚ) / 529) * (1 : ℚ) = ((259659626542575110547720141205 : ℚ) / 128047361057182147419942)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_034e8a49
#print axioms SigmoidNNRuleCert_034e8a49.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_034e8a49.cert_sigmoid_nn_block_R2_universal
