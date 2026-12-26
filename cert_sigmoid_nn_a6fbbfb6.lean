import Mathlib

namespace SigmoidNNRuleCert_a6fbbfb6

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-244/3)*X + (12688/27)*X^2 + (-140608/729)*X^3
    Block R1 residual = 540724/243 | disc(P) = 555728502784/729. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-244 : ℚ) / 3) - 4 * (3 * ((-140608 : ℚ) / 729) + 2) = ((540724 : ℚ) / 243)) ∧ (((12688 : ℚ) / 27) ^ 2 * ((-244 : ℚ) / 3) ^ 2 - 4 * ((-140608 : ℚ) / 729) * ((-244 : ℚ) / 3) ^ 3 - 4 * ((12688 : ℚ) / 27) ^ 3 * (1 : ℚ) - 27 * ((-140608 : ℚ) / 729) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((-140608 : ℚ) / 729) * ((12688 : ℚ) / 27) * ((-244 : ℚ) / 3) * (1 : ℚ) = (((745472 : ℚ) / 27) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_a6fbbfb6
#print axioms SigmoidNNRuleCert_a6fbbfb6.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_a6fbbfb6.cert_sigmoid_nn_block_R2_universal
