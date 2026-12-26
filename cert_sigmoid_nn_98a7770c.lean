import Mathlib

namespace SigmoidNNRuleCert_98a7770c

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-139/4)*X + (-5421/16)*X^2 + (59319/64)*X^3
    Block R1 residual = -178641/16 | disc(P) = 623001600. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-139 : ℚ) / 4) - 4 * (3 * ((59319 : ℚ) / 64) + 2) = ((-178641 : ℚ) / 16)) ∧ (((-5421 : ℚ) / 16) ^ 2 * ((-139 : ℚ) / 4) ^ 2 - 4 * ((59319 : ℚ) / 64) * ((-139 : ℚ) / 4) ^ 3 - 4 * ((-5421 : ℚ) / 16) ^ 3 * (1 : ℚ) - 27 * ((59319 : ℚ) / 64) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((59319 : ℚ) / 64) * ((-5421 : ℚ) / 16) * ((-139 : ℚ) / 4) * (1 : ℚ) = ((24960 : ℚ) ^ 2)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_98a7770c
#print axioms SigmoidNNRuleCert_98a7770c.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_98a7770c.cert_sigmoid_nn_block_R2_universal
