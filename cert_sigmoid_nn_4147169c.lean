import Mathlib

namespace SigmoidNNRuleCert_4147169c

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-988)*X + (304304)*X^2 + (-156141590545/5344)*X^3
    Block R1 residual = 468423440979/1336 | disc(P) = 920405604307274031493/28558336. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    ((-988 : ℚ) - 4 * (3 * ((-156141590545 : ℚ) / 5344) + 2) = ((468423440979 : ℚ) / 1336)) ∧ ((304304 : ℚ) ^ 2 * (-988 : ℚ) ^ 2 - 4 * ((-156141590545 : ℚ) / 5344) * (-988 : ℚ) ^ 3 - 4 * (304304 : ℚ) ^ 3 * (1 : ℚ) - 27 * ((-156141590545 : ℚ) / 5344) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((-156141590545 : ℚ) / 5344) * (304304 : ℚ) * (-988 : ℚ) * (1 : ℚ) = ((920405604307274031493 : ℚ) / 28558336)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_4147169c
#print axioms SigmoidNNRuleCert_4147169c.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_4147169c.cert_sigmoid_nn_block_R2_universal
