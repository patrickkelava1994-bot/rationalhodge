import Mathlib

namespace SigmoidNNRuleCert_33653d59

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-4288/25)*X + (60784273/9888)*X^2 + (-289662795/6292)*X^3
    Block R1 residual = 21717650001/39325 | disc(P) = 130488956142830650238576390964643/1868843131902489600000. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-4288 : ℚ) / 25) - 4 * (3 * ((-289662795 : ℚ) / 6292) + 2) = ((21717650001 : ℚ) / 39325)) ∧ (((60784273 : ℚ) / 9888) ^ 2 * ((-4288 : ℚ) / 25) ^ 2 - 4 * ((-289662795 : ℚ) / 6292) * ((-4288 : ℚ) / 25) ^ 3 - 4 * ((60784273 : ℚ) / 9888) ^ 3 * (1 : ℚ) - 27 * ((-289662795 : ℚ) / 6292) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((-289662795 : ℚ) / 6292) * ((60784273 : ℚ) / 9888) * ((-4288 : ℚ) / 25) * (1 : ℚ) = ((130488956142830650238576390964643 : ℚ) / 1868843131902489600000)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_33653d59
#print axioms SigmoidNNRuleCert_33653d59.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_33653d59.cert_sigmoid_nn_block_R2_universal
