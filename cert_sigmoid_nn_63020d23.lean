import Mathlib

namespace SigmoidNNRuleCert_63020d23

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-403/25)*X + (-2478332/9633)*X^2 + (34234369/8421)*X^3
    Block R1 residual = -3425129521/70175 | disc(P) = 1175750689839366193969798277081/110049869563733876765625. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-403 : ℚ) / 25) - 4 * (3 * ((34234369 : ℚ) / 8421) + 2) = ((-3425129521 : ℚ) / 70175)) ∧ (((-2478332 : ℚ) / 9633) ^ 2 * ((-403 : ℚ) / 25) ^ 2 - 4 * ((34234369 : ℚ) / 8421) * ((-403 : ℚ) / 25) ^ 3 - 4 * ((-2478332 : ℚ) / 9633) ^ 3 * (1 : ℚ) - 27 * ((34234369 : ℚ) / 8421) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((34234369 : ℚ) / 8421) * ((-2478332 : ℚ) / 9633) * ((-403 : ℚ) / 25) * (1 : ℚ) = ((1175750689839366193969798277081 : ℚ) / 110049869563733876765625)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_63020d23
#print axioms SigmoidNNRuleCert_63020d23.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_63020d23.cert_sigmoid_nn_block_R2_universal
