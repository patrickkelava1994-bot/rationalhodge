import Mathlib

namespace SigmoidNNRuleCert_495094a0

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-436/27)*X + (-2081962/8083)*X^2 + (20652134/5089)*X^3
    Block R1 residual = -6694609444/137403 | disc(P) = 3546531608945814310007321240372/269199302704702224107841. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-436 : ℚ) / 27) - 4 * (3 * ((20652134 : ℚ) / 5089) + 2) = ((-6694609444 : ℚ) / 137403)) ∧ (((-2081962 : ℚ) / 8083) ^ 2 * ((-436 : ℚ) / 27) ^ 2 - 4 * ((20652134 : ℚ) / 5089) * ((-436 : ℚ) / 27) ^ 3 - 4 * ((-2081962 : ℚ) / 8083) ^ 3 * (1 : ℚ) - 27 * ((20652134 : ℚ) / 5089) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((20652134 : ℚ) / 5089) * ((-2081962 : ℚ) / 8083) * ((-436 : ℚ) / 27) * (1 : ℚ) = ((3546531608945814310007321240372 : ℚ) / 269199302704702224107841)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_495094a0
#print axioms SigmoidNNRuleCert_495094a0.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_495094a0.cert_sigmoid_nn_block_R2_universal
