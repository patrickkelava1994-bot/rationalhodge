import Mathlib

namespace SigmoidNNRuleCert_16150d61

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-448/27)*X + (-1933754/7375)*X^2 + (27690215/7017)*X^3
    Block R1 residual = -2992096316/63153 | disc(P) = 6702608455856469561499275455899/129586292502734162109375. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-448 : ℚ) / 27) - 4 * (3 * ((27690215 : ℚ) / 7017) + 2) = ((-2992096316 : ℚ) / 63153)) ∧ (((-1933754 : ℚ) / 7375) ^ 2 * ((-448 : ℚ) / 27) ^ 2 - 4 * ((27690215 : ℚ) / 7017) * ((-448 : ℚ) / 27) ^ 3 - 4 * ((-1933754 : ℚ) / 7375) ^ 3 * (1 : ℚ) - 27 * ((27690215 : ℚ) / 7017) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((27690215 : ℚ) / 7017) * ((-1933754 : ℚ) / 7375) * ((-448 : ℚ) / 27) * (1 : ℚ) = ((6702608455856469561499275455899 : ℚ) / 129586292502734162109375)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_16150d61
#print axioms SigmoidNNRuleCert_16150d61.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_16150d61.cert_sigmoid_nn_block_R2_universal
