import Mathlib

namespace SigmoidNNRuleCert_009fb49c

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-6076/361)*X + (-2459509/9294)*X^2 + (28269566/7273)*X^3
    Block R1 residual = -122528955084/2625553 | disc(P) = 35864095282424365541314281776048149/499455493124824029024268254. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-6076 : ℚ) / 361) - 4 * (3 * ((28269566 : ℚ) / 7273) + 2) = ((-122528955084 : ℚ) / 2625553)) ∧ (((-2459509 : ℚ) / 9294) ^ 2 * ((-6076 : ℚ) / 361) ^ 2 - 4 * ((28269566 : ℚ) / 7273) * ((-6076 : ℚ) / 361) ^ 3 - 4 * ((-2459509 : ℚ) / 9294) ^ 3 * (1 : ℚ) - 27 * ((28269566 : ℚ) / 7273) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((28269566 : ℚ) / 7273) * ((-2459509 : ℚ) / 9294) * ((-6076 : ℚ) / 361) * (1 : ℚ) = ((35864095282424365541314281776048149 : ℚ) / 499455493124824029024268254)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_009fb49c
#print axioms SigmoidNNRuleCert_009fb49c.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_009fb49c.cert_sigmoid_nn_block_R2_universal
