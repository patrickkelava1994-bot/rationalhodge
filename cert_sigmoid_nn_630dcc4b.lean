import Mathlib

namespace SigmoidNNRuleCert_630dcc4b

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-832/49)*X + (-1706686/6413)*X^2 + (31487815/8178)*X^3
    Block R1 residual = -3087474182/66787 | disc(P) = 58183389445541336458389026884867/691743230164709767821084. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-832 : ℚ) / 49) - 4 * (3 * ((31487815 : ℚ) / 8178) + 2) = ((-3087474182 : ℚ) / 66787)) ∧ (((-1706686 : ℚ) / 6413) ^ 2 * ((-832 : ℚ) / 49) ^ 2 - 4 * ((31487815 : ℚ) / 8178) * ((-832 : ℚ) / 49) ^ 3 - 4 * ((-1706686 : ℚ) / 6413) ^ 3 * (1 : ℚ) - 27 * ((31487815 : ℚ) / 8178) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((31487815 : ℚ) / 8178) * ((-1706686 : ℚ) / 6413) * ((-832 : ℚ) / 49) * (1 : ℚ) = ((58183389445541336458389026884867 : ℚ) / 691743230164709767821084)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_630dcc4b
#print axioms SigmoidNNRuleCert_630dcc4b.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_630dcc4b.cert_sigmoid_nn_block_R2_universal
