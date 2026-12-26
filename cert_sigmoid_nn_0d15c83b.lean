import Mathlib

namespace SigmoidNNRuleCert_0d15c83b

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-976/49)*X + (-762719/2606)*X^2 + (20155246/6353)*X^3
    Block R1 residual = -11859975552/311297 | disc(P) = 6212491871956471475070298365383/21009184430059285303214. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-976 : ℚ) / 49) - 4 * (3 * ((20155246 : ℚ) / 6353) + 2) = ((-11859975552 : ℚ) / 311297)) ∧ (((-762719 : ℚ) / 2606) ^ 2 * ((-976 : ℚ) / 49) ^ 2 - 4 * ((20155246 : ℚ) / 6353) * ((-976 : ℚ) / 49) ^ 3 - 4 * ((-762719 : ℚ) / 2606) ^ 3 * (1 : ℚ) - 27 * ((20155246 : ℚ) / 6353) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((20155246 : ℚ) / 6353) * ((-762719 : ℚ) / 2606) * ((-976 : ℚ) / 49) * (1 : ℚ) = ((6212491871956471475070298365383 : ℚ) / 21009184430059285303214)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_0d15c83b
#print axioms SigmoidNNRuleCert_0d15c83b.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_0d15c83b.cert_sigmoid_nn_block_R2_universal
