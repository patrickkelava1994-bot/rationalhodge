import Mathlib

namespace SigmoidNNRuleCert_a392e73e

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-508/25)*X + (-2876639/9723)*X^2 + (29270482/9483)*X^3
    Block R1 residual = -2929286188/79025 | disc(P) = 45936196199106236538460829105144/143505939069887417296875. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-508 : ℚ) / 25) - 4 * (3 * ((29270482 : ℚ) / 9483) + 2) = ((-2929286188 : ℚ) / 79025)) ∧ (((-2876639 : ℚ) / 9723) ^ 2 * ((-508 : ℚ) / 25) ^ 2 - 4 * ((29270482 : ℚ) / 9483) * ((-508 : ℚ) / 25) ^ 3 - 4 * ((-2876639 : ℚ) / 9723) ^ 3 * (1 : ℚ) - 27 * ((29270482 : ℚ) / 9483) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((29270482 : ℚ) / 9483) * ((-2876639 : ℚ) / 9723) * ((-508 : ℚ) / 25) * (1 : ℚ) = ((45936196199106236538460829105144 : ℚ) / 143505939069887417296875)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_a392e73e
#print axioms SigmoidNNRuleCert_a392e73e.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_a392e73e.cert_sigmoid_nn_block_R2_universal
