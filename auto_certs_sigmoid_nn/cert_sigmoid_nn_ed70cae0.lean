import Mathlib

namespace SigmoidNNRuleCert_ed70cae0

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-1339)*X + (5690750001/10000)*X^2 + (-675537500097/8800)*X^3
    Block R1 residual = 2026609536891/2200 | disc(P) = 631657636666108595257967001/7562500000000. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    ((-1339 : ℚ) - 4 * (3 * ((-675537500097 : ℚ) / 8800) + 2) = ((2026609536891 : ℚ) / 2200)) ∧ (((5690750001 : ℚ) / 10000) ^ 2 * (-1339 : ℚ) ^ 2 - 4 * ((-675537500097 : ℚ) / 8800) * (-1339 : ℚ) ^ 3 - 4 * ((5690750001 : ℚ) / 10000) ^ 3 * (1 : ℚ) - 27 * ((-675537500097 : ℚ) / 8800) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((-675537500097 : ℚ) / 8800) * ((5690750001 : ℚ) / 10000) * (-1339 : ℚ) * (1 : ℚ) = ((631657636666108595257967001 : ℚ) / 7562500000000)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_ed70cae0
#print axioms SigmoidNNRuleCert_ed70cae0.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_ed70cae0.cert_sigmoid_nn_block_R2_universal
