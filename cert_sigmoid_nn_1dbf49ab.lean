import Mathlib

namespace SigmoidNNRuleCert_1dbf49ab

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-604)*X + (108720)*X^2 + (-42404472003/7271)*X^3
    Block R1 residual = 508849214184/7271 | disc(P) = 352037788218573422349/52867441. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    ((-604 : ℚ) - 4 * (3 * ((-42404472003 : ℚ) / 7271) + 2) = ((508849214184 : ℚ) / 7271)) ∧ ((108720 : ℚ) ^ 2 * (-604 : ℚ) ^ 2 - 4 * ((-42404472003 : ℚ) / 7271) * (-604 : ℚ) ^ 3 - 4 * (108720 : ℚ) ^ 3 * (1 : ℚ) - 27 * ((-42404472003 : ℚ) / 7271) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((-42404472003 : ℚ) / 7271) * (108720 : ℚ) * (-604 : ℚ) * (1 : ℚ) = ((352037788218573422349 : ℚ) / 52867441)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_1dbf49ab
#print axioms SigmoidNNRuleCert_1dbf49ab.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_1dbf49ab.cert_sigmoid_nn_block_R2_universal
