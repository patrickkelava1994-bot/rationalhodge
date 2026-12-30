import Mathlib

namespace SigmoidNNRuleCert_ad037f52

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-337/3)*X + (48865/27)*X^2 + (-27207619/6506)*X^3
    Block R1 residual = 488562809/9759 | disc(P) = 7281580288839302135807/833142732588. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-337 : ℚ) / 3) - 4 * (3 * ((-27207619 : ℚ) / 6506) + 2) = ((488562809 : ℚ) / 9759)) ∧ (((48865 : ℚ) / 27) ^ 2 * ((-337 : ℚ) / 3) ^ 2 - 4 * ((-27207619 : ℚ) / 6506) * ((-337 : ℚ) / 3) ^ 3 - 4 * ((48865 : ℚ) / 27) ^ 3 * (1 : ℚ) - 27 * ((-27207619 : ℚ) / 6506) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((-27207619 : ℚ) / 6506) * ((48865 : ℚ) / 27) * ((-337 : ℚ) / 3) * (1 : ℚ) = ((7281580288839302135807 : ℚ) / 833142732588)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_ad037f52
#print axioms SigmoidNNRuleCert_ad037f52.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_ad037f52.cert_sigmoid_nn_block_R2_universal
