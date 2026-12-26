import Mathlib

namespace SigmoidNNRuleCert_0310fecf

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-592/25)*X + (-2179439/6848)*X^2 + (17855848/7355)*X^3
    Block R1 residual = -1072515912/36775 | disc(P) = 6580896402512374720655118387043/13572087143234560000000. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-592 : ℚ) / 25) - 4 * (3 * ((17855848 : ℚ) / 7355) + 2) = ((-1072515912 : ℚ) / 36775)) ∧ (((-2179439 : ℚ) / 6848) ^ 2 * ((-592 : ℚ) / 25) ^ 2 - 4 * ((17855848 : ℚ) / 7355) * ((-592 : ℚ) / 25) ^ 3 - 4 * ((-2179439 : ℚ) / 6848) ^ 3 * (1 : ℚ) - 27 * ((17855848 : ℚ) / 7355) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((17855848 : ℚ) / 7355) * ((-2179439 : ℚ) / 6848) * ((-592 : ℚ) / 25) * (1 : ℚ) = ((6580896402512374720655118387043 : ℚ) / 13572087143234560000000)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_0310fecf
#print axioms SigmoidNNRuleCert_0310fecf.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_0310fecf.cert_sigmoid_nn_block_R2_universal
