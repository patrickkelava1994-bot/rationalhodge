import Mathlib

namespace SigmoidNNRuleCert_aafab898

/-- Neural Snapped-Sigmoid Reconstructed Rule Certificate:
    P(X) = 1 + (-796/49)*X + (-874559/3382)*X^2 + (18490139/4584)*X^3
    Block R1 residual = -906470627/18718 | disc(P) = 86426696455185507614038446157/3984621060583715270208. -/
theorem cert_sigmoid_nn_block_R1_and_disc :
    (((-796 : ℚ) / 49) - 4 * (3 * ((18490139 : ℚ) / 4584) + 2) = ((-906470627 : ℚ) / 18718)) ∧ (((-874559 : ℚ) / 3382) ^ 2 * ((-796 : ℚ) / 49) ^ 2 - 4 * ((18490139 : ℚ) / 4584) * ((-796 : ℚ) / 49) ^ 3 - 4 * ((-874559 : ℚ) / 3382) ^ 3 * (1 : ℚ) - 27 * ((18490139 : ℚ) / 4584) ^ 2 * (1 : ℚ) ^ 2 + 18 * ((18490139 : ℚ) / 4584) * ((-874559 : ℚ) / 3382) * ((-796 : ℚ) / 49) * (1 : ℚ) = ((86426696455185507614038446157 : ℚ) / 3984621060583715270208)) := by
  exact ⟨by norm_num, by norm_num⟩

/-- Universal Block-R2 equal-discriminant syzygy on the reconstructed carrier quadratic. -/
theorem cert_sigmoid_nn_block_R2_universal (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) ^ 2 - 2 * (A + 2) * (B' + A + 1) + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

end SigmoidNNRuleCert_aafab898
#print axioms SigmoidNNRuleCert_aafab898.cert_sigmoid_nn_block_R1_and_disc
#print axioms SigmoidNNRuleCert_aafab898.cert_sigmoid_nn_block_R2_universal
