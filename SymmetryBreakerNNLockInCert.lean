import Mathlib

set_option autoImplicit false

namespace CycleHesse.SymmetryBreakerNN

theorem symmetry_breaker_latent_margin
    (x16 x13 x23 x56 : ℚ)
    (h16 : (656514225221589 : ℚ) / 17592186044416 < x16 ∧ x16 < (656514225221590 : ℚ) / 17592186044416)
    (h13 : (177603622859984 : ℚ) / 17592186044416 < x13 ∧ x13 < (177603622859985 : ℚ) / 17592186044416)
    (h23 : (53900266218349 : ℚ) / 17592186044416 < x23 ∧ x23 < (53900266218350 : ℚ) / 17592186044416)
    (h56 : (37997442013414 : ℚ) / 17592186044416 < x56 ∧ x56 < (37997442013415 : ℚ) / 17592186044416) :
    (7 : ℚ) < (5 * (x16 - x56) + (x13 - x23)) / 26 := by
  linarith [h16.1, h13.1, h23.2, h56.2]

theorem nn_amoeba_interior_lock_in
    (r1 r2 : ℚ)
    (hr1 : (1087794 : ℚ) / 1048576 < r1 ∧ r1 < (1087797 : ℚ) / 1048576)
    (hr2 : (1049193 : ℚ) / 1048576 < r2 ∧ r2 < (1049196 : ℚ) / 1048576) :
    (1 : ℚ) / 2 < r1 + r2 + (3 / 25 : ℚ) * (r1 * r2) - 1 ∧
    (1 : ℚ) / 2 < 1 + r2 + (3 / 25 : ℚ) * (r1 * r2) - r1 ∧
    (1 : ℚ) / 2 < 1 + r1 + (3 / 25 : ℚ) * (r1 * r2) - r2 ∧
    (1 : ℚ) / 2 < 1 + r1 + r2 - (3 / 25 : ℚ) * (r1 * r2) := by
  have hprod_lo : ((1087794 : ℚ) / 1048576) * ((1049193 : ℚ) / 1048576) < r1 * r2 := by
    nlinarith [hr1.1, hr2.1]
  have hprod_hi : r1 * r2 < ((1087797 : ℚ) / 1048576) * ((1049196 : ℚ) / 1048576) := by
    nlinarith [hr1.1, hr1.2, hr2.1, hr2.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hr1.1, hr1.2, hr2.1, hr2.2, hprod_lo, hprod_hi]

end CycleHesse.SymmetryBreakerNN

#print axioms CycleHesse.SymmetryBreakerNN.symmetry_breaker_latent_margin
#print axioms CycleHesse.SymmetryBreakerNN.nn_amoeba_interior_lock_in
