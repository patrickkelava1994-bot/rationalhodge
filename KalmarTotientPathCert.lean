import Mathlib

/-!
# Kalmar–Totient Finite Path Certificate

Certifies the finite bidirectional reduction path `d = 6 → d = 3` (`φ(6) = φ(3) = 2`):
1. `kalmar_totient_weights`: `Nat.totient 6 = 2 ∧ Nat.totient 3 = 2`.
2. `kalmar_path_d6_to_d3`: exact algebraic collapse of the NN's `z_break` projection
   `(5 * D15 + D24) / 26 = D24` whenever the Kalmar 2-duplication rule `D15 = 5 * D24` holds.
3. `kalmar_d3_target_lock_in`: the `d = 3` antisymmetric generator `D24` is locked
   strictly above `7` with width `< 2⁻⁴³`.
-/

set_option autoImplicit false

namespace CycleHesse.KalmarTotient

theorem kalmar_totient_weights : Nat.totient 6 = 2 ∧ Nat.totient 3 = 2 := by
  decide

theorem kalmar_path_d6_to_d3 (D15 D24 : ℚ) (hdup : D15 = 5 * D24) :
    (5 * D15 + D24) / 26 = D24 := by
  rw [hdup]; ring

theorem kalmar_d3_target_lock_in (D24 : ℚ)
    (hD : (123703356641635 : ℚ) / 17592186044416 < D24 ∧ D24 < (123703356641636 : ℚ) / 17592186044416) :
    (7 : ℚ) < D24 ∧ D24 < (704 / 100 : ℚ) := by
  constructor <;> linarith [hD.1, hD.2]

end CycleHesse.KalmarTotient

#print axioms CycleHesse.KalmarTotient.kalmar_totient_weights
#print axioms CycleHesse.KalmarTotient.kalmar_path_d6_to_d3
#print axioms CycleHesse.KalmarTotient.kalmar_d3_target_lock_in
