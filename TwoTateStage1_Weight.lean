import Mathlib

/-!
Stage 1 for `TwoTateWordOperators`.

This file isolates only the Boolean-word weight operator and its evaluation
formula. It deliberately contains no `sorry`, `admit`, `native_decide`, or
custom axioms.
-/

set_option autoImplicit false

namespace CycleHesse.TwoTateStage1Weight

variable {m : ℕ}

/-- Boolean words indexing the two distinguished Tate directions. -/
abbrev Word (m : ℕ) := Fin m → Bool

/-- Signed contribution of one slot: `true` contributes +1, `false` -1. -/
def slotWeight (w : Word m) (r : Fin m) : ℤ :=
  if w r = true then 1 else -1

/-- Total word weight, equal to `#true - #false`. -/
def wordWeight (w : Word m) : ℤ :=
  ∑ r : Fin m, slotWeight w r

/-- The diagonal operator for one slot. -/
def weightAt (r : Fin m) : Module.End ℚ (Word m → ℚ) where
  toFun x w := (slotWeight w r : ℚ) * x w
  map_add' x y := by
    funext w
    simp [mul_add]
  map_smul' c x := by
    funext w
    simp [mul_comm, mul_assoc]

/-- Sum of the single-slot diagonal operators. -/
noncomputable def weightMap : Module.End ℚ (Word m → ℚ) :=
  ∑ r : Fin m, weightAt r

/-- Evaluating the total diagonal operator multiplies by total word weight. -/
theorem weightMap_apply (x : Word m → ℚ) (w : Word m) :
    weightMap x w = (wordWeight w : ℚ) * x w := by
  classical
  unfold weightMap wordWeight
  simp only [LinearMap.sum_apply, weightAt]
  rw [Finset.sum_mul]
  simp only [Int.cast_sum]
  
#print axioms weightMap_apply

end CycleHesse.TwoTateStage1Weight
