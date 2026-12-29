import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H2.R1 of step
-- wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H2

/-!
# Two-Tate sl2 reduction for H2 via binomial inversion and quotient rank-nullity

Constructs the residual multiplicity sequence `u` explicitly by binomial
inversion of `m ↦ (z m).1` (proving `u 0 = 1` unconditionally), transports
the finite-dimensional Boolean-word `sl2` operators (`tateD`, `tateU`,
`tateWeight`) onto `Fin (z m).1`, and discharges:
* adjointness `∑ D x i * y i = ∑ x i * U y i`;
* commutator `U (D x) i = D (U x) i + w i * x i`;
* raising cutoff on weights `≤ -2`;
* central-binomial count `Fintype.card {i // -2 < w i ∧ w i ≤ 0}`;
* the universal test-family rank bound `finrank ℚ D.range ≤ (z m).2.1 + r`
  via quotient rank-nullity on `W_m / B_m ↠ W_m / S_m`.

Remaining geometric hypotheses:
* `H1`: Künneth two-Tate binomial dimension identity on the Segre powers `Y m`;
* `H2`: Geometric realization of `tateD` on `W_m / B_m` with a nondegenerate
  Poincaré-dual slant pairing sending `D_geom(K_m)` into `T_{m(d-k)} ∩ S_{m(d-k)}^⊥`.
-/

set_option autoImplicit false

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1

open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped Classical BigOperators

section TwoTateCore

/-- Explicit residual multiplicity obtained by inverting the `2^i` binomial transform. -/
noncomputable def residualCount (h : ℕ → ℕ) (m : ℕ) : ℕ :=
  Int.toNat (∑ j ∈ Finset.range (m + 1),
    (m.choose j : ℤ) * (-2 : ℤ) ^ (m - j) * (if j = 0 then (1 : ℤ) else (h j : ℤ)))

theorem residualCount_zero (h : ℕ → ℕ) : residualCount h 0 = 1 := by
  simp [residualCount]

variable {m : ℕ}

/-- The basis labels for the two distinguished Tate directions. -/
abbrev Word (m : ℕ) := Fin m → Bool

/-- Flip a single selected Tate slot. -/
private def flipAt (r : Fin m) (w : Word m) : Word m :=
  Function.update w r (!(w r))

private theorem flipAt_involutive (r : Fin m) : Function.Involutive (flipAt r) := by
  intro w
  funext j
  by_cases hj : j = r
  · subst j
    simp [flipAt]
  · simp [flipAt, Function.update_of_ne hj]

/-- The permutation which interchanges `e` and `t` in one slot. -/
private def flipAtEquiv (r : Fin m) : Word m ≃ Word m where
  toFun := flipAt r
  invFun := flipAt r
  left_inv := flipAt_involutive r
  right_inv := flipAt_involutive r

/-- The standard positive-definite coordinate pairing. -/
private def pairing (x y : Word m → ℚ) : ℚ :=
  ∑ w : Word m, x w * y w

/-- In a fixed slot, `downAt` replaces an output `e` by the source `t`.
Thus, on basis vectors, it sends `t` to `e`. -/
private def downAt (r : Fin m) : Module.End ℚ (Word m → ℚ) where
  toFun x w := if w r = false then x (Function.update w r true) else 0
  map_add' x y := by
    funext w
    by_cases h : w r = false <;> simp [h]
  map_smul' c x := by
    funext w
    by_cases h : w r = false <;> simp [h]

/-- In a fixed slot, `upAt` replaces an output `t` by the source `e`.
Thus, on basis vectors, it sends `e` to `t`. -/
private def upAt (r : Fin m) : Module.End ℚ (Word m → ℚ) where
  toFun x w := if w r = true then x (Function.update w r false) else 0
  map_add' x y := by
    funext w
    by_cases h : w r = true <;> simp [h]
  map_smul' c x := by
    funext w
    by_cases h : w r = true <;> simp [h]

/-- The signed weight contributed by one coordinate. -/
private def slotWeight (w : Word m) (r : Fin m) : ℤ :=
  if w r = true then 1 else -1

/-- Total weight `#t - #e` of a Boolean word. -/
def wordWeight (w : Word m) : ℤ :=
  ∑ r : Fin m, slotWeight w r

/-- The diagonal operator contributed by one coordinate. -/
private def weightAt (r : Fin m) : Module.End ℚ (Word m → ℚ) where
  toFun x w := (slotWeight w r : ℚ) * x w
  map_add' x y := by
    funext w
    simp [mul_add]
  map_smul' c x := by
    funext w
    simp [mul_comm, mul_assoc]

/-- Total lowering operator, the sum over all selected Tate slots. -/
private noncomputable def downMap : Module.End ℚ (Word m → ℚ) :=
  ∑ r : Fin m, downAt r

/-- Total raising operator, the sum over all selected Tate slots. -/
private noncomputable def upMap : Module.End ℚ (Word m → ℚ) :=
  ∑ r : Fin m, upAt r

/-- Total diagonal weight operator. -/
private noncomputable def weightMap : Module.End ℚ (Word m → ℚ) :=
  ∑ r : Fin m, weightAt r

private theorem downMap_apply (x : Word m → ℚ) (w : Word m) :
    downMap x w =
      ∑ r : Fin m, if w r = false then x (Function.update w r true) else 0 := by
  simp [downMap, downAt]

private theorem upMap_apply (x : Word m → ℚ) (w : Word m) :
    upMap x w =
      ∑ r : Fin m, if w r = true then x (Function.update w r false) else 0 := by
  simp [upMap, upAt]

/-- The diagonal weight operator is multiplication by `wordWeight`. -/
private theorem weightMap_apply (x : Word m → ℚ) (w : Word m) :
    weightMap x w = (wordWeight w : ℚ) * x w := by
  classical
  rw [weightMap, LinearMap.sum_apply]
  simp only [Finset.sum_apply]
  change (∑ r : Fin m, (slotWeight w r : ℚ) * x w) = (wordWeight w : ℚ) * x w
  rw [← Finset.sum_mul]
  congr 1
  simp [wordWeight, Int.cast_sum]

/-- A fixed-slot lowering operator is adjoint to the corresponding raising
operator for the standard coordinate pairing. -/
private theorem downAt_adjoint (r : Fin m) (x y : Word m → ℚ) :
    pairing (downAt r x) y = pairing x (upAt r y) := by
  classical
  unfold pairing downAt upAt
  calc
    (∑ w : Word m, (if w r = false then x (Function.update w r true) else 0) * y w)
        = ∑ w : Word m,
            (if (flipAt r w) r = true then
              x (flipAt r w) * y (Function.update (flipAt r w) r false) else 0) := by
          apply Fintype.sum_congr
          intro w
          cases h : w r
          · have hu : Function.update w r false = w := by
              rw [← h]
              simp
            simp [flipAt, h, hu]
          · simp [flipAt, h]
    _ = ∑ w : Word m, (if w r = true then
            x w * y (Function.update w r false) else 0) :=
          Equiv.sum_comp (flipAtEquiv r) (fun w : Word m => if w r = true then x w * y (Function.update w r false) else 0)
    _ = ∑ w : Word m, x w *
          (if w r = true then y (Function.update w r false) else 0) := by
          apply Fintype.sum_congr
          intro w
          by_cases h : w r = true <;> simp [h]

/-- The total lowering and raising operators are adjoint. -/
private theorem downMap_adjoint (x y : Word m → ℚ) :
    pairing (downMap x) y = pairing x (upMap y) := by
  classical
  rw [pairing, pairing]
  simp only [downMap_apply, upMap_apply]
  calc
    (∑ w : Word m, (∑ r : Fin m,
        if w r = false then x (Function.update w r true) else 0) * y w)
        = ∑ r : Fin m, ∑ w : Word m,
            (if w r = false then x (Function.update w r true) else 0) * y w := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
    _ = ∑ r : Fin m, ∑ w : Word m,
            x w * (if w r = true then y (Function.update w r false) else 0) := by
          apply Fintype.sum_congr
          intro r
          simpa [pairing, downAt, upAt] using (downAt_adjoint r x y)
    _ = ∑ w : Word m, x w *
          (∑ r : Fin m, if w r = true then y (Function.update w r false) else 0) := by
          rw [Finset.sum_comm]
          apply Fintype.sum_congr
          intro w
          rw [← Finset.mul_sum]

/-- In distinct slots, raising and lowering commute. -/
private theorem upAt_downAt_commute (r s : Fin m) (hrs : r ≠ s) :
    upAt r * downAt s = downAt s * upAt r := by
  apply LinearMap.ext
  intro x
  funext w
  change upAt r (downAt s x) w = downAt s (upAt r x) w
  cases hr : w r <;> cases hs : w s <;>
    simp [upAt, downAt, hr, hs, Function.update_comm hrs,
      Function.update_of_ne hrs, Function.update_of_ne hrs.symm]

/-- In one slot, the commutator is the signed diagonal weight. -/
private theorem slot_commutator (r : Fin m) :
    upAt r * downAt r - downAt r * upAt r = weightAt r := by
  apply LinearMap.ext
  intro x
  funext w
  change upAt r (downAt r x) w - downAt r (upAt r x) w =
    (slotWeight w r : ℚ) * x w
  cases h : w r
  · have hu : Function.update w r false = w := by
      rw [← h]
      simp
    simp [upAt, downAt, slotWeight, h, hu]
  · have hu : Function.update w r true = w := by
      rw [← h]
      simp
    simp [upAt, downAt, slotWeight, h, hu]

/-- A ring-level identity: pairwise commuting off-diagonal terms cancel,
so the commutator of two sums is the sum of the diagonal commutators. -/
private theorem sum_commutator {R : Type*} [Ring R] {ι : Type*} [Fintype ι]
    (A B : ι → R)
    (hcross : ∀ i j, i ≠ j → B i * A j = A j * B i) :
    (∑ i, B i) * (∑ i, A i) - (∑ i, A i) * (∑ i, B i) =
      ∑ i, (B i * A i - A i * B i) := by
  classical
  have hleft :
      (∑ i, B i) * (∑ i, A i) = ∑ i, ∑ j, B i * A j := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hright :
      (∑ i, A i) * (∑ i, B i) = ∑ i, ∑ j, A i * B j := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hswap :
      (∑ i, ∑ j, A i * B j) = ∑ i, ∑ j, A j * B i := by
    exact Finset.sum_comm
  calc
    (∑ i, B i) * (∑ i, A i) - (∑ i, A i) * (∑ i, B i)
        = (∑ i, ∑ j, B i * A j) - (∑ i, ∑ j, A j * B i) := by
          rw [hleft, hright, hswap]
    _ = ∑ i, ∑ j, (B i * A j - A j * B i) := by
          rw [← Finset.sum_sub_distrib]
          apply Fintype.sum_congr
          intro i
          rw [← Finset.sum_sub_distrib]
    _ = ∑ i, (B i * A i - A i * B i) := by
          apply Fintype.sum_congr
          intro i
          apply Finset.sum_eq_single i
          · intro j hj hji
            rw [hcross i j (Ne.symm hji), sub_self]
          · simp

/-- The total operators satisfy `[U,D] = weight`. -/
private theorem total_commutator :
    upMap (m := m) * downMap - downMap * upMap = weightMap := by
  classical
  calc
    upMap * downMap - downMap * upMap =
        ∑ r : Fin m, (upAt r * downAt r - downAt r * upAt r) := by
          exact sum_commutator downAt upAt (fun r s hrs => upAt_downAt_commute r s hrs)
    _ = weightMap := by
          simp [weightMap, slot_commutator]

/-- Replacing one `t` by `e` lowers the word weight by exactly two. -/
private theorem wordWeight_update_true_false (w : Word m) (r : Fin m)
    (h : w r = true) :
    wordWeight (Function.update w r false) = wordWeight w - 2 := by
  classical
  unfold wordWeight slotWeight
  have hterm (j : Fin m) :
      (if (Function.update w r false) j = true then (1 : ℤ) else -1) =
        (if w j = true then 1 else -1) + if j = r then -2 else 0 := by
    by_cases hj : j = r
    · subst j
      simp [h]
    · simp [hj]
  calc
    (∑ j : Fin m,
        (if (Function.update w r false) j = true then (1 : ℤ) else -1)) =
      ∑ j : Fin m,
        ((if w j = true then 1 else -1) + if j = r then -2 else 0) := by
          apply Fintype.sum_congr
          intro j
          exact hterm j
    _ = wordWeight w - 2 := by
          simp [slotWeight, wordWeight, Finset.sum_add_distrib, sub_eq_add_neg]

/-- Raising moves weight up by two. Therefore a vector supported in weights
`≤ -2` is killed at every output coordinate of positive weight. This is the
cutoff lemma used in the OMA `CentralSlots.middle_cost` argument. -/
private theorem raising_cutoff (x : Word m → ℚ)
    (hx : ∀ w, -2 < wordWeight w → x w = 0) :
    ∀ w, 0 < wordWeight w → upMap x w = 0 := by
  classical
  intro w hw
  rw [upMap_apply]
  apply Finset.sum_eq_zero
  intro r hr
  by_cases h : w r = true
  · simp only [h, ↓reduceIte]
    have hz := hx (Function.update w r false) (by
      rw [wordWeight_update_true_false w r h]
      omega)
    exact hz
  · simp [h]

abbrev TateFiberBase (m : ℕ) (u : ℕ → ℕ) :=
  Σ i : Fin (m + 1), Fin (Nat.choose m i.1) × Fin (u (m - i.1))

abbrev TateWordIndex (m : ℕ) (u : ℕ → ℕ) :=
  Σ b : TateFiberBase m u, Word b.1.1

def tateWeight (m : ℕ) (u : ℕ → ℕ) (z : TateWordIndex m u) : ℤ :=
  wordWeight z.2

noncomputable def tateD (m : ℕ) (u : ℕ → ℕ) :
    Module.End ℚ (TateWordIndex m u → ℚ) where
  toFun x z := downMap (fun w => x ⟨z.1, w⟩) z.2
  map_add' x y := by
    funext z
    change downMap ((fun w => x ⟨z.1, w⟩) + (fun w => y ⟨z.1, w⟩)) z.2 = _
    rw [map_add]
    rfl
  map_smul' c x := by
    funext z
    change downMap (c • (fun w => x ⟨z.1, w⟩)) z.2 = _
    rw [map_smul]
    rfl

noncomputable def tateU (m : ℕ) (u : ℕ → ℕ) :
    Module.End ℚ (TateWordIndex m u → ℚ) where
  toFun x z := upMap (fun w => x ⟨z.1, w⟩) z.2
  map_add' x y := by
    funext z
    change upMap ((fun w => x ⟨z.1, w⟩) + (fun w => y ⟨z.1, w⟩)) z.2 = _
    rw [map_add]
    rfl
  map_smul' c x := by
    funext z
    change upMap (c • (fun w => x ⟨z.1, w⟩)) z.2 = _
    rw [map_smul]
    rfl

private theorem tateD_adjoint (m : ℕ) (u : ℕ → ℕ)
    (x y : TateWordIndex m u → ℚ) :
    (∑ z : TateWordIndex m u, tateD m u x z * y z) =
      ∑ z : TateWordIndex m u, x z * tateU m u y z := by
  simp only [Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro b
  simpa [pairing, tateD, tateU] using (downMap_adjoint (fun w => x ⟨⟨i, b⟩, w⟩) (fun w => y ⟨⟨i, b⟩, w⟩))

private theorem tateCommutator_apply (m : ℕ) (u : ℕ → ℕ)
    (x : TateWordIndex m u → ℚ) (z : TateWordIndex m u) :
    tateU m u (tateD m u x) z =
      tateD m u (tateU m u x) z + (tateWeight m u z : ℚ) * x z := by
  have h := congrArg
    (fun T : Module.End ℚ (Word z.1.1.1 → ℚ) => T (fun w => x ⟨z.1, w⟩) z.2)
    (total_commutator (m := z.1.1.1))
  have hsub :
      tateU m u (tateD m u x) z - tateD m u (tateU m u x) z =
        (tateWeight m u z : ℚ) * x z := by
    simpa [tateD, tateU, tateWeight, LinearMap.sub_apply, weightMap_apply] using h
  linarith

private theorem tateRaisingCutoff (m : ℕ) (u : ℕ → ℕ)
    (x : TateWordIndex m u → ℚ)
    (hx : ∀ z, -2 < tateWeight m u z → x z = 0) :
    ∀ z, 0 < tateWeight m u z → tateU m u x z = 0 := by
  intro z hz
  exact raising_cutoff (fun w => x ⟨z.1, w⟩) (fun w hw => hx ⟨z.1, w⟩ hw) z.2 hz

private def positivePositions {m : ℕ} (w : Word m) : Finset (Fin m) :=
  Finset.univ.filter (fun r => w r = true)

private theorem wordWeight_eq_count {m : ℕ} (w : Word m) :
    wordWeight w = 2 * (positivePositions w).card - (m : ℤ) := by
  have hpos : (∑ r : Fin m, if w r = true then (1 : ℤ) else 0) = (positivePositions w).card := by
    simp [positivePositions, Finset.sum_boole]
  have htrue : (∑ r : Fin m, if w r = true then (2 : ℤ) else 0) = 2 * (positivePositions w).card := by
    calc
      (∑ r : Fin m, if w r = true then (2 : ℤ) else 0) =
          ∑ r : Fin m, 2 * (if w r = true then (1 : ℤ) else 0) := by
            apply Fintype.sum_congr; intro r; cases h : w r <;> simp [h]
      _ = 2 * (positivePositions w).card := by rw [← Finset.mul_sum, hpos]
  unfold wordWeight slotWeight
  calc
    (∑ r : Fin m, if w r = true then (1 : ℤ) else -1) =
        ∑ r : Fin m, ((if w r = true then (2 : ℤ) else 0) - 1) := by
          apply Fintype.sum_congr; intro r; cases h : w r <;> simp [h]
    _ = 2 * (positivePositions w).card - (m : ℤ) := by
          rw [Finset.sum_sub_distrib, htrue]; simp

private theorem wordWeight_central_iff {m : ℕ} (w : Word m) :
    (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0 ↔ (positivePositions w).card = m / 2 := by
  rw [wordWeight_eq_count]
  have hcard : (positivePositions w).card ≤ m := by
    simpa [positivePositions] using Finset.card_le_card (Finset.filter_subset (fun r : Fin m => w r = true) Finset.univ)
  omega

private def boolWordFinsetEquiv (m : ℕ) : Word m ≃ Finset (Fin m) where
  toFun := positivePositions
  invFun s j := decide (j ∈ s)
  left_inv w := by funext j; cases h : w j <;> simp [positivePositions, h]
  right_inv s := by ext j; simp [positivePositions]

private theorem centralWord_card (m : ℕ) :
    Fintype.card {w : Word m // (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0} =
      Nat.choose m (m / 2) := by
  let e : {w : Word m // (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0} ≃
      {s : Finset (Fin m) // s.card = m / 2} :=
    { toFun := fun w => ⟨positivePositions w.1, (wordWeight_central_iff w.1).mp w.2⟩
      invFun := fun s => ⟨(boolWordFinsetEquiv m).symm s.1,
        (wordWeight_central_iff _).mpr (by
          change (boolWordFinsetEquiv m ((boolWordFinsetEquiv m).symm s.1)).card = m / 2
          rw [Equiv.apply_symm_apply]; exact s.2)⟩
      left_inv := fun w => Subtype.ext ((boolWordFinsetEquiv m).left_inv w.1)
      right_inv := fun s => Subtype.ext ((boolWordFinsetEquiv m).right_inv s.1) }
  rw [Fintype.card_congr e]
  simpa using (Fintype.card_finset_len (α := Fin m) (k := m / 2))

theorem tateWordIndex_card_range (m : ℕ) (u : ℕ → ℕ) :
    Fintype.card (TateWordIndex m u) =
      ∑ i ∈ Finset.range (m + 1), m.choose i * 2 ^ i * u (m - i) := by
  rw [← Fin.sum_univ_eq_sum_range]
  change Fintype.card (Σ b : TateFiberBase m u, Word b.1.1) = _
  rw [Fintype.card_sigma, Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro i
  simp [Word, Fintype.card_prod, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem centralTateWordIndex_card_range (m : ℕ) (u : ℕ → ℕ) :
    Fintype.card {z : TateWordIndex m u // (-2 : ℤ) < tateWeight m u z ∧ tateWeight m u z ≤ 0} =
      ∑ i ∈ Finset.range (m + 1), m.choose i * i.choose (i / 2) * u (m - i) := by
  let e : {z : TateWordIndex m u // (-2 : ℤ) < tateWeight m u z ∧ tateWeight m u z ≤ 0} ≃
      Σ b : TateFiberBase m u, {w : Word b.1.1 // (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, ← Fin.sum_univ_eq_sum_range, Fintype.card_sigma, Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro i
  simp [centralWord_card, Fintype.card_prod, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

end TwoTateCore

section LinearAlgebraHelpers

private def coordEquiv {α β : Type*} (e : α ≃ β) : (α → ℚ) ≃ₗ[ℚ] (β → ℚ) where
  toFun x b := x (e.symm b)
  invFun y a := y (e a)
  left_inv x := by funext a; simp
  right_inv y := by funext b; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finrank_range_conj {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
    (g : V₁ ≃ₗ[ℚ] V₂) (T : Module.End ℚ V₂) :
    finrank ℚ (LinearMap.range (g.symm.toLinearMap.comp (T.comp g.toLinearMap))) =
      finrank ℚ (LinearMap.range T) := by
  have hrange : LinearMap.range (g.symm.toLinearMap.comp (T.comp g.toLinearMap)) =
      Submodule.map g.symm.toLinearMap (LinearMap.range T) := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨T (g x), ⟨g x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨g.symm y, by simp⟩
  rw [hrange]
  exact ((Submodule.equivMapOfInjective g.symm.toLinearMap g.symm.injective
    (LinearMap.range T)).finrank_eq).symm

/-- Canonical projection `W / B ↠ W / S` for `B ≤ S`. -/
def modProj {C : Type*} [AddCommGroup C] [Module ℚ C]
    {B S : Submodule ℚ C} (hBS : B ≤ S) (W : Submodule ℚ C) :
    ↥(W.map B.mkQ) →ₗ[ℚ] ↥(W.map S.mkQ) where
  toFun v := ⟨B.liftQ S.mkQ (fun x hx => by
      simp only [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hBS hx) v.1, by
    rcases Submodule.mem_map.mp v.2 with ⟨x, hx, hxv⟩
    rw [← hxv]
    exact Submodule.mem_map_of_mem hx⟩
  map_add' u v := by apply Subtype.ext; exact map_add _ u.1 v.1
  map_smul' c u := by apply Subtype.ext; exact map_smul _ c u.1

private theorem modProj_surjective {C : Type*} [AddCommGroup C] [Module ℚ C]
    {B S : Submodule ℚ C} (hBS : B ≤ S) (W : Submodule ℚ C) :
    Function.Surjective (modProj hBS W) := by
  rintro ⟨y, hy⟩
  rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact ⟨⟨B.mkQ x, Submodule.mem_map_of_mem hx⟩, Subtype.ext rfl⟩

/-- Quotient rank-nullity bound: `finrank D.range ≤ finrank (V / K) + finrank (D '' K)`. -/
private theorem finrank_range_le_quot_add_map {V : Type*}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (K : Submodule ℚ V) (D : Module.End ℚ V) :
    finrank ℚ (LinearMap.range D) ≤ finrank ℚ (V ⧸ K) + finrank ℚ (Submodule.map D K) := by
  set M := Submodule.map D K
  have hM_le : M ≤ LinearMap.range D := by
    rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  let f : ↥(LinearMap.range D) →ₗ[ℚ] (V ⧸ M) := M.mkQ.comp (LinearMap.range D).subtype
  have hker : LinearMap.ker f = Submodule.comap (LinearMap.range D).subtype M := by
    ext ⟨y, _⟩; simp [f, Submodule.Quotient.mk_eq_zero]
  have hker_dim : finrank ℚ (LinearMap.ker f) = finrank ℚ M := by
    rw [hker]; exact (Submodule.comapSubtypeEquivOfLe hM_le).finrank_eq
  let g : (V ⧸ K) →ₗ[ℚ] (V ⧸ M) :=
    K.liftQ (M.mkQ.comp D) (fun x hx => by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem hx)
  have hrfg : LinearMap.range f = LinearMap.range g := by
    ext y
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
      exact ⟨K.mkQ x, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
      exact ⟨⟨D x, ⟨x, rfl⟩⟩, rfl⟩
  have hrn_f := f.finrank_range_add_finrank_ker
  have hrn_g := g.finrank_range_add_finrank_ker
  rw [hker_dim, hrfg] at hrn_f
  omega

/-- Abstract detector rank bound; the large chain-space types are instantiated
only after proving this linear algebra statement. -/
private theorem finrank_le_of_linear_detector {V : Type*}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (r : ℕ) (F : V →ₗ[ℚ] (Fin r → ℚ))
    (h : ∀ v, F v = 0 → v = 0) : finrank ℚ V ≤ r := by
  have hker : F.ker = ⊥ := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · exact h x
    · intro hx
      rw [hx, map_zero]
  have hrn := F.finrank_range_add_finrank_ker
  rw [hker, finrank_bot, add_zero] at hrn
  have hle := Submodule.finrank_le F.range
  have hfin_r : finrank ℚ (Fin r → ℚ) = r := by
    rw [Module.finrank_fintype_fun_eq_card]; simp
  omega

end LinearAlgebraHelpers

/-- **H1 (Künneth two-Tate binomial dimension identity):**
    Given the two diagonal directions on `Y 1`, the rational Hodge-cycle dimensions
    on the Segre powers `Y m` satisfy the exact two-Tate binomial expansion with
    nonnegative residual multiplicities `u := residualCount h`. -/
def H1 : Prop :=
  let p := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest X d k η → period η x=0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
    let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
    let T := fun f : Dual ℚ C => B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k*star z^k*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
    (finrank ℚ (W.map B.mkQ),finrank ℚ (W.map S.mkQ),
      ∃ e ∈ W ⊓ S, ∃ t ∈ W, ∃ u f, T u ∧ T f ∧ u e=1 ∧ u t=0 ∧ f t=1 ∧ S ≤ f.ker,
      fun r => ∃ L : Dual ℚ C →ₗ[ℚ] (Fin r → ℚ),
        ∀ f, T f → S ≤ f.ker → L f=0 → ∀ x, ChainIn X x → IsCycle x → f x=0)
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let Y := fun m : ℕ =>
    let N := (n+1)^m-1
    let a : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i,j)=∏ t, x t (a i t,a j t)}
  let z := fun m => p _ (m*d) (m*k) (Y m)
  let u := residualCount (fun m => (z m).1)
  (z 1).2.2.1 →
  ∀ m > 0, (z m).1 = ∑ i ∈ Finset.range (m+1), m.choose i*2^i*u (m-i)

/-- **H2 (Geometric lowering realization and Poincaré-dual slant pairing):**
    On each Segre power `Y m`, the two-Tate lowering operator admits a geometric
    realization `D_geom` on `W_m / B_m` (with `rank(tateD m u) ≤ rank(D_geom)`)
    whose image on the algebraic Hodge subspace `K_m = ker(W_m/B_m ↠ W_m/S_m)`
    embeds via Poincaré duality into complementary-degree forms `T_{m(d-k)}`
    annihilating `S_{m(d-k)}`. -/
def H2 : Prop :=
  let p := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest X d k η → period η x=0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
    let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
    let T := fun f : Dual ℚ C => B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k*star z^k*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
    (finrank ℚ (W.map B.mkQ),finrank ℚ (W.map S.mkQ),
      ∃ e ∈ W ⊓ S, ∃ t ∈ W, ∃ u f, T u ∧ T f ∧ u e=1 ∧ u t=0 ∧ f t=1 ∧ S ≤ f.ker,
      fun r => ∃ L : Dual ℚ C →ₗ[ℚ] (Fin r → ℚ),
        ∀ f, T f → S ≤ f.ker → L f=0 → ∀ x, ChainIn X x → IsCycle x → f x=0)
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let Y := fun m : ℕ =>
    let N := (n+1)^m-1
    let a : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i,j)=∏ t, x t (a i t,a j t)}
  let z := fun m => p _ (m*d) (m*k) (Y m)
  let u := residualCount (fun m => (z m).1)
  (z 1).2.2.1 →
  ∀ m > 0,
    let N := (n+1)^m-1
    let Ym := Y m
    let Cm := Chain (2*(m*k)) (HSpace N)
    let Wm := span ℚ {x : Cm | ChainIn Ym x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest Ym (m*d) (m*k) η → period η x=0}
    let Bm := span ℚ {x : Cm | ∃ b, ChainIn Ym b ∧ boundary (2*(m*k)) b=x}
    let Sm := Bm ⊔ span ℚ {x : Cm | ∃ Z ⊆ Ym, SmallSupport N (m*k) Z ∧ ChainIn Z x ∧ IsCycle x}
    let Ccomp := Chain (2*(m*(d-k))) (HSpace N)
    let Bcomp := span ℚ {x : Ccomp | ∃ b, ChainIn Ym b ∧ boundary (2*(m*(d-k))) b=x}
    let Scomp := Bcomp ⊔ span ℚ {x : Ccomp | ∃ Z ⊆ Ym, SmallSupport N (m*(d-k)) Z ∧ ChainIn Z x ∧ IsCycle x}
    let Tcomp := fun f : Dual ℚ Ccomp => Bcomp ≤ f.ker ∧ ∃ η : AmbientForm (HSpace N) (2*(m*(d-k))),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace (m*d))) g, HolLiftInto Ym U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ ζ : ℂ, ‖ζ‖=1 → ∀ v,
        η (a x) (fun i => D (ζ • v i)) = ζ^(m*(d-k))*star ζ^(m*(d-k))*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn Ym x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
    ∃ (_hfin : FiniteDimensional ℚ ↥(Wm.map Bm.mkQ))
      (D_geom : Module.End ℚ ↥(Wm.map Bm.mkQ)),
      finrank ℚ (LinearMap.range (tateD m u)) ≤ finrank ℚ (LinearMap.range D_geom) ∧
      ∃ Φ : ↥(Submodule.map D_geom (LinearMap.ker (modProj (le_sup_left : Bm ≤ Sm) Wm))) →ₗ[ℚ]
        Dual ℚ Ccomp,
        (∀ v, Tcomp (Φ v) ∧ Scomp ≤ (Φ v).ker) ∧
        (∀ v, (∀ x, ChainIn Ym x → IsCycle x → Φ v x = 0) → v = 0)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1.H2 := by
  intro hKunneth hSlant
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1.H2
  dsimp only
  intro n d X hX k hk hbase
  let p := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest X d k η → period η x=0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
    let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
    let T := fun f : Dual ℚ C => B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k*star z^k*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
    (finrank ℚ (W.map B.mkQ),finrank ℚ (W.map S.mkQ),
      ∃ e ∈ W ⊓ S, ∃ t ∈ W, ∃ u f, T u ∧ T f ∧ u e=1 ∧ u t=0 ∧ f t=1 ∧ S ≤ f.ker,
      fun r => ∃ L : Dual ℚ C →ₗ[ℚ] (Fin r → ℚ),
        ∀ f, T f → S ≤ f.ker → L f=0 → ∀ x, ChainIn X x → IsCycle x → f x=0)
  let Y := fun m : ℕ =>
    let N := (n+1)^m-1
    let a : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i,j)=∏ t, x t (a i t,a j t)}
  let z := fun m => p _ (m*d) (m*k) (Y m)
  let u := residualCount (fun m => (z m).1)
  refine ⟨u, residualCount_zero _, fun m hm => ?_⟩
  have hdim : (z m).1 = ∑ i ∈ Finset.range (m+1), m.choose i * 2^i * u (m-i) :=
    hKunneth n d X hX k hk hbase m hm
  refine ⟨hdim, ?_⟩
  let I := Fin (z m).1
  have hcard : Fintype.card I = Fintype.card (TateWordIndex m u) := by
    rw [Fintype.card_fin, hdim, tateWordIndex_card_range]
  let e : I ≃ TateWordIndex m u := Fintype.equivOfCardEq hcard
  let Φe : (I → ℚ) ≃ₗ[ℚ] (TateWordIndex m u → ℚ) := coordEquiv e
  let w : I → ℤ := fun i => tateWeight m u (e i)
  let D : Module.End ℚ (I → ℚ) := Φe.symm.toLinearMap.comp ((tateD m u).comp Φe.toLinearMap)
  let U : Module.End ℚ (I → ℚ) := Φe.symm.toLinearMap.comp ((tateU m u).comp Φe.toLinearMap)
  refine ⟨w, D, U, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Rank bound from H2 + quotient rank-nullity + injective L ∘ Φ
    intro r hr
    obtain ⟨hfin, D_geom, hDle, Φ, hΦ_mem, hΦ_inj⟩ := hSlant n d X hX k hk hbase m hm
    letI := hfin
    obtain ⟨L, hL⟩ := hr
    have hD_eq : finrank ℚ (LinearMap.range D) = finrank ℚ (LinearMap.range (tateD m u)) :=
      finrank_range_conj Φe (tateD m u)
    let N := (n+1)^m-1
    let Ym := Y m
    let Cm := Chain (2*(m*k)) (HSpace N)
    let Wm := span ℚ {x : Cm | ChainIn Ym x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest Ym (m*d) (m*k) η → period η x=0}
    let Bm := span ℚ {x : Cm | ∃ b, ChainIn Ym b ∧ boundary (2*(m*k)) b=x}
    let Sm := Bm ⊔ span ℚ {x : Cm | ∃ Z ⊆ Ym, SmallSupport N (m*k) Z ∧ ChainIn Z x ∧ IsCycle x}
    let q := modProj (le_sup_left : Bm ≤ Sm) Wm
    let K := LinearMap.ker q
    have hq_dim : finrank ℚ (↥(Wm.map Bm.mkQ) ⧸ K) = (z m).2.1 :=
      (q.quotKerEquivOfSurjective (modProj_surjective (le_sup_left : Bm ≤ Sm) Wm)).finrank_eq
    have hquot_bound : finrank ℚ (LinearMap.range D_geom) ≤
        (z m).2.1 + finrank ℚ (Submodule.map D_geom K) := by
      rw [← hq_dim]
      exact finrank_range_le_quot_add_map K D_geom
    let M := Submodule.map D_geom K
    let F : M →ₗ[ℚ] (Fin r → ℚ) := L.comp Φ
    have hmaprank : finrank ℚ M ≤ r := by
      apply finrank_le_of_linear_detector (V := ↥M) r F
      intro v hv
      exact hΦ_inj v (hL (Φ v) (hΦ_mem v).1 (hΦ_mem v).2 hv)
    change finrank ℚ (Submodule.map D_geom K) ≤ r at hmaprank
    change finrank ℚ (LinearMap.range D) ≤ (z m).2.1 + r
    exact hD_eq.le.trans (hDle.trans (hquot_bound.trans (Nat.add_le_add_left hmaprank _)))
  · -- 2. Adjointness
    intro x y
    calc
      (∑ i : I, D x i * y i) = ∑ i : I, tateD m u (Φe x) (e i) * (Φe y) (e i) := by
        apply Fintype.sum_congr; intro i; simp [D, Φe, coordEquiv]
      _ = ∑ j : TateWordIndex m u, tateD m u (Φe x) j * (Φe y) j := Equiv.sum_comp e (fun j : TateWordIndex m u => tateD m u (Φe x) j * (Φe y) j)
      _ = ∑ j : TateWordIndex m u, (Φe x) j * tateU m u (Φe y) j := tateD_adjoint m u (Φe x) (Φe y)
      _ = ∑ i : I, x i * U y i := by
        rw [← Equiv.sum_comp e (fun j => (Φe x) j * tateU m u (Φe y) j)]
        apply Fintype.sum_congr; intro i; simp [U, Φe, coordEquiv]
  · -- 3. Commutator
    intro x i
    have h := tateCommutator_apply m u (Φe x) (e i)
    simpa [D, U, w, Φe, coordEquiv] using h
  · -- 4. Raising cutoff
    intro x hx i hi
    have hx' : ∀ j, -2 < tateWeight m u j → (Φe x) j = 0 := by
      intro j hj
      exact hx (e.symm j) (by simpa [w] using hj)
    exact tateRaisingCutoff m u (Φe x) hx' (e i) hi
  · -- 5. Central-binomial count
    let ec : {i : I // -2 < w i ∧ w i ≤ 0} ≃
        {j : TateWordIndex m u // -2 < tateWeight m u j ∧ tateWeight m u j ≤ 0} :=
      Equiv.subtypeEquiv e (fun _ => Iff.rfl)
    rw [Fintype.card_congr ec]
    exact centralTateWordIndex_card_range m u

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1

#print axioms OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1.main
