import Mathlib

/-!
# Two-Tate word operators: the finite-dimensional sl2 core of H2

This module constructs the lowering and raising operators on the Boolean-word
part of a two-Tate decomposition.  A word records, in each selected slot,
`false = e` or `true = t`.

The residual Hodge multiplicity is an inert coefficient fibre: all operators
leave it unchanged.  Thus the identities proved here are stable under taking
any finite direct sum of such fibres (in particular, under multiplicities
`u (m-i)` in the OMA decomposition).

What this module does prove:
* the standard coordinate pairing makes `downAt r` adjoint to `upAt r`;
* the total operators are adjoint;
* `[U,D] = U D - D U` is the diagonal weight `#t - #e`;
* `U` raises weight by two, giving the `(-2,0]` support cutoff used in H2.

It does not identify the geometric Hodge decomposition, the algebraic
subspace, or the correspondence pairing. Those are separate inputs needed
to instantiate the full OMA H2 statement.
-/

set_option autoImplicit false

namespace CycleHesse.TwoTateWordOperators

variable {m : ℕ}

/-- The basis labels for the two distinguished Tate directions. -/
abbrev Word (m : ℕ) := Fin m → Bool

/-- Flip a single selected Tate slot. -/
def flipAt (r : Fin m) (w : Word m) : Word m :=
  Function.update w r (!(w r))

theorem flipAt_involutive (r : Fin m) : Function.Involutive (flipAt r) := by
  intro w
  funext j
  by_cases hj : j = r
  · subst j
    simp [flipAt]
  · simp [flipAt, Function.update_of_ne hj]

/-- The permutation which interchanges `e` and `t` in one slot. -/
def flipAtEquiv (r : Fin m) : Word m ≃ Word m where
  toFun := flipAt r
  invFun := flipAt r
  left_inv := flipAt_involutive r
  right_inv := flipAt_involutive r

/-- The standard positive-definite coordinate pairing. -/
def pairing (x y : Word m → ℚ) : ℚ :=
  ∑ w : Word m, x w * y w

/-- In a fixed slot, `downAt` replaces an output `e` by the source `t`.
Thus, on basis vectors, it sends `t` to `e`. -/
def downAt (r : Fin m) : Module.End ℚ (Word m → ℚ) where
  toFun x w := if w r = false then x (Function.update w r true) else 0
  map_add' x y := by
    funext w
    by_cases h : w r = false <;> simp [h]
  map_smul' c x := by
    funext w
    by_cases h : w r = false <;> simp [h]

/-- In a fixed slot, `upAt` replaces an output `t` by the source `e`.
Thus, on basis vectors, it sends `e` to `t`. -/
def upAt (r : Fin m) : Module.End ℚ (Word m → ℚ) where
  toFun x w := if w r = true then x (Function.update w r false) else 0
  map_add' x y := by
    funext w
    by_cases h : w r = true <;> simp [h]
  map_smul' c x := by
    funext w
    by_cases h : w r = true <;> simp [h]

/-- The signed weight contributed by one coordinate. -/
def slotWeight (w : Word m) (r : Fin m) : ℤ :=
  if w r = true then 1 else -1

/-- Total weight `#t - #e` of a Boolean word. -/
def wordWeight (w : Word m) : ℤ :=
  ∑ r : Fin m, slotWeight w r

/-- The diagonal operator contributed by one coordinate. -/
def weightAt (r : Fin m) : Module.End ℚ (Word m → ℚ) where
  toFun x w := (slotWeight w r : ℚ) * x w
  map_add' x y := by
    funext w
    simp [mul_add]
  map_smul' c x := by
    funext w
    simp [mul_left_comm, mul_comm, mul_assoc]

/-- Total lowering operator, the sum over all selected Tate slots. -/
noncomputable def downMap : Module.End ℚ (Word m → ℚ) :=
  ∑ r : Fin m, downAt r

/-- Total raising operator, the sum over all selected Tate slots. -/
noncomputable def upMap : Module.End ℚ (Word m → ℚ) :=
  ∑ r : Fin m, upAt r

/-- Total diagonal weight operator. -/
noncomputable def weightMap : Module.End ℚ (Word m → ℚ) :=
  ∑ r : Fin m, weightAt r

@[simp] theorem downMap_apply (x : Word m → ℚ) (w : Word m) :
    downMap x w =
      ∑ r : Fin m, if w r = false then x (Function.update w r true) else 0 := by
  simp [downMap, downAt]

@[simp] theorem upMap_apply (x : Word m → ℚ) (w : Word m) :
    upMap x w =
      ∑ r : Fin m, if w r = true then x (Function.update w r false) else 0 := by
  simp [upMap, upAt]

/-- The diagonal weight operator is multiplication by `wordWeight`. -/
theorem weightMap_apply (x : Word m → ℚ) (w : Word m) :
    weightMap x w = (wordWeight w : ℚ) * x w := by
  classical
  simp [weightMap, weightAt, wordWeight, slotWeight, ← Finset.sum_mul,
    Int.cast_sum, mul_comm]

/-- A fixed-slot lowering operator is adjoint to the corresponding raising
operator for the standard coordinate pairing. -/
theorem downAt_adjoint (r : Fin m) (x y : Word m → ℚ) :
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
          cases h : w r <;> simp [flipAt, h]
    _ = ∑ w : Word m, (if w r = true then
            x w * y (Function.update w r false) else 0) :=
          Equiv.sum_comp (flipAtEquiv r) _
    _ = ∑ w : Word m, x w *
          (if w r = true then y (Function.update w r false) else 0) := by
          apply Fintype.sum_congr
          intro w
          by_cases h : w r = true <;> simp [h]

/-- The total lowering and raising operators are adjoint. -/
theorem downMap_adjoint (x y : Word m → ℚ) :
    pairing (downMap x) y = pairing x (upMap y) := by
  classical
  rw [pairing, pairing]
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
          simpa [pairing] using (downAt_adjoint r x y)
    _ = ∑ w : Word m, x w *
          (∑ r : Fin m, if w r = true then y (Function.update w r false) else 0) := by
          rw [Finset.sum_comm]
          apply Fintype.sum_congr
          intro w
          rw [← Finset.mul_sum]

/-- In distinct slots, raising and lowering commute. -/
theorem upAt_downAt_commute (r s : Fin m) (hrs : r ≠ s) :
    upAt r * downAt s = downAt s * upAt r := by
  ext x w
  change upAt r (downAt s x) w = downAt s (upAt r x) w
  cases hr : w r <;> cases hs : w s <;>
    simp [upAt, downAt, hr, hs, Function.update_comm hrs,
      Function.update_of_ne hrs, Function.update_of_ne hrs.symm]

/-- In one slot, the commutator is the signed diagonal weight. -/
theorem slot_commutator (r : Fin m) :
    upAt r * downAt r - downAt r * upAt r = weightAt r := by
  ext x w
  change upAt r (downAt r x) w - downAt r (upAt r x) w =
    (slotWeight w r : ℚ) * x w
  cases h : w r <;> simp [upAt, downAt, slotWeight, weightAt, h]

/-- A ring-level identity: pairwise commuting off-diagonal terms cancel,
so the commutator of two sums is the sum of the diagonal commutators. -/
theorem sum_commutator {R : Type*} [Ring R] {ι : Type*} [Fintype ι]
    (A B : ι → R)
    (hcross : ∀ i j, i ≠ j → B i * A j = A j * B i) :
    (∑ i, B i) * (∑ i, A i) - (∑ i, A i) * (∑ i, B i) =
      ∑ i, (B i * A i - A i * B i) := by
  classical
  have hleft :
      (∑ i, B i) * (∑ i, A i) = ∑ i, ∑ j, B i * A j := by
    simp [Finset.sum_mul, Finset.mul_sum]
  have hright :
      (∑ i, A i) * (∑ i, B i) = ∑ i, ∑ j, A i * B j := by
    simp [Finset.sum_mul, Finset.mul_sum]
  have hswap :
      (∑ i, ∑ j, A i * B j) = ∑ i, ∑ j, A j * B i := by
    simpa only [Finset.sum_comm]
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
          rw [Finset.sum_eq_single i]
          · simp
          · intro j hj hji
            simp [hcross i j (Ne.symm hji)]
          · simp

/-- The total operators satisfy `[U,D] = weight`. -/
theorem total_commutator :
    upMap * downMap - downMap * upMap = weightMap := by
  classical
  calc
    upMap * downMap - downMap * upMap =
        ∑ r : Fin m, (upAt r * downAt r - downAt r * upAt r) := by
          exact sum_commutator downAt upAt (fun r s hrs => upAt_downAt_commute r s hrs)
    _ = weightMap := by
          simp [weightMap, slot_commutator]

/-- Replacing one `t` by `e` lowers the word weight by exactly two. -/
theorem wordWeight_update_true_false (w : Word m) (r : Fin m)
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
    · simp [Function.update_of_ne hj]
  calc
    (∑ j : Fin m,
        (if (Function.update w r false) j = true then (1 : ℤ) else -1)) =
      ∑ j : Fin m,
        ((if w j = true then 1 else -1) + if j = r then -2 else 0) := by
          apply Fintype.sum_congr
          intro j
          exact hterm j
    _ = wordWeight w - 2 := by
          simp [wordWeight, Finset.sum_add_distrib]

/-- Raising moves weight up by two. Therefore a vector supported in weights
`≤ -2` is killed at every output coordinate of positive weight. This is the
cutoff lemma used in the OMA `CentralSlots.middle_cost` argument. -/
theorem raising_cutoff (x : Word m → ℚ)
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

#print axioms downAt_adjoint
#print axioms downMap_adjoint
#print axioms total_commutator
#print axioms raising_cutoff


section FiberedDirectSum

variable {Base : Type*} [Fintype Base] (len : Base → ℕ)

/-- A direct sum of Boolean-word fibres. The base label can record a chosen
subset of slots and an arbitrary residual Hodge-basis vector. -/
abbrev FiberedWordIndex := Σ b : Base, Word (len b)

/-- The direct-sum coordinate pairing. -/
def fiberPairing (x y : FiberedWordIndex len → ℚ) : ℚ :=
  ∑ z : FiberedWordIndex len, x z * y z

/-- The standard coordinate pairing is perfect: it identifies the finite
coordinate space with its rational dual. This is an auxiliary coordinate
identification, not the geometric Poincare pairing used in the OMA H2
annihilation condition. -/
noncomputable def coordinateDualEquiv :
    (FiberedWordIndex len → ℚ) ≃ₗ[ℚ]
      Module.Dual ℚ (FiberedWordIndex len → ℚ) := by
  classical
  exact (Pi.basisFun ℚ (FiberedWordIndex len)).toDualEquiv

/-- Evaluating the perfect pairing equivalence is exactly the coordinate dot
product used by the adjointness calculations below. -/
theorem coordinateDualEquiv_apply (x y : FiberedWordIndex len → ℚ) :
    coordinateDualEquiv len x y = fiberPairing len x y := by
  classical
  let b := Pi.basisFun ℚ (FiberedWordIndex len)
  change (b.toDualEquiv x) y = ∑ z, x z * y z
  conv_lhs => rw [← b.sum_repr y]
  calc
    (b.toDualEquiv x) (∑ z, b.repr y z • b z) =
        ∑ z, b.repr y z * (b.toDualEquiv x) (b z) := by
          simp [map_sum, map_smul, smul_eq_mul]
    _ = ∑ z, x z * y z := by
          apply Fintype.sum_congr
          intro z
          simp [Module.Basis.toDualEquiv_apply,
            Module.Basis.toDual_apply_left, Pi.basisFun_repr, mul_comm]

/-- Lower in the Boolean word while leaving the base/residual label fixed. -/
noncomputable def fiberDownMap :
    Module.End ℚ (FiberedWordIndex len → ℚ) where
  toFun x z := downMap (fun w => x ⟨z.1, w⟩) z.2
  map_add' x y := by
    funext z
    simp
  map_smul' c x := by
    funext z
    simp

/-- Raise in the Boolean word while leaving the base/residual label fixed. -/
noncomputable def fiberUpMap :
    Module.End ℚ (FiberedWordIndex len → ℚ) where
  toFun x z := upMap (fun w => x ⟨z.1, w⟩) z.2
  map_add' x y := by
    funext z
    simp
  map_smul' c x := by
    funext z
    simp

/-- Diagonal total-weight operator on the full direct sum. -/
noncomputable def fiberWeightMap :
    Module.End ℚ (FiberedWordIndex len → ℚ) where
  toFun x z := (wordWeight z.2 : ℚ) * x z
  map_add' x y := by
    funext z
    simp [mul_add]
  map_smul' c x := by
    funext z
    simp [mul_left_comm, mul_comm, mul_assoc]

@[simp] theorem fiberWeightMap_apply (x : FiberedWordIndex len → ℚ)
    (z : FiberedWordIndex len) :
    fiberWeightMap len x z = (wordWeight z.2 : ℚ) * x z := rfl

@[simp] theorem fiberDownMap_apply (x : FiberedWordIndex len → ℚ)
    (z : FiberedWordIndex len) :
    fiberDownMap len x z = downMap (fun w => x ⟨z.1, w⟩) z.2 := rfl

@[simp] theorem fiberUpMap_apply (x : FiberedWordIndex len → ℚ)
    (z : FiberedWordIndex len) :
    fiberUpMap len x z = upMap (fun w => x ⟨z.1, w⟩) z.2 := rfl

/-- Adjointness survives arbitrary finite direct sums of word fibres. -/
theorem fiberDownMap_adjoint (x y : FiberedWordIndex len → ℚ) :
    fiberPairing len (fiberDownMap len x) y =
      fiberPairing len x (fiberUpMap len y) := by
  classical
  simp only [fiberPairing, Fintype.sum_sigma, fiberDownMap_apply, fiberUpMap_apply]
  apply Fintype.sum_congr
  intro b
  simpa [pairing] using
    (downMap_adjoint (fun w => x ⟨b, w⟩) (fun w => y ⟨b, w⟩))

/-- Adjointness in the literal `∑ D x i * y i` form used by OMA H2. -/
theorem fiberDownMap_adjoint_sum (x y : FiberedWordIndex len → ℚ) :
    (∑ z : FiberedWordIndex len, fiberDownMap len x z * y z) =
      ∑ z : FiberedWordIndex len, x z * fiberUpMap len y z := by
  simpa [fiberPairing] using fiberDownMap_adjoint len x y

/-- The commutator identity also survives arbitrary finite direct sums. -/
theorem fiberTotal_commutator :
    fiberUpMap len * fiberDownMap len - fiberDownMap len * fiberUpMap len =
      fiberWeightMap len := by
  classical
  ext x z
  change upMap (fun w => fiberDownMap len x ⟨z.1, w⟩) z.2 -
      downMap (fun w => fiberUpMap len x ⟨z.1, w⟩) z.2 =
        (wordWeight z.2 : ℚ) * x z
  have hdown :
      (fun w : Word (len z.1) => fiberDownMap len x ⟨z.1, w⟩) =
        downMap (fun w => x ⟨z.1, w⟩) := by
    funext w
    rfl
  have hup :
      (fun w : Word (len z.1) => fiberUpMap len x ⟨z.1, w⟩) =
        upMap (fun w => x ⟨z.1, w⟩) := by
    funext w
    rfl
  rw [hdown, hup]
  have h := congrArg
    (fun T : Module.End ℚ (Word (len z.1) → ℚ) =>
      T (fun w => x ⟨z.1, w⟩) z.2)
    (total_commutator (m := len z.1))
  simpa [weightMap_apply] using h

/-- Pointwise form of the H2 commutator clause. -/
theorem fiberCommutator_apply (x : FiberedWordIndex len → ℚ)
    (z : FiberedWordIndex len) :
    fiberUpMap len (fiberDownMap len x) z =
      fiberDownMap len (fiberUpMap len x) z +
        (wordWeight z.2 : ℚ) * x z := by
  have h := congrArg (fun T : Module.End ℚ (FiberedWordIndex len → ℚ) => T x z)
    (fiberTotal_commutator (len := len))
  have hsub :
      fiberUpMap len (fiberDownMap len x) z -
        fiberDownMap len (fiberUpMap len x) z =
          (wordWeight z.2 : ℚ) * x z := by
    simpa [LinearMap.sub_apply, fiberWeightMap_apply] using h
  linarith

/-- The raising cutoff is fibrewise and therefore holds on the whole direct
sum, including arbitrary residual multiplicities. -/
theorem fiberRaisingCutoff (x : FiberedWordIndex len → ℚ)
    (hx : ∀ z, -2 < wordWeight z.2 → x z = 0) :
    ∀ z, 0 < wordWeight z.2 → fiberUpMap len x z = 0 := by
  intro z hz
  rw [fiberUpMap_apply]
  exact raising_cutoff (fun w => x ⟨z.1, w⟩)
    (fun w hw => hx ⟨z.1, w⟩ hw) z.2 hz

end FiberedDirectSum

section OMAIndex

/-- Positions carrying the positive (`t`) Tate label. -/
def positivePositions {m : ℕ} (w : Word m) : Finset (Fin m) :=
  Finset.univ.filter (fun r => w r = true)

/-- The number of positive positions is at most the word length. -/
lemma positivePositions_card_le {m : ℕ} (w : Word m) :
    (positivePositions w).card ≤ m := by
  unfold positivePositions
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- The word weight is `2 * (# positive positions) - m`. -/
theorem wordWeight_eq_count {m : ℕ} (w : Word m) :
    wordWeight w = 2 * (positivePositions w).card - (m : ℤ) := by
  classical
  have hpos :
      (∑ r : Fin m, if w r = true then (1 : ℤ) else 0) =
        (positivePositions w).card := by
    simp [positivePositions, Finset.sum_boole]
  have htrue :
      (∑ r : Fin m, if w r = true then (2 : ℤ) else 0) =
        2 * (positivePositions w).card := by
    calc
      (∑ r : Fin m, if w r = true then (2 : ℤ) else 0) =
          ∑ r : Fin m, 2 * (if w r = true then (1 : ℤ) else 0) := by
            apply Fintype.sum_congr
            intro r
            cases h : w r <;> simp [h]
      _ = 2 * (∑ r : Fin m, if w r = true then (1 : ℤ) else 0) := by
            rw [Finset.mul_sum]
      _ = 2 * (positivePositions w).card := by rw [hpos]
  unfold wordWeight slotWeight
  calc
    (∑ r : Fin m, if w r = true then (1 : ℤ) else -1) =
        ∑ r : Fin m, ((if w r = true then (2 : ℤ) else 0) - 1) := by
          apply Fintype.sum_congr
          intro r
          cases h : w r <;> simp [h]
    _ = (∑ r : Fin m, if w r = true then (2 : ℤ) else 0) -
          ∑ r : Fin m, (1 : ℤ) := by
          rw [Finset.sum_sub_distrib]
    _ = 2 * (positivePositions w).card - (m : ℤ) := by
          rw [htrue]
          simp

/-- The central-weight condition `-2 < weight ≤ 0` is equivalent to having
exactly `floor(m/2)` positive positions. -/
theorem wordWeight_central_iff {m : ℕ} (w : Word m) :
    (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0 ↔
      (positivePositions w).card = m / 2 := by
  rw [wordWeight_eq_count]
  have hcard := positivePositions_card_le w
  omega

/-- Words whose weights are `-1` or `0`. -/
abbrev CentralWord (m : ℕ) :=
  {w : Word m // (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0}

/-- Subsets of cardinality `floor(m/2)`. -/
abbrev CentralFinset (m : ℕ) :=
  {s : Finset (Fin m) // s.card = m / 2}

/-- A Boolean word is equivalent to its set of positive positions. -/
def boolWordFinsetEquiv (m : ℕ) : Word m ≃ Finset (Fin m) where
  toFun := positivePositions
  invFun := fun s j => decide (j ∈ s)
  left_inv := by
    intro w
    funext j
    cases h : w j <;> simp [positivePositions, h]
  right_inv := by
    intro s
    ext j
    simp [positivePositions]

/-- Central words correspond exactly to subsets of size `floor(m/2)`. -/
def centralWordEquivFinset (m : ℕ) : CentralWord m ≃ CentralFinset m where
  toFun w := ⟨positivePositions w.1, (wordWeight_central_iff w.1).mp w.2⟩
  invFun s := ⟨(boolWordFinsetEquiv m).symm s.1,
    (wordWeight_central_iff _).mpr (by simpa using s.2)⟩
  left_inv := by
    intro w
    apply Subtype.ext
    exact (boolWordFinsetEquiv m).left_inv w.1
  right_inv := by
    intro s
    apply Subtype.ext
    exact (boolWordFinsetEquiv m).right_inv s.1

/-- Exact central binomial count for the Boolean-word fibre. -/
theorem centralWord_card (m : ℕ) :
    Fintype.card (CentralWord m) = Nat.choose m (m / 2) := by
  classical
  calc
    Fintype.card (CentralWord m) = Fintype.card (CentralFinset m) :=
      Fintype.card_congr (centralWordEquivFinset m)
    _ = Nat.choose m (m / 2) := by
      simpa [CentralFinset] using
        (Fintype.card_finset_len (α := Fin m) (k := m / 2))

/-- The base fibre records the selected-position count, the selected subset,
and one basis vector from the residual Hodge space of dimension `u (m-i)`. -/
abbrev TateFiberBase (m : ℕ) (u : ℕ → ℕ) :=
  Σ i : Fin (m + 1), Fin (Nat.choose m i.1) × Fin (u (m - i.1))

/-- The complete two-Tate index, including all residual multiplicities. -/
abbrev TateWordIndex (m : ℕ) (u : ℕ → ℕ) :=
  FiberedWordIndex (fun b : TateFiberBase m u => b.1.1)

/-- Exact dimension of the full two-Tate word index. This matches the
recurrence used by the OMA H2 hypothesis. -/
theorem tateWordIndex_card (m : ℕ) (u : ℕ → ℕ) :
    Fintype.card (TateWordIndex m u) =
      ∑ i : Fin (m + 1),
        Nat.choose m i.1 * 2 ^ i.1 * u (m - i.1) := by
  classical
  simp [TateWordIndex, FiberedWordIndex, TateFiberBase,
    Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun,
    Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- The central-weight part of the full two-Tate index. -/
abbrev CentralTateWordIndex (m : ℕ) (u : ℕ → ℕ) :=
  Σ b : TateFiberBase m u, CentralWord (b.1.1)

/-- Re-expressing the central-weight subtype as a sigma of central fibres. -/
def centralTateWordIndexEquiv (m : ℕ) (u : ℕ → ℕ) :
    {z : TateWordIndex m u //
      (-2 : ℤ) < wordWeight z.2 ∧ wordWeight z.2 ≤ 0} ≃
        CentralTateWordIndex m u where
  toFun z := ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
  invFun z := ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  left_inv := by
    rintro ⟨⟨b, w⟩, hw⟩
    rfl
  right_inv := by
    rintro ⟨b, ⟨w, hw⟩⟩
    rfl

/-- The central-weight subspace has exactly the central-binomial dimension
appearing in the OMA H2 target. -/
theorem centralTateWordIndex_card (m : ℕ) (u : ℕ → ℕ) :
    Fintype.card {z : TateWordIndex m u //
      (-2 : ℤ) < wordWeight z.2 ∧ wordWeight z.2 ≤ 0} =
      ∑ i : Fin (m + 1),
        Nat.choose m i.1 * Nat.choose i.1 (i.1 / 2) * u (m - i.1) := by
  classical
  calc
    Fintype.card {z : TateWordIndex m u //
        (-2 : ℤ) < wordWeight z.2 ∧ wordWeight z.2 ≤ 0} =
        Fintype.card (CentralTateWordIndex m u) :=
          Fintype.card_congr (centralTateWordIndexEquiv m u)
    _ = ∑ i : Fin (m + 1),
          Nat.choose m i.1 * Nat.choose i.1 (i.1 / 2) * u (m - i.1) := by
          simp [CentralTateWordIndex, TateFiberBase, Fintype.card_sigma,
            Fintype.card_prod, centralWord_card,
            Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- The `m = 0` convention in the OMA recurrence is recovered when the
residual zero-fold Hodge space has its distinguished unit basis vector. -/
theorem tateWordIndex_card_zero (u : ℕ → ℕ) (hu0 : u 0 = 1) :
    Fintype.card (TateWordIndex 0 u) = 1 := by
  rw [tateWordIndex_card]
  simp [hu0]

/-- Weight function on the complete OMA index. -/
def tateWeight (m : ℕ) (u : ℕ → ℕ) (z : TateWordIndex m u) : ℤ :=
  wordWeight z.2

/-- Lowering operator `D` on the complete OMA two-Tate index. -/
noncomputable def tateD (m : ℕ) (u : ℕ → ℕ) :
    Module.End ℚ (TateWordIndex m u → ℚ) :=
  fiberDownMap (fun b : TateFiberBase m u => b.1.1)

/-- Raising operator `U` on the complete OMA two-Tate index. -/
noncomputable def tateU (m : ℕ) (u : ℕ → ℕ) :
    Module.End ℚ (TateWordIndex m u → ℚ) :=
  fiberUpMap (fun b : TateFiberBase m u => b.1.1)

/-- Auxiliary coordinate identification of the complete OMA index with its
dual. The geometric Poincare pairing required for the annihilator condition
must still be supplied separately. -/
noncomputable def tateCoordinateDualEquiv (m : ℕ) (u : ℕ) :
    (TateWordIndex m u → ℚ) ≃ₗ[ℚ]
      Module.Dual ℚ (TateWordIndex m u → ℚ) :=
  coordinateDualEquiv (fun b : TateFiberBase m u => b.1.1)

/-- OMA H2's adjointness equation for the complete two-Tate index. -/
theorem tateD_adjoint (m : ℕ) (u : ℕ → ℕ)
    (x y : TateWordIndex m u → ℚ) :
    (∑ z : TateWordIndex m u, tateD m u x z * y z) =
      ∑ z : TateWordIndex m u, x z * tateU m u y z := by
  simpa [tateD, tateU] using
    (fiberDownMap_adjoint_sum
      (fun b : TateFiberBase m u => b.1.1) x y)

/-- The auxiliary coordinate duality evaluates the same dot product as the
adjointness identity. This is not the missing geometric annihilation lemma. -/
theorem tateCoordinatePairing_adjoint (m : ℕ) (u : ℕ → ℕ)
    (x y : TateWordIndex m u → ℚ) :
    tateCoordinateDualEquiv m u (tateD m u x) y =
      tateCoordinateDualEquiv m u x (tateU m u y) := by
  unfold tateCoordinateDualEquiv tateD tateU
  rw [coordinateDualEquiv_apply, coordinateDualEquiv_apply]
  exact fiberDownMap_adjoint
    (fun b : TateFiberBase m u => b.1.1) x y

/-- Pointwise commutator clause in the exact OMA H2 orientation. -/
theorem tateCommutator_apply (m : ℕ) (u : ℕ → ℕ)
    (x : TateWordIndex m u → ℚ) (z : TateWordIndex m u) :
    tateU m u (tateD m u x) z =
      tateD m u (tateU m u x) z + (tateWeight m u z : ℚ) * x z := by
  simpa [tateD, tateU, tateWeight] using
    (fiberCommutator_apply
      (fun b : TateFiberBase m u => b.1.1) x z)

/-- Pointwise raising cutoff in the OMA index: a vector supported in weights
`≤ -2` is killed by `U` at every positive-weight coordinate. -/
theorem tateRaisingCutoff (m : ℕ) (u : ℕ → ℕ)
    (x : TateWordIndex m u → ℚ)
    (hx : ∀ z, -2 < tateWeight m u z → x z = 0) :
    ∀ z, 0 < tateWeight m u z → tateU m u x z = 0 := by
  simpa [tateU, tateWeight] using
    (fiberRaisingCutoff
      (fun b : TateFiberBase m u => b.1.1) x hx)

end OMAIndex

#print axioms coordinateDualEquiv
#print axioms coordinateDualEquiv_apply
#print axioms fiberDownMap_adjoint
#print axioms fiberDownMap_adjoint_sum
#print axioms fiberTotal_commutator
#print axioms fiberCommutator_apply
#print axioms fiberRaisingCutoff
#print axioms tateWordIndex_card
#print axioms centralTateWordIndex_card
#print axioms tateD_adjoint
#print axioms tateCoordinatePairing_adjoint
#print axioms tateCommutator_apply
#print axioms tateRaisingCutoff

end CycleHesse.TwoTateWordOperators
