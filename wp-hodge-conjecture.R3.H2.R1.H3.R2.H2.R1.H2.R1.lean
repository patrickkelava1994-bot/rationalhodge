import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H2.R1 of step
-- wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H2

/-!
# Two-Tate sl2 reduction for the Segre lowering operator via binomial inversion

Constructs the residual multiplicity sequence `u` explicitly by binomial
inversion of `m ↦ (z m).1` (proving `u 0 = 1` unconditionally), transports
the finite-dimensional Boolean-word `sl2` operators onto `Fin (z m).1`, and
discharges all algebraic `sl2` and quotient rank-nullity obligations:
* adjointness `∑ D x i * y i = ∑ i, x i * U y i`;
* diagonal weight commutator `U (D x) i = D (U x) i + w i * x i`;
* raising cutoff on weights `≤ -2`;
* central-binomial weight count `Fintype.card {i // -2 < w i ∧ w i ≤ 0}`;
* universal test-family rank bound `finrank ℚ D.range ≤ (z m).2.1 + r`
  via quotient rank-nullity on `W_m / B_m ↠ W_m / S_m`.

Remaining geometric hypotheses:
* `H1`: Künneth two-Tate binomial dimension identity on the Segre powers `Y m`;
* `H2`: Geometric realization `Dg` of the Boolean lowering operator on `W_m / B_m`
  with Poincaré-dual slant pairing sending `Dg(K_m)` into `T_{m(d-k)} ∩ S_{m(d-k)}^⊥`.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1

open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped Classical BigOperators

section TwoTateCore

private noncomputable def residualCount (h : ℕ → ℕ) (m : ℕ) : ℕ :=
  Int.toNat (∑ j ∈ Finset.range (m + 1),
    (m.choose j : ℤ) * (-2 : ℤ) ^ (m - j) * if j = 0 then 1 else (h j : ℤ))

private theorem residualCount_zero (h : ℕ → ℕ) : residualCount h 0 = 1 := by
  simp [residualCount]

private abbrev Word (m : ℕ) := Fin m → Bool

private def flipAt {m : ℕ} (r : Fin m) (w : Word m) : Word m :=
  Function.update w r (!(w r))

private theorem flipAt_involutive {m : ℕ} (r : Fin m) :
    Function.Involutive (flipAt r) := by
  intro w
  funext j
  by_cases hj : j = r
  · subst j; simp [flipAt]
  · simp [flipAt, Function.update_of_ne hj]

private def flipAtEquiv {m : ℕ} (r : Fin m) : Word m ≃ Word m where
  toFun := flipAt r
  invFun := flipAt r
  left_inv := flipAt_involutive r
  right_inv := flipAt_involutive r

private def pairing {m : ℕ} (x y : Word m → ℚ) : ℚ :=
  ∑ w : Word m, x w * y w

private def downAt {m : ℕ} (r : Fin m) : Module.End ℚ (Word m → ℚ) where
  toFun x w := if w r = false then x (Function.update w r true) else 0
  map_add' x y := by funext w; by_cases h : w r = false <;> simp [h]
  map_smul' c x := by funext w; by_cases h : w r = false <;> simp [h]

private def upAt {m : ℕ} (r : Fin m) : Module.End ℚ (Word m → ℚ) where
  toFun x w := if w r = true then x (Function.update w r false) else 0
  map_add' x y := by funext w; by_cases h : w r = true <;> simp [h]
  map_smul' c x := by funext w; by_cases h : w r = true <;> simp [h]

private def slotWeight {m : ℕ} (w : Word m) (r : Fin m) : ℤ :=
  if w r = true then 1 else -1

private def wordWeight {m : ℕ} (w : Word m) : ℤ :=
  ∑ r : Fin m, slotWeight w r

private def weightAt {m : ℕ} (r : Fin m) : Module.End ℚ (Word m → ℚ) where
  toFun x w := (slotWeight w r : ℚ) * x w
  map_add' x y := by funext w; simp [mul_add]
  map_smul' c x := by funext w; simp [mul_comm, mul_assoc]

private noncomputable def downMap {m : ℕ} : Module.End ℚ (Word m → ℚ) :=
  ∑ r : Fin m, downAt r

private noncomputable def upMap {m : ℕ} : Module.End ℚ (Word m → ℚ) :=
  ∑ r : Fin m, upAt r

private noncomputable def weightMap {m : ℕ} : Module.End ℚ (Word m → ℚ) :=
  ∑ r : Fin m, weightAt r

private theorem downMap_apply {m : ℕ} (x : Word m → ℚ) (w : Word m) :
    downMap x w = ∑ r : Fin m, if w r = false then x (Function.update w r true) else 0 := by
  simp [downMap, downAt]

private theorem upMap_apply {m : ℕ} (x : Word m → ℚ) (w : Word m) :
    upMap x w = ∑ r : Fin m, if w r = true then x (Function.update w r false) else 0 := by
  simp [upMap, upAt]

private theorem weightMap_apply {m : ℕ} (x : Word m → ℚ) (w : Word m) :
    weightMap x w = (wordWeight w : ℚ) * x w := by
  rw [weightMap, LinearMap.sum_apply, Finset.sum_apply]
  simp only [weightAt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_mul, wordWeight, Int.cast_sum]

private theorem downAt_adjoint {m : ℕ} (r : Fin m) (x y : Word m → ℚ) :
    pairing (downAt r x) y = pairing x (upAt r y) := by
  unfold pairing downAt upAt
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hstep : ∀ w : Word m,
      (if w r = false then x (Function.update w r true) else 0) * y w =
        if flipAt r w r = true then
          x (flipAt r w) * y (Function.update (flipAt r w) r false)
        else 0 := by
    intro w
    cases h : w r
    · have hupd : Function.update (Function.update w r true) r false = w := by
        rw [Function.update_idem, ← h, Function.update_eq_self]
      simp [flipAt, h, hupd]
    · simp [flipAt, h]
  calc
    (∑ w : Word m, (if w r = false then x (Function.update w r true) else 0) * y w)
        = ∑ w : Word m, (if flipAt r w r = true then
            x (flipAt r w) * y (Function.update (flipAt r w) r false) else 0) :=
          Fintype.sum_congr _ _ hstep
    _ = ∑ w : Word m, (if w r = true then
            x w * y (Function.update w r false) else 0) :=
          Equiv.sum_comp (flipAtEquiv r)
            (fun w => if w r = true then x w * y (Function.update w r false) else 0)
    _ = ∑ w : Word m, x w * (if w r = true then y (Function.update w r false) else 0) := by
          apply Fintype.sum_congr; intro w; by_cases h : w r = true <;> simp [h]

private theorem downMap_adjoint {m : ℕ} (x y : Word m → ℚ) :
    pairing (downMap x) y = pairing x (upMap y) := by
  rw [pairing, pairing]
  simp only [downMap_apply, upMap_apply]
  calc
    (∑ w : Word m, (∑ r : Fin m,
        if w r = false then x (Function.update w r true) else 0) * y w)
        = ∑ r : Fin m, ∑ w : Word m,
            (if w r = false then x (Function.update w r true) else 0) * y w := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    _ = ∑ r : Fin m, ∑ w : Word m,
            x w * (if w r = true then y (Function.update w r false) else 0) := by
          apply Fintype.sum_congr; intro r
          simpa [pairing, downAt, upAt] using (downAt_adjoint r x y)
    _ = ∑ w : Word m, x w *
          (∑ r : Fin m, if w r = true then y (Function.update w r false) else 0) := by
          rw [Finset.sum_comm]; apply Fintype.sum_congr; intro w; rw [← Finset.mul_sum]

private theorem upAt_downAt_commute {m : ℕ} (r s : Fin m) (hrs : r ≠ s) :
    upAt r * downAt s = downAt s * upAt r := by
  apply LinearMap.ext; intro x; funext w
  change upAt r (downAt s x) w = downAt s (upAt r x) w
  cases hr : w r <;> cases hs : w s <;>
    simp [upAt, downAt, hr, hs, Function.update_comm hrs,
      Function.update_of_ne hrs, Function.update_of_ne hrs.symm]

private theorem slot_commutator {m : ℕ} (r : Fin m) :
    upAt r * downAt r - downAt r * upAt r = weightAt r := by
  apply LinearMap.ext; intro x; funext w
  change upAt r (downAt r x) w - downAt r (upAt r x) w = (slotWeight w r : ℚ) * x w
  cases h : w r
  · have hupd : Function.update w r false = w := by rw [← h, Function.update_eq_self]
    simp [upAt, downAt, slotWeight, h, hupd]
  · have hupd : Function.update w r true = w := by rw [← h, Function.update_eq_self]
    simp [upAt, downAt, slotWeight, h, hupd]

private theorem sum_commutator {R : Type*} [Ring R] {ι : Type*} [Fintype ι]
    (A B : ι → R) (hcross : ∀ i j, i ≠ j → B i * A j = A j * B i) :
    (∑ i, B i) * (∑ i, A i) - (∑ i, A i) * (∑ i, B i) = ∑ i, (B i * A i - A i * B i) := by
  have hleft : (∑ i, B i) * (∑ i, A i) = ∑ i, ∑ j, B i * A j := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hright : (∑ i, A i) * (∑ i, B i) = ∑ i, ∑ j, A i * B j := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hswap : (∑ i, ∑ j, A i * B j) = ∑ i, ∑ j, A j * B i := Finset.sum_comm
  calc
    (∑ i, B i) * (∑ i, A i) - (∑ i, A i) * (∑ i, B i)
        = (∑ i, ∑ j, B i * A j) - (∑ i, ∑ j, A j * B i) := by rw [hleft, hright, hswap]
    _ = ∑ i, ∑ j, (B i * A j - A j * B i) := by
          rw [← Finset.sum_sub_distrib]; apply Fintype.sum_congr; intro i
          rw [← Finset.sum_sub_distrib]
    _ = ∑ i, (B i * A i - A i * B i) := by
          apply Fintype.sum_congr; intro i
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
          intro j _ hji
          rw [hcross i j (Ne.symm hji), sub_self]

private theorem total_commutator {m : ℕ} :
    upMap (m := m) * downMap - downMap * upMap = weightMap := by
  calc
    upMap * downMap - downMap * upMap =
        ∑ r : Fin m, (upAt r * downAt r - downAt r * upAt r) :=
          sum_commutator downAt upAt (fun r s hrs => upAt_downAt_commute r s hrs)
    _ = weightMap := by simp [weightMap, slot_commutator]

private theorem wordWeight_update_true_false {m : ℕ} (w : Word m) (r : Fin m)
    (h : w r = true) :
    wordWeight (Function.update w r false) = wordWeight w - 2 := by
  unfold wordWeight slotWeight
  have hterm (j : Fin m) :
      (if (Function.update w r false) j = true then (1 : ℤ) else -1) =
        (if w j = true then 1 else -1) + if j = r then -2 else 0 := by
    by_cases hj : j = r
    · subst j; simp [h]
    · simp [hj]
  calc
    (∑ j : Fin m, (if (Function.update w r false) j = true then (1 : ℤ) else -1)) =
        ∑ j : Fin m, ((if w j = true then 1 else -1) + if j = r then -2 else 0) :=
          Fintype.sum_congr _ _ hterm
    _ = (∑ j : Fin m, if w j = true then (1 : ℤ) else -1) - 2 := by
          rw [Finset.sum_add_distrib]
          simp [sub_eq_add_neg]

private theorem raising_cutoff {m : ℕ} (x : Word m → ℚ)
    (hx : ∀ w, -2 < wordWeight w → x w = 0) :
    ∀ w, 0 < wordWeight w → upMap x w = 0 := by
  intro w hw
  rw [upMap_apply]
  apply Finset.sum_eq_zero
  intro r _
  by_cases h : w r = true
  · simp only [h, ↓reduceIte]
    exact hx (Function.update w r false) (by rw [wordWeight_update_true_false w r h]; omega)
  · simp [h]

private abbrev TateFiberBase (m : ℕ) (u : ℕ → ℕ) :=
  Σ i : Fin (m + 1), Fin (Nat.choose m i.1) × Fin (u (m - i.1))

private abbrev TateWordIndex (m : ℕ) (u : ℕ → ℕ) :=
  Σ b : TateFiberBase m u, Word b.1.1

private def tateWeight (m : ℕ) (u : ℕ → ℕ) (z : TateWordIndex m u) : ℤ :=
  wordWeight z.2

private noncomputable def tateD (m : ℕ) (u : ℕ → ℕ) :
    Module.End ℚ (TateWordIndex m u → ℚ) where
  toFun x z := downMap (fun w => x ⟨z.1, w⟩) z.2
  map_add' x y := by
    funext z
    exact congrArg (fun f : Word z.1.1.1 → ℚ => f z.2)
      (map_add (downMap (m := z.1.1.1)) (fun w => x ⟨z.1, w⟩) (fun w => y ⟨z.1, w⟩))
  map_smul' c x := by
    funext z
    exact congrArg (fun f : Word z.1.1.1 → ℚ => f z.2)
      (map_smul (downMap (m := z.1.1.1)) c (fun w => x ⟨z.1, w⟩))

private noncomputable def tateU (m : ℕ) (u : ℕ → ℕ) :
    Module.End ℚ (TateWordIndex m u → ℚ) where
  toFun x z := upMap (fun w => x ⟨z.1, w⟩) z.2
  map_add' x y := by
    funext z
    exact congrArg (fun f : Word z.1.1.1 → ℚ => f z.2)
      (map_add (upMap (m := z.1.1.1)) (fun w => x ⟨z.1, w⟩) (fun w => y ⟨z.1, w⟩))
  map_smul' c x := by
    funext z
    exact congrArg (fun f : Word z.1.1.1 → ℚ => f z.2)
      (map_smul (upMap (m := z.1.1.1)) c (fun w => x ⟨z.1, w⟩))

private theorem tateD_adjoint (m : ℕ) (u : ℕ → ℕ)
    (x y : TateWordIndex m u → ℚ) :
    (∑ z : TateWordIndex m u, tateD m u x z * y z) =
      ∑ z : TateWordIndex m u, x z * tateU m u y z := by
  conv_lhs => rw [Fintype.sum_sigma]
  conv_rhs => rw [Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro b
  simpa [pairing, tateD, tateU] using (downMap_adjoint (fun w => x ⟨b, w⟩) (fun w => y ⟨b, w⟩))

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
            apply Fintype.sum_congr; intro r; cases w r <;> simp
      _ = 2 * (positivePositions w).card := by rw [← Finset.mul_sum, hpos]
  unfold wordWeight slotWeight
  calc
    (∑ r : Fin m, if w r = true then (1 : ℤ) else -1) =
        ∑ r : Fin m, ((if w r = true then (2 : ℤ) else 0) - 1) := by
          apply Fintype.sum_congr; intro r; cases w r <;> simp
    _ = 2 * (positivePositions w).card - (m : ℤ) := by
          rw [Finset.sum_sub_distrib, htrue]; simp

private theorem wordWeight_central_iff {m : ℕ} (w : Word m) :
    (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0 ↔ (positivePositions w).card = m / 2 := by
  rw [wordWeight_eq_count]
  have hcard : (positivePositions w).card ≤ m := by
    calc
      (positivePositions w).card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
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
          rw [show positivePositions ((boolWordFinsetEquiv m).symm s.1) = s.1 from
            (boolWordFinsetEquiv m).right_inv s.1]
          exact s.2)⟩
      left_inv := fun w => Subtype.ext ((boolWordFinsetEquiv m).left_inv w.1)
      right_inv := fun s => Subtype.ext ((boolWordFinsetEquiv m).right_inv s.1) }
  rw [Fintype.card_congr e]
  simp

private theorem tateWordIndex_card_range (m : ℕ) (u : ℕ → ℕ) :
    Fintype.card (TateWordIndex m u) =
      ∑ i ∈ Finset.range (m + 1), m.choose i * 2 ^ i * u (m - i) := by
  have hcard : Fintype.card (TateWordIndex m u) =
      ∑ b : TateFiberBase m u, 2 ^ b.1.1 := by
    simp [TateWordIndex, Fintype.card_sigma, Fintype.card_bool, Fintype.card_fin]
  calc
    Fintype.card (TateWordIndex m u) = ∑ b : TateFiberBase m u, 2 ^ b.1.1 := hcard
    _ = ∑ i : Fin (m + 1), ∑ _ : Fin (Nat.choose m i.1) × Fin (u (m - i.1)), 2 ^ i.1 := by
        rw [Fintype.sum_sigma]
    _ = ∑ i : Fin (m + 1), Nat.choose m i.1 * 2 ^ i.1 * u (m - i.1) := by
        apply Fintype.sum_congr; intro i
        rw [Finset.sum_const]
        simp [Fintype.card_prod, Nat.mul_assoc, Nat.mul_comm]
    _ = ∑ i ∈ Finset.range (m + 1), m.choose i * 2 ^ i * u (m - i) := by
        let f : ℕ → ℕ := fun j => m.choose j * 2 ^ j * u (m - j)
        change (∑ i : Fin (m + 1), f i) = ∑ i ∈ Finset.range (m + 1), f i
        rw [Fin.sum_univ_eq_sum_range]

private theorem centralTateWordIndex_card_range (m : ℕ) (u : ℕ → ℕ) :
    Fintype.card {z : TateWordIndex m u // (-2 : ℤ) < tateWeight m u z ∧ tateWeight m u z ≤ 0} =
      ∑ i ∈ Finset.range (m + 1), m.choose i * i.choose (i / 2) * u (m - i) := by
  let e : {z : TateWordIndex m u // (-2 : ℤ) < tateWeight m u z ∧ tateWeight m u z ≤ 0} ≃
      Σ b : TateFiberBase m u, {w : Word b.1.1 // (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  calc
    Fintype.card {z : TateWordIndex m u // (-2 : ℤ) < tateWeight m u z ∧ tateWeight m u z ≤ 0} =
        Fintype.card (Σ b : TateFiberBase m u,
          {w : Word b.1.1 // (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0}) :=
      Fintype.card_congr e
    _ = ∑ b : TateFiberBase m u,
          Fintype.card {w : Word b.1.1 // (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0} := by
      rw [Fintype.card_sigma]
    _ = ∑ b : TateFiberBase m u, Nat.choose b.1.1 (b.1.1 / 2) := by
      apply Fintype.sum_congr; intro b; exact centralWord_card b.1.1
    _ = ∑ i : Fin (m + 1), ∑ _ : Fin (Nat.choose m i.1) × Fin (u (m - i.1)),
          Nat.choose i.1 (i.1 / 2) := by
      rw [Fintype.sum_sigma]
    _ = ∑ i : Fin (m + 1), Nat.choose m i.1 * Nat.choose i.1 (i.1 / 2) * u (m - i.1) := by
      apply Fintype.sum_congr; intro i
      rw [Finset.sum_const]
      simp [Fintype.card_prod, Nat.mul_assoc, Nat.mul_comm]
    _ = ∑ i ∈ Finset.range (m + 1), m.choose i * i.choose (i / 2) * u (m - i) := by
      let f : ℕ → ℕ := fun j => m.choose j * j.choose (j / 2) * u (m - j)
      change (∑ i : Fin (m + 1), f i) = ∑ i ∈ Finset.range (m + 1), f i
      rw [Fin.sum_univ_eq_sum_range]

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

private def modProj {C : Type*} [AddCommGroup C] [Module ℚ C]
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

private theorem comap_eq_ker_modProj {C : Type*} [AddCommGroup C] [Module ℚ C]
    {B S : Submodule ℚ C} (hBS : B ≤ S) (W : Submodule ℚ C) :
    Submodule.comap (W.map B.mkQ).subtype (S.map B.mkQ) = LinearMap.ker (modProj hBS W) := by
  ext ⟨y, hy⟩
  rcases Submodule.mem_map.mp hy with ⟨x, _, rfl⟩
  simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map,
    LinearMap.mem_ker, modProj, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff,
    ZeroMemClass.coe_zero, Submodule.liftQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨s, hsS, hsx⟩
    have hdiff : s - x ∈ B := (Submodule.Quotient.eq B).mp hsx
    have hsub : s - (s - x) ∈ S := S.sub_mem hsS (hBS hdiff)
    simpa using hsub
  · intro hxS
    exact ⟨x, hxS, rfl⟩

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

private theorem finrank_le_of_inj_map {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (f : V → W) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℚ) x, f (c • x) = c • f x)
    (hker : ∀ x, f x = 0 → x = 0) :
    finrank ℚ V ≤ finrank ℚ W := by
  let g : V →ₗ[ℚ] W := ⟨⟨f, hadd⟩, hsmul⟩
  have hgker : LinearMap.ker g = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact hker v hv
  have hrn := g.finrank_range_add_finrank_ker
  rw [hgker, finrank_bot, add_zero] at hrn
  have hle : finrank ℚ (LinearMap.range g) ≤ finrank ℚ W := Submodule.finrank_le _
  omega

private theorem rank_bound_abstract
    {V Q U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup Q] [Module ℚ Q]
    [AddCommGroup U] [Module ℚ U]
    {r : ℕ}
    (q : V →ₗ[ℚ] Q) (hq : Function.Surjective q)
    (K : Submodule ℚ V) (hK : K = LinearMap.ker q)
    (D_geom : Module.End ℚ V)
    (Φ : ↥(Submodule.map D_geom K) →ₗ[ℚ] U)
    (L : U →ₗ[ℚ] (Fin r → ℚ))
    (hker : ∀ v, L (Φ v) = 0 → v = 0) :
    finrank ℚ (LinearMap.range D_geom) ≤ finrank ℚ Q + r := by
  have hq_dim : finrank ℚ (V ⧸ K) = finrank ℚ Q := by
    rw [hK]; exact (q.quotKerEquivOfSurjective hq).finrank_eq
  have hquot : finrank ℚ (LinearMap.range D_geom) ≤
      finrank ℚ Q + finrank ℚ ↥(Submodule.map D_geom K) := by
    rw [← hq_dim]
    exact finrank_range_le_quot_add_map K D_geom
  have hle : finrank ℚ ↥(Submodule.map D_geom K) ≤ finrank ℚ (Fin r → ℚ) :=
    finrank_le_of_inj_map (fun v => L (Φ v))
      (fun x y => by rw [map_add, map_add])
      (fun c x => by rw [map_smul, map_smul])
      hker
  have hfin_r : finrank ℚ (Fin r → ℚ) = r := Module.finrank_fin_fun ℚ
  omega

end LinearAlgebraHelpers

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
      ∃ e ∈ W ⊓ S, ∃ t ∈ W, ∃ u f, T u ∧ T f ∧ u e=1 ∧ u t=0 ∧ f t=1 ∧ S ≤ f.ker)
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let Y := fun m : ℕ =>
    let N := (n+1)^m-1
    let a : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i,j)=∏ t, x t (a i t,a j t)}
  let z := fun m => p _ (m*d) (m*k) (Y m)
  let u := fun m : ℕ => Int.toNat (∑ j ∈ Finset.range (m+1),
    (m.choose j : ℤ) * (-2 : ℤ)^(m-j) * if j = 0 then 1 else ((z j).1 : ℤ))
  (z 1).2.2 →
  ∀ m > 0, (z m).1 = ∑ i ∈ Finset.range (m+1), m.choose i*2^i*u (m-i)

def H2 : Prop :=
 let p:=fun n d k (X:Set (HSpace n))=>
  let C:=Chain (2*k) (HSpace n)
  let W:=span ℚ {x:C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest X d k η → period η x=0}
  let B:=span ℚ {x:C | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
  let S:=B ⊔ span ℚ {x:C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
  let T:=fun f:Dual ℚ C=>B ≤ f.ker ∧ ∃ η:AmbientForm (HSpace n) (2*k),
   (∀ r:ℕ, ContDiff ℝ r η) ∧ (∀ (U:Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
    let a:=fun y=>projPt (g y)
    let D:=fderiv ℝ a x
    (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z:ℂ, ‖z‖=1 → ∀ v,
    η (a x) (fun i=>D (z • v i))=z^k*star z^k*η (a x) (D ∘ v)) ∧
   ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
  (W,B,S,T,∃ e ∈ W ⊓ S, ∃ t ∈ W, ∃ u f, T u ∧ T f ∧ u e=1 ∧ u t=0 ∧ f t=1 ∧ S ≤ f.ker)
 ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
 let Y:=fun m:ℕ=>
  let N:=(n+1)^m-1
  let a:Fin (N+1) ≃ (Fin m → Fin (n+1)):=Fintype.equivOfCardEq
   (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
  {y:HSpace N | ∃ x:Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i,j)=∏ t, x t (a i t,a j t)}
 let q:=fun m=>p _ (m*d) (m*k) (Y m)
 let u:=fun m:ℕ=>Int.toNat (∑ j ∈ Finset.range (m+1),
  (m.choose j:ℤ)*(-2:ℤ)^(m-j)*if j=0 then 1 else (finrank ℚ ((q j).1.map (q j).2.1.mkQ):ℤ))
 (q 1).2.2.2.2 → ∀ m > 0,
 let J:=Σ b:(Σ i:Fin (m+1), Fin (m.choose i.1) × Fin (u (m-i.1))), Fin b.1.1 → Bool
 let d0:(J → ℚ) → (J → ℚ):=fun x z=>
  ∑ r:Fin z.1.1.1, if z.2 r=false then x ⟨z.1,Function.update z.2 r true⟩ else 0
 let V:=(q m).1.map (q m).2.1.mkQ
 let c:=p _ (m*d) (m*(d-k)) (Y m)
 ∃ (_:FiniteDimensional ℚ V) (Dg:Module.End ℚ V),
  finrank ℚ (span ℚ (range d0)) ≤ finrank ℚ Dg.range ∧
  ∃ Φ:↥(map Dg (comap V.subtype ((q m).2.2.1.map (q m).2.1.mkQ))) →ₗ[ℚ]
   Dual ℚ (Chain (2*(m*(d-k))) (HSpace ((n+1)^m-1))),
   (∀ v, c.2.2.2.1 (Φ v) ∧ c.2.2.1 ≤ (Φ v).ker) ∧
   ∀ v, (∀ x, ChainIn (Y m) x → IsCycle x → Φ v x=0) → v=0

section MainProof

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1.H2 := by
  intro hKunneth hSlant n d X hX k hk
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
  change (z 1).2.2.1 → _
  intro hbase
  let u := residualCount (fun m => (z m).1)
  refine ⟨u, residualCount_zero _, fun m hm => ?_⟩
  have hdim : (z m).1 = ∑ i ∈ Finset.range (m + 1), m.choose i * 2 ^ i * u (m - i) :=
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
  · intro r hr
    obtain ⟨hfin, D_geom, hDle, Φ, hΦ_mem, hΦ_inj⟩ := hSlant n d X hX k hk hbase m hm
    obtain ⟨L, hL⟩ := hr
    have hD_eq : finrank ℚ (LinearMap.range D) = finrank ℚ (LinearMap.range (tateD m u)) :=
      finrank_range_conj Φe (tateD m u)
    have hspan : span ℚ (range (fun (x : TateWordIndex m u → ℚ) (z' : TateWordIndex m u) =>
        ∑ r' : Fin z'.1.1.1, if z'.2 r' = false then x ⟨z'.1, Function.update z'.2 r' true⟩ else 0)) =
        LinearMap.range (tateD m u) := by
      have hd0 : (fun (x : TateWordIndex m u → ℚ) (z' : TateWordIndex m u) =>
          ∑ r' : Fin z'.1.1.1, if z'.2 r' = false then x ⟨z'.1, Function.update z'.2 r' true⟩ else 0) =
          ⇑(tateD m u) := by
        funext x z'
        exact (downMap_apply (fun w' => x ⟨z'.1, w'⟩) z'.2).symm
      rw [hd0]
      exact (LinearMap.range (tateD m u)).span_eq
    have hDle' : finrank ℚ (LinearMap.range (tateD m u)) ≤ finrank ℚ (LinearMap.range D_geom) := by
      rw [← hspan]
      exact hDle
    let N := (n+1)^m-1
    let Ym := Y m
    let Cm := Chain (2*(m*k)) (HSpace N)
    let Wm := span ℚ {x : Cm | ChainIn Ym x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest Ym (m*d) (m*k) η → period η x=0}
    let Bm := span ℚ {x : Cm | ∃ b, ChainIn Ym b ∧ boundary (2*(m*k)) b=x}
    let Sm := Bm ⊔ span ℚ {x : Cm | ∃ Z ⊆ Ym, SmallSupport N (m*k) Z ∧ ChainIn Z x ∧ IsCycle x}
    have hBS : Bm ≤ Sm := le_sup_left
    let Km := Submodule.comap (Wm.map Bm.mkQ).subtype (Sm.map Bm.mkQ)
    have hbound : finrank ℚ (LinearMap.range D_geom) ≤ (z m).2.1 + r :=
      @rank_bound_abstract _ _ _ _ _ hfin _ _ _ _ _
        (modProj hBS Wm) (modProj_surjective hBS Wm)
        Km (comap_eq_ker_modProj hBS Wm)
        D_geom Φ L
        (fun v hv => hΦ_inj v (hL (Φ v) (hΦ_mem v).1 (hΦ_mem v).2 hv))
    exact (hD_eq.le.trans hDle').trans hbound
  · intro x y
    calc
      (∑ i : I, D x i * y i) = ∑ i : I, tateD m u (Φe x) (e i) * (Φe y) (e i) := by
        apply Fintype.sum_congr; intro i; simp [D, Φe, coordEquiv]
      _ = ∑ j : TateWordIndex m u, tateD m u (Φe x) j * (Φe y) j :=
        Equiv.sum_comp e (fun j : TateWordIndex m u => tateD m u (Φe x) j * (Φe y) j)
      _ = ∑ j : TateWordIndex m u, (Φe x) j * tateU m u (Φe y) j := tateD_adjoint m u (Φe x) (Φe y)
      _ = ∑ i : I, x i * U y i := by
        rw [← Equiv.sum_comp e (fun j : TateWordIndex m u => (Φe x) j * tateU m u (Φe y) j)]
        apply Fintype.sum_congr; intro i; simp [U, Φe, coordEquiv]
  · intro x i
    have h := tateCommutator_apply m u (Φe x) (e i)
    simpa [D, U, w, Φe, coordEquiv] using h
  · intro x hx i hi
    have hx' : ∀ j, -2 < tateWeight m u j → (Φe x) j = 0 := by
      intro j hj
      exact hx (e.symm j) (by simpa [w] using hj)
    exact tateRaisingCutoff m u (Φe x) hx' (e i) hi
  · let ec : {i : I // -2 < w i ∧ w i ≤ 0} ≃
        {j : TateWordIndex m u // -2 < tateWeight m u j ∧ tateWeight m u j ≤ 0} :=
      Equiv.subtypeEquiv e (fun _ => Iff.rfl)
    rw [Fintype.card_congr ec]
    exact centralTateWordIndex_card_range m u

end MainProof

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1
