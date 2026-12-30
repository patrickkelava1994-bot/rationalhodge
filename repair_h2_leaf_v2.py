#!/usr/bin/env python3
"""Apply a second-pass repair to the OMA H2 Lean leaf.

Run from the Lake project directory:
  python3 /path/to/repair_h2_leaf_v2.py

The script edits a sibling `.v2.lean` file, never the source file.  It checks
all declaration anchors before writing the output.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys

DEFAULT_NAME = "wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H2.R1.lean"


def replace_decl(src: str, declaration: str, next_marker: str, replacement: str) -> str:
    start = src.find(declaration)
    if start < 0:
        raise ValueError(f"Missing declaration anchor: {declaration!r}")
    end = src.find(next_marker, start + len(declaration))
    if end < 0:
        raise ValueError(f"Missing end marker {next_marker!r} after {declaration!r}")
    return src[:start] + replacement.rstrip() + "\n\n" + src[end:]


def replace_once(src: str, old: str, new: str, label: str) -> str:
    n = src.count(old)
    if n != 1:
        raise ValueError(f"Expected exactly one occurrence of {label}; found {n}.")
    return src.replace(old, new, 1)


WEIGHT_MAP = r'''private theorem weightMap_apply {m : ℕ} (x : Word m → ℚ) (w : Word m) :
    weightMap x w = (wordWeight w : ℚ) * x w := by
  change
    (∑ r : Fin m, (slotWeight w r : ℚ) * x w) =
      (wordWeight w : ℚ) * x w
  rw [← Finset.sum_mul]
  congr 1
  simp [wordWeight, Int.cast_sum]
'''

DOWN_AT_ADJOINT = r'''private theorem downAt_adjoint {m : ℕ} (r : Fin m) (x y : Word m → ℚ) :
    pairing (downAt r x) y = pairing x (upAt r y) := by
  classical
  unfold pairing downAt upAt
  let f : Word m → ℚ := fun w =>
    (if w r = false then x (Function.update w r true) else 0) * y w
  have hflip (w : Word m) :
      f (flipAt r w) =
        x w * (if w r = true then y (Function.update w r false) else 0) := by
    cases h : w r <;> simp [f, flipAt, h, Function.update]
  calc
    (∑ w : Word m,
        (if w r = false then x (Function.update w r true) else 0) * y w)
        = ∑ w : Word m, f w := by rfl
    _ = ∑ w : Word m, f (flipAt r w) :=
      (Equiv.sum_comp (flipAtEquiv r) f).symm
    _ = ∑ w : Word m,
        x w * (if w r = true then y (Function.update w r false) else 0) := by
      apply Fintype.sum_congr
      intro w
      exact hflip w
'''

DOWN_MAP_ADJOINT = r'''private theorem downMap_adjoint {m : ℕ} (x y : Word m → ℚ) :
    pairing (downMap x) y = pairing x (upMap y) := by
  classical
  simp only [pairing, downMap_apply, upMap_apply]
  calc
    (∑ w : Word m,
        (∑ r : Fin m,
          (if w r = false then x (Function.update w r true) else 0)) * y w)
        = ∑ w : Word m, ∑ r : Fin m,
            (if w r = false then x (Function.update w r true) else 0) * y w := by
          apply Fintype.sum_congr
          intro w
          rw [Finset.sum_mul]
    _ = ∑ r : Fin m, ∑ w : Word m,
          (if w r = false then x (Function.update w r true) else 0) * y w := by
          exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun w r =>
              (if w r = false then x (Function.update w r true) else 0) * y w)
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
'''

COMMUTE = r'''private theorem upAt_downAt_commute {m : ℕ} (r s : Fin m) (hrs : r ≠ s) :
    upAt r * downAt s = downAt s * upAt r := by
  ext w x
  change upAt r (downAt s x) w = downAt s (upAt r x) w
  cases hr : w r <;> cases hs : w s <;>
    simp [upAt, downAt, hr, hs, Function.update_comm hrs,
      Function.update_of_ne hrs, Function.update_of_ne hrs.symm]
'''

SLOT_COMMUTATOR = r'''private theorem slot_commutator {m : ℕ} (r : Fin m) :
    upAt r * downAt r - downAt r * upAt r = weightAt r := by
  ext w x
  change upAt r (downAt r x) w - downAt r (upAt r x) w =
    (slotWeight w r : ℚ) * x w
  cases h : w r <;> simp [upAt, downAt, slotWeight, weightAt, h]
'''

SUM_COMMUTATOR = r'''private theorem sum_commutator {R : Type*} [Ring R] {ι : Type*} [Fintype ι]
    (A B : ι → R) (hcross : ∀ i j, i ≠ j → B i * A j = A j * B i) :
    (∑ i, B i) * (∑ i, A i) - (∑ i, A i) * (∑ i, B i) =
      ∑ i, (B i * A i - A i * B i) := by
  classical
  have hleft : (∑ i, B i) * (∑ i, A i) = ∑ i, ∑ j, B i * A j := by
    calc
      (∑ i, B i) * (∑ j, A j) = ∑ i, B i * (∑ j, A j) := by rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, B i * A j := by
        apply Fintype.sum_congr
        intro i
        rw [Finset.mul_sum]
  have hright : (∑ i, A i) * (∑ i, B i) = ∑ i, ∑ j, A i * B j := by
    calc
      (∑ i, A i) * (∑ j, B j) = ∑ i, A i * (∑ j, B j) := by rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, A i * B j := by
        apply Fintype.sum_congr
        intro i
        rw [Finset.mul_sum]
  have hswap : (∑ i, ∑ j, A i * B j) = ∑ i, ∑ j, A j * B i := by
    exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => A i * B j)
  calc
    (∑ i, B i) * (∑ i, A i) - (∑ i, A i) * (∑ i, B i)
        = (∑ i, ∑ j, B i * A j) - (∑ i, ∑ j, A j * B i) := by
          rw [hleft, hright, hswap]
    _ = ∑ i, ∑ j, (B i * A j - A j * B i) := by
          rw [Finset.sum_sub_distrib]
          apply Fintype.sum_congr
          intro i
          rw [Finset.sum_sub_distrib]
    _ = ∑ i, (B i * A i - A i * B i) := by
          apply Fintype.sum_congr
          intro i
          rw [Finset.sum_eq_single i]
          · simp
          · intro j hji
            simp [hcross i j (Ne.symm hji)]
          · simp
'''

WEIGHT_UPDATE = r'''private theorem wordWeight_update_true_false {m : ℕ} (w : Word m) (r : Fin m)
    (h : w r = true) :
    wordWeight (Function.update w r false) = wordWeight w - 2 := by
  unfold wordWeight
  have hterm (j : Fin m) :
      slotWeight (Function.update w r false) j =
        slotWeight w j + if j = r then -2 else 0 := by
    by_cases hj : j = r
    · subst j
      simp [slotWeight, h]
    · simp [slotWeight, Function.update_of_ne (Ne.symm hj)]
  calc
    (∑ j : Fin m, slotWeight (Function.update w r false) j) =
        ∑ j : Fin m, (slotWeight w j + if j = r then -2 else 0) := by
          apply Fintype.sum_congr
          intro j
          exact hterm j
    _ = (∑ j : Fin m, slotWeight w j) +
          ∑ j : Fin m, (if j = r then (-2 : ℤ) else 0) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ j : Fin m, slotWeight w j) - 2 := by
          simp
'''

TATED_TATEU = r'''noncomputable def tateD (m : ℕ) (u : ℕ → ℕ) :
    Module.End ℚ (TateWordIndex m u → ℚ) where
  toFun x z := downMap (fun w => x ⟨z.1, w⟩) z.2
  map_add' x y := by
    funext z
    exact congrArg
      (fun f : Word z.1.1.1 → ℚ => f z.2)
      (map_add (downMap (m := z.1.1.1))
        (fun w => x ⟨z.1, w⟩) (fun w => y ⟨z.1, w⟩))
  map_smul' c x := by
    funext z
    exact congrArg
      (fun f : Word z.1.1.1 → ℚ => f z.2)
      (map_smul (downMap (m := z.1.1.1)) c
        (fun w => x ⟨z.1, w⟩))

noncomputable def tateU (m : ℕ) (u : ℕ → ℕ) :
    Module.End ℚ (TateWordIndex m u → ℚ) where
  toFun x z := upMap (fun w => x ⟨z.1, w⟩) z.2
  map_add' x y := by
    funext z
    exact congrArg
      (fun f : Word z.1.1.1 → ℚ => f z.2)
      (map_add (upMap (m := z.1.1.1))
        (fun w => x ⟨z.1, w⟩) (fun w => y ⟨z.1, w⟩))
  map_smul' c x := by
    funext z
    exact congrArg
      (fun f : Word z.1.1.1 → ℚ => f z.2)
      (map_smul (upMap (m := z.1.1.1)) c
        (fun w => x ⟨z.1, w⟩))
'''

TATED_ADJOINT = r'''private theorem tateD_adjoint (m : ℕ) (u : ℕ → ℕ)
    (x y : TateWordIndex m u → ℚ) :
    (∑ z : TateWordIndex m u, tateD m u x z * y z) =
      ∑ z : TateWordIndex m u, x z * tateU m u y z := by
  classical
  change
    (∑ b : TateFiberBase m u, ∑ w : Word b.1.1,
      downMap (fun w' => x ⟨b, w'⟩) w * y ⟨b, w⟩) =
    ∑ b : TateFiberBase m u, ∑ w : Word b.1.1,
      x ⟨b, w⟩ * upMap (fun w' => y ⟨b, w'⟩) w
  apply Fintype.sum_congr
  intro b
  exact downMap_adjoint
    (fun w => x ⟨b, w⟩) (fun w => y ⟨b, w⟩)
'''

WORD_WEIGHT_CENTRAL = r'''private theorem wordWeight_central_iff {m : ℕ} (w : Word m) :
    (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0 ↔
      (positivePositions w).card = m / 2 := by
  rw [wordWeight_eq_count]
  have hcard : (positivePositions w).card ≤ m := by
    calc
      (positivePositions w).card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  omega
'''

CENTRAL_WORD_CARD = r'''private theorem centralWord_card (m : ℕ) :
    Fintype.card {w : Word m // (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0} =
      Nat.choose m (m / 2) := by
  classical
  let e : {w : Word m // (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0} ≃
      {s : Finset (Fin m) // s.card = m / 2} :=
    { toFun := fun w =>
        ⟨positivePositions w.1, (wordWeight_central_iff w.1).mp w.2⟩
      invFun := fun s =>
        ⟨(boolWordFinsetEquiv m).symm s.1,
          (wordWeight_central_iff _).mpr (by
            change (positivePositions ((boolWordFinsetEquiv m).symm s.1)).card = m / 2
            rw [(boolWordFinsetEquiv m).apply_symm_apply s.1]
            exact s.2)⟩
      left_inv := fun w => Subtype.ext ((boolWordFinsetEquiv m).left_inv w.1)
      right_inv := fun s => Subtype.ext ((boolWordFinsetEquiv m).apply_symm_apply s.1) }
  rw [Fintype.card_congr e]
  simpa using (Fintype.card_finset_len (α := Fin m) (k := m / 2))
'''

TATE_CARD = r'''theorem tateWordIndex_card_range (m : ℕ) (u : ℕ → ℕ) :
    Fintype.card (TateWordIndex m u) =
      ∑ i ∈ Finset.range (m + 1), m.choose i * 2 ^ i * u (m - i) := by
  classical
  have hcard : Fintype.card (TateWordIndex m u) =
      ∑ b : TateFiberBase m u, 2 ^ b.1.1 := by
    simp [TateWordIndex, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  calc
    Fintype.card (TateWordIndex m u) =
        ∑ b : TateFiberBase m u, 2 ^ b.1.1 := hcard
    _ = ∑ i : Fin (m + 1),
          ∑ q : Fin (Nat.choose m i.1) × Fin (u (m - i.1)), 2 ^ i.1 := by
        rw [Fintype.sum_sigma]
    _ = ∑ i : Fin (m + 1),
          Nat.choose m i.1 * 2 ^ i.1 * u (m - i.1) := by
        apply Fintype.sum_congr
        intro i
        rw [Fintype.sum_const]
        simp [Fintype.card_prod, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = ∑ i ∈ Finset.range (m + 1),
          m.choose i * 2 ^ i * u (m - i) := by
        let f : ℕ → ℕ := fun j => m.choose j * 2 ^ j * u (m - j)
        change (∑ i : Fin (m + 1), f i) =
          ∑ i ∈ Finset.range (m + 1), f i
        rw [Fin.sum_univ_eq_sum_range]
'''

CENTRAL_TATE_CARD = r'''theorem centralTateWordIndex_card_range
    (m : ℕ) (u : ℕ → ℕ) :
    Fintype.card
      {z : TateWordIndex m u //
        (-2 : ℤ) < tateWeight m u z ∧ tateWeight m u z ≤ 0} =
      ∑ i ∈ Finset.range (m + 1),
        m.choose i * i.choose (i / 2) * u (m - i) := by
  classical
  let e :
      {z : TateWordIndex m u //
        (-2 : ℤ) < tateWeight m u z ∧ tateWeight m u z ≤ 0} ≃
      Σ b : TateFiberBase m u,
        {w : Word b.1.1 //
          (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  calc
    Fintype.card
        {z : TateWordIndex m u //
          (-2 : ℤ) < tateWeight m u z ∧ tateWeight m u z ≤ 0} =
      Fintype.card
        (Σ b : TateFiberBase m u,
          {w : Word b.1.1 //
            (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0}) :=
      Fintype.card_congr e
    _ = ∑ b : TateFiberBase m u,
        Fintype.card
          {w : Word b.1.1 //
            (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0} := by
      rw [Fintype.card_sigma]
    _ = ∑ b : TateFiberBase m u,
        Nat.choose b.1.1 (b.1.1 / 2) := by
      apply Fintype.sum_congr
      intro b
      exact centralWord_card b.1.1
    _ = ∑ i : Fin (m + 1),
        ∑ q : Fin (Nat.choose m i.1) × Fin (u (m - i.1)),
          Nat.choose i.1 (i.1 / 2) := by
      rw [Fintype.sum_sigma]
    _ = ∑ i : Fin (m + 1),
        Nat.choose m i.1 * Nat.choose i.1 (i.1 / 2) * u (m - i.1) := by
      apply Fintype.sum_congr
      intro i
      rw [Fintype.sum_const]
      simp [Fintype.card_prod, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = ∑ i ∈ Finset.range (m + 1),
        m.choose i * i.choose (i / 2) * u (m - i) := by
      let f : ℕ → ℕ := fun j => m.choose j * Nat.choose j (j / 2) * u (m - j)
      change (∑ i : Fin (m + 1), f i) =
        ∑ i ∈ Finset.range (m + 1), f i
      rw [Fin.sum_univ_eq_sum_range]
'''

RANK_BLOCK = r'''  · -- 1. Rank bound from H2 + quotient rank-nullity + injective L ∘ Φ
    intro r hr
    obtain ⟨hfin, D_geom, hDle, Φ, hΦ_mem, hΦ_inj⟩ :=
      hSlant n d X hX k hk hbase m hm
    obtain ⟨L, hL⟩ := hr
    have hD_eq :
        finrank ℚ (LinearMap.range D) =
          finrank ℚ (LinearMap.range (tateD m u)) :=
      finrank_range_conj Φe (tateD m u)
    let N := (n+1)^m-1
    let Ym := Y m
    let Cm := Chain (2*(m*k)) (HSpace N)
    let Wm := span ℚ {x : Cm | ChainIn Ym x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest Ym (m*d) (m*k) η → period η x=0}
    let Bm := span ℚ {x : Cm | ∃ b, ChainIn Ym b ∧ boundary (2*(m*k)) b=x}
    let Sm := Bm ⊔ span ℚ {x : Cm | ∃ Z ⊆ Ym,
      SmallSupport N (m*k) Z ∧ ChainIn Z x ∧ IsCycle x}
    let q := modProj (le_sup_left : Bm ≤ Sm) Wm
    let K := LinearMap.ker q
    letI : FiniteDimensional ℚ ↥(Wm.map Bm.mkQ) := hfin
    have hq_dim :
        finrank ℚ (↥(Wm.map Bm.mkQ) ⧸ K) = (z m).2.1 :=
      (q.quotKerEquivOfSurjective
        (modProj_surjective (le_sup_left : Bm ≤ Sm) Wm)).finrank_eq
    have hquot_bound :
        finrank ℚ (LinearMap.range D_geom) ≤
          (z m).2.1 + finrank ℚ (Submodule.map D_geom K) := by
      rw [← hq_dim]
      exact finrank_range_le_quot_add_map K D_geom
    have hcomp_inj : Function.Injective (L.comp Φ) := by
      intro v₁ v₂ hv
      have hsub0 : L (Φ (v₁ - v₂)) = 0 := by
        have hmap : (L.comp Φ) (v₁ - v₂) =
            (L.comp Φ) v₁ - (L.comp Φ) v₂ := map_sub (L.comp Φ) v₁ v₂
        rw [hmap, hv, sub_self]
      have hvan := hL (Φ (v₁ - v₂))
        (hΦ_mem (v₁ - v₂)).1 (hΦ_mem (v₁ - v₂)).2 hsub0
      exact sub_eq_zero.mp (hΦ_inj (v₁ - v₂) hvan)
    have hker0 : LinearMap.ker (L.comp Φ) = ⊥ := by
      exact LinearMap.ker_eq_bot.mpr hcomp_inj
    have hrn := (L.comp Φ).finrank_range_add_finrank_ker
    rw [hker0, finrank_bot, add_zero] at hrn
    have hle_r :
        finrank ℚ (LinearMap.range (L.comp Φ)) ≤
          finrank ℚ (Fin r → ℚ) := Submodule.finrank_le _
    have hfin_r : finrank ℚ (Fin r → ℚ) = r := by
      rw [Module.finrank_fintype_fun_eq_card]
      simp
    have hM_bound : finrank ℚ (Submodule.map D_geom K) ≤ r := by
      calc
        finrank ℚ (Submodule.map D_geom K) =
            finrank ℚ (LinearMap.range (L.comp Φ)) := by
              simpa using hrn.symm
        _ ≤ finrank ℚ (Fin r → ℚ) := hle_r
        _ = r := hfin_r
    have hgeom_bound :
        finrank ℚ (LinearMap.range D_geom) ≤ (z m).2.1 + r := by
      calc
        finrank ℚ (LinearMap.range D_geom) ≤
            (z m).2.1 + finrank ℚ (Submodule.map D_geom K) := hquot_bound
        _ ≤ (z m).2.1 + r := by omega
    rw [hD_eq]
    exact le_trans hDle hgeom_bound
'''


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", default=DEFAULT_NAME)
    args = parser.parse_args()
    path = Path(args.source).expanduser().resolve()
    if not path.is_file():
        print(f"Source file not found: {path}", file=sys.stderr)
        return 2
    src = path.read_text(encoding="utf-8")

    # Replace broken core lemmas by declaration-level anchors (robust to spacing).
    src = replace_decl(src, "private theorem weightMap_apply", "private theorem downAt_adjoint", WEIGHT_MAP)
    src = replace_decl(src, "private theorem downAt_adjoint", "private theorem downMap_adjoint", DOWN_AT_ADJOINT)
    src = replace_decl(src, "private theorem downMap_adjoint", "private theorem upAt_downAt_commute", DOWN_MAP_ADJOINT)
    src = replace_decl(src, "private theorem upAt_downAt_commute", "private theorem slot_commutator", COMMUTE)
    src = replace_decl(src, "private theorem slot_commutator", "private theorem sum_commutator", SLOT_COMMUTATOR)
    src = replace_decl(src, "private theorem sum_commutator", "private theorem total_commutator", SUM_COMMUTATOR)
    src = replace_decl(src, "private theorem wordWeight_update_true_false", "private theorem raising_cutoff", WEIGHT_UPDATE)
    src = replace_decl(src, "noncomputable def tateD", "private theorem tateD_adjoint", TATED_TATEU)
    src = replace_decl(src, "private theorem tateD_adjoint", "private theorem tateCommutator_apply", TATED_ADJOINT)
    src = replace_decl(src, "private theorem wordWeight_central_iff", "private def boolWordFinsetEquiv", WORD_WEIGHT_CENTRAL)
    src = replace_decl(src, "private theorem centralWord_card", "theorem tateWordIndex_card_range", CENTRAL_WORD_CARD)
    src = replace_decl(src, "theorem tateWordIndex_card_range", "theorem centralTateWordIndex_card_range", TATE_CARD)
    src = replace_decl(src, "theorem centralTateWordIndex_card_range", "end TwoTateCore", CENTRAL_TATE_CARD)

    # Move the base-case premise introduction into the body after the dependent lets.
    src, n = re.subn(
        r"(?m)^\s*intro hKunneth hSlant n d X hX k hk(?: hbase)?\s*$",
        "  intro hKunneth hSlant n d X hX k hk",
        src,
        count=1,
    )
    if n != 1:
        raise ValueError(f"Could not uniquely locate main intro line (matches={n}).")
    src = replace_once(
        src,
        "  let u := residualCount (fun m => (z m).1)\n  refine ⟨u, residualCount_zero _, fun m hm => ?_⟩\n",
        "  let u := residualCount (fun m => (z m).1)\n"
        "  change (z 1).2.2.1 → _\n"
        "  intro hbase\n"
        "  refine ⟨u, residualCount_zero _, fun m hm => ?_⟩\n",
        "main base premise",
    )

    # Replace the complete rank proof so the finite-dimensional instance is introduced
    # only after the local quotient subtype Wm.map Bm.mkQ exists.
    start = src.find("  · -- 1. Rank bound from H2")
    end = src.find("  · -- 2. Adjointness", start)
    if start < 0 or end < 0:
        raise ValueError("Could not locate main rank-proof block.")
    src = src[:start] + RANK_BLOCK + src[end:]

    # Make the two finite reindexing sums explicit in the adjointness field.
    src = replace_once(
        src,
        "      _ = ∑ j : TateWordIndex m u, tateD m u (Φe x) j * (Φe y) j := Equiv.sum_comp e _\n",
        "      _ = ∑ j : TateWordIndex m u, tateD m u (Φe x) j * (Φe y) j := by\n"
        "        exact Equiv.sum_comp e (fun j : TateWordIndex m u =>\n"
        "          tateD m u (Φe x) j * (Φe y) j)\n",
        "first adjointness reindex",
    )
    src = replace_once(
        src,
        "        rw [← Equiv.sum_comp e (fun j => (Φe x) j * tateU m u (Φe y) j)]\n",
        "        rw [← Equiv.sum_comp e (fun j : TateWordIndex m u =>\n"
        "          (Φe x) j * tateU m u (Φe y) j)]\n",
        "second adjointness reindex",
    )

    out = path.with_name(path.stem + ".v2.lean")
    if out.exists():
        print(f"Refusing to overwrite existing output: {out}", file=sys.stderr)
        return 3
    out.write_text(src, encoding="utf-8")
    print(f"Wrote candidate: {out}")
    print("The original file was not changed.")
    print("This candidate has not been compiled here; run the Lake build before adopting it.")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError) as exc:
        print(f"Repair failed: {exc}", file=sys.stderr)
        raise SystemExit(1)
