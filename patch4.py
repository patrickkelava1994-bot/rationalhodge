#!/usr/bin/env python3
"""
patch_hodge40.py — Exact Lean 4.34.0-rc2 patch for hodge40.lean.
Usage: python3 patch_hodge40.py [hodge40.lean]
"""
import shutil
import sys
from pathlib import Path


def replace_exact(src: str, old: str, new: str, label: str) -> str:
    n = src.count(old)
    if n == 0:
        raise RuntimeError(f"[PATCH FAILED] Pattern not found for: {label}")
    if n > 1:
        raise RuntimeError(f"[PATCH FAILED] Pattern matched {n} times (expected 1) for: {label}")
    return src.replace(old, new, 1)


def patch_hodge40(text: str) -> str:
    # ------------------------------------------------------------------
    # SECTION 1 FIXES (lines 126-345)
    # ------------------------------------------------------------------
    text = replace_exact(
        text,
        """        intro p q
        by_cases hpa : p = a
        · subst hpa
          by_cases hqd : q = d
          · subst hqd; simp [flip0, flip1, flip2, had, Ne.symm had]
          · by_cases hqa : q = a
            · subst hqa; simp [hγ_diag]
            · simp [flip0, flip1, flip2, hqa, hqd, had]
        · by_cases hpd : p = d
          · subst hpd
            by_cases hqa : q = a
            · subst hqa
              simp only [flip0, flip1, flip2, had, Ne.symm had, ↓reduceIte, or_true, true_or,
                and_self, false_and, zero_add]
              rw [hγ_symm d a 0 0, hγ_symm d a 1 1, hγ_symm d a 0 1, hγ_symm d a 1 0]
              ring
            · by_cases hqd : q = d
              · subst hqd; simp [hγ_diag]
              · simp [flip0, flip1, flip2, hqa, hqd, Ne.symm had]
          · simp [flip0, flip1, flip2, hpa, hpd]""",
        """        intro p q
        by_cases hpa : p = a
        · subst p
          by_cases hqd : q = d
          · subst q; simp [flip0, flip1, flip2, had, Ne.symm had]
          · by_cases hqa : q = a
            · subst q; simp [hγ_diag, had, Ne.symm had]
            · simp [flip0, flip1, flip2, hqa, hqd, had]; ring
        · by_cases hpd : p = d
          · subst p
            by_cases hqa : q = a
            · subst q
              simp [flip0, flip1, flip2, had, Ne.symm had]
              rw [hγ_symm d a 0 0, hγ_symm d a 1 1, hγ_symm d a 0 1, hγ_symm d a 1 0]
              ring
            · by_cases hqd : q = d
              · subst q; simp [hγ_diag, had, Ne.symm had]
              · simp [flip0, flip1, flip2, hqa, hqd, Ne.symm had]; ring
          · by_cases hqa : q = a
            · subst q; simp [flip0, flip1, flip2, hpa, hpd, had]; ring
            · by_cases hqd : q = d
              · subst q; simp [flip0, flip1, flip2, hpa, hpd, Ne.symm had]; ring
              · simp [flip0, flip1, flip2, hpa, hpd, hqa, hqd]; ring""",
        "Section 1: hrect hterm (lines 126-145)"
    )

    text = replace_exact(
        text,
        """        by_cases hxd : x = d
        · subst hxd
          simp only [Ne.symm had, ↓reduceIte, flip0, flip1, D]
          linear_combination -hrect had
        · by_cases hxa : x = a <;> simp [hxa, hxd, flip0, flip1]""",
        """        by_cases hxd : x = d
        · subst x
          simp only [Ne.symm had, ↓reduceIte, flip0, flip1, D]
          linear_combination -hrect had
        · by_cases hxa : x = a
          · subst x; simp [had]
          · simp [hxa, hxd, flip0, flip1]""",
        "Section 1: hsingle hpt (line 197)"
    )

    text = replace_exact(
        text,
        """        by_cases hpa : p = a
        · subst hpa; simp [had]
        · by_cases hqa : q = a
          · subst hqa; simp [had]
          · by_cases hpd : p = d
            · subst hpd
              by_cases hqd : q = d
              · subst hqd; simp [hγ_diag]
              · simp only [hpa, hqa, or_self, ↓reduceIte, flip0, flip1, hqd, not_false_eq_true,
                  and_self, false_and, add_zero, D]
                rw [hγ_symm d q 0 0, hγ_symm d q 1 0]
            · by_cases hqd : q = d
              · subst hqd
                simp only [hpa, hqa, or_self, ↓reduceIte, flip0, flip1, hpd, not_false_eq_true,
                  and_self, false_and, zero_add, D]
              · simp [hpa, hqa, hpd, hqd, flip0, flip1]""",
        """        by_cases hpa : p = a
        · subst p; simp [had]
        · by_cases hqa : q = a
          · subst q; simp [had]
          · by_cases hpd : p = d
            · subst p
              by_cases hqd : q = d
              · subst q; simp [hγ_diag]
              · simp [hpa, hqa, hqd, flip0, flip1, D]
                rw [hγ_symm d q 0 0, hγ_symm d q 1 0]
            · by_cases hqd : q = d
              · subst q
                simp [hpa, hqa, hpd, flip0, flip1, D]
              · simp [hpa, hqa, hpd, hqd, flip0, flip1]""",
        "Section 1: hdouble hpt (lines 210-225)"
    )

    text = replace_exact(
        text,
        """          by_cases hp : p = d
          · subst hp; simp only [↓reduceIte, true_and]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hqa : q = a <;> by_cases hqd : q = d <;> simp [hqa, hqd]""",
        """          by_cases hp : p = d
          · subst p; simp only [↓reduceIte, true_and]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hqa : q = a <;> by_cases hqd : q = d <;> simp [hqa, hqd]""",
        "Section 1: hdouble hs1 subst p (line 233)"
    )

    text = replace_exact(
        text,
        """    fin_cases s
    · rfl
    · have e0 := h1 i (flip0 m)""",
        """    fin_cases s
    · rfl
    · change α i a 1 = α i a 0
      have e0 := h1 i (flip0 m)""",
        "Section 1: hα_const Fin 2 normalization (line 318)"
    )

    text = replace_exact(
        text,
        """        by_cases hp : p = a
        · subst hp
          by_cases hq : q = a
          · subst hq; simp [hc_diag]
          · simp [hq]
        · by_cases hq : q = a <;> simp [hp, hq]""",
        """        by_cases hp : p = a
        · subst p
          by_cases hq : q = a
          · subst q; simp [hc_diag]
          · simp [hq]
        · by_cases hq : q = a <;> simp [hp, hq]""",
        "Section 1: hsum2 subst p (line 340)"
    )

    # ------------------------------------------------------------------
    # SECTION 2 FIXES (lines 440-845)
    # ------------------------------------------------------------------
    text = replace_exact(text, "def WextM ", "noncomputable def WextM ", "Section 2: noncomputable WextM")
    text = replace_exact(text, "def Ctot ", "noncomputable def Ctot ", "Section 2: noncomputable Ctot")
    text = replace_exact(text, "def uNval ", "noncomputable def uNval ", "Section 2: noncomputable uNval")
    text = replace_exact(text, "def Uvec ", "noncomputable def Uvec ", "Section 2: noncomputable Uvec")

    text = replace_exact(
        text,
        """      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring""",
        """      rw [Finset.mul_sum, Finset.sum_mul]""",
        "Section 2: sum_Uvec_zero redundant refine (line 645)"
    )

    text = replace_exact(
        text,
        """  set W := WextM iW wp W_wing
  set eb := wingVec iW W_wing
  set y := yVec iW wp alpha
  set E := Evec iW W_wing
  have hW_split""",
        """  set W := WextM iW wp W_wing
  set eb := wingVec iW W_wing
  set y := yVec iW wp alpha
  set E := Evec iW W_wing
  have hB_self : ∀ x : Fin m, Bmat θ (eb x) (eb x) = 0 := fun x => B_wingVec_self θ iW W_wing x
  have hW_split""",
        "Section 2: add hB_self in spine_hyperplane_shift_const"
    )

    text = replace_exact(
        text,
        """      simp only [B_add_left, B_add_right, B_sub_left, B_sub_right, B_smul_left, B_smul_right,
        B_wingVec_self]""",
        """      simp only [B_add_left, B_add_right, B_sub_left, B_sub_right, B_smul_left, B_smul_right,
        hB_self]""",
        "Section 2: hquad_bd hB_self (line 740)"
    )

    text = replace_exact(
        text,
        """        by_cases hb : b = a
        · subst hb
          by_cases hd : d = a
          · subst hd; simp [hc_diag]
          · simp [hd]
        · by_cases hd : d = a <;> simp [hb, hd]""",
        """        by_cases hb : b = a
        · subst b
          by_cases hd : d = a
          · subst d; simp [hc_diag]
          · simp [hd]
        · by_cases hd : d = a <;> simp [hb, hd]""",
        "Section 2: hsplit_c subst b (line 753)"
    )

    text = replace_exact(
        text,
        """    simp_rw [hpt_all, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]""",
        """    simp only [hpt_all, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]""",
        "Section 2: hpt_all simp only (line 781)"
    )

    text = replace_exact(
        text,
        """  have huN_W : (∑ b : Fin m, uNval c b * Bmat θ (eb b) W) =
      -(Ctot c) * Bmat θ E W - ∑ b : Fin m, Cdeg c b * Bmat θ (eb b) W := by
    rw [hB_E W, Finset.mul_sum]
    have hpt : ∀ b : Fin m, uNval c b * Bmat θ (eb b) W =
        -(Ctot c * Bmat θ (eb b) W) - Cdeg c b * Bmat θ (eb b) W := fun b => by unfold uNval; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have huN_ea : (∑ b : Fin m, uNval c b * Bmat θ (eb b) (eb a)) =
      -(Ctot c) * Bmat θ E (eb a) - ∑ b : Fin m, Cdeg c b * Bmat θ (eb b) (eb a) := by
    rw [hB_E (eb a), Finset.mul_sum]
    have hpt : ∀ b : Fin m, uNval c b * Bmat θ (eb b) (eb a) =
        -(Ctot c * Bmat θ (eb b) (eb a)) - Cdeg c b * Bmat θ (eb b) (eb a) := fun b => by unfold uNval; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib]""",
        """  have huN_W : (∑ b : Fin m, uNval c b * Bmat θ (eb b) W) =
      -(Ctot c) * Bmat θ E W - ∑ b : Fin m, Cdeg c b * Bmat θ (eb b) W := by
    rw [hB_E W]
    have hpt : ∀ b : Fin m, uNval c b * Bmat θ (eb b) W =
        -(Ctot c * Bmat θ (eb b) W) - Cdeg c b * Bmat θ (eb b) W := fun b => by unfold uNval; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  have huN_ea : (∑ b : Fin m, uNval c b * Bmat θ (eb b) (eb a)) =
      -(Ctot c) * Bmat θ E (eb a) - ∑ b : Fin m, Cdeg c b * Bmat θ (eb b) (eb a) := by
    rw [hB_E (eb a)]
    have hpt : ∀ b : Fin m, uNval c b * Bmat θ (eb b) (eb a) =
        -(Ctot c * Bmat θ (eb b) (eb a)) - Cdeg c b * Bmat θ (eb b) (eb a) := fun b => by unfold uNval; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring""",
        "Section 2: huN_W & huN_ea (lines 833-844)"
    )

    # ------------------------------------------------------------------
    # SECTION 3 FIXES: Restore T7_expand + master identity + main theorem
    # ------------------------------------------------------------------
    t7_header = """/-! ### Exact 4-Wing Quartic Reduction `T₇` -/

private lemma T7_expand {n m : ℕ} (θ : Fin n → ℝ) (iW : Fin m → Fin n)
    (wp : Fin n → ℝ) (W_wing : Fin m → ℝ)
    (c : Fin m → Fin m → ℝ) (hc_symm : ∀ a b, c a b = c b a) (hc_diag : ∀ a, c a a = 0) :
    let W := WextM iW wp W_wing
    let eb := wingVec iW W_wing
    (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        c a b * c p q * spineK7 θ iW wp W_wing a b p q) =
      ((1 / 2) * Ctot c ^ 2 - (1 / 2) * (∑ a : Fin m, Cdeg c a ^ 2) +
        (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, c a b ^ 2)) * Bmat θ W W +
      Ctot c * (∑ a : Fin m, Cdeg c a * Bmat θ (eb a) W) -
      (∑ a : Fin m, ∑ b : Fin m, c a b * Cdeg c b * Bmat θ (eb a) W) +
      (1 / 4) * Ctot c * (∑ a : Fin m, ∑ b : Fin m, c a b * Bmat θ (eb a) (eb b)) +
      (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, Cdeg c a * Cdeg c b * Bmat θ (eb a) (eb b)) -
      (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, c a b * c a d * Bmat θ (eb b) (eb d)) := by
  dsimp only
  set W := WextM iW wp W_wing
  set eb := wingVec iW W_wing
  have hB_self : ∀ x : Fin m, Bmat θ (eb x) (eb x) = 0 := fun x => B_wingVec_self θ iW W_wing x
  set sumC2 : ℝ := ∑ a : Fin m, Cdeg c a ^ 2
  set sumc2 : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b ^ 2
  set sCeW : ℝ := ∑ a : Fin m, Cdeg c a * Bmat θ (eb a) W
  set sC2eW : ℝ := ∑ a : Fin m, Cdeg c a ^ 2 * Bmat θ (eb a) W
  set scCeW : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b * Cdeg c b * Bmat θ (eb a) W
  set sc2eW : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b ^ 2 * Bmat θ (eb a) W
  set sce : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b * Bmat θ (eb a) (eb b)
  set scCe : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb a) (eb b)
  set sCCe : ℝ := ∑ a : Fin m, ∑ b : Fin m, Cdeg c a * Cdeg c b * Bmat θ (eb a) (eb b)
  set sc2e : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b ^ 2 * Bmat θ (eb a) (eb b)
  set sccbd : ℝ := ∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, c a b * c a d * Bmat θ (eb b) (eb d)
  let f2 : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b p q =>
    if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then c a b * c p q * Bmat θ (eb a) (eb b) else 0
  let f3ap : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b p q =>
    if a = p ∧ b ≠ q then c a b * c p q * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb q i)) else 0
  let f3aq : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b p q =>
    if a = q ∧ b ≠ p then c a b * c p q * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb p i)) else 0
  let f3bp : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b p q =>
    if b = p ∧ a ≠ q then c a b * c p q * Bmat θ (eb b) (fun i => W i + (1 / 2) * (eb a i + eb q i)) else 0
  let f3bq : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b p q =>
    if b = q ∧ a ≠ p then c a b * c p q * Bmat θ (eb b) (fun i => W i + (1 / 2) * (eb a i + eb p i)) else 0
  let f4 : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b p q =>
    if a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q then
      c a b * c p q * ((1 / 2) *
        Bmat θ (fun i => W i + (1 / 2) * (eb a i + eb b i + eb p i + eb q i))
               (fun i => W i + (1 / 2) * (eb a i + eb b i + eb p i + eb q i)))
    else 0
  have hsplit : ∀ a b p q : Fin m,
      c a b * c p q * spineK7 θ iW wp W_wing a b p q =
      f2 a b p q + f3ap a b p q + f3aq a b p q + f3bp a b p q + f3bq a b p q + f4 a b p q := by
    intro a b p q
    by_cases hab : a = b
    · subst a; simp [spineK7, f2, f3ap, f3aq, f3bp, f3bq, f4, hc_diag]
    · by_cases hpq : p = q
      · subst p; simp [spineK7, f2, f3ap, f3aq, f3bp, f3bq, f4, hc_diag]
      · unfold spineK7 f2 f3ap f3aq f3bp f3bq f4
        dsimp only
        by_cases hap : a = p
        · subst p
          by_cases hbq : b = q
          · subst q; simp [hab, Ne.symm hab]
          · simp [hab, hpq, hbq, Ne.symm hab, Ne.symm hpq]
        · by_cases haq : a = q
          · subst q
            by_cases hbp : b = p
            · subst p; simp [hab, Ne.symm hab]
            · simp [hab, hpq, hap, hbp, Ne.symm hab, Ne.symm hpq]
          · by_cases hbp : b = p
            · subst p; simp [hab, hpq, hap, haq, Ne.symm hab]
            · by_cases hbq : b = q
              · subst q; simp [hab, hpq, hap, haq, hbp]
              · simp [hab, hpq, hap, haq, hbp, hbq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  -- Part 2: ∑ f2 = 2 * sc2e
  have hS2 : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, f2 a b p q) = 2 * sc2e := by
    have hpt : ∀ a b p q : Fin m, f2 a b p q =
        (if p = a ∧ q = b then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0) +
        (if p = b ∧ q = a then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0) := fun a b p q => by
      dsimp only [f2]
      by_cases hab : a = b
      · subst a; simp [hc_diag]
      · by_cases h1 : p = a ∧ q = b
        · rcases h1 with ⟨rfl, rfl⟩; simp [hab, Ne.symm hab, sq]
        · by_cases h2 : p = b ∧ q = a
          · rcases h2 with ⟨rfl, rfl⟩
            have hne : ¬(a = b ∧ b = a) := fun h => hab h.1
            simp [hne, hc_symm b a, sq]
          · have h1' : ¬(a = p ∧ b = q) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
            have h2' : ¬(a = q ∧ b = p) := fun h => h2 ⟨h.2.symm, h.1.symm⟩
            simp [h1, h2, h1', h2']
    simp_rw [hpt, Finset.sum_add_distrib]
    have hsA : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        if p = a ∧ q = b then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0) = sc2e := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hin : ∀ p : Fin m, (∑ q : Fin m, if p = a ∧ q = b then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0) =
          if p = a then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0 := fun p => by
        by_cases hp : p = a <;> simp [hp]
      simp_rw [hin]; simp
    have hsB : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        if p = b ∧ q = a then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0) = sc2e := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hin : ∀ p : Fin m, (∑ q : Fin m, if p = b ∧ q = a then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0) =
          if p = b then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0 := fun p => by
        by_cases hp : p = b <;> simp [hp]
      simp_rw [hin]; simp
    rw [hsA, hsB]; ring
  -- Part 3: all 4 branches equal sC2eW - sc2eW + scCe - sc2e
  have hS3ap : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, f3ap a b p q) =
      sC2eW - sc2eW + scCe - sc2e := by
    have helim : ∀ a b : Fin m, (∑ p : Fin m, ∑ q : Fin m, f3ap a b p q) =
        ∑ q : Fin m, if q = b then 0 else
          c a b * c a q * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb q i)) := fun a b => by
      dsimp only [f3ap]
      have hin : ∀ p : Fin m,
          (∑ q : Fin m, if a = p ∧ b ≠ q then
            c a b * c p q * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb q i)) else 0) =
          if p = a then (∑ q : Fin m, if q = b then 0 else
            c a b * c a q * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb q i))) else 0 := fun p => by
        by_cases hp : p = a
        · subst p; simp only [↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hqb : q = b
          · subst q; simp
          · simp [hqb, Ne.symm hqb]
        · simp [hp, Ne.symm hp]
      simp_rw [hin]; simp
    simp_rw [helim, sum_ite_ne_zero]
    have hexp : ∀ a b q : Fin m,
        c a b * c a q * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb q i)) =
        (c a b * c a q) * Bmat θ (eb a) W +
        (1 / 2) * (c a b * c a q * Bmat θ (eb a) (eb b)) +
        (1 / 2) * (c a b * c a q * Bmat θ (eb a) (eb q)) := fun a b q => by
      rw [B_add_right, B_smul_right, B_add_right]; ring
    simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 :"""

    text = replace_exact(
        text,
        """/-! ### Exact 4-Wing Quartic Reduction `T₇` -/

have h1 :""",
        t7_header,
        "Section 3: restore T7_expand header"
    )

    text = replace_exact(
        text,
        """    have h2 : (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin m, c a b * c a q * Bmat θ (eb a) (eb b)) = scCe := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring""",
        """    have h2 : (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin m, c a b * c a q * Bmat θ (eb a) (eb b)) = scCe := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]""",
        "T7: h2 early close"
    )

    text = replace_exact(
        text,
        """      dsimp only [g4]
      simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, B_wingVec_self]""",
        """      dsimp only [g4]
      simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, hB_self]""",
        "T7: hg4_exp hB_self"
    )

    text = replace_exact(
        text,
        """      intro a b p q
      by_cases hab : a = b
      · subst hab; simp [f4, hc_diag]
      · by_cases hpq : p = q
        · subst hpq; simp [f4, hc_diag]
        · dsimp only [f4]
          change (if a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q then c a b * c p q * g4 a b p q else 0) = _
          by_cases hap : a = p
          · subst hap
            by_cases hbq : b = q
            · subst hbq; simp [hab, Ne.symm hab]
            · simp [hab, hpq, hbq, Ne.symm hab, Ne.symm hpq]
          · by_cases haq : a = q
            · subst haq
              by_cases hbp : b = p
              · subst hbp; simp [hab, Ne.symm hab]
              · simp [hab, hpq, hap, hbp, Ne.symm hab, Ne.symm hpq]
            · by_cases hbp : b = p
              · subst hbp; simp [hab, hpq, hap, haq, Ne.symm hab, Ne.symm hpq]
              · by_cases hbq : b = q
                · subst hbq; simp [hab, hpq, hap, haq, hbp]
                · simp [hap, haq, hbp, hbq]
    simp_rw [hIE, Finset.sum_add_distrib, Finset.sum_sub_distrib]""",
        """      intro a b p q
      by_cases hab : a = b
      · subst a; simp [f4, hc_diag]
      · by_cases hpq : p = q
        · subst p; simp [f4, hc_diag]
        · dsimp only [f4]
          change (if a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q then c a b * c p q * g4 a b p q else 0) = _
          by_cases hap : a = p
          · subst p
            by_cases hbq : b = q
            · subst q; simp [hab, Ne.symm hab]; ring
            · simp [hab, hpq, hbq, Ne.symm hab, Ne.symm hpq]
          · by_cases haq : a = q
            · subst q
              by_cases hbp : b = p
              · subst p; simp [hab, Ne.symm hab]; ring
              · simp [hab, hpq, hap, hbp, Ne.symm hab, Ne.symm hpq]
            · by_cases hbp : b = p
              · subst p; simp [hab, hpq, hap, haq, Ne.symm hab, Ne.symm hpq]
              · by_cases hbq : b = q
                · subst q; simp [hab, hpq, hap, haq, hbp]
                · simp [hap, haq, hbp, hbq]
    simp only [hIE, Finset.sum_add_distrib, Finset.sum_sub_distrib]""",
        "T7: hIE subst + simp only"
    )

    text = replace_exact(
        text,
        """      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hW0 :""",
        """      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hW0 :""",
        "T7: hFull simp only"
    )

    text = replace_exact(
        text,
        """        simp_rw [hin, ← Finset.mul_sum]
      have hEpq :""",
        """        simp_rw [hin, ← Finset.mul_sum]; rfl
      have hEpq :""",
        "T7: hEab rfl"
    )

    text = replace_exact(
        text,
        """        have h1 : ∀ a b : Fin m, (∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb a) (eb p)) =
            ∑ p : Fin m, c a b * Cdeg c p * Bmat θ (eb a) (eb p) := fun a b =>
          Finset.sum_congr rfl fun p _ => by
            unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by ring""",
        """        have h1 : ∀ a b : Fin m, (∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb a) (eb p)) =
            ∑ p : Fin m, c a b * Cdeg c p * Bmat θ (eb a) (eb p) := fun a b =>
          Finset.sum_congr rfl fun p _ => by
            unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]""",
        "T7: hEap early close"
    )

    text = replace_exact(
        text,
        """          by_cases hp : p = a
          · subst hp; simp
          · simp [hp, Ne.symm hp]
        simp_rw [hin]; simp
      simp_rw [helim]
      have hpt : ∀ a b q : Fin m, c a b * c a q * g4 a b a q =
          (1 / 2) * (c a b * c a q * Bmat θ W W) +
          (c a b * c a q * Bmat θ (eb a) W) +
          (1 / 2) * (c a b * c a q * Bmat θ (eb b) W) + (1 / 2) * (c a b * c a q * Bmat θ (eb q) W) +
          (1 / 2) * (c a b * c a q * Bmat θ (eb a) (eb b)) + (1 / 2) * (c a b * c a q * Bmat θ (eb a) (eb q)) +
          (1 / 4) * (c a b * c a q * Bmat θ (eb b) (eb q)) := fun a b q => by
        rw [hg4_exp, B_wingVec_self, B_symm θ (eb b) (eb a)]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]""",
        """          by_cases hp : p = a
          · subst p; simp
          · simp [hp, Ne.symm hp]
        simp_rw [hin]; simp
      simp_rw [helim]
      have hpt : ∀ a b q : Fin m, c a b * c a q * g4 a b a q =
          (1 / 2) * (c a b * c a q * Bmat θ W W) +
          (c a b * c a q * Bmat θ (eb a) W) +
          (1 / 2) * (c a b * c a q * Bmat θ (eb b) W) + (1 / 2) * (c a b * c a q * Bmat θ (eb q) W) +
          (1 / 2) * (c a b * c a q * Bmat θ (eb a) (eb b)) + (1 / 2) * (c a b * c a q * Bmat θ (eb a) (eb q)) +
          (1 / 4) * (c a b * c a q * Bmat θ (eb b) (eb q)) := fun a b q => by
        rw [hg4_exp, hB_self, B_symm θ (eb b) (eb a)]; ring
      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]""",
        "T7: hEq_ap subst p + hB_self + simp only"
    )

    text = replace_exact(
        text,
        """      have hE : (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin m, c a b * c a q * Bmat θ (eb a) (eb b)) = scCe := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by ring""",
        """      have hE : (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin m, c a b * c a q * Bmat θ (eb a) (eb b)) = scCe := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]""",
        "T7: hEq_ap hE early close"
    )

    text = replace_exact(
        text,
        """          by_cases hp : p = a
          · subst hp
            have hq : ∀ q : Fin m, (if a = a ∧ b = q then c a b * c a q * g4 a b a q else 0) =
                if q = b then c a b ^ 2 * g4 a b a b else 0 := fun q => by
              by_cases hqb : q = b
              · subst hqb; simp [sq]
              · simp [hqb, Ne.symm hqb]
            simp_rw [hq]; simp
          · simp [hp, Ne.symm hp]
        simp_rw [hin]; simp
      simp_rw [helim]
      have hpt : ∀ a b : Fin m, c a b ^ 2 * g4 a b a b =
          (1 / 2) * (c a b ^ 2 * Bmat θ W W) +
          (c a b ^ 2 * Bmat θ (eb a) W) + (c a b ^ 2 * Bmat θ (eb b) W) +
          (c a b ^ 2 * Bmat θ (eb a) (eb b)) := fun a b => by
        rw [hg4_exp, B_wingVec_self, B_wingVec_self, B_symm θ (eb b) (eb a)]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hW2 : (∑ a : Fin m, ∑ b : Fin m, c a b ^ 2 * Bmat θ W W) = sumc2 * Bmat θ W W := by
        simp_rw [← Finset.sum_mul]""",
        """          by_cases hp : p = a
          · subst p
            have hq : ∀ q : Fin m, (if a = a ∧ b = q then c a b * c a q * g4 a b a q else 0) =
                if q = b then c a b ^ 2 * g4 a b a b else 0 := fun q => by
              by_cases hqb : q = b
              · subst q; simp [sq]
              · simp [hqb, Ne.symm hqb]
            simp_rw [hq]; simp
          · simp [hp, Ne.symm hp]
        simp_rw [hin]; simp
      simp_rw [helim]
      have hpt : ∀ a b : Fin m, c a b ^ 2 * g4 a b a b =
          (1 / 2) * (c a b ^ 2 * Bmat θ W W) +
          (c a b ^ 2 * Bmat θ (eb a) W) + (c a b ^ 2 * Bmat θ (eb b) W) +
          (c a b ^ 2 * Bmat θ (eb a) (eb b)) := fun a b => by
        rw [hg4_exp, hB_self, hB_self, B_symm θ (eb b) (eb a)]; ring
      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hW2 : (∑ a : Fin m, ∑ b : Fin m, c a b ^ 2 * Bmat θ W W) = sumc2 * Bmat θ W W := by
        simp_rw [← Finset.sum_mul]; rfl""",
        "T7: hEq_apbq subst p/q + hB_self + simp only + rfl"
    )

    text = replace_exact(
        text,
        """  set E := Evec iW W_wing
  set sumC2 : ℝ := ∑ a : Fin m, Cdeg c a ^ 2""",
        """  set E := Evec iW W_wing
  have hB_self : ∀ x : Fin m, Bmat θ (eb x) (eb x) = 0 := fun x => B_wingVec_self θ iW W_wing x
  set sumC2 : ℝ := ∑ a : Fin m, Cdeg c a ^ 2""",
        "Master: add hB_self"
    )

    text = replace_exact(
        text,
        """    have hUW : ∀ a : Fin m, Cdeg c a * Bmat θ (Uvec iW wp W_wing c alpha a) W =
        Cdeg c a * Bmat θ (y a) W + (1 / 2) * (Cdeg c a ^ 2 * Bmat θ W W) -
        (1 / 2) * Ctot c * (Cdeg c a * Bmat θ (eb a) W) -
        (1 / 2) * (Cdeg c a ^ 2 * Bmat θ (eb a) W) +
        (1 / 2) * (∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W) := fun a => by
      unfold Uvec uNval
      simp only [B_add_left, B_smul_left, B_sum_left, Finset.mul_sum]
      have hinner : (∑ b : Fin m, Cdeg c a * (c a b * Bmat θ (eb b) W)) =
          ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W :=
        Finset.sum_congr rfl fun b _ => by ring
      rw [Finset.mul_sum]
      have hinner2 : (∑ b : Fin m, Cdeg c a * ((1 / 2) * (c a b * Bmat θ (eb b) W))) =
          (1 / 2) * ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      change Cdeg c a * (Bmat θ (y a) W + (1 / 2) * Cdeg c a * Bmat θ W W +
        (1 / 2) * -(Ctot c + Cdeg c a) * Bmat θ (eb a) W +
        (1 / 2) * ∑ b : Fin m, c a b * Bmat θ (eb b) W) = _
      have hring : Cdeg c a * ((1 / 2) * ∑ b : Fin m, c a b * Bmat θ (eb b) W) =
          (1 / 2) * ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W := by
        rw [← mul_assoc, mul_comm (Cdeg c a) (1 / 2), mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun b _ => by ring
      linarith
    simp_rw [hUW, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]""",
        """    have hUW : ∀ a : Fin m, Cdeg c a * Bmat θ (Uvec iW wp W_wing c alpha a) W =
        Cdeg c a * Bmat θ (y a) W + (1 / 2) * (Cdeg c a ^ 2 * Bmat θ W W) -
        (1 / 2) * Ctot c * (Cdeg c a * Bmat θ (eb a) W) -
        (1 / 2) * (Cdeg c a ^ 2 * Bmat θ (eb a) W) +
        (1 / 2) * (∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W) := fun a => by
      have hU : Bmat θ (Uvec iW wp W_wing c alpha a) W =
          Bmat θ (y a) W + (1 / 2) * Cdeg c a * Bmat θ W W +
          (1 / 2) * uNval c a * Bmat θ (eb a) W +
          (1 / 2) * ∑ b : Fin m, c a b * Bmat θ (eb b) W := by
        unfold Uvec; simp only [B_add_left, B_smul_left, B_sum_left]; rfl
      have hring : Cdeg c a * ((1 / 2) * ∑ b : Fin m, c a b * Bmat θ (eb b) W) =
          (1 / 2) * ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W := by
        rw [← mul_assoc, mul_comm (Cdeg c a) (1 / 2), mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hU]; unfold uNval; linear_combination hring
    simp only [hUW, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]""",
        "Master: hUW & hCH"
    )

    text = replace_exact(
        text,
        """      unfold Uvec uNval
      simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, B_sum_left, B_sum_right,
        B_wingVec_self]
      have hsym1 : Bmat θ W (y a) = Bmat θ (y a) W := B_symm θ W (y a)
      have hsym2 : Bmat θ (eb a) (y a) = Bmat θ (y a) (eb a) := B_symm θ (eb a) (y a)
      have hsym3 : Bmat θ W (eb a) = Bmat θ (eb a) W := B_symm θ W (eb a)
      have hsym4 : (∑ b : Fin m, c a b * Bmat θ (eb b) (y a)) =
          ∑ b : Fin m, c a b * Bmat θ (y a) (eb b) :=
        Finset.sum_congr rfl fun b _ => by rw [B_symm θ (eb b) (y a)]
      have hsym5 : (∑ b : Fin m, c a b * Bmat θ W (eb b)) =
          ∑ b : Fin m, c a b * Bmat θ (eb b) W :=
        Finset.sum_congr rfl fun b _ => by rw [B_symm θ W (eb b)]
      have hsym6 : (∑ b : Fin m, c a b * Bmat θ (eb b) (eb a)) =
          ∑ b : Fin m, c a b * Bmat θ (eb a) (eb b) :=
        Finset.sum_congr rfl fun b _ => by rw [B_symm θ (eb b) (eb a)]
      have hmulW : Cdeg c a * (∑ b : Fin m, c a b * Bmat θ (eb b) W) =
          ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have hmulE : Cdeg c a * (∑ b : Fin m, c a b * Bmat θ (eb a) (eb b)) =
          ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb a) (eb b) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have hcc : (∑ b : Fin m, c a b * ∑ d : Fin m, c a d * Bmat θ (eb b) (eb d)) =
          ∑ b : Fin m, ∑ d : Fin m, c a b * c a d * Bmat θ (eb b) (eb d) :=
        Finset.sum_congr rfl fun b _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      rw [hsym1, hsym2, hsym3, hsym4, hsym5, hsym6, hcc]
      linear_combination (1 / 2) * hmulW - (1 / 2) * hmulE
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]""",
        """      have hU_eq : Uvec iW wp W_wing c alpha a =
          fun i => y a i + (1 / 2) * Cdeg c a * W i + (1 / 2) * uNval c a * eb a i +
            (1 / 2) * ∑ b : Fin m, c a b * eb b i := rfl
      rw [hU_eq]
      simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, B_sum_left, B_sum_right,
        hB_self]
      have hsym1 : Bmat θ W (y a) = Bmat θ (y a) W := B_symm θ W (y a)
      have hsym2 : Bmat θ (eb a) (y a) = Bmat θ (y a) (eb a) := B_symm θ (eb a) (y a)
      have hsym3 : Bmat θ W (eb a) = Bmat θ (eb a) W := B_symm θ W (eb a)
      have hsym4 : (∑ b : Fin m, c a b * Bmat θ (eb b) (y a)) =
          ∑ b : Fin m, c a b * Bmat θ (y a) (eb b) :=
        Finset.sum_congr rfl fun b _ => by rw [B_symm θ (eb b) (y a)]
      have hsym6 : (∑ b : Fin m, c a b * Bmat θ (eb b) (eb a)) =
          ∑ b : Fin m, c a b * Bmat θ (eb a) (eb b) :=
        Finset.sum_congr rfl fun b _ => by rw [B_symm θ (eb b) (eb a)]
      have hlast :
          (∑ b : Fin m, c a b *
            (Bmat θ (y a) (eb b) + (1 / 2) * Cdeg c a * Bmat θ W (eb b) +
             (1 / 2) * uNval c a * Bmat θ (eb a) (eb b) +
             (1 / 2) * ∑ d : Fin m, c a d * Bmat θ (eb d) (eb b))) =
          (∑ b : Fin m, c a b * Bmat θ (y a) (eb b)) +
          (1 / 2) * (∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W) +
          (1 / 2) * uNval c a * (∑ b : Fin m, c a b * Bmat θ (eb a) (eb b)) +
          (1 / 2) * (∑ b : Fin m, ∑ d : Fin m, c a b * c a d * Bmat θ (eb b) (eb d)) := by
        have hdist : ∀ b : Fin m,
            c a b * (Bmat θ (y a) (eb b) + (1 / 2) * Cdeg c a * Bmat θ W (eb b) +
              (1 / 2) * uNval c a * Bmat θ (eb a) (eb b) +
              (1 / 2) * ∑ d : Fin m, c a d * Bmat θ (eb d) (eb b)) =
            c a b * Bmat θ (y a) (eb b) +
            (1 / 2) * (c a b * Cdeg c a * Bmat θ (eb b) W) +
            ((1 / 2) * uNval c a) * (c a b * Bmat θ (eb a) (eb b)) +
            (1 / 2) * (∑ d : Fin m, c a b * c a d * Bmat θ (eb b) (eb d)) := fun b => by
          have hinner : c a b * ((1 / 2) * ∑ d : Fin m, c a d * Bmat θ (eb d) (eb b)) =
              (1 / 2) * ∑ d : Fin m, c a b * c a d * Bmat θ (eb b) (eb d) := by
            rw [← mul_assoc, mul_comm (c a b) (1 / 2), mul_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun d _ => by rw [B_symm θ (eb d) (eb b)]; ring
          rw [B_symm θ W (eb b)]
          linear_combination hinner
        simp only [hdist, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hmulW : Cdeg c a * (∑ b : Fin m, c a b * Bmat θ (eb b) W) =
          ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have hmulE : Cdeg c a * (∑ b : Fin m, c a b * Bmat θ (eb a) (eb b)) =
          ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb a) (eb b) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsym1, hsym2, hsym3, hsym4, hsym6, hlast]
      unfold uNval
      linear_combination (1 / 4) * hmulW - (1 / 2) * hmulE
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]""",
        "Master: hUU"
    )

    text = replace_exact(
        text,
        """      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hB_E]""",
        """      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hB_E]""",
        "Master: hT3 hL"
    )

    text = replace_exact(
        text,
        """      by_cases hb : b = a
      · subst hb
        by_cases hd : d = b
        · subst hd; simp [hc_diag]
        · simp [hd, Ne.symm hd]; ring
      · by_cases hd : d = a
        · subst hd; simp [hb, Ne.symm hb]; ring
        · simp [hb, hd, Ne.symm hb, Ne.symm hd, hlin]""",
        """      by_cases hb : b = a
      · subst b
        by_cases hd : d = a
        · subst d; simp [hc_diag]
        · simp [hd, Ne.symm hd]; ring
      · by_cases hd : d = a
        · subst d; simp [hb, Ne.symm hb]; ring
        · simp only [hb, hd, Ne.symm hb, Ne.symm hd, or_self, ↓reduceIte, sub_zero, hlin]""",
        "Master: hT4 hsplit"
    )

    text = replace_exact(
        text,
        """      have hB : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (y a) (eb a)) =
          2 * Ctot c * syea := by
        have hin : ∀ a : Fin m, (∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (y a) (eb a)) =
            2 * Ctot c * Bmat θ (y a) (eb a) := fun a => by
          simp_rw [← Finset.sum_mul, sum_c_double]
        simp_rw [hin, ← Finset.mul_sum]""",
        """      have hB : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (y a) (eb a)) =
          2 * Ctot c * syea := by
        have hin : ∀ a : Fin m, (∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (y a) (eb a)) =
            2 * Ctot c * Bmat θ (y a) (eb a) := fun a => by
          simp_rw [← Finset.sum_mul, sum_c_double]
        simp_rw [hin, ← Finset.mul_sum]; rfl""",
        "Master: hT4 hB rfl"
    )

    text = replace_exact(
        text,
        """        simp_rw [hd, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
      simp_rw [hin, Finset.sum_add_distrib, ← Finset.mul_sum]""",
        """        simp_rw [hd, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
      simp_rw [hin, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl""",
        "Master: hT4 hSub1 rfl"
    )

    text = replace_exact(
        text,
        """    have h2 : (∑ a : Fin m, ∑ b : Fin m, Cdeg c a * Bmat θ (eb a) (eb b)) = sCeE :=
      Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, ← B_sum_right]; rfl""",
        """    have h2 : (∑ a : Fin m, Cdeg c a * ∑ b : Fin m, Bmat θ (eb a) (eb b)) = sCeE :=
      Finset.sum_congr rfl fun a _ => by rw [← B_sum_right]; rfl""",
        "Master: hT5 h2"
    )

    text = replace_exact(
        text,
        """      by_cases hb : b = a
      · subst hb
        by_cases hd : d = b
        · subst hd; simp [hc_diag]
        · simp [hd, Ne.symm hd, B_wingVec_self]
      · by_cases hd : d = a
        · subst hd; simp [hb, Ne.symm hb, B_wingVec_self]
        · simp [hb, hd, Ne.symm hb, Ne.symm hd, hlin]""",
        """      by_cases hb : b = a
      · subst b
        by_cases hd : d = a
        · subst d; simp [hc_diag]
        · rw [hB_self]; simp [hd, Ne.symm hd]; ring
      · by_cases hd : d = a
        · subst d; rw [hB_self]; simp [hb, Ne.symm hb]; ring
        · simp only [hb, hd, Ne.symm hb, Ne.symm hd, or_self, ↓reduceIte, sub_zero, hlin]""",
        "Master: hT6 hsplit"
    )

    text = replace_exact(
        text,
        """        have hin : ∀ a : Fin m, (∑ b : Fin m, ∑ d : Fin m, uNval c a * c b d * Bmat θ (eb a) (eb b)) =
            ∑ b : Fin m, uNval c a * Cdeg c b * Bmat θ (eb a) (eb b) := fun a =>
          Finset.sum_congr rfl fun b _ => by
            unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ => by ring""",
        """        have hin : ∀ a : Fin m, (∑ b : Fin m, ∑ d : Fin m, uNval c a * c b d * Bmat θ (eb a) (eb b)) =
            ∑ b : Fin m, uNval c a * Cdeg c b * Bmat θ (eb a) (eb b) := fun a =>
          Finset.sum_congr rfl fun b _ => by
            unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]""",
        "Master: hT6 hB early close"
    )

    text = replace_exact(
        text,
        """      (by rw [← B_symm]; exact hU_orth a)""",
        """      (by exact (B_symm θ _ _).trans (hU_orth a))""",
        "Main theorem: B_symm (line 1720)"
    )

    return text


def main():
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("hodge40.lean")
    if not target.exists():
        raise SystemExit(f"File not found: {target}")
    backup = target.with_suffix(".lean.bak")
    shutil.copy2(target, backup)
    original = target.read_text(encoding="utf-8")
    patched = patch_hodge40(original)
    target.write_text(patched, encoding="utf-8")
    print(f"[OK] Backed up original to {backup}")
    print(f"[OK] Patched {target}: {len(original.splitlines())} -> {len(patched.splitlines())} lines.")


if __name__ == "__main__":
    main()
