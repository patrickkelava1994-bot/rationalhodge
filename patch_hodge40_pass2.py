#!/usr/bin/env python3
"""
patch_hodge40_pass2.py
======================
Final surgical pass on the 1978-line `hodge40.lean` to eliminate all remaining
errors & unused-simp-arg warnings under Lean 4.34.0-rc2:
  1. Lines 132-148: remove redundant `; ring` / `ring` where `simp`/`rw` closed
     the goal, and drop unused `Ne.symm had` / `had` simp args.
  2. Line 831: `simp [B_wingVec_self]` -> `simp [hB_self]`.
  3. Lines 994-1011 (`T7_expand` `hsplit`): unfold `W, eb` via `dsimp only [W, eb]`
     so `spineK7` matches `f2..f4`, and clean unused simp args.
  4. Lines 1022-1026 (`T7_expand` `hS2`): `rcases h2 with ⟨hp, hq⟩; subst p; subst q`
     so `a` and `b` stay in scope.
  5. Lines 1158-1168 (`T7_expand` `hIE`): remove redundant `; ring` and unused simp args.
  6. Line 1316 (`T7_expand` `hEq_ap` `hC`): remove redundant `; ring` after `rw [hc_symm b a]`.
  7. Line 1371 (`T7_expand` `hEq_apbq` `helim`): use `rw [Finset.sum_congr rfl fun q _ => hq q]; simp`.
  8. Lines 1723, 1725 (`hT6` `hsplit`): remove redundant `; ring` after `simp`.
  9. Lines 1822-1825 (`spine_master_quad_identity`): fold `hT7'` and `hC0_eq`
     into the local `set` atoms before `ring`.

Usage:
    python3 patch_hodge40_pass2.py [hodge40.lean]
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


def patch_pass2(text: str) -> str:
    # 1. Lines 130-148: hrect hterm
    text = replace_exact(
        text,
        """          · by_cases hqa : q = a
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
        """          · by_cases hqa : q = a
            · subst q; simp [hγ_diag, had]
            · simp [flip0, flip1, flip2, hqa, hqd, had]
        · by_cases hpd : p = d
          · subst p
            by_cases hqa : q = a
            · subst q
              simp [flip0, flip1, flip2, had, Ne.symm had]
              rw [hγ_symm d a 0 0, hγ_symm d a 1 1, hγ_symm d a 0 1, hγ_symm d a 1 0]
            · by_cases hqd : q = d
              · subst q; simp [hγ_diag, Ne.symm had]
              · simp [flip0, flip1, flip2, hqa, hqd, Ne.symm had]
          · by_cases hqa : q = a
            · subst q; simp [flip0, flip1, flip2, hpa, hpd, had]
            · by_cases hqd : q = d
              · subst q; simp [flip0, flip1, flip2, hpa, hpd, Ne.symm had]
              · simp [flip0, flip1, flip2, hpa, hpd, hqa, hqd]""",
        "1. Lines 132-148: hrect hterm"
    )

    # 2. Line 831: hc3_b
    text = replace_exact(
        text,
        """    have hc3_b : (∑ b : Fin m, c a b * (Bmat θ (eb a) (eb a) + Bmat θ (eb b) (eb a))) =
        ∑ b : Fin m, c a b * Bmat θ (eb b) (eb a) := by
      simp [B_wingVec_self]""",
        """    have hc3_b : (∑ b : Fin m, c a b * (Bmat θ (eb a) (eb a) + Bmat θ (eb b) (eb a))) =
        ∑ b : Fin m, c a b * Bmat θ (eb b) (eb a) := by
      simp [hB_self]""",
        "2. Line 831: hc3_b hB_self"
    )

    # 3. Lines 994-1011: T7_expand hsplit
    text = replace_exact(
        text,
        """      · unfold spineK7 f2 f3ap f3aq f3bp f3bq f4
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
              · simp [hab, hpq, hap, haq, hbp, hbq]""",
        """      · unfold spineK7 f2 f3ap f3aq f3bp f3bq f4
        dsimp only [W, eb]
        by_cases hap : a = p
        · subst p
          by_cases hbq : b = q
          · subst q; simp [hab, Ne.symm hab]
          · simp [hab, hpq, hbq, Ne.symm hab]
        · by_cases haq : a = q
          · subst q
            by_cases hbp : b = p
            · subst p; simp [hab, Ne.symm hab]
            · simp [hab, hpq, hap, hbp, Ne.symm hab]
          · by_cases hbp : b = p
            · subst p; simp [hab, hpq, haq]
            · by_cases hbq : b = q
              · subst q; simp [hab, hpq, hap, hbp]
              · simp [hab, hpq, hap, haq, hbp, hbq]""",
        "3. Lines 994-1011: T7 hsplit dsimp only [W, eb]"
    )

    # 4. Lines 1021-1026: T7 hS2 rcases direction
    text = replace_exact(
        text,
        """      · by_cases h1 : p = a ∧ q = b
        · rcases h1 with ⟨rfl, rfl⟩; simp [hab, Ne.symm hab, sq]
        · by_cases h2 : p = b ∧ q = a
          · rcases h2 with ⟨rfl, rfl⟩
            have hne : ¬(a = b ∧ b = a) := fun h => hab h.1
            simp [hne, hc_symm b a, sq]""",
        """      · by_cases h1 : p = a ∧ q = b
        · rcases h1 with ⟨hp, hq⟩; subst p; subst q; simp [hab, Ne.symm hab, sq]
        · by_cases h2 : p = b ∧ q = a
          · rcases h2 with ⟨hp, hq⟩; subst p; subst q
            have hne : ¬(a = b ∧ b = a) := fun h => hab h.1
            simp [hne, hc_symm b a, sq]""",
        "4. Lines 1021-1026: T7 hS2 subst p/q"
    )

    # 5. Lines 1155-1169: T7 hS4 hIE
    text = replace_exact(
        text,
        """          by_cases hap : a = p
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
                · simp [hap, haq, hbp, hbq]""",
        """          by_cases hap : a = p
          · subst p
            by_cases hbq : b = q
            · subst q; simp [hab, Ne.symm hab]
            · simp [hpq, hbq, Ne.symm hab]
          · by_cases haq : a = q
            · subst q
              by_cases hbp : b = p
              · subst p; simp [hab, Ne.symm hab]
              · simp [hap, hbp, Ne.symm hab]
            · by_cases hbp : b = p
              · subst p; simp [hab, hpq, haq]
              · by_cases hbq : b = q
                · subst q; simp [hab, hap, hbp]
                · simp [hap, haq, hbp, hbq]""",
        "5. Lines 1155-1169: T7 hIE"
    )

    # 6. Line 1316: T7 hEq_ap hC
    text = replace_exact(
        text,
        """        have h1 : ∀ a b : Fin m, (∑ q : Fin m, c a b * c a q * Bmat θ (eb b) W) =
            c b a * Cdeg c a * Bmat θ (eb b) W := fun a b => by
          unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by rw [hc_symm b a]; ring""",
        """        have h1 : ∀ a b : Fin m, (∑ q : Fin m, c a b * c a q * Bmat θ (eb b) W) =
            c b a * Cdeg c a * Bmat θ (eb b) W := fun a b => by
          unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by rw [hc_symm b a]""",
        "6. Line 1316: T7 hC"
    )

    # 7. Line 1371: T7 hEq_apbq helim
    text = replace_exact(
        text,
        """            have hq : ∀ q : Fin m, (if a = a ∧ b = q then c a b * c a q * g4 a b a q else 0) =
                if q = b then c a b ^ 2 * g4 a b a b else 0 := fun q => by
              by_cases hqb : q = b
              · subst q; simp [sq]
              · simp [hqb, Ne.symm hqb]
            simp_rw [hq]; simp""",
        """            have hq : ∀ q : Fin m, (if a = a ∧ b = q then c a b * c a q * g4 a b a q else 0) =
                if q = b then c a b ^ 2 * g4 a b a b else 0 := fun q => by
              by_cases hqb : q = b
              · subst q; simp [sq]
              · simp [hqb, Ne.symm hqb]
            rw [Finset.sum_congr rfl fun q _ => hq q]; simp""",
        "7. Line 1371: T7 hEq_apbq helim"
    )

    # 8. Lines 1723, 1725: hT6 hsplit
    text = replace_exact(
        text,
        """      by_cases hb : b = a
      · subst b
        by_cases hd : d = a
        · subst d; simp [hc_diag]
        · rw [hB_self]; simp [hd, Ne.symm hd]; ring
      · by_cases hd : d = a
        · subst d; rw [hB_self]; simp [hb, Ne.symm hb]; ring
        · simp only [hb, hd, Ne.symm hb, Ne.symm hd, or_self, ↓reduceIte, sub_zero, hlin]""",
        """      by_cases hb : b = a
      · subst b
        by_cases hd : d = a
        · subst d; simp [hc_diag]
        · rw [hB_self]; simp [hd, Ne.symm hd]
      · by_cases hd : d = a
        · subst d; rw [hB_self]; simp [hb, Ne.symm hb]
        · simp only [hb, hd, Ne.symm hb, Ne.symm hd, or_self, ↓reduceIte, sub_zero, hlin]""",
        "8. Lines 1723-1725: hT6 hsplit"
    )

    # 9. Lines 1822-1825: spine_master_quad_identity final closure
    text = replace_exact(
        text,
        """  rw [Finset.sum_neg_distrib, hT2, hT3, hT4, hT5, hT6, hT7, hCH, hUU]
  unfold spineConst0
  change _ = 2 * Ctot c * (XP - (1 / 2) * Ctot c * Bmat θ W W + (1 / 2) * syea + (1 / 8) * sce) - _
  ring""",
        """  have hT7' :
      (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        c a b * c p q * spineK7 θ iW wp W_wing a b p q) =
      ((1 / 2) * Ctot c ^ 2 - (1 / 2) * sumC2 + (1 / 4) * sumc2) * Bmat θ W W +
      Ctot c * sCeW - scCeW + (1 / 4) * Ctot c * sce + (1 / 4) * sCCe - (1 / 4) * sccbd := hT7
  have hC0_eq : spineConst0 θ iW wp W_wing XP c alpha =
      XP - (1 / 2) * Ctot c * Bmat θ W W + (1 / 2) * syea + (1 / 8) * sce := rfl
  rw [Finset.sum_neg_distrib, hT2, hT3, hT4, hT5, hT6, hT7', hCH, hUU, hC0_eq]
  ring""",
        "9. Lines 1822-1825: spine_master_quad_identity final ring"
    )

    return text


def main():
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("hodge40.lean")
    if not target.exists():
        raise SystemExit(f"File not found: {target}")
    backup = target.with_suffix(".lean.bak2")
    shutil.copy2(target, backup)
    original = target.read_text(encoding="utf-8")
    patched = patch_pass2(original)
    target.write_text(patched, encoding="utf-8")
    print(f"[OK] Backed up to {backup}")
    print(f"[OK] Applied pass 2 to {target}: {len(original.splitlines())} -> {len(patched.splitlines())} lines.")


if __name__ == "__main__":
    main()
