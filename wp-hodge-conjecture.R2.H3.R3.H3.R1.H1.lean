import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H3_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R2.H3.R3.H3.R1.H1

/-!
# Unconditional Prism Chain-Homotopy Homology Transport (`R2.H3.R3.H3.R1.H1`)

Proves `OMA.R_wp_hodge_conjecture_R2_H3_R3_H3_R1.H1` for every `TopologicalSpace E` and every
homological degree `j : ℕ` (including `j = 0`):
given subsets `X, T, W ⊆ E` and any continuous homotopy `H : C(↥(Set.Icc (0 : ℝ) 1) × E, E)`
mapping `[0, 1] × W` into `X`, fixing `W` at `t = 0`, and mapping `W` into `T` at `t = 1`,
the `(j + 1)`-prism operator `prismChain j H` constructs for every `j`-cycle `u` in `W` a
homologous `j`-cycle `a = push(H₁) u` in `T` and a `(j + 1)`-chain `b = - prismChain j H u` in `X`
satisfying `boundary j b = u - a`.
-/

namespace WP.PrismHomotopyTransport

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators Classical

section SimplicialPrism

private def collapse {j : ℕ} (p : Fin (j + 1)) (r : Fin (j + 2)) : Fin (j + 1) :=
  if h : r.val ≤ p.val then ⟨r.val, Nat.lt_of_le_of_lt h p.isLt⟩
  else ⟨r.val - 1, by omega⟩

private theorem val_collapse {j : ℕ} (p : Fin (j + 1)) (r : Fin (j + 2)) :
    (collapse p r).val = if r.val ≤ p.val then r.val else r.val - 1 := by
  unfold collapse
  split_ifs <;> rfl

private theorem val_succAbove {m : ℕ} (p : Fin (m + 2)) (x : Fin (m + 1)) :
    (p.succAbove x).val = if x.val < p.val then x.val else x.val + 1 := by
  unfold Fin.succAbove
  by_cases h : x.castSucc < p
  · rw [if_pos h, Fin.val_castSucc]
    have h' : x.val < p.val := h
    rw [if_pos h']
  · rw [if_neg h, Fin.val_succ]
    have h' : ¬ x.val < p.val := h
    rw [if_neg h']

private def upperVal {j : ℕ} (p : Fin (j + 1)) (w : BarySimplex (j + 1)) : ℝ :=
  ∑ r : Fin (j + 2), if p.val < r.val then w.val r else 0

private theorem upperVal_mem_Icc {j : ℕ} (p : Fin (j + 1)) (w : BarySimplex (j + 1)) :
    upperVal p w ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun r _ => by split_ifs; exact w.2.1 r; exact le_rfl, ?_⟩
  calc
    upperVal p w ≤ ∑ r : Fin (j + 2), w.val r :=
      Finset.sum_le_sum fun r _ => by split_ifs; exact le_rfl; exact w.2.1 r
    _ = 1 := w.2.2

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem continuous_upperVal {j : ℕ} (p : Fin (j + 1)) :
    Continuous (upperVal p) := by
  unfold upperVal
  refine continuous_finset_sum_real Finset.univ
    (fun (r : Fin (j + 2)) (w : BarySimplex (j + 1)) => if p.val < r.val then w.val r else 0)
    fun r _ => ?_
  by_cases h : p.val < r.val
  · simp only [if_pos h]
    exact (continuous_apply r).comp continuous_subtype_val
  · simp only [if_neg h]
    exact continuous_const

private def upperTime {j : ℕ} (p : Fin (j + 1)) :
    C(BarySimplex (j + 1), ↥(Set.Icc (0 : ℝ) 1)) :=
  ContinuousMap.mk
    (fun w => ⟨upperVal p w, upperVal_mem_Icc p w⟩)
    ((continuous_upperVal p).subtype_mk (upperVal_mem_Icc p))

private noncomputable def collapseMap {j : ℕ} (p : Fin (j + 1)) :
    C(BarySimplex (j + 1), BarySimplex j) :=
  ContinuousMap.mk
    (_root_.stdSimplex.map (collapse p))
    (_root_.stdSimplex.continuous_map (collapse p))

private noncomputable def prismSimplex {j : ℕ} {E : Type*} [TopologicalSpace E]
    (H : C(↥(Set.Icc (0 : ℝ) 1) × E, E)) (s : Simplex j E) (p : Fin (j + 1)) :
    Simplex (j + 1) E :=
  H.comp ((upperTime p).prodMk (s.comp (collapseMap p)))

private noncomputable def prismChain (j : ℕ) {E : Type*} [TopologicalSpace E]
    (H : C(↥(Set.Icc (0 : ℝ) 1) × E, E)) : Chain j E →ₗ[ℚ] Chain (j + 1) E :=
  Finsupp.linearCombination ℚ fun s =>
    ∑ p : Fin (j + 1), Finsupp.single (prismSimplex H s p) ((-1 : ℚ) ^ p.val)

private noncomputable def sliceMap {E : Type*} [TopologicalSpace E]
    (H : C(↥(Set.Icc (0 : ℝ) 1) × E, E)) (t : ↥(Set.Icc (0 : ℝ) 1)) : C(E, E) :=
  H.comp ((ContinuousMap.const E t).prodMk (ContinuousMap.id E))

private noncomputable def pushChain {j : ℕ} {E : Type*} [TopologicalSpace E]
    (φ : C(E, E)) : Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s => Finsupp.single (φ.comp s) (1 : ℚ)

private theorem pushChain_single {j : ℕ} {E : Type*} [TopologicalSpace E]
    (φ : C(E, E)) (s : Simplex j E) (q : ℚ) :
    pushChain φ (Finsupp.single s q) = Finsupp.single (φ.comp s) q := by
  simp [pushChain, Finsupp.linearCombination_single]

private theorem pushChain_boundary {k : ℕ} {E : Type*} [TopologicalSpace E]
    (φ : C(E, E)) (c : Chain (k + 1) E) :
    pushChain φ (boundary k c) = boundary k (pushChain φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [boundary, pushChain_single, Finsupp.linearCombination_single, map_smul, map_sum]
    rfl

private theorem stdSimplex_map_val {a b : ℕ}
    (f : Fin (a + 1) → Fin (b + 1)) (u : BarySimplex a) (r : Fin (b + 1)) :
    (_root_.stdSimplex.map f u).val r =
      ∑ x : Fin (a + 1), if f x = r then u.val x else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ f u.val) r = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

private theorem stdSimplex_map_id {m : ℕ} (u : BarySimplex m) :
    _root_.stdSimplex.map (fun a : Fin (m + 1) => a) u = u := by
  apply Subtype.ext
  funext r
  rw [stdSimplex_map_val]
  simp

private theorem stdSimplex_map_comp {a b c : ℕ}
    (f : Fin (b + 1) → Fin (c + 1)) (g : Fin (a + 1) → Fin (b + 1)) (u : BarySimplex a) :
    _root_.stdSimplex.map f (_root_.stdSimplex.map g u) = _root_.stdSimplex.map (f ∘ g) u := by
  apply Subtype.ext
  funext r
  simp only [stdSimplex_map_val, Function.comp_apply]
  calc
    (∑ y : Fin (b + 1), if f y = r then ∑ x : Fin (a + 1), (if g x = y then u.val x else 0) else 0)
        = ∑ y : Fin (b + 1), ∑ x : Fin (a + 1),
            if g x = y then (if f y = r then u.val x else 0) else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hfy : f y = r <;> simp [hfy]
    _ = ∑ x : Fin (a + 1), ∑ y : Fin (b + 1),
            if g x = y then (if f y = r then u.val x else 0) else 0 :=
          Finset.sum_comm
    _ = ∑ x : Fin (a + 1), if f (g x) = r then u.val x else 0 := by
          refine Finset.sum_congr rfl fun x _ => by simp

private theorem upperVal_map {j m : ℕ} (p : Fin (j + 1)) (g : Fin (m + 1) → Fin (j + 2))
    (u : BarySimplex m) :
    upperVal p (_root_.stdSimplex.map g u) =
      ∑ x : Fin (m + 1), if p.val < (g x).val then u.val x else 0 := by
  simp only [upperVal, stdSimplex_map_val]
  calc
    (∑ r : Fin (j + 2), if p.val < r.val then ∑ x : Fin (m + 1), (if g x = r then u.val x else 0) else 0)
        = ∑ r : Fin (j + 2), ∑ x : Fin (m + 1),
            if g x = r then (if p.val < r.val then u.val x else 0) else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hpr : p.val < r.val <;> simp [hpr]
    _ = ∑ x : Fin (m + 1), ∑ r : Fin (j + 2),
            if g x = r then (if p.val < r.val then u.val x else 0) else 0 :=
          Finset.sum_comm
    _ = ∑ x : Fin (m + 1), if p.val < (g x).val then u.val x else 0 := by
          refine Finset.sum_congr rfl fun x _ => by simp

private theorem collapse_succAbove_castSucc {j : ℕ} (p : Fin (j + 1)) :
    collapse p ∘ p.castSucc.succAbove = fun x : Fin (j + 1) => x := by
  funext x
  apply Fin.ext
  simp only [Function.comp_apply]
  rw [val_collapse, val_succAbove, Fin.val_castSucc]
  split_ifs <;> omega

private theorem collapse_succAbove_succ {j : ℕ} (p : Fin (j + 1)) :
    collapse p ∘ p.succ.succAbove = fun x : Fin (j + 1) => x := by
  funext x
  apply Fin.ext
  simp only [Function.comp_apply]
  rw [val_collapse, val_succAbove, Fin.val_succ]
  split_ifs <;> omega

private theorem prism_face_top {j : ℕ} {E : Type*} [TopologicalSpace E]
    (H : C(↥(Set.Icc (0 : ℝ) 1) × E, E)) (s : Simplex j E) :
    simplexFace (prismSimplex H s (0 : Fin (j + 1))) (0 : Fin (j + 2)) =
      (sliceMap H ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩).comp s := by
  ext u
  change H (upperTime 0 (_root_.stdSimplex.map (0 : Fin (j + 2)).succAbove u),
      s (_root_.stdSimplex.map (collapse 0) (_root_.stdSimplex.map (0 : Fin (j + 2)).succAbove u))) =
    H (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, s u)
  have h0 : (0 : Fin (j + 2)) = (0 : Fin (j + 1)).castSucc := rfl
  have hmap : _root_.stdSimplex.map (collapse (0 : Fin (j + 1)))
      (_root_.stdSimplex.map (0 : Fin (j + 2)).succAbove u) = u := by
    rw [stdSimplex_map_comp, h0, collapse_succAbove_castSucc, stdSimplex_map_id]
  have htime : upperTime (0 : Fin (j + 1))
      (_root_.stdSimplex.map (0 : Fin (j + 2)).succAbove u) =
      ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := by
    apply Subtype.ext
    change upperVal (0 : Fin (j + 1)) (_root_.stdSimplex.map (0 : Fin (j + 2)).succAbove u) = 1
    rw [upperVal_map]
    have hall : ∀ x : Fin (j + 1), (0 : Fin (j + 1)).val < ((0 : Fin (j + 2)).succAbove x).val := by
      intro x
      rw [val_succAbove, Fin.val_zero, Fin.val_zero]
      split_ifs <;> omega
    simp only [hall, ↓reduceIte, u.2.2]
  rw [hmap, htime]

private theorem prism_face_bot {j : ℕ} {E : Type*} [TopologicalSpace E]
    (H : C(↥(Set.Icc (0 : ℝ) 1) × E, E)) (s : Simplex j E) :
    simplexFace (prismSimplex H s (Fin.last j)) (Fin.last (j + 1)) =
      (sliceMap H ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).comp s := by
  ext u
  change H (upperTime (Fin.last j) (_root_.stdSimplex.map (Fin.last (j + 1)).succAbove u),
      s (_root_.stdSimplex.map (collapse (Fin.last j))
          (_root_.stdSimplex.map (Fin.last (j + 1)).succAbove u))) =
    H (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, s u)
  have hlast : (Fin.last (j + 1)) = (Fin.last j).succ := by
    apply Fin.ext; simp [Fin.last]
  have hmap : _root_.stdSimplex.map (collapse (Fin.last j))
      (_root_.stdSimplex.map (Fin.last (j + 1)).succAbove u) = u := by
    rw [stdSimplex_map_comp, hlast, collapse_succAbove_succ, stdSimplex_map_id]
  have htime : upperTime (Fin.last j)
      (_root_.stdSimplex.map (Fin.last (j + 1)).succAbove u) =
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := by
    apply Subtype.ext
    change upperVal (Fin.last j) (_root_.stdSimplex.map (Fin.last (j + 1)).succAbove u) = 0
    rw [upperVal_map]
    apply Finset.sum_eq_zero
    intro x _
    have hnot : ¬ ((Fin.last j).val < ((Fin.last (j + 1)).succAbove x).val) := by
      rw [val_succAbove, Fin.val_last, Fin.val_last]
      split_ifs <;> omega
    exact if_neg hnot
  rw [hmap, htime]

private theorem prism_face_diag_cancel {k : ℕ} {E : Type*} [TopologicalSpace E]
    (H : C(↥(Set.Icc (0 : ℝ) 1) × E, E)) (s : Simplex (k + 1) E) (q : Fin (k + 1)) :
    simplexFace (prismSimplex H s q.castSucc) q.castSucc.succ =
      simplexFace (prismSimplex H s q.succ) q.succ.castSucc := by
  ext u
  change H (upperTime q.castSucc (_root_.stdSimplex.map q.castSucc.succ.succAbove u),
      s (_root_.stdSimplex.map (collapse q.castSucc)
          (_root_.stdSimplex.map q.castSucc.succ.succAbove u))) =
    H (upperTime q.succ (_root_.stdSimplex.map q.succ.castSucc.succAbove u),
      s (_root_.stdSimplex.map (collapse q.succ)
          (_root_.stdSimplex.map q.succ.castSucc.succAbove u)))
  have hmap1 : _root_.stdSimplex.map (collapse q.castSucc)
      (_root_.stdSimplex.map q.castSucc.succ.succAbove u) = u := by
    rw [stdSimplex_map_comp, collapse_succAbove_succ, stdSimplex_map_id]
  have hmap2 : _root_.stdSimplex.map (collapse q.succ)
      (_root_.stdSimplex.map q.succ.castSucc.succAbove u) = u := by
    rw [stdSimplex_map_comp, collapse_succAbove_castSucc, stdSimplex_map_id]
  have htime : upperTime q.castSucc (_root_.stdSimplex.map q.castSucc.succ.succAbove u) =
      upperTime q.succ (_root_.stdSimplex.map q.succ.castSucc.succAbove u) := by
    apply Subtype.ext
    change upperVal q.castSucc (_root_.stdSimplex.map q.castSucc.succ.succAbove u) =
      upperVal q.succ (_root_.stdSimplex.map q.succ.castSucc.succAbove u)
    rw [upperVal_map, upperVal_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : q.castSucc.val < (q.castSucc.succ.succAbove x).val ↔
        q.succ.val < (q.succ.castSucc.succAbove x).val := by
      simp only [val_succAbove, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    by_cases h : q.succ.val < (q.succ.castSucc.succAbove x).val
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  rw [hmap1, hmap2, htime]

private theorem prism_face_offDiag_le {k : ℕ} {E : Type*} [TopologicalSpace E]
    (H : C(↥(Set.Icc (0 : ℝ) 1) × E, E)) (s : Simplex (k + 1) E)
    (q : Fin (k + 1)) (r : Fin (k + 2)) (hrq : r.val ≤ q.val) :
    simplexFace (prismSimplex H s q.succ) r.castSucc =
      prismSimplex H (simplexFace s r) q := by
  ext u
  change H (upperTime q.succ (_root_.stdSimplex.map r.castSucc.succAbove u),
      s (_root_.stdSimplex.map (collapse q.succ)
          (_root_.stdSimplex.map r.castSucc.succAbove u))) =
    H (upperTime q u,
      s (_root_.stdSimplex.map r.succAbove (_root_.stdSimplex.map (collapse q) u)))
  have hcol : collapse q.succ ∘ r.castSucc.succAbove = r.succAbove ∘ collapse q := by
    funext x
    apply Fin.ext
    simp only [Function.comp_apply]
    rw [val_collapse, val_succAbove, val_succAbove, val_collapse,
      Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  have hmap : _root_.stdSimplex.map (collapse q.succ)
      (_root_.stdSimplex.map r.castSucc.succAbove u) =
      _root_.stdSimplex.map r.succAbove (_root_.stdSimplex.map (collapse q) u) := by
    rw [stdSimplex_map_comp, stdSimplex_map_comp, hcol]
  have htime : upperTime q.succ (_root_.stdSimplex.map r.castSucc.succAbove u) = upperTime q u := by
    apply Subtype.ext
    change upperVal q.succ (_root_.stdSimplex.map r.castSucc.succAbove u) = upperVal q u
    rw [upperVal_map, upperVal]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : q.succ.val < (r.castSucc.succAbove x).val ↔ q.val < x.val := by
      rw [val_succAbove, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    by_cases h : q.val < x.val
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  rw [hmap, htime]

private theorem prism_face_offDiag_gt {k : ℕ} {E : Type*} [TopologicalSpace E]
    (H : C(↥(Set.Icc (0 : ℝ) 1) × E, E)) (s : Simplex (k + 1) E)
    (q : Fin (k + 1)) (r : Fin (k + 2)) (hqr : q.val < r.val) :
    simplexFace (prismSimplex H s q.castSucc) r.succ =
      prismSimplex H (simplexFace s r) q := by
  ext u
  change H (upperTime q.castSucc (_root_.stdSimplex.map r.succ.succAbove u),
      s (_root_.stdSimplex.map (collapse q.castSucc)
          (_root_.stdSimplex.map r.succ.succAbove u))) =
    H (upperTime q u,
      s (_root_.stdSimplex.map r.succAbove (_root_.stdSimplex.map (collapse q) u)))
  have hcol : collapse q.castSucc ∘ r.succ.succAbove = r.succAbove ∘ collapse q := by
    funext x
    apply Fin.ext
    simp only [Function.comp_apply]
    rw [val_collapse, val_succAbove, val_succAbove, val_collapse,
      Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  have hmap : _root_.stdSimplex.map (collapse q.castSucc)
      (_root_.stdSimplex.map r.succ.succAbove u) =
      _root_.stdSimplex.map r.succAbove (_root_.stdSimplex.map (collapse q) u) := by
    rw [stdSimplex_map_comp, stdSimplex_map_comp, hcol]
  have htime : upperTime q.castSucc (_root_.stdSimplex.map r.succ.succAbove u) = upperTime q u := by
    apply Subtype.ext
    change upperVal q.castSucc (_root_.stdSimplex.map r.succ.succAbove u) = upperVal q u
    rw [upperVal_map, upperVal]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : q.castSucc.val < (r.succ.succAbove x).val ↔ q.val < x.val := by
      rw [val_succAbove, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    by_cases h : q.val < x.val
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  rw [hmap, htime]

private def prismIndexEquiv (k : ℕ) :
    ((Fin (k + 2) ⊕ Fin (k + 2)) ⊕ (Fin (k + 1) × Fin (k + 2))) ≃
      (Fin (k + 2) × Fin (k + 3)) where
  toFun
    | .inl (.inl p) => (p, p.castSucc)
    | .inl (.inr p) => (p, p.succ)
    | .inr (q, r) => if r.val ≤ q.val then (q.succ, r.castSucc) else (q.castSucc, r.succ)
  invFun pi :=
    if h1 : pi.2.val = pi.1.val then
      .inl (.inl pi.1)
    else if h2 : pi.2.val = pi.1.val + 1 then
      .inl (.inr pi.1)
    else if h3 : pi.2.val < pi.1.val then
      .inr (⟨pi.1.val - 1, by omega⟩, ⟨pi.2.val, by omega⟩)
    else
      .inr (⟨pi.1.val, by omega⟩, ⟨pi.2.val - 1, by omega⟩)
  left_inv x := by
    rcases x with (p | p) | ⟨q, r⟩
    · dsimp only [Fin.val_castSucc]
      rw [dif_pos rfl]
    · have hne : p.val + 1 ≠ p.val := by omega
      dsimp only [Fin.val_succ]
      rw [dif_neg hne, dif_pos rfl]
    · by_cases hrq : r.val ≤ q.val
      · have h1 : r.val ≠ q.val + 1 := by omega
        have h2 : r.val ≠ q.val + 1 + 1 := by omega
        have h3 : r.val < q.val + 1 := by omega
        dsimp only
        rw [if_pos hrq]
        dsimp only [Fin.val_castSucc, Fin.val_succ]
        rw [dif_neg h1, dif_neg h2, dif_pos h3]
        exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl))
      · have h1 : r.val + 1 ≠ q.val := by omega
        have h2 : r.val + 1 ≠ q.val + 1 := by omega
        have h3 : ¬ (r.val + 1 < q.val) := by omega
        dsimp only
        rw [if_neg hrq]
        dsimp only [Fin.val_castSucc, Fin.val_succ]
        rw [dif_neg h1, dif_neg h2, dif_neg h3]
        exact congrArg Sum.inr (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega)))
  right_inv pi := by
    rcases pi with ⟨p, i⟩
    by_cases h1 : i.val = p.val
    · dsimp only
      rw [dif_pos h1]
      exact Prod.ext rfl (Fin.ext h1.symm)
    · by_cases h2 : i.val = p.val + 1
      · dsimp only
        rw [dif_neg h1, dif_pos h2]
        exact Prod.ext rfl (Fin.ext h2.symm)
      · by_cases h3 : i.val < p.val
        · have hrq : i.val ≤ p.val - 1 := by omega
          dsimp only
          rw [dif_neg h1, dif_neg h2, dif_pos h3]
          dsimp only
          rw [if_pos hrq]
          exact Prod.ext (Fin.ext (by dsimp only [Fin.val_succ]; omega)) (Fin.ext rfl)
        · have hnrq : ¬ (i.val - 1 ≤ p.val) := by omega
          dsimp only
          rw [dif_neg h1, dif_neg h2, dif_neg h3]
          dsimp only
          rw [if_neg hnrq]
          exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only [Fin.val_succ]; omega))

private theorem boundary_prismChain_zero {E : Type*} [TopologicalSpace E]
    (H : C(↥(Set.Icc (0 : ℝ) 1) × E, E)) (c : Chain 0 E) :
    boundary 0 (prismChain 0 H c) =
      pushChain (sliceMap H ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩) c -
      pushChain (sliceMap H ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single s a =>
    have hsa : Finsupp.single s a = a • Finsupp.single s (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hsa, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    rw [prismChain, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_one,
      Fin.val_zero, pow_zero, boundary, Finsupp.linearCombination_single, one_smul,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      pushChain_single, pushChain_single]
    have htop := prism_face_top H s
    have hbot : simplexFace (prismSimplex H s (0 : Fin 1)) (1 : Fin 2) =
        (sliceMap H ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).comp s :=
      prism_face_bot H s
    rw [htop, hbot, sub_eq_add_neg, ← Finsupp.single_neg]

private theorem boundary_prismChain_succ (k : ℕ) {E : Type*} [TopologicalSpace E]
    (H : C(↥(Set.Icc (0 : ℝ) 1) × E, E)) (c : Chain (k + 1) E) :
    boundary (k + 1) (prismChain (k + 1) H c) =
      pushChain (sliceMap H ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩) c -
      pushChain (sliceMap H ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) c -
      prismChain k H (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single s a =>
    have hsa : Finsupp.single s a = a • Finsupp.single s (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hsa]
    simp only [map_smul, ← smul_sub]
    congr 1
    rw [prismChain, Finsupp.linearCombination_single, one_smul, map_sum,
      pushChain_single, pushChain_single]
    let F : Fin (k + 2) × Fin (k + 3) → Chain (k + 1) E := fun pi =>
      Finsupp.single (simplexFace (prismSimplex H s pi.1) pi.2)
        ((-1 : ℚ) ^ pi.1.val * (-1 : ℚ) ^ pi.2.val)
    have hLHS :
        (∑ p : Fin (k + 2),
            boundary (k + 1) (Finsupp.single (prismSimplex H s p) ((-1 : ℚ) ^ p.val))) =
          ∑ pi : Fin (k + 2) × Fin (k + 3), F pi := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp : Finsupp.single (prismSimplex H s p) ((-1 : ℚ) ^ p.val) =
          ((-1 : ℚ) ^ p.val) • Finsupp.single (prismSimplex H s p) 1 := by
        simp [Finsupp.smul_single]
      rw [hp, map_smul, boundary, Finsupp.linearCombination_single, one_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [F, Finsupp.smul_single, smul_eq_mul]
    rw [hLHS, ← Equiv.sum_comp (prismIndexEquiv k) F, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hDiag :
        (∑ p : Fin (k + 2), F (prismIndexEquiv k (.inl (.inl p)))) +
        (∑ p : Fin (k + 2), F (prismIndexEquiv k (.inl (.inr p)))) =
          Finsupp.single ((sliceMap H ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩).comp s) 1 -
          Finsupp.single ((sliceMap H ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).comp s) 1 := by
      rw [Fin.sum_univ_succ (fun p : Fin (k + 2) => F (prismIndexEquiv k (.inl (.inl p)))),
        Fin.sum_univ_castSucc (fun p : Fin (k + 2) => F (prismIndexEquiv k (.inl (.inr p))))]
      have hcancel :
          (∑ q : Fin (k + 1), F (prismIndexEquiv k (.inl (.inl q.succ)))) +
          (∑ q : Fin (k + 1), F (prismIndexEquiv k (.inl (.inr q.castSucc)))) = 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro q _
        dsimp only [prismIndexEquiv, F, Equiv.coe_fn_mk]
        rw [prism_face_diag_cancel H s q, ← Finsupp.single_add]
        have hsign : (-1 : ℚ) ^ q.succ.val * (-1 : ℚ) ^ q.succ.castSucc.val +
            (-1 : ℚ) ^ q.castSucc.val * (-1 : ℚ) ^ q.castSucc.succ.val = 0 := by
          simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
          ring
        rw [hsign, Finsupp.single_zero]
      have h0 : F (prismIndexEquiv k (.inl (.inl 0))) =
          Finsupp.single ((sliceMap H ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩).comp s) 1 := by
        dsimp only [prismIndexEquiv, F, Equiv.coe_fn_mk]
        rw [Fin.castSucc_zero, prism_face_top H s]
        simp
      have hlast : F (prismIndexEquiv k (.inl (.inr (Fin.last (k + 1))))) =
          - Finsupp.single ((sliceMap H ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).comp s) 1 := by
        dsimp only [prismIndexEquiv, F, Equiv.coe_fn_mk]
        have hl : (Fin.last (k + 1)).succ = Fin.last (k + 2) := by
          apply Fin.ext; simp [Fin.last]
        rw [hl, prism_face_bot H s, ← Finsupp.single_neg]
        congr 1
        simp only [Fin.val_last, ← pow_add]
        have hodd : (-1 : ℚ) ^ ((k + 1) + (k + 2)) = -1 := by
          have : (k + 1) + (k + 2) = 2 * (k + 1) + 1 := by omega
          rw [this, pow_succ, pow_mul]
          norm_num
        exact hodd
      rw [h0, hlast]
      calc
        (Finsupp.single ((sliceMap H ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩).comp s) 1 +
            ∑ q : Fin (k + 1), F (prismIndexEquiv k (.inl (.inl q.succ)))) +
          ((∑ q : Fin (k + 1), F (prismIndexEquiv k (.inl (.inr q.castSucc)))) +
            -Finsupp.single ((sliceMap H ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).comp s) 1)
          = Finsupp.single ((sliceMap H ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩).comp s) 1 +
              ((∑ q : Fin (k + 1), F (prismIndexEquiv k (.inl (.inl q.succ)))) +
               (∑ q : Fin (k + 1), F (prismIndexEquiv k (.inl (.inr q.castSucc))))) -
              Finsupp.single ((sliceMap H ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).comp s) 1 := by
                abel
        _ = Finsupp.single ((sliceMap H ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩).comp s) 1 -
              Finsupp.single ((sliceMap H ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).comp s) 1 := by
                rw [hcancel, add_zero]
    have hOff :
        (∑ qr : Fin (k + 1) × Fin (k + 2), F (prismIndexEquiv k (.inr qr))) =
          - prismChain k H (boundary k (Finsupp.single s 1)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm,
        boundary, Finsupp.linearCombination_single, one_smul, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr : Finsupp.single (simplexFace s r) ((-1 : ℚ) ^ r.val) =
          ((-1 : ℚ) ^ r.val) • Finsupp.single (simplexFace s r) 1 := by
        simp [Finsupp.smul_single]
      rw [hr, map_smul, prismChain, Finsupp.linearCombination_single, one_smul,
        Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_neg]
      by_cases hrq : r.val ≤ q.val
      · dsimp only [prismIndexEquiv, F, Equiv.coe_fn_mk]
        simp only [if_pos hrq, prism_face_offDiag_le H s q r hrq]
        congr 1
        simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
        ring
      · have hqr : q.val < r.val := Nat.lt_of_not_ge hrq
        dsimp only [prismIndexEquiv, F, Equiv.coe_fn_mk]
        simp only [if_neg hrq, prism_face_offDiag_gt H s q r hqr]
        congr 1
        simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
        ring
    rw [hDiag, hOff]
    abel

private theorem mem_support_linearCombination {α β : Type*}
    (F : α → β →₀ ℚ) (c : α →₀ ℚ) (y : β)
    (hy : y ∈ (Finsupp.linearCombination ℚ F c).support) :
    ∃ x ∈ c.support, y ∈ (F x).support := by
  by_contra h
  push Not at h
  have hy0 : (Finsupp.linearCombination ℚ F c) y = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_apply]
    apply Finset.sum_eq_zero
    intro x hx
    simp [Finsupp.notMem_support_iff.mp (h x hx)]
  exact Finsupp.mem_support_iff.mp hy hy0

private theorem pushChain_eq_self_of_fixes {j : ℕ} {E : Type*} [TopologicalSpace E]
    {W : Set E} {φ : C(E, E)} (hfix : ∀ x ∈ W, φ x = x)
    {u : Chain j E} (hu : ChainIn W u) :
    pushChain φ u = u := by
  have hsum : (∑ s ∈ u.support, Finsupp.single s (u s)) = u := Finsupp.sum_single u
  rw [← hsum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [pushChain_single]
  have hcomp : φ.comp s = s := by
    ext t
    exact hfix (s t) (hu s (Finsupp.mem_support_iff.mp hs) t)
  rw [hcomp]

private theorem chainIn_pushChain {j : ℕ} {E : Type*} [TopologicalSpace E]
    {W T : Set E} {φ : C(E, E)} (hmap : ∀ x ∈ W, φ x ∈ T)
    {u : Chain j E} (hu : ChainIn W u) :
    ChainIn T (pushChain φ u) := by
  intro σ hσ t
  obtain ⟨s, hs, hmem⟩ :=
    mem_support_linearCombination (fun s => Finsupp.single (φ.comp s) (1 : ℚ)) u σ
      (Finsupp.mem_support_iff.mpr hσ)
  have hσ_eq : σ = φ.comp s := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hmem (Finsupp.single_eq_of_ne hne)
  rw [hσ_eq]
  exact hmap (s t) (hu s (Finsupp.mem_support_iff.mp hs) t)

private theorem isCycle_pushChain {j : ℕ} {E : Type*} [TopologicalSpace E]
    (φ : C(E, E)) {u : Chain j E} (hu : IsCycle u) :
    IsCycle (pushChain φ u) := by
  cases j with
  | zero => trivial
  | succ k =>
    change boundary k (pushChain φ u) = 0
    rw [← pushChain_boundary, hu, map_zero]

private theorem chainIn_neg_prismChain {j : ℕ} {E : Type*} [TopologicalSpace E]
    {W X : Set E} {H : C(↥(Set.Icc (0 : ℝ) 1) × E, E)}
    (hHX : ∀ (t : ↥(Set.Icc (0 : ℝ) 1)) (x : E), x ∈ W → H (t, x) ∈ X)
    {u : Chain j E} (hu : ChainIn W u) :
    ChainIn X (- prismChain j H u) := by
  intro τ hτ w
  have hτ' : prismChain j H u τ ≠ 0 := by
    intro h0; apply hτ; simp [h0]
  obtain ⟨s, hs, hmem⟩ :=
    mem_support_linearCombination
      (fun s => ∑ p : Fin (j + 1), Finsupp.single (prismSimplex H s p) ((-1 : ℚ) ^ p.val))
      u τ (Finsupp.mem_support_iff.mpr hτ')
  obtain ⟨p, _, hp_ne⟩ : ∃ p ∈ (Finset.univ : Finset (Fin (j + 1))),
      (Finsupp.single (prismSimplex H s p) ((-1 : ℚ) ^ p.val)) τ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply Finsupp.mem_support_iff.mp hmem
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero hall
  have hτ_eq : τ = prismSimplex H s p := by
    by_contra hne
    exact hp_ne (Finsupp.single_eq_of_ne hne)
  rw [hτ_eq]
  exact hHX (upperTime p w) (s (collapseMap p w))
    (hu s (Finsupp.mem_support_iff.mp hs) (collapseMap p w))

theorem prism_homotopy_transport : OMA.R_wp_hodge_conjecture_R2_H3_R3_H3_R1.H1 := by
  intro E _ X T W H hHX hH0 hH1 j u huW huCyc
  let φ₁ := sliceMap H ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  let φ₀ := sliceMap H ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let a : Chain j E := pushChain φ₁ u
  let b : Chain (j + 1) E := - prismChain j H u
  have hu0 : pushChain φ₀ u = u := pushChain_eq_self_of_fixes hH0 huW
  refine ⟨a, chainIn_pushChain hH1 huW, isCycle_pushChain φ₁ huCyc,
    b, chainIn_neg_prismChain hHX huW, ?_⟩
  cases j with
  | zero =>
    dsimp only [b, a]
    rw [map_neg, boundary_prismChain_zero, hu0, neg_sub]
  | succ k =>
    change boundary k u = 0 at huCyc
    dsimp only [b, a]
    rw [map_neg, boundary_prismChain_succ, huCyc, map_zero, sub_zero, hu0, neg_sub]

end SimplicialPrism

end WP.PrismHomotopyTransport

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3_H3_R1.H1 :=
  WP.PrismHomotopyTransport.prism_homotopy_transport
