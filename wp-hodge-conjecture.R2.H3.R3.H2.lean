import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3
import Mathlib

-- Proof of step wp-hodge-conjecture.R2.H3.R3.H2

/-!
# Unconditional Two-Open-Set Small-Chains Subdivision (`OMA.R_wp_hodge_conjecture_R2_H3_R3.H2`)

Proves Hatcher, *Algebraic Topology*, Proposition 2.21 for two open sets `(U, V)` covering
`Y ⊆ E` in any `TopologicalSpace E` and any homological degree `j : ℕ`:
every `j`-cycle `a` carried in `Y` (`ChainIn Y a`, `IsCycle a`) is homologous inside `Y`
(`ChainIn Y b`, `boundary j b = a - u`) to a `j`-cycle `u` (`ChainIn Y u`, `IsCycle u`)
each of whose simplices lies wholly in `U` or wholly in `V`.

Key ingredients:
1. Degree `j = 0`: `BarySimplex 0` is a subsingleton, so `u = a` and `b = 0` already satisfy the claim.
2. Degree `j = k + 1`: Recursive affine barycentric subdivision `sdAff n : AffChain n n` and
   prism chain homotopy `HAff n : AffChain (n + 1) n` for all `n : ℕ`, satisfying
   `boundary (k + 1) (HChain (k + 1) c) = c - sdChain (k + 1) c - HChain k (boundary k c)`,
   nested vertex-subset diameter contraction with factor `(k + 1) / (k + 2) < 1`, and a
   compactness two-set Lebesgue number separation on `BarySimplex (k + 1)`.
-/

namespace WP.TwoSetSmallChains

open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators

/-! ## Section 1. General-Dimension Affine Simplices and Barycentric Subdivision -/

section AffineBarycentric

private noncomputable def baryVertex (k : ℕ) (i : Fin (k + 1)) : BarySimplex k :=
  ⟨Pi.single i (1 : ℝ), by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    · simp⟩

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

private def affFun {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (t : BarySimplex k) :
    BarySimplex m :=
  ⟨fun r => ∑ j : Fin (k + 1), t.val j * (v j).val r, by
    refine ⟨fun r => Finset.sum_nonneg fun j _ => mul_nonneg (t.2.1 j) ((v j).2.1 r), ?_⟩
    rw [Finset.sum_comm]
    calc
      (∑ j : Fin (k + 1), ∑ r : Fin (m + 1), t.val j * (v j).val r)
          = ∑ j : Fin (k + 1), t.val j * ∑ r : Fin (m + 1), (v j).val r := by
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ j : Fin (k + 1), t.val j := by
            refine Finset.sum_congr rfl fun j _ => by rw [(v j).2.2, mul_one]
      _ = 1 := t.2.2⟩

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private def affMap {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    C(BarySimplex k, BarySimplex m) :=
  ⟨affFun v, Continuous.subtype_mk (continuous_pi fun r =>
    continuous_finset_sum_real Finset.univ (fun j (t : BarySimplex k) => t.val j * (v j).val r)
      fun j _ => ((continuous_apply j).comp continuous_subtype_val).mul continuous_const) _⟩

private theorem affMap_id (k : ℕ) : affMap (baryVertex k) = ContinuousMap.id (BarySimplex k) := by
  ext t r
  change (∑ j : Fin (k + 1), t.val j * (Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ) r) = t.val r
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

private theorem affMap_comp {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m)
    (w : Fin (k + 1) → BarySimplex l) :
    (affMap v).comp (affMap w) = affMap (fun j => affMap v (w j)) := by
  ext t r
  change (∑ i : Fin (l + 1), (∑ j : Fin (k + 1), t.val j * (w j).val i) * (v i).val r) =
    ∑ j : Fin (k + 1), t.val j * ∑ i : Fin (l + 1), (w j).val i * (v i).val r
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem affMap_baryVertex {k m : ℕ} (w : Fin (k + 1) → BarySimplex m) (a : Fin (k + 1)) :
    affMap w (baryVertex k a) = w a := by
  apply Subtype.ext
  funext r
  change (∑ j : Fin (k + 1), (Pi.single a (1 : ℝ) : Fin (k + 1) → ℝ) j * (w j).val r) = (w a).val r
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hja; simp [Pi.single_eq_of_ne hja]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private theorem affMap_face {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affMap v) i = affMap (v ∘ i.succAbove) := by
  ext t r
  change (affFun v (_root_.stdSimplex.map i.succAbove t)).val r =
    (affFun (v ∘ i.succAbove) t).val r
  simp only [affFun, _root_.stdSimplex.map, FunOnFinite.linearMap_apply_apply, Function.comp_apply]
  simp_rw [Finset.sum_mul]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a ha => ?_).trans
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _)
  rw [(Finset.mem_filter.mp ha).2]
  rfl

private abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

private noncomputable def toChain {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (affMap v) (1 : ℚ))

private noncomputable def pushChain {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) : Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (φ.comp s) (1 : ℚ))

private theorem pushChain_single {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) (s : Simplex k E) (q : ℚ) :
    pushChain φ (Finsupp.single s q) = Finsupp.single (φ.comp s) q := by
  simp [pushChain, Finsupp.linearCombination_single]

private theorem pushChain_boundary {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) (c : Chain (k + 1) E) :
    pushChain φ (boundary k c) = boundary k (pushChain φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [boundary, pushChain_single, Finsupp.linearCombination_single, map_smul, map_sum]
    rfl

private noncomputable def affBoundary (k m : ℕ) : AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)

private theorem toChain_boundary {k m : ℕ} (c : AffChain (k + 1) m) :
    boundary k (toChain c) = toChain (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    rw [toChain, Finsupp.linearCombination_single, map_smul, boundary,
      Finsupp.linearCombination_single, one_smul, affBoundary, Finsupp.linearCombination_single,
      map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toChain, Finsupp.linearCombination_single]
    simp [affMap_face, Finsupp.smul_single]

private noncomputable def affCone {k m : ℕ} (p : BarySimplex m) :
    AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.linearCombination ℚ fun v => Finsupp.single (Fin.cons p v) (1 : ℚ)

private theorem succ_succAbove_zero {n : ℕ} (j : Fin (n + 1)) :
    j.succ.succAbove (0 : Fin (n + 1)) = 0 := by
  apply Fin.ext
  simp [Fin.succAbove]

private theorem succ_succAbove_succ {n : ℕ} (j : Fin (n + 1)) (a : Fin n) :
    j.succ.succAbove a.succ = (j.succAbove a).succ := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp_all

private theorem affBoundary_cone {k m : ℕ} (p : BarySimplex m) (c : AffChain (k + 1) m) :
    affBoundary (k + 1) m (affCone p c) = c - affCone p (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single v q =>
    have hsq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hsq, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    have hL : affCone p (Finsupp.single v 1) = Finsupp.single (Fin.cons p v) 1 := by
      rw [affCone, Finsupp.linearCombination_single, one_smul]
    rw [hL, affBoundary, Finsupp.linearCombination_single, one_smul,
      affBoundary, Finsupp.linearCombination_single, one_smul, map_sum, Fin.sum_univ_succ]
    simp only [pow_zero, Fin.val_zero, Fin.val_succ, pow_succ']
    have h0 : (Fin.cons p v ∘ Fin.succAbove (0 : Fin (k + 3))) = v := by
      funext j; simp [Fin.succAbove_zero]
    have hs : ∀ j : Fin (k + 2),
        (Fin.cons p v ∘ Fin.succAbove j.succ) = Fin.cons p (v ∘ j.succAbove) := by
      intro j
      funext r
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨a, rfl⟩
      · dsimp; rw [succ_succAbove_zero]; rfl
      · dsimp; rw [succ_succAbove_succ]; rfl
    rw [h0]
    conv_lhs =>
      arg 2
      arg 2
      ext j
      rw [hs j]
    have hcone_sum :
        (∑ j : Fin (k + 2),
            (affCone p) (Finsupp.single (v ∘ j.succAbove) ((-1 : ℚ) ^ (j : ℕ)))) =
          ∑ j : Fin (k + 2),
            Finsupp.single (Fin.cons p (v ∘ j.succAbove)) ((-1 : ℚ) ^ (j : ℕ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [affCone, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hcone_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by simp [Finsupp.single_neg]

private theorem affBoundary_cone_zero {m : ℕ} (p : BarySimplex m)
    (v₀ v₁ : BarySimplex m) :
    affBoundary 1 m (affCone p (Finsupp.single ![v₀, v₁] 1)) =
      Finsupp.single ![v₀, v₁] 1 -
        (Finsupp.single ![p, v₁] 1 - Finsupp.single ![p, v₀] 1) := by
  rw [affCone, Finsupp.linearCombination_single, one_smul, affBoundary,
    Finsupp.linearCombination_single, one_smul, Fin.sum_univ_three]
  have hf0 : (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (0 : Fin 3)) = ![v₀, v₁] := by
    funext i; fin_cases i <;> rfl
  have hf1 : (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (1 : Fin 3)) = ![p, v₁] := by
    funext i; fin_cases i <;> rfl
  have hf2 : (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (2 : Fin 3)) = ![p, v₀] := by
    funext i; fin_cases i <;> rfl
  change Finsupp.single (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (0 : Fin 3)) ((-1 : ℚ) ^ (0 : ℕ)) +
      Finsupp.single (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (1 : Fin 3)) ((-1 : ℚ) ^ (1 : ℕ)) +
      Finsupp.single (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (2 : Fin 3)) ((-1 : ℚ) ^ (2 : ℕ)) =
    Finsupp.single ![v₀, v₁] 1 - (Finsupp.single ![p, v₁] 1 - Finsupp.single ![p, v₀] 1)
  rw [hf0, hf1, hf2]
  norm_num
  abel

private noncomputable def pushAff {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m) :
    AffChain k l →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ fun w => Finsupp.single (fun i => affMap v (w i)) (1 : ℚ)

private theorem pushAff_comp {k n l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (n + 1) → BarySimplex l)
    (c : AffChain k n) :
    pushAff v (pushAff w c) = pushAff (fun i => affMap v (w i)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single u c' =>
    have hu1 : pushAff w (Finsupp.single u c') =
        c' • Finsupp.single (fun j => affMap w (u j)) 1 := by
      rw [pushAff, Finsupp.linearCombination_single]
    have hu2 : pushAff (fun i => affMap v (w i)) (Finsupp.single u c') =
        c' • Finsupp.single (fun j => affMap (fun i => affMap v (w i)) (u j)) 1 := by
      rw [pushAff, Finsupp.linearCombination_single]
    rw [hu1, hu2, map_smul, pushAff, Finsupp.linearCombination_single, one_smul]
    congr 1
    apply congrArg (fun f => Finsupp.single f (1 : ℚ))
    funext j
    exact DFunLike.congr_fun (affMap_comp v w) (u j)

private theorem pushAff_baryVertex {l m : ℕ} (v : Fin (l + 1) → BarySimplex m) :
    pushAff v (Finsupp.single (baryVertex l) 1) = Finsupp.single v 1 := by
  rw [pushAff, Finsupp.linearCombination_single, one_smul]
  apply congrArg (fun f => Finsupp.single f (1 : ℚ))
  funext i
  exact affMap_baryVertex v i

private theorem pushAff_boundary {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m)
    (c : AffChain (k + 1) l) :
    pushAff v (affBoundary k l c) = affBoundary k m (pushAff v c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w q =>
    have h1 : affBoundary k l (Finsupp.single w q) =
        q • ∑ i : Fin (k + 2), Finsupp.single (w ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
      rw [affBoundary, Finsupp.linearCombination_single]
    have h2 : pushAff v (Finsupp.single w q) =
        q • Finsupp.single (fun j => affMap v (w j)) 1 := by
      rw [pushAff, Finsupp.linearCombination_single]
    rw [h1, h2, map_smul, map_sum, map_smul,
      affBoundary, Finsupp.linearCombination_single, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pushAff, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

private theorem toChain_pushAff {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m)
    (c : AffChain k l) :
    toChain (pushAff v c) = pushChain (affMap v) (toChain c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w q =>
    simp only [toChain, pushAff, pushChain, Finsupp.linearCombination_single, map_smul,
      affMap_comp]

private theorem affBoundary_affBoundary {k m : ℕ} (c : AffChain (k + 2) m) :
    affBoundary k m (affBoundary (k + 1) m c) = 0 := by
  have h1 : toChain (affBoundary k m (affBoundary (k + 1) m c)) =
      boundary k (boundary (k + 1) (toChain c)) := by
    rw [toChain_boundary, toChain_boundary]
  have h0 : boundary k (boundary (k + 1) (toChain c)) = 0 :=
    OMA.R_wp_hodge_conjecture_R2_H3_R3.boundary_boundary (toChain c)
  -- Direct proof on AffChain via involution
  clear h1 h0
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    have h1 : affBoundary (k + 1) m (Finsupp.single v q) =
        q • ∑ x : Fin (k + 3), Finsupp.single (v ∘ x.succAbove) ((-1 : ℚ) ^ x.val) := by
      rw [affBoundary, Finsupp.linearCombination_single]
    rw [h1, map_smul, map_sum]
    suffices (∑ i : Fin (k + 3), ∑ j : Fin (k + 2),
        Finsupp.single ((v ∘ i.succAbove) ∘ j.succAbove)
          ((-1 : ℚ) ^ i.val * (-1 : ℚ) ^ j.val)) = 0 by
      have hinner :
          (∑ x : Fin (k + 3),
              affBoundary k m (Finsupp.single (v ∘ x.succAbove) ((-1 : ℚ) ^ (x : ℕ)))) =
            ∑ i : Fin (k + 3), ∑ j : Fin (k + 2),
              Finsupp.single ((v ∘ i.succAbove) ∘ j.succAbove)
                ((-1 : ℚ) ^ i.val * (-1 : ℚ) ^ j.val) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [affBoundary, Finsupp.linearCombination_single, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Finsupp.smul_single]
      rw [hinner, this, smul_zero]
    let f : Fin (k + 3) × Fin (k + 2) → AffChain k m := fun p =>
      ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) •
        Finsupp.single ((v ∘ p.1.succAbove) ∘ p.2.succAbove) 1
    have hconv : (∑ i : Fin (k + 3), ∑ j : Fin (k + 2),
        Finsupp.single ((v ∘ i.succAbove) ∘ j.succAbove)
          ((-1 : ℚ) ^ i.val * (-1 : ℚ) ^ j.val)) = ∑ p, f p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [f, Finsupp.smul_single]
    rw [hconv]
    apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
    · rintro ⟨i, j⟩ _
      have hcomp : ((v ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove) =
          ((v ∘ i.succAbove) ∘ j.succAbove) := by
        funext a
        simp only [Function.comp_apply, Fin.succAbove_succAbove_succAbove_predAbove]
      simp only [f, hcomp, OMA.R_wp_hodge_conjecture_R2_H3_R3.sign_pair, neg_smul, add_neg_cancel]
    · rintro ⟨i, j⟩ _ _ he
      exact Fin.succAbove_ne i j (congrArg Prod.fst he)
    · rintro ⟨i, j⟩ _
      simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
    · intro p _; exact Finset.mem_univ _

private noncomputable def barycenter (k : ℕ) : BarySimplex k :=
  ⟨fun _ => (1 : ℝ) / (k + 1 : ℝ), by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]
    push_cast
    ring⟩

/-! ### Recursive Barycentric Subdivision `sdAff n` and Prism Homotopy `HAff n` -/

private noncomputable def sdAff : ∀ n : ℕ, AffChain n n
  | 0 => Finsupp.single (baryVertex 0) 1
  | n + 1 =>
      affCone (barycenter (n + 1))
        ((Finsupp.linearCombination ℚ fun v => pushAff v (sdAff n))
          (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1)))

private noncomputable def sdOp (n m : ℕ) : AffChain n m →ₗ[ℚ] AffChain n m :=
  Finsupp.linearCombination ℚ fun v => pushAff v (sdAff n)

private theorem sdAff_succ (n : ℕ) :
    sdAff (n + 1) =
      affCone (barycenter (n + 1))
        (sdOp n (n + 1) (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1))) :=
  rfl

private theorem sdOp_zero (m : ℕ) (c : AffChain 0 m) : sdOp 0 m c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    have hsq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hsq, map_smul, sdOp, Finsupp.linearCombination_single, one_smul]
    change q • pushAff v (Finsupp.single (baryVertex 0) 1) = _
    rw [pushAff_baryVertex]

private theorem pushAff_sdOp {n l m : ℕ} (v : Fin (l + 1) → BarySimplex m) (d : AffChain n l) :
    pushAff v (sdOp n l d) = sdOp n m (pushAff v d) := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w r =>
    have h1 : sdOp n l (Finsupp.single w r) = r • pushAff w (sdAff n) := by
      rw [sdOp, Finsupp.linearCombination_single]
    have h2 : pushAff v (Finsupp.single w r) =
        r • Finsupp.single (fun i => affMap v (w i)) 1 := by
      rw [pushAff, Finsupp.linearCombination_single]
    rw [h1, h2, map_smul, map_smul, sdOp, Finsupp.linearCombination_single,
      one_smul, pushAff_comp]

private theorem sdAff_one_eq :
    sdAff 1 =
      Finsupp.single ![barycenter 1, baryVertex 1 1] 1 -
        Finsupp.single ![barycenter 1, baryVertex 1 0] 1 := by
  rw [sdAff_succ 0, sdOp_zero]
  have hbd : affBoundary 0 1 (Finsupp.single (baryVertex 1) 1) =
      Finsupp.single ![baryVertex 1 1] 1 - Finsupp.single ![baryVertex 1 0] 1 := by
    rw [affBoundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two]
    have h0 : (baryVertex 1 ∘ Fin.succAbove (0 : Fin 2)) = ![baryVertex 1 1] := by
      funext i; fin_cases i; rfl
    have h1 : (baryVertex 1 ∘ Fin.succAbove (1 : Fin 2)) = ![baryVertex 1 0] := by
      funext i; fin_cases i; rfl
    rw [h0, h1]
    simp only [Fin.val_zero, Fin.val_one]
    norm_num
    abel
  rw [hbd, map_sub, affCone, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul]
  rfl

private theorem affBoundary_sdAff_and_sdOp :
    ∀ n : ℕ,
      affBoundary n (n + 1) (sdAff (n + 1)) =
        sdOp n (n + 1) (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1)) ∧
      (∀ (m : ℕ) (c : AffChain (n + 1) m),
        affBoundary n m (sdOp (n + 1) m c) = sdOp n m (affBoundary n m c)) := by
  have hlift : ∀ (n : ℕ),
      affBoundary n (n + 1) (sdAff (n + 1)) =
        sdOp n (n + 1) (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1)) →
      ∀ (m : ℕ) (c : AffChain (n + 1) m),
        affBoundary n m (sdOp (n + 1) m c) = sdOp n m (affBoundary n m c) := by
    intro n hbase m c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single v q =>
      have hsq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
        simp [Finsupp.smul_single]
      rw [hsq, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [sdOp, Finsupp.linearCombination_single, one_smul, ← pushAff_boundary,
        hbase, pushAff_sdOp, pushAff_boundary, pushAff_baryVertex]
  intro n
  induction n with
  | zero =>
    have hbase0 : affBoundary 0 1 (sdAff 1) =
        sdOp 0 1 (affBoundary 0 1 (Finsupp.single (baryVertex 1) 1)) := by
      rw [sdOp_zero, sdAff_one_eq, map_sub]
      have hedge : ∀ a b : BarySimplex 1,
          affBoundary 0 1 (Finsupp.single ![a, b] 1) =
            Finsupp.single ![b] 1 - Finsupp.single ![a] 1 := by
        intro a b
        rw [affBoundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two]
        have h0 : (![a, b] ∘ Fin.succAbove (0 : Fin 2)) = ![b] := by
          funext i; fin_cases i; rfl
        have h1 : (![a, b] ∘ Fin.succAbove (1 : Fin 2)) = ![a] := by
          funext i; fin_cases i; rfl
        rw [h0, h1]
        simp only [Fin.val_zero, Fin.val_one]
        norm_num
        abel
      have hid : baryVertex 1 = ![baryVertex 1 0, baryVertex 1 1] := by
        funext i; fin_cases i <;> rfl
      rw [hedge, hedge, hid, hedge]
      abel
    exact ⟨hbase0, hlift 0 hbase0⟩
  | succ k ih =>
    have hbase : affBoundary (k + 1) (k + 2) (sdAff (k + 2)) =
        sdOp (k + 1) (k + 2)
          (affBoundary (k + 1) (k + 2) (Finsupp.single (baryVertex (k + 2)) 1)) := by
      rw [sdAff_succ (k + 1), affBoundary_cone, ih.2, affBoundary_affBoundary,
        map_zero, map_zero, sub_zero]
    exact ⟨hbase, hlift (k + 1) hbase⟩

private noncomputable def HAff : ∀ n : ℕ, AffChain (n + 1) n
  | 0 => 0
  | n + 1 =>
      affCone (barycenter (n + 1))
        (Finsupp.single (baryVertex (n + 1)) 1 -
          (Finsupp.linearCombination ℚ fun v => pushAff v (HAff n))
            (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1)))

private noncomputable def HOp (n m : ℕ) : AffChain n m →ₗ[ℚ] AffChain (n + 1) m :=
  Finsupp.linearCombination ℚ fun v => pushAff v (HAff n)

private theorem HAff_succ (n : ℕ) :
    HAff (n + 1) =
      affCone (barycenter (n + 1))
        (Finsupp.single (baryVertex (n + 1)) 1 -
          HOp n (n + 1) (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1))) :=
  rfl

private theorem HOp_zero (m : ℕ) (c : AffChain 0 m) : HOp 0 m c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    rw [HOp, Finsupp.linearCombination_single]
    change q • pushAff v (0 : AffChain 1 0) = 0
    simp

private theorem pushAff_HOp {n l m : ℕ} (v : Fin (l + 1) → BarySimplex m) (d : AffChain n l) :
    pushAff v (HOp n l d) = HOp n m (pushAff v d) := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w r =>
    have h1 : HOp n l (Finsupp.single w r) = r • pushAff w (HAff n) := by
      rw [HOp, Finsupp.linearCombination_single]
    have h2 : pushAff v (Finsupp.single w r) =
        r • Finsupp.single (fun i => affMap v (w i)) 1 := by
      rw [pushAff, Finsupp.linearCombination_single]
    rw [h1, h2, map_smul, map_smul, HOp, Finsupp.linearCombination_single,
      one_smul, pushAff_comp]

private theorem affBoundary_HAff_and_HOp :
    ∀ n : ℕ,
      affBoundary (n + 1) (n + 1) (HAff (n + 1)) =
        Finsupp.single (baryVertex (n + 1)) 1 - sdAff (n + 1) -
          HOp n (n + 1) (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1)) ∧
      (∀ (m : ℕ) (c : AffChain (n + 1) m),
        affBoundary (n + 1) m (HOp (n + 1) m c) =
          c - sdOp (n + 1) m c - HOp n m (affBoundary n m c)) := by
  have hlift : ∀ (n : ℕ),
      affBoundary (n + 1) (n + 1) (HAff (n + 1)) =
        Finsupp.single (baryVertex (n + 1)) 1 - sdAff (n + 1) -
          HOp n (n + 1) (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1)) →
      ∀ (m : ℕ) (c : AffChain (n + 1) m),
        affBoundary (n + 1) m (HOp (n + 1) m c) =
          c - sdOp (n + 1) m c - HOp n m (affBoundary n m c) := by
    intro n hbase m c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | single v q =>
      have hsq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
        simp [Finsupp.smul_single]
      rw [hsq, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub, ← smul_sub]
      congr 1
      rw [HOp, Finsupp.linearCombination_single, one_smul, ← pushAff_boundary,
        hbase, map_sub, map_sub, pushAff_baryVertex, pushAff_HOp, pushAff_boundary,
        pushAff_baryVertex]
      have hsd : pushAff v (sdAff (n + 1)) = sdOp (n + 1) m (Finsupp.single v 1) := by
        rw [sdOp, Finsupp.linearCombination_single, one_smul]
      rw [hsd]
  intro n
  induction n with
  | zero =>
    have hbase0 : affBoundary 1 1 (HAff 1) =
        Finsupp.single (baryVertex 1) 1 - sdAff 1 -
          HOp 0 1 (affBoundary 0 1 (Finsupp.single (baryVertex 1) 1)) := by
      rw [HAff_succ 0, HOp_zero, sub_zero, sub_zero, sdAff_one_eq]
      have hid : baryVertex 1 = ![baryVertex 1 0, baryVertex 1 1] := by
        funext i; fin_cases i <;> rfl
      conv_lhs => rw [hid]
      rw [affBoundary_cone_zero, ← hid]
    exact ⟨hbase0, hlift 0 hbase0⟩
  | succ k ih =>
    have hbase : affBoundary (k + 2) (k + 2) (HAff (k + 2)) =
        Finsupp.single (baryVertex (k + 2)) 1 - sdAff (k + 2) -
          HOp (k + 1) (k + 2)
            (affBoundary (k + 1) (k + 2) (Finsupp.single (baryVertex (k + 2)) 1)) := by
      rw [HAff_succ (k + 1), affBoundary_cone, map_sub, ih.2,
        affBoundary_affBoundary, map_zero, sub_zero, sub_sub_cancel, ← sdAff_succ (k + 1)]
      abel
    exact ⟨hbase, hlift (k + 1) hbase⟩

/-! ### Singular Chain Operators `sdChain n` and `HChain n` -/

private noncomputable def sdChain (n : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain n E →ₗ[ℚ] Chain n E :=
  Finsupp.linearCombination ℚ fun s => pushChain s (toChain (sdAff n))

private noncomputable def HChain (n : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain n E →ₗ[ℚ] Chain (n + 1) E :=
  Finsupp.linearCombination ℚ fun s => pushChain s (toChain (HAff n))

private theorem pushChain_comp_simp {k : ℕ} {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    (ψ : C(F, G)) (φ : C(E, F)) (c : Chain k E) :
    pushChain ψ (pushChain φ c) = pushChain (ψ.comp φ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q => simp [pushChain_single]

private theorem pushChain_toChain_op {k l m : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex m E) (c : AffChain l m) (std : AffChain k l) :
    pushChain s (toChain (Finsupp.linearCombination ℚ (fun v => pushAff v std) c)) =
      Finsupp.linearCombination ℚ (fun t : Simplex l E => pushChain t (toChain std))
        (pushChain s (toChain c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    have h1 : toChain (Finsupp.single v q) = q • Finsupp.single (affMap v) 1 := by
      rw [toChain, Finsupp.linearCombination_single]
    rw [Finsupp.linearCombination_single, map_smul, map_smul, toChain_pushAff,
      pushChain_comp_simp, h1, map_smul, pushChain_single, map_smul,
      Finsupp.linearCombination_single, one_smul]

private theorem sdChain_boundary (n : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (n + 1) E) :
    boundary n (sdChain (n + 1) c) = sdChain n (boundary n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    have hsq : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hsq, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [sdChain, Finsupp.linearCombination_single, one_smul, ← pushChain_boundary,
      toChain_boundary, (affBoundary_sdAff_and_sdOp n).1, sdOp,
      pushChain_toChain_op, ← toChain_boundary, pushChain_boundary]
    have hto : pushChain s (toChain (Finsupp.single (baryVertex (n + 1)) 1)) =
        Finsupp.single s 1 := by
      simp only [toChain, Finsupp.linearCombination_single, one_smul, pushChain_single, affMap_id]
      rfl
    rw [hto, sdChain]

private theorem HChain_boundary (n : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (n + 1) E) :
    boundary (n + 1) (HChain (n + 1) c) =
      c - sdChain (n + 1) c - HChain n (boundary n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single s q =>
    have hsq : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hsq, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub, ← smul_sub]
    congr 1
    rw [HChain, Finsupp.linearCombination_single, one_smul, ← pushChain_boundary,
      toChain_boundary, (affBoundary_HAff_and_HOp n).1, map_sub, map_sub,
      map_sub, map_sub, HOp, pushChain_toChain_op, ← toChain_boundary, pushChain_boundary]
    have hto : pushChain s (toChain (Finsupp.single (baryVertex (n + 1)) 1)) =
        Finsupp.single s 1 := by
      simp only [toChain, Finsupp.linearCombination_single, one_smul, pushChain_single, affMap_id]
      rfl
    rw [hto]
    simp only [sdChain, HChain, Finsupp.linearCombination_single, one_smul]

private theorem sdChain_isCycle {n : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain (n + 1) E} (hc : IsCycle c) :
    IsCycle (sdChain (n + 1) c) := by
  change boundary n (sdChain (n + 1) c) = 0
  change boundary n c = 0 at hc
  rw [sdChain_boundary, hc, map_zero]

private theorem sdChain_isCycle_iter (n m : ℕ) {E : Type*} [TopologicalSpace E]
    {c : Chain (n + 1) E} (hc : IsCycle c) :
    IsCycle ((sdChain (n + 1))^[m] c) := by
  induction m with
  | zero => exact hc
  | succ m ih => rw [Function.iterate_succ_apply']; exact sdChain_isCycle ih

private theorem mem_support_pushChain_toChain {k m : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex m E) (c : AffChain k m) (t : Simplex k E)
    (ht : t ∈ (pushChain s (toChain c)).support) :
    ∃ v ∈ c.support, t = s.comp (affMap v) := by
  obtain ⟨u, hu, hut⟩ := mem_support_linearCombination _ (toChain c) t ht
  obtain ⟨v, hv, huv⟩ := mem_support_linearCombination _ c u hu
  have h1 : u = affMap v := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp huv (Finsupp.single_eq_of_ne hne)
  have h2 : t = s.comp u := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hut (Finsupp.single_eq_of_ne hne)
  exact ⟨v, hv, by rw [h2, h1]⟩

private theorem sdChain_chainIn (n : ℕ) {E : Type*} [TopologicalSpace E]
    {Y : Set E} {c : Chain n E} (hc : ChainIn Y c) :
    ChainIn Y (sdChain n c) := by
  intro t ht x
  obtain ⟨s, hs, hst⟩ := mem_support_linearCombination _ c t (Finsupp.mem_support_iff.mpr ht)
  obtain ⟨v, _, rfl⟩ := mem_support_pushChain_toChain s (sdAff n) t hst
  exact hc s (Finsupp.mem_support_iff.mp hs) (affMap v x)

private theorem sdChain_chainIn_iter (n m : ℕ) {E : Type*} [TopologicalSpace E]
    {Y : Set E} {c : Chain n E} (hc : ChainIn Y c) :
    ChainIn Y ((sdChain n)^[m] c) := by
  induction m with
  | zero => exact hc
  | succ m ih => rw [Function.iterate_succ_apply']; exact sdChain_chainIn n ih

private theorem HChain_chainIn (n : ℕ) {E : Type*} [TopologicalSpace E]
    {Y : Set E} {c : Chain n E} (hc : ChainIn Y c) :
    ChainIn Y (HChain n c) := by
  intro t ht x
  obtain ⟨s, hs, hst⟩ := mem_support_linearCombination _ c t (Finsupp.mem_support_iff.mpr ht)
  obtain ⟨v, _, rfl⟩ := mem_support_pushChain_toChain s (HAff n) t hst
  exact hc s (Finsupp.mem_support_iff.mp hs) (affMap v x)

private noncomputable def HChainIter (n M : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (n + 1) E) : Chain (n + 2) E :=
  ∑ r ∈ Finset.range M, HChain (n + 1) ((sdChain (n + 1))^[r] c)

private theorem HChainIter_chainIn (n M : ℕ) {E : Type*} [TopologicalSpace E]
    {Y : Set E} {c : Chain (n + 1) E} (hc : ChainIn Y c) :
    ChainIn Y (HChainIter n M c) := by
  induction M with
  | zero =>
    unfold HChainIter
    simp only [Finset.range_zero, Finset.sum_empty]
    exact OMA.R_wp_hodge_conjecture_R2.chainIn_zero' Y
  | succ M ih =>
    unfold HChainIter at ih ⊢
    rw [Finset.sum_range_succ]
    exact OMA.R_wp_hodge_conjecture_R2.chainIn_add ih
      (HChain_chainIn (n + 1) (sdChain_chainIn_iter (n + 1) M hc))

private theorem HChainIter_boundary (n M : ℕ) {E : Type*} [TopologicalSpace E]
    {c : Chain (n + 1) E} (hc : IsCycle c) :
    boundary (n + 1) (HChainIter n M c) = c - (sdChain (n + 1))^[M] c := by
  induction M with
  | zero =>
    unfold HChainIter
    simp
  | succ M ih =>
    unfold HChainIter at ih ⊢
    rw [Finset.sum_range_succ, map_add, ih, HChain_boundary]
    have hcycM : boundary n ((sdChain (n + 1))^[M] c) = 0 := sdChain_isCycle_iter n M hc
    rw [hcycM, map_zero, sub_zero, Function.iterate_succ_apply']
    abel

/-! ## Section 2. Diameter Contraction in Arbitrary Dimension `n = k + 1` -/

private theorem dist_affMap_le {k m : ℕ} (w : Fin (k + 1) → BarySimplex m) {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ a b : Fin (k + 1), dist (w a) (w b) ≤ D)
    (t₁ t₂ : BarySimplex k) :
    dist (affMap w t₁) (affMap w t₂) ≤ D := by
  change dist (affFun w t₁).val (affFun w t₂).val ≤ D
  rw [dist_pi_le_iff hD]
  intro r
  rw [Real.dist_eq]
  have hdiff : (affFun w t₁).val r - (affFun w t₂).val r =
      ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * ((w a).val r - (w b).val r) := by
    have h1 : (affFun w t₁).val r =
        ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * (w a).val r := by
      change (∑ a : Fin (k + 1), t₁.val a * (w a).val r) = _
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul]
      have : (∑ b : Fin (k + 1), t₁.val a * t₂.val b) = t₁.val a := by
        rw [← Finset.mul_sum, t₂.2.2, mul_one]
      rw [this]
    have h2 : (affFun w t₂).val r =
        ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * (w b).val r := by
      change (∑ b : Fin (k + 1), t₂.val b * (w b).val r) = _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul]
      have : (∑ a : Fin (k + 1), t₁.val a * t₂.val b) = t₂.val b := by
        rw [← Finset.sum_mul, t₁.2.2, one_mul]
      rw [this]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hdiff]
  calc
    |∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * ((w a).val r - (w b).val r)|
        ≤ ∑ a : Fin (k + 1), |∑ b : Fin (k + 1), t₁.val a * t₂.val b * ((w a).val r - (w b).val r)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), |t₁.val a * t₂.val b * ((w a).val r - (w b).val r)| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * D := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (t₁.2.1 a), abs_of_nonneg (t₂.2.1 b)]
          have hab : |(w a).val r - (w b).val r| ≤ D := by
            rw [← Real.dist_eq]
            exact (dist_le_pi_dist (w a).val (w b).val r).trans (hw a b)
          exact mul_le_mul_of_nonneg_left hab (mul_nonneg (t₁.2.1 a) (t₂.2.1 b))
    _ = D := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, t₂.2.2, mul_one, t₁.2.2, one_mul]

private theorem dist_nested_avg_le_gen {k : ℕ}
    {w : Fin (k + 2) → BarySimplex (k + 1)} {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ a b : Fin (k + 2), dist (w a) (w b) ≤ D)
    (S T : Finset (Fin (k + 2))) (hS : S.Nonempty) (hST : S ⊆ T)
    (p q : BarySimplex (k + 1))
    (hp : ∀ r, p.val r = (∑ i ∈ S, (w i).val r) / (S.card : ℝ))
    (hq : ∀ r, q.val r = (∑ j ∈ T, (w j).val r) / (T.card : ℝ)) :
    dist p q ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) * D := by
  change dist p.val q.val ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) * D
  rw [dist_pi_le_iff (by positivity)]
  intro r
  rw [Real.dist_eq, hp r, hq r]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hS.card_pos (Finset.card_le_card hST))
  have hTle : T.card ≤ k + 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ T
  have hSleT : S.card ≤ T.card := Finset.card_le_card hST
  have hSge1 : 1 ≤ S.card := hS.card_pos
  have hsplit : (∑ j ∈ T, (w j).val r) = (∑ j ∈ T \ S, (w j).val r) + (∑ i ∈ S, (w i).val r) := by
    rw [Finset.sum_sdiff hST]
  have hcard_sdiff : ((T \ S).card : ℝ) = (T.card : ℝ) - (S.card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hST, Nat.cast_sub hSleT]
  have hrewrite :
      (∑ i ∈ S, (w i).val r) / (S.card : ℝ) - (∑ j ∈ T, (w j).val r) / (T.card : ℝ) =
        (∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)) / ((S.card : ℝ) * (T.card : ℝ)) := by
    rw [hsplit]
    have hsum_expand :
        (∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)) =
          ((T \ S).card : ℝ) * (∑ i ∈ S, (w i).val r) -
          (S.card : ℝ) * (∑ j ∈ T \ S, (w j).val r) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hsum_expand, hcard_sdiff]
    field_simp [ne_of_gt hSpos, ne_of_gt hTpos]
    ring
  rw [hrewrite, abs_div, abs_of_pos (mul_pos hSpos hTpos)]
  have hnum : |∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)| ≤
      ((T \ S).card : ℝ) * (S.card : ℝ) * D := by
    calc
      |∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)|
          ≤ ∑ j ∈ T \ S, |∑ i ∈ S, ((w i).val r - (w j).val r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ T \ S, ∑ i ∈ S, |(w i).val r - (w j).val r| :=
            Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ T \ S, ∑ _i ∈ S, D := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
            rw [← Real.dist_eq]
            exact (dist_le_pi_dist (w i).val (w j).val r).trans (hw i j)
      _ = ((T \ S).card : ℝ) * (S.card : ℝ) * D := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hfrac : ((T \ S).card : ℝ) / (T.card : ℝ) ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [hcard_sdiff, div_le_div_iff₀ hTpos hk2]
    have hT_r : (T.card : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hTle
    have hS_r : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSge1
    nlinarith
  calc
    |∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)| / ((S.card : ℝ) * (T.card : ℝ))
        ≤ (((T \ S).card : ℝ) * (S.card : ℝ) * D) / ((S.card : ℝ) * (T.card : ℝ)) :=
          div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hSpos hTpos))
    _ = (((T \ S).card : ℝ) / (T.card : ℝ)) * D := by field_simp [ne_of_gt hSpos, ne_of_gt hTpos]
    _ ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) * D := mul_le_mul_of_nonneg_right hfrac hD

private theorem sdAff_support_nested :
    ∀ (n : ℕ), ∀ u ∈ (sdAff n).support,
      ∃ S : Fin (n + 1) → Finset (Fin (n + 1)),
        (∀ a, (S a).Nonempty) ∧
        (∀ a b : Fin (n + 1), a ≤ b → S b ⊆ S a) ∧
        ∀ (a : Fin (n + 1)) (r : Fin (n + 1)),
          (u a).val r = (∑ i ∈ S a, (baryVertex n i).val r) / ((S a).card : ℝ) := by
  have hsingle_eq : ∀ {α : Type} {x y : α} {q : ℚ},
      y ∈ (Finsupp.single x q).support → y = x := fun hy => by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hy (Finsupp.single_eq_of_ne hne)
  have hcone_supp : ∀ {k m : ℕ} (p : BarySimplex m) (c : AffChain k m)
      (u : Fin (k + 2) → BarySimplex m),
      u ∈ (affCone p c).support → ∃ w ∈ c.support, u = Fin.cons p w := by
    intro k m p c u hu
    obtain ⟨w, hw, hwu⟩ := mem_support_linearCombination _ c u hu
    exact ⟨w, hw, hsingle_eq hwu⟩
  have hpush_supp : ∀ {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m) (c : AffChain k l)
      (u : Fin (k + 1) → BarySimplex m),
      u ∈ (pushAff v c).support → ∃ w ∈ c.support, u = fun j => affMap v (w j) := by
    intro k l m v c u hu
    obtain ⟨w, hw, hwu⟩ := mem_support_linearCombination _ c u hu
    exact ⟨w, hw, hsingle_eq hwu⟩
  have hbd_supp : ∀ {k m : ℕ} (v : Fin (k + 2) → BarySimplex m)
      (u : Fin (k + 1) → BarySimplex m),
      u ∈ (affBoundary k m (Finsupp.single v 1)).support →
        ∃ i : Fin (k + 2), u = v ∘ i.succAbove := by
    intro k m v u hu
    rw [affBoundary, Finsupp.linearCombination_single, one_smul] at hu
    by_contra h
    push Not at h
    have h0 : (∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)) u = 0 := by
      rw [Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro i _
      exact Finsupp.single_eq_of_ne (h i)
    exact Finsupp.mem_support_iff.mp hu h0
  have hpush_avg : ∀ {k l m : ℕ} (f : Fin (l + 1) → Fin (m + 1)) (hf : Function.Injective f)
      (u : Fin (k + 1) → BarySimplex l) (S : Fin (k + 1) → Finset (Fin (l + 1)))
      (havg : ∀ a r, (u a).val r = (∑ i ∈ S a, (baryVertex l i).val r) / ((S a).card : ℝ))
      (a : Fin (k + 1)) (r : Fin (m + 1)),
      (affMap (baryVertex m ∘ f) (u a)).val r =
        (∑ i ∈ (S a).image f, (baryVertex m i).val r) / (((S a).image f).card : ℝ) := by
    intro k l m f hf u S havg a r
    rw [Finset.card_image_of_injective _ hf, Finset.sum_image (fun _ _ _ _ h => hf h)]
    change (∑ j : Fin (l + 1), (u a).val j * (baryVertex m (f j)).val r) = _
    simp_rw [havg, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    calc
      (∑ j : Fin (l + 1), (∑ i ∈ S a, (baryVertex l i).val j) * (baryVertex m (f j)).val r)
          = ∑ j : Fin (l + 1), ∑ i ∈ S a, (baryVertex l i).val j * (baryVertex m (f j)).val r := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      _ = ∑ i ∈ S a, ∑ j : Fin (l + 1), (baryVertex l i).val j * (baryVertex m (f j)).val r :=
            Finset.sum_comm
      _ = ∑ i ∈ S a, (baryVertex m (f i)).val r := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp [baryVertex]
            · intro j _ hji; simp [baryVertex, Pi.single_eq_of_ne hji]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
  intro n
  induction n with
  | zero =>
    intro u hu
    have hu_eq : u = baryVertex 0 := hsingle_eq hu
    subst hu_eq
    refine ⟨fun _ => Finset.univ, fun _ => ⟨0, Finset.mem_univ 0⟩,
      fun _ _ _ => Finset.subset_univ _, fun a r => ?_⟩
    fin_cases a; fin_cases r
    simp [baryVertex]
  | succ k ih =>
    intro u hu
    rw [sdAff_succ k] at hu
    obtain ⟨w₁, hw₁, rfl⟩ := hcone_supp _ _ u hu
    obtain ⟨v₁, hv₁, hw₁'⟩ := mem_support_linearCombination _ _ w₁ hw₁
    obtain ⟨i₁, rfl⟩ := hbd_supp (baryVertex (k + 1)) v₁ hv₁
    obtain ⟨u₁, hu₁, rfl⟩ := hpush_supp _ _ w₁ hw₁'
    obtain ⟨S₁, hne₁, hmono₁, havg₁⟩ := ih u₁ hu₁
    refine ⟨Fin.cons Finset.univ (fun a => (S₁ a).image i₁.succAbove), ?_, ?_, ?_⟩
    · intro a; refine Fin.cases ⟨0, Finset.mem_univ 0⟩ (fun j => (hne₁ j).image _) a
    · intro a b hab
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · simp only [Fin.cons_zero]; exact Finset.subset_univ _
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · exfalso; change a'.succ.val ≤ (0 : Fin (k + 2)).val at hab; simp at hab
        · simp only [Fin.cons_succ]
          exact Finset.image_subset_image (hmono₁ a' b' (Fin.succ_le_succ_iff.mp hab))
    · intro a r
      refine Fin.cases ?_ (fun j => ?_) a
      · simp only [Fin.cons_zero, barycenter, Finset.card_univ, Fintype.card_fin]
        congr 1
        · rw [Finset.sum_eq_single r]
          · simp [baryVertex]
          · intro j _ hj; simp [baryVertex, Pi.single_eq_of_ne (Ne.symm hj)]
          · intro hr; exact (hr (Finset.mem_univ r)).elim
        · push_cast; ring
      · simpa only [Fin.cons_succ] using
          hpush_avg i₁.succAbove Fin.succAbove_right_injective u₁ S₁ havg₁ j r

private theorem sdChain_contracts {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s₀ : Simplex (k + 1) E) (m : ℕ) (τ : Simplex (k + 1) E)
    (hτ : τ ∈ ((sdChain (k + 1))^[m] (Finsupp.single s₀ 1)).support) :
    ∃ w : Fin (k + 2) → BarySimplex (k + 1),
      τ = s₀.comp (affMap w) ∧
      ∀ a b : Fin (k + 2), dist (w a) (w b) ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ m := by
  induction m generalizing τ with
  | zero =>
    have hτ' : τ = s₀ := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hτ (Finsupp.single_eq_of_ne hne)
    subst hτ'
    refine ⟨baryVertex (k + 1), ?_, fun a b => ?_⟩
    · rw [affMap_id]; rfl
    · rw [pow_zero]
      change dist (baryVertex (k + 1) a).val (baryVertex (k + 1) b).val ≤ 1
      rw [dist_pi_le_iff zero_le_one]
      intro r
      rw [Real.dist_eq]
      have ha := (baryVertex (k + 1) a).2.1 r
      have hb := (baryVertex (k + 1) b).2.1 r
      have ha1 : (baryVertex (k + 1) a).val r ≤ 1 := by
        calc (baryVertex (k + 1) a).val r ≤ ∑ j : Fin (k + 2), (baryVertex (k + 1) a).val j :=
              Finset.single_le_sum (fun j _ => (baryVertex (k + 1) a).2.1 j) (Finset.mem_univ r)
          _ = 1 := (baryVertex (k + 1) a).2.2
      have hb1 : (baryVertex (k + 1) b).val r ≤ 1 := by
        calc (baryVertex (k + 1) b).val r ≤ ∑ j : Fin (k + 2), (baryVertex (k + 1) b).val j :=
              Finset.single_le_sum (fun j _ => (baryVertex (k + 1) b).2.1 j) (Finset.mem_univ r)
          _ = 1 := (baryVertex (k + 1) b).2.2
      rw [abs_le]; constructor <;> linarith
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at hτ
    obtain ⟨σ, hσ, hστ⟩ := mem_support_linearCombination _ _ τ hτ
    obtain ⟨u, hu, rfl⟩ := mem_support_pushChain_toChain σ (sdAff (k + 1)) τ hστ
    obtain ⟨w, rfl, hw⟩ := ih σ hσ
    obtain ⟨S, hne, hmono, havg⟩ := sdAff_support_nested (k + 1) u hu
    let w' : Fin (k + 2) → BarySimplex (k + 1) := fun a => affMap w (u a)
    refine ⟨w', ?_, ?_⟩
    · change (s₀.comp (affMap w)).comp (affMap u) = s₀.comp (affMap w')
      rw [ContinuousMap.comp_assoc, affMap_comp]
    · have hw'_avg : ∀ a r, (w' a).val r = (∑ i ∈ S a, (w i).val r) / ((S a).card : ℝ) := by
        intro a r
        change (∑ j : Fin (k + 2), (u a).val j * (w j).val r) = _
        simp_rw [havg a, div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1
        calc
          (∑ j : Fin (k + 2), (∑ i ∈ S a, (baryVertex (k + 1) i).val j) * (w j).val r)
              = ∑ j : Fin (k + 2), ∑ i ∈ S a, (baryVertex (k + 1) i).val j * (w j).val r := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
          _ = ∑ i ∈ S a, ∑ j : Fin (k + 2), (baryVertex (k + 1) i).val j * (w j).val r :=
                Finset.sum_comm
          _ = ∑ i ∈ S a, (w i).val r := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_eq_single i]
                · simp [baryVertex]
                · intro j _ hji; simp [baryVertex, Pi.single_eq_of_ne hji]
                · intro hi; exact (hi (Finset.mem_univ i)).elim
      intro a b
      rw [pow_succ']
      rcases le_total a b with hab | hba
      · rw [dist_comm]
        exact dist_nested_avg_le_gen (by positivity) hw (S b) (S a) (hne b) (hmono a b hab)
          (w' b) (w' a) (hw'_avg b) (hw'_avg a)
      · exact dist_nested_avg_le_gen (by positivity) hw (S a) (S b) (hne a) (hmono b a hba)
          (w' a) (w' b) (hw'_avg a) (hw'_avg b)

end AffineBarycentric

/-! ## Section 3. Compactness Two-Open-Set Lebesgue Number & Main Proof -/

section TwoSetCover

private theorem compactSpace_barySimplex (n : ℕ) : CompactSpace (BarySimplex n) := by
  have hsub : (_root_.stdSimplex ℝ (Fin (n + 1)) : Set (Fin (n + 1) → ℝ)) ⊆
      Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    calc x i ≤ ∑ j : Fin (n + 1), x j :=
          Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
      _ = 1 := hx.2
  have hclosed : IsClosed (_root_.stdSimplex ℝ (Fin (n + 1)) : Set (Fin (n + 1) → ℝ)) := by
    have h1 : IsClosed {x : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), 0 ≤ x i} := by
      have heq : {x : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), 0 ≤ x i} =
          ⋂ i : Fin (n + 1), {x : Fin (n + 1) → ℝ | 0 ≤ x i} := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), x i = 1} :=
      isClosed_eq (continuous_finset_sum_real Finset.univ
        (fun i (x : Fin (n + 1) → ℝ) => x i) fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hcomp : IsCompact (_root_.stdSimplex ℝ (Fin (n + 1)) : Set (Fin (n + 1) → ℝ)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  exact isCompact_iff_compactSpace.mp hcomp

private theorem exists_two_open_lebesgue {n : ℕ}
    {U₀ V₀ : Set (BarySimplex n)} (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀)
    (hcov : ∀ x : BarySimplex n, x ∈ U₀ ∨ x ∈ V₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : BarySimplex n → BarySimplex n,
      (∀ x y : BarySimplex n, dist (f x) (f y) < δ) →
      (∀ x, f x ∈ U₀) ∨ (∀ x, f x ∈ V₀) := by
  have : CompactSpace (BarySimplex n) := compactSpace_barySimplex n
  let K₁ : Set (BarySimplex n) := U₀ᶜ
  let K₂ : Set (BarySimplex n) := V₀ᶜ
  rcases K₁.eq_empty_or_nonempty with hK1_emp | hK1_ne
  · refine ⟨1, zero_lt_one, fun f _ => Or.inl fun x => ?_⟩
    by_contra hx
    have hmem : f x ∈ K₁ := hx
    rw [hK1_emp] at hmem
    exact hmem
  · rcases K₂.eq_empty_or_nonempty with hK2_emp | hK2_ne
    · refine ⟨1, zero_lt_one, fun f _ => Or.inr fun x => ?_⟩
      by_contra hx
      have hmem : f x ∈ K₂ := hx
      rw [hK2_emp] at hmem
      exact hmem
    · have hK1_comp : IsCompact K₁ := (isClosed_compl_iff.mpr hU₀).isCompact
      have hK2_comp : IsCompact K₂ := (isClosed_compl_iff.mpr hV₀).isCompact
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
        (hK1_comp.prod hK2_comp).exists_isMinOn (hK1_ne.prod hK2_ne) continuous_dist.continuousOn
      have hne : p₀.1 ≠ p₀.2 := by
        intro heq
        rcases hcov p₀.1 with h1 | h2
        · exact hp₀_mem.1 h1
        · exact hp₀_mem.2 (heq ▸ h2)
      refine ⟨dist p₀.1 p₀.2, dist_pos.mpr hne, fun f hf => ?_⟩
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      have hle : dist p₀.1 p₀.2 ≤ dist (f x) (f y) :=
        isMinOn_iff.mp hp₀_min (f x, f y) ⟨hx, hy⟩
      exact not_lt_of_ge hle (hf x y)

private theorem sdChain_iter_zero {n : ℕ} {E : Type*} [TopologicalSpace E] (m : ℕ) :
    (sdChain n)^[m] (0 : Chain n E) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

private theorem sdChain_iter_add {n : ℕ} {E : Type*} [TopologicalSpace E]
    (m : ℕ) (x y : Chain n E) :
    (sdChain n)^[m] (x + y) = (sdChain n)^[m] x + (sdChain n)^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem sdChain_iter_smul {n : ℕ} {E : Type*} [TopologicalSpace E]
    (m : ℕ) (q : ℚ) (x : Chain n E) :
    (sdChain n)^[m] (q • x) = q • (sdChain n)^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

private theorem sdChain_iter_sum {n : ℕ} {E : Type*} [TopologicalSpace E] {ι : Type*}
    (m : ℕ) (s : Finset ι) (f : ι → Chain n E) :
    (sdChain n)^[m] (∑ i ∈ s, f i) = ∑ i ∈ s, (sdChain n)^[m] (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, sdChain_iter_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sdChain_iter_add, ih]

private theorem barySimplex0_eq (x y : BarySimplex 0) : x = y := by
  apply Subtype.ext
  funext i
  fin_cases i
  have hx : x.val 0 = 1 := by simpa using x.2.2
  have hy : y.val 0 = 1 := by simpa using y.2.2
  exact hx.trans hy.symm

theorem small_chains_two_open : OMA.R_wp_hodge_conjecture_R2_H3_R3.H2 := by
  intro E _ Y U V hU hV hcov j a ha hcyc
  cases j with
  | zero =>
    refine ⟨a, ha, hcyc, ?_, 0, OMA.R_wp_hodge_conjecture_R2.chainIn_zero' Y, by simp⟩
    intro s hs
    let x₀ : BarySimplex 0 := baryVertex 0 0
    rcases hcov (ha s hs x₀) with hxU | hxV
    · exact Or.inl fun x => barySimplex0_eq x x₀ ▸ hxU
    · exact Or.inr fun x => barySimplex0_eq x x₀ ▸ hxV
  | succ k =>
    have hsmall_single : ∀ s₀ ∈ a.support,
        ∃ M : ℕ, ∀ m ≥ M, ∀ τ ∈ ((sdChain (k + 1))^[m] (Finsupp.single s₀ 1)).support,
          (∀ x, τ x ∈ U) ∨ (∀ x, τ x ∈ V) := by
      intro s₀ hs₀
      have hcov_s₀ : ∀ x : BarySimplex (k + 1), x ∈ s₀ ⁻¹' U ∨ x ∈ s₀ ⁻¹' V :=
        fun x => hcov (ha s₀ (Finsupp.mem_support_iff.mp hs₀) x)
      obtain ⟨δ, hδ_pos, hleb⟩ :=
        exists_two_open_lebesgue (hU.preimage s₀.continuous) (hV.preimage s₀.continuous) hcov_s₀
      have hlt1 : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hnonneg : 0 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ_pos hlt1
      refine ⟨M, fun m hm τ hτ => ?_⟩
      obtain ⟨w, rfl, hw⟩ := sdChain_contracts s₀ m τ hτ
      have hpow : (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ m ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ M :=
        pow_le_pow_of_le_one hnonneg (le_of_lt hlt1) hm
      have hdiam : ∀ x y : BarySimplex (k + 1), dist (affMap w x) (affMap w y) < δ :=
        fun x y => lt_of_le_of_lt ((dist_affMap_le w (pow_nonneg hnonneg m) hw x y).trans hpow) hM
      exact hleb (affMap w) hdiam
    let f : {s₀ // s₀ ∈ a.support} → ℕ := fun s₀ => Classical.choose (hsmall_single s₀.1 s₀.2)
    let M : ℕ := Finset.univ.sup f
    let u : Chain (k + 1) E := (sdChain (k + 1))^[M] a
    let b : Chain (k + 2) E := HChainIter k M a
    refine ⟨u, sdChain_chainIn_iter (k + 1) M ha, sdChain_isCycle_iter k M hcyc, ?_,
      b, HChainIter_chainIn k M ha, HChainIter_boundary k M hcyc⟩
    intro τ hτ
    have hex_s₀ : ∃ s₀ : {s₀ // s₀ ∈ a.support},
        τ ∈ ((sdChain (k + 1))^[M] (Finsupp.single s₀.1 1)).support := by
      by_contra hnone
      push Not at hnone
      apply hτ
      have ha_sum : a = ∑ s₀ : {s₀ // s₀ ∈ a.support},
          (a s₀.1) • Finsupp.single s₀.1 (1 : ℚ) := by
        conv_lhs => rw [← OMA.R_wp_hodge_conjecture_R2_H3_R3.atom_decomp a]
        exact (Finset.sum_coe_sort a.support
          (fun s₀ => (a s₀) • Finsupp.single s₀ (1 : ℚ))).symm
      change ((sdChain (k + 1))^[M] a) τ = 0
      rw [ha_sum, sdChain_iter_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s₀ _ => ?_
      rw [sdChain_iter_smul, Finsupp.smul_apply,
        Finsupp.notMem_support_iff.mp (hnone s₀), smul_zero]
    obtain ⟨s₀, hτ_s₀⟩ := hex_s₀
    have hle : f s₀ ≤ M := Finset.le_sup (f := f) (Finset.mem_univ s₀)
    exact Classical.choose_spec (hsmall_single s₀.1 s₀.2) M hle τ hτ_s₀

end TwoSetCover

end WP.TwoSetSmallChains

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3.H2 :=
  WP.TwoSetSmallChains.small_chains_two_open
