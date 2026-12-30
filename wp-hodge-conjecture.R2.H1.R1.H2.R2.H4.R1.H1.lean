import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1_H2_R2_H4_R1

/-!
# Proof of wp-hodge-conjecture.R2.H1.R1.H2.R2.H4.R1.H1

Unconditional proof that any finite union `⋃ i : Fin r, (F i) '' (W i)` of `C¹` images of
smooth projective `k`-folds `W i ⊆ HSpace p` whose individual component images are projectively
algebraic in `HSpace m` satisfies `SmallSupport m k (⋃ i : Fin r, (F i) '' (W i))`.

1. Finite unions of `ProjAlg m` subsets are `ProjAlg m` by induction over `Finset.univ`
   using `projAlg_empty'` and `projAlg_union`.
2. Every rank-1 Hermitian projector `y = projPt z` (`z ≠ 0`) has unit trace
   `∑ t, y (t, t) = 1`, hence at least one nonzero diagonal entry `y (t, t) ≠ 0`, whose
   `t`-th column `fun l => y (l, t)` is a nonzero scalar multiple of `z` projecting back to `y`.
3. Countable chart extraction on each `W i` combined with `C¹` differentiability of
   `u ↦ F i (projPt (g i x u)) (·, t)` and Haar-measure nullity (`patch_image_null`) yields a
   single `(k+1)`-tuple of linear forms `L` avoiding every component `(F i) '' (W i)` simultaneously.
-/

namespace WP.SmoothImageUnionSmallSupport

open MeasureTheory Set OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R2
  (projAlg_empty' projAlg_union normSum_ne_zero' projPt_smul
   dot_eq_zero_of_projPt_eq patch_image_null row_in_patch)
open scoped BigOperators Classical

private theorem projAlg_biUnion_finset {ι : Type*} {m : ℕ} (s : Finset ι)
    (B : ι → Set (HSpace m)) (hB : ∀ i ∈ s, ProjAlg m (B i)) :
    ProjAlg m (⋃ i ∈ s, B i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (⋃ i ∈ (∅ : Finset ι), B i) = ∅ := by simp
    rw [h0]
    exact projAlg_empty' m
  | @insert a s ha ih =>
    have hins : (⋃ i ∈ insert a s, B i) = B a ∪ ⋃ i ∈ s, B i := by
      ext x; simp
    rw [hins]
    exact projAlg_union (hB a (Finset.mem_insert_self a s))
      (ih (fun i hi => hB i (Finset.mem_insert_of_mem hi)))

private theorem projAlg_iUnion_fintype {ι : Type*} [Fintype ι] {m : ℕ}
    (B : ι → Set (HSpace m)) (hB : ∀ i, ProjAlg m (B i)) :
    ProjAlg m (⋃ i, B i) := by
  have heq : (⋃ i, B i) = ⋃ i ∈ (Finset.univ : Finset ι), B i := by
    ext x; simp
  rw [heq]
  exact projAlg_biUnion_finset Finset.univ B (fun i _ => hB i)

private theorem matrixTrace_projPt {m : ℕ} {z : Fin (m + 1) → ℂ} (hz : z ≠ 0) :
    (∑ t : Fin (m + 1), projPt z (t, t)) = 1 := by
  have hden : (∑ j : Fin (m + 1), z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
  simp only [projPt, ← Finset.sum_div]
  exact div_self hden

private theorem exists_diag_ne_zero_of_projPt {m : ℕ} {z : Fin (m + 1) → ℂ} (hz : z ≠ 0) :
    ∃ t : Fin (m + 1), projPt z (t, t) ≠ 0 := by
  have htr : (∑ t : Fin (m + 1), projPt z (t, t)) = 1 := matrixTrace_projPt hz
  by_contra h
  have hall : ∀ t : Fin (m + 1), projPt z (t, t) = 0 :=
    fun t => Classical.not_not.mp fun hne => h ⟨t, hne⟩
  simp only [hall, Finset.sum_const_zero] at htr
  exact zero_ne_one htr

private theorem projPt_col_lift {m : ℕ} {z : Fin (m + 1) → ℂ} (hz : z ≠ 0)
    {t : Fin (m + 1)} (ht : projPt z (t, t) ≠ 0) :
    (fun l : Fin (m + 1) => projPt z (l, t)) ≠ 0 ∧
      projPt (fun l : Fin (m + 1) => projPt z (l, t)) = projPt z := by
  have hden : (∑ j : Fin (m + 1), z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
  have hzt : z t ≠ 0 := by
    intro h0
    apply ht
    simp [projPt, h0]
  let α : ℂ := star (z t) / (∑ j : Fin (m + 1), z j * star (z j))
  have hα : α ≠ 0 := div_ne_zero (star_ne_zero.mpr hzt) hden
  have hcol : (fun l : Fin (m + 1) => projPt z (l, t)) = α • z := by
    funext l
    simp only [projPt, Pi.smul_apply, smul_eq_mul, α]
    ring
  refine ⟨?_, ?_⟩
  · rw [hcol]
    intro h0
    have := congrFun h0 t
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact mul_ne_zero hα hzt this
  · rw [hcol]
    exact projPt_smul z hα

private theorem differentiableOn_real_projPt {p k : ℕ} {U : Set (HChartSpace k)}
    {g : HChartSpace k → (Fin (p + 1) → ℂ)}
    (hU : IsOpen U) (hg_hol : DifferentiableOn ℂ g U) (hg_ne : ∀ u ∈ U, g u ≠ 0) :
    DifferentiableOn ℝ (fun u => projPt (g u)) U := by
  intro u hu
  apply DifferentiableAt.differentiableWithinAt
  have hgu : DifferentiableAt ℝ g u :=
    (hg_hol.differentiableAt (hU.mem_nhds hu)).restrictScalars ℝ
  have hcoord : ∀ l : Fin (p + 1), DifferentiableAt ℝ (fun x => g x l) u :=
    fun l => differentiableAt_pi.mp hgu l
  have hconj : ∀ l : Fin (p + 1), DifferentiableAt ℝ (fun x => star (g x l)) u :=
    fun l => Complex.conjCLE.differentiableAt.comp u (hcoord l)
  have hden : DifferentiableAt ℝ (fun x => ∑ j : Fin (p + 1), g x j * star (g x j)) u := by
    have hsum : ∀ s : Finset (Fin (p + 1)),
        DifferentiableAt ℝ (fun x => ∑ j ∈ s, g x j * star (g x j)) u := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact differentiableAt_const 0
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hcoord a).mul (hconj a)).add ih
    exact hsum Finset.univ
  have hden_ne : (∑ j : Fin (p + 1), g u j * star (g u j)) ≠ 0 :=
    normSum_ne_zero' (hg_ne u hu)
  rw [differentiableAt_pi]
  intro ij
  change DifferentiableAt ℝ
    (fun x => (g x ij.1 * star (g x ij.2)) * (∑ j : Fin (p + 1), g x j * star (g x j))⁻¹) u
  exact ((hcoord ij.1).mul (hconj ij.2)).mul (hden.inv hden_ne)

theorem smoothImageUnion_smallSupport : OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2_H4_R1.H1 := by
  intro r p m k W F hW hF hAlgComp
  have hAlg : ProjAlg m (⋃ i : Fin r, (F i) '' (W i)) :=
    projAlg_iUnion_fintype (fun i : Fin r => (F i) '' (W i)) hAlgComp
  choose U V g _ hHol hVopen hxV himg _ using fun (i : Fin r) (x : W i) => (hW i).2.2 x.1 x.2
  choose T hT_cnt hT_cov using fun i : Fin r =>
    TopologicalSpace.isOpen_iUnion_countable (V i) (hVopen i)
  let liftG : ∀ (i : Fin r) (x : W i) (t : Fin (m + 1)), HChartSpace k → (Fin (m + 1) → ℂ) :=
    fun i x t u l => F i (projPt (g i x u)) (l, t)
  let patch : ∀ (i : Fin r) (x : W i) (t : Fin (m + 1)) (l₀ : Fin (m + 1)),
      Set (Fin (k + 1) → Fin (m + 1) → ℂ) :=
    fun i x t l₀ =>
      (fun (M : Fin (k + 1) → Fin (m + 1) → ℂ) (j : Fin (k + 1)) (l : Fin (m + 1)) =>
          if l = l₀ then
            -(∑ b : Fin m, M j (l₀.succAbove b) *
                liftG i x t (fun a : Fin k => M a.castSucc l₀) (l₀.succAbove b)) /
              liftG i x t (fun a : Fin k => M a.castSucc l₀) l₀
          else M j l) ''
        {M : Fin (k + 1) → Fin (m + 1) → ℂ | M (Fin.last k) l₀ = 0 ∧
          (fun a : Fin k => M a.castSucc l₀) ∈ U i x ∧
          liftG i x t (fun a : Fin k => M a.castSucc l₀) l₀ ≠ 0}
  let bad : Set (Fin (k + 1) → Fin (m + 1) → ℂ) :=
    ⋃ i : Fin r, ⋃ x ∈ T i, ⋃ t : Fin (m + 1), ⋃ l₀ : Fin (m + 1), patch i x t l₀
  have hbad_null : Measure.addHaar bad = 0 := by
    refine measure_iUnion_null fun i => ?_
    refine (measure_biUnion_null_iff (hT_cnt i)).mpr fun x _ => ?_
    refine measure_iUnion_null fun t => ?_
    refine measure_iUnion_null fun l₀ => ?_
    have hdiff_lift : DifferentiableOn ℝ (liftG i x t) (U i x) := by
      have h1 : DifferentiableOn ℝ (fun u => projPt (g i x u)) (U i x) :=
        differentiableOn_real_projPt (hHol i x).1 (hHol i x).2.1
          (fun u hu => ((hHol i x).2.2 u hu).1)
      have h2 : Differentiable ℝ (F i) := (hF i).differentiable one_ne_zero
      have hcomp : DifferentiableOn ℝ (fun u => F i (projPt (g i x u))) (U i x) :=
        h2.comp_differentiableOn h1
      rw [differentiableOn_pi]
      intro l
      exact (differentiableOn_pi.mp hcomp) (l, t)
    exact patch_image_null (hHol i x).1 hdiff_lift l₀
  have hproper : bad ≠ Set.univ := by
    intro he
    rw [he] at hbad_null
    exact (NeZero.ne (Measure.addHaar (Set.univ : Set (Fin (k + 1) → Fin (m + 1) → ℂ)))) hbad_null
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzY
  by_contra hnone
  have hzero : ∀ j : Fin (k + 1), (∑ l : Fin (m + 1), L j l * z l) = 0 :=
    fun j => Classical.not_not.mp fun hne => hnone ⟨j, hne⟩
  obtain ⟨i, hiY⟩ := Set.mem_iUnion.mp hzY
  rcases hiY with ⟨q, hqW, hqF⟩
  have hq_cov : q ∈ ⋃ x : W i, V i x := Set.mem_iUnion.mpr ⟨⟨q, hqW⟩, hxV i ⟨q, hqW⟩⟩
  rw [← hT_cov i] at hq_cov
  obtain ⟨x, hxT, hqxV⟩ := Set.mem_iUnion₂.mp hq_cov
  have hq_inter : q ∈ W i ∩ V i x := ⟨hqW, hqxV⟩
  rw [← himg i x] at hq_inter
  rcases hq_inter with ⟨u, huU, hqg_eq⟩
  obtain ⟨t, ht_ne⟩ := exists_diag_ne_zero_of_projPt hz
  have hF_eq : F i (projPt (g i x u)) = projPt z := by
    dsimp only at hqg_eq
    rw [hqg_eq, hqF]
  have hcol_eq : liftG i x t u = fun l => projPt z (l, t) := by
    funext l; simp [liftG, hF_eq]
  obtain ⟨hw_ne, hpw_eq⟩ := projPt_col_lift hz ht_ne
  rw [← hcol_eq] at hw_ne hpw_eq
  have hex_l₀ : ∃ l₀ : Fin (m + 1), liftG i x t u l₀ ≠ 0 := by
    by_contra h0
    exact hw_ne (funext fun l => Classical.not_not.mp fun hl => h0 ⟨l, hl⟩)
  obtain ⟨l₀, hl₀⟩ := hex_l₀
  have hL_lift : ∀ j : Fin (k + 1), (∑ l : Fin (m + 1), L j l * liftG i x t u l) = 0 :=
    fun j => dot_eq_zero_of_projPt_eq hw_ne hpw_eq.symm (L j) (hzero j)
  apply hL
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨x, hxT,
    Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨l₀, row_in_patch huU l₀ hl₀ L hL_lift⟩⟩⟩⟩

end WP.SmoothImageUnionSmallSupport

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2_H4_R1.H1 :=
  WP.SmoothImageUnionSmallSupport.smoothImageUnion_smallSupport
