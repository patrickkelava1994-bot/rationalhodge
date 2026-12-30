import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H1_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R3.H2.R1.H1.R1.H1

/-!
# Unconditional Boundary-Degree Algebraic Cycle Realization (`R3.H2.R1.H1.R1.H1`)

Proves `OMA.R_wp_hodge_conjecture_R3_H2_R1_H1_R1.H1` unconditionally:
* For `k = 0`, every `0`-chain `c` in `X` has all vertices contained in a finite subset `S ⊆ X`,
  which is projectively algebraic (`projAlg_finset`) and avoided by a Haar-generic hyperplane
  (`exists_dot_ne_zero`), yielding `SmallSupport n 0 (S : Set (HSpace n))` and `ChainIn S c`.
* For `k = d`, a countable open holomorphic chart cover of `X` combined with Haar-nullity of the
  `(d + 1)`-hyperplane incidence varieties (`patch_image_null`) proves `SmallSupport n d X`,
  so `Y = X` itself carries `c`.
-/

namespace WP.BoundaryDegreeAlgebraicSupport

open OMA.S_wp_hodge_conjecture MeasureTheory Set
open scoped Classical BigOperators

private theorem normSum_ne_zero {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

private theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) =
      (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [projPt]
  ring

private theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

private theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) =
      (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) =
    (α * star α) * (w ij.1 * star (w ij.2)) by ring, mul_div_mul_left _ _ hα']

private theorem projAlg_empty (n : ℕ) : ProjAlg n ∅ := by
  refine ⟨{1}, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro x
    constructor
    · intro h
      exact absurd h (Set.notMem_empty x)
    · rintro ⟨_, _, _, h⟩
      have h1 := h 1 (Set.mem_singleton 1)
      simp at h1

private theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 -
      MvPolynomial.C (w p.1) * MvPolynomial.X p.2), ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra h
        push Not at h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]

private theorem projAlg_union {n : ℕ} {A B : Set (HSpace n)}
    (hA : ProjAlg n A) (hB : ProjAlg n B) : ProjAlg n (A ∪ B) := by
  obtain ⟨E₁, hE₁h, hE₁⟩ := hA
  obtain ⟨E₂, hE₂h, hE₂⟩ := hB
  refine ⟨{h | ∃ f ∈ E₁, ∃ g ∈ E₂, h = f * g}, ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨e₁, he₁⟩ := hE₁h f hf
    obtain ⟨e₂, he₂⟩ := hE₂h g hg
    exact ⟨e₁ + e₂, he₁.mul he₂⟩
  · intro x
    constructor
    · rintro (hx | hx)
      · obtain ⟨z, hz, rfl, h1⟩ := (hE₁ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, hf, g, _, rfl⟩
        rw [map_mul, h1 f hf, zero_mul]
      · obtain ⟨z, hz, rfl, h2⟩ := (hE₂ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, _, g, hg, rfl⟩
        rw [map_mul, h2 g hg, mul_zero]
    · rintro ⟨z, hz, rfl, hall⟩
      by_cases h1 : ∀ f ∈ E₁, MvPolynomial.eval z f = 0
      · exact Or.inl ((hE₁ _).mpr ⟨z, hz, rfl, h1⟩)
      · push Not at h1
        obtain ⟨f, hf, hfz⟩ := h1
        refine Or.inr ((hE₂ _).mpr ⟨z, hz, rfl, fun g hg => ?_⟩)
        have hfg := hall (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hfz

private theorem projAlg_finset {n : ℕ} (S : Finset (HSpace n))
    (hS : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y) :
    ProjAlg n (S : Set (HSpace n)) := by
  induction S using Finset.induction_on with
  | empty => simpa using projAlg_empty n
  | @insert y s _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    obtain ⟨w, hw, rfl⟩ := hS y (Finset.mem_insert_self y s)
    exact projAlg_union (projAlg_singleton hw)
      (ih fun u hu => hS u (Finset.mem_insert_of_mem hu))

private theorem exists_dot_ne_zero {n : ℕ} (W : Finset (Fin (n + 1) → ℂ))
    (hW : ∀ w ∈ W, w ≠ 0) :
    ∃ v : Fin (n + 1) → ℂ, ∀ w ∈ W, (∑ i, v i * w i) ≠ 0 := by
  let S : (Fin (n + 1) → ℂ) → Submodule ℝ (Fin (n + 1) → ℂ) := fun w =>
    { carrier := {v | ∑ i, v i * w i = 0}
      add_mem' := by
        intro a b ha hb
        change ∑ i, (a + b) i * w i = 0
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := by
        intro r a ha
        change ∑ i, (r • a) i * w i = 0
        simp only [Pi.smul_apply, Complex.real_smul, mul_assoc, ← Finset.mul_sum]
        rw [ha, mul_zero] }
  have hS : ∀ w ∈ W, S w ≠ ⊤ := by
    intro w hw htop
    have hmem : (fun i => star (w i)) ∈ S w := by rw [htop]; trivial
    have h0 : ∑ i, star (w i) * w i = 0 := hmem
    apply normSum_ne_zero (hW w hw)
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hnull : Measure.addHaar (⋃ w : W, (S w.1 : Set (Fin (n + 1) → ℂ))) = 0 :=
    measure_iUnion_null fun w => Measure.addHaar_submodule _ _ (hS w.1 w.2)
  have hne : (⋃ w : W, (S w.1 : Set (Fin (n + 1) → ℂ))) ≠ Set.univ := by
    intro h
    rw [h] at hnull
    exact (NeZero.ne (Measure.addHaar (Set.univ : Set (Fin (n + 1) → ℂ)))) hnull
  obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr hne
  exact ⟨v, fun w hw h => hv (Set.mem_iUnion.mpr ⟨⟨w, hw⟩, h⟩)⟩

private theorem baryZero_eq (t t' : BarySimplex 0) : t = t' := by
  have : Subsingleton (Fin (0 + 1)) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact Subsingleton.elim t t'

private theorem patch_domain_null {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    Measure.addHaar {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
      (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} = 0 := by
  let S : Submodule ℝ (Fin (d + 1) → Fin (n + 1) → ℂ) :=
    { carrier := {M | M (Fin.last d) i = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a _ _ + b _ _ = 0
        rw [ha, hb, add_zero]
      smul_mem' := by
        intro r a ha
        change r • a _ _ = 0
        rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (Fin (d + 1) → Fin (n + 1) → ℂ))) (fun _ h => h.1)
    (Measure.addHaar_submodule Measure.addHaar S hS)

private theorem patch_image_null {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℝ g U) (i : Fin (n + 1)) :
    Measure.addHaar ((fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0}) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (patch_domain_null U g i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (fun A : Fin (d + 1) → Fin (n + 1) → ℂ =>
      (fun a : Fin d => A a.castSucc i)) M := by fun_prop
  have hlift := ((hg _ hM.2.1).differentiableAt (hU.mem_nhds hM.2.1)).comp M hp
  have hc (t : Fin (n + 1)) : DifferentiableAt ℝ
      (fun A : Fin (d + 1) → Fin (n + 1) → ℂ => g (fun a : Fin d => A a.castSucc i) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [if_neg h]
    fun_prop

private theorem row_in_patch {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {u : HChartSpace d} (hu : u ∈ U)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Fin (d + 1) → Fin (n + 1) → ℂ)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} := by
  let M : Fin (d + 1) → Fin (n + 1) → ℂ := fun j l =>
    if l = i then Fin.lastCases (0 : ℂ) u j else L j l
  have hp : (fun a : Fin d => M a.castSucc i) = u := by
    funext a
    simp [M]
  have hM : ∀ j b, M j (i.succAbove b) = L j (i.succAbove b) := by
    intro j b
    simp [M, Fin.succAbove_ne]
  refine ⟨M, ⟨by simp [M], hp ▸ hu, hp ▸ hi⟩, ?_⟩
  funext j l
  dsimp only
  by_cases h : l = i
  · subst l
    rw [if_pos rfl, hp]
    simp only [hM]
    rw [div_eq_iff hi]
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    linear_combination -hs
  · rw [if_neg h]
    simp [M, h]

private theorem smoothProj_smallSupport {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  obtain ⟨hAlg, _, hCharts⟩ := hX
  choose U V g h hu hv hxV himg _ using fun x : X => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Fin (d + 1) → Fin (n + 1) → ℂ) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g x (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g x (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U x ∧ g x (fun a : Fin d => M a.castSucc i) i ≠ 0}
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    exact patch_image_null (hu x).1 ((hu x).2.1.restrictScalars ℝ) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin (d + 1) → Fin (n + 1) → ℂ)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z _ hzX
  by_contra hzero
  push Not at hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra ha
    push Not at ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨i, row_in_patch huu i hi L
    (fun j => dot_eq_zero_of_projPt_eq hw he.symm (L j) (hzero j))⟩⟩

theorem boundary_degree_algebraic_support :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H1_R1.H1 := by
  intro n d X hX k _ hbdry c hcX hcCyc
  rcases hbdry with rfl | rfl
  · let t0 : BarySimplex 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    let S : Finset (HSpace n) := c.support.image fun s => s t0
    have hSX : (S : Set (HSpace n)) ⊆ X := by
      intro y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact hcX s (Finsupp.mem_support_iff.mp hs) t0
    have hrep : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y := by
      intro y hy
      obtain ⟨_, _, hAlg⟩ := hX.1
      obtain ⟨w, hw, hpw, _⟩ := (hAlg y).mp (hSX (Finset.mem_coe.mpr hy))
      exact ⟨w, hw, hpw⟩
    have hSalg : ProjAlg n (S : Set (HSpace n)) := projAlg_finset S hrep
    choose! r hr0 hrp using hrep
    obtain ⟨v, hv⟩ := exists_dot_ne_zero (S.image r) (by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      exact hr0 y hy)
    refine ⟨(S : Set (HSpace n)), hSX, ⟨hSalg, fun _ => v, ?_⟩, ?_, hcCyc⟩
    · intro z _ hzS
      refine ⟨0, fun h0 => ?_⟩
      have hy : projPt z ∈ S := Finset.mem_coe.mp hzS
      have hw := hv (r (projPt z)) (Finset.mem_image_of_mem r hy)
      exact hw (dot_eq_zero_of_projPt_eq (hr0 _ hy) (hrp _ hy).symm v h0)
    · intro s hs t
      rw [baryZero_eq t t0]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hs))
  · exact ⟨X, Subset.rfl, smoothProj_smallSupport hX, hcX, hcCyc⟩

end WP.BoundaryDegreeAlgebraicSupport

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H1_R1.H1 :=
  WP.BoundaryDegreeAlgebraicSupport.boundary_degree_algebraic_support
