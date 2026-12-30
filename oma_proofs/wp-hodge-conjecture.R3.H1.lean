import OMAReductions.R_wp_hodge_conjecture_R3
import Mathlib

-- Proof of step wp-hodge-conjecture.R3.H1

/-!
# Unconditional Zariski-Open Generic Hyperplane Cone Certificate (`R3.H1`)

Proves `OMA.R_wp_hodge_conjecture_R3.H1` unconditionally for every `SmallSupport n k Y`:
given homogeneous defining equations of `Y` and one witnessing `(k + 1)`-tuple of linear forms `M`
having no common nonzero zero on the affine cone over `Y`, Hilbert's Nullstellensatz forces a power
`N` of the irrelevant ideal into the augmented ideal `(A, row_0, ..., row_k)`, and the Nakayama
determinant trick on the finite-rank degree-`N` homogeneous submodule over the universal coefficient
polynomial ring `MvPolynomial (Fin (k + 1) × Fin (n + 1)) ℂ` produces a nonzero polynomial `p`
with `p(M) = 1` certifying every `L` in the principal open locus `p(L) ≠ 0`.
-/

namespace WP.GenericHyperplaneConeCertificate

open OMA.S_wp_hodge_conjecture MvPolynomial
open scoped BigOperators Pointwise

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

private theorem power_of_only_zero {σ : Type} [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

private theorem degree_mem_power {σ R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

private theorem uniform_killer {σ R : Type} [Fintype σ] [CommRing R]
    (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh

private theorem cone_certificate {σ τ : Type} [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (L₀ : τ × σ → ℂ)
    (good : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
      ∃ j, (∑ i : σ, L₀ (j, i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (τ × σ) ℂ, eval L₀ p = 1 ∧
      ∀ L : τ × σ → ℂ, eval L p ≠ 0 →
        ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
          ∃ j, (∑ i : σ, L (j, i) * z i) ≠ 0 := by
  let row := fun j : τ => ∑ i : σ, C (L₀ (j, i)) * X i
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ A ∪ Set.range row, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨j, hj⟩ := good z hn (fun f hf => hz f (.inl hf))
    apply hj
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using
      hz (row j) (.inr (Set.mem_range_self j))
  obtain ⟨N, hN⟩ := power_of_only_zero _ isolated
  let R := MvPolynomial (τ × σ) ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let U := fun j : τ => ∑ i : σ, C (X (j, i) : R) * X i
  let J := Ideal.span (F '' A ∪ Set.range U)
  let I := RingHom.ker (eval L₀)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨f, hf, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨d, hd⟩ := hom f hf
      exact ⟨d, hd.map C⟩
    · exact ⟨1, IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      simp only [Function.comp_def, F, map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro f (hf | ⟨j, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f, hf, rfl⟩))
    change F (row j) ∈ J ⊔ B
    have ht : U j ∈ J := Ideal.subset_span (.inr (Set.mem_range_self j))
    have hd : F (row j) - U j ∈ B := by
      simp only [row, F, U, map_sum, map_mul, map_C, map_X, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul, ← map_sub]
      apply Ideal.mul_mem_right
      have hker : C (L₀ (j, i)) - X (j, i) ∈ I := by
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub,
          eval_C, eval_X, sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hker
    exact (sub_add_cancel (F (row j)) (U j)) ▸
      (show F (row j) - U j + U j ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left ht))
  obtain ⟨p, hp, kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval L₀) at hp
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p, hp, ?_⟩
  intro L hLp z hn hz
  by_contra bad
  have bad' : ∀ j, (∑ i : σ, L (j, i) * z i) = 0 := by
    intro j
    by_contra hj
    exact bad ⟨j, hj⟩
  have van : J ≤ RingHom.ker (eval₂Hom (eval L) z) := by
    rw [show J = Ideal.span (F '' A ∪ Set.range U) from rfl, Ideal.span_le]
    rintro _ (⟨f, hf, rfl⟩ | ⟨j, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, F, eval₂Hom_map_hom]
      have hcomp : (eval L).comp (C : ℂ →+* R) = RingHom.id ℂ :=
        RingHom.ext fun r => eval_C r
      rw [hcomp]
      exact hz f hf
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simpa only [U, map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X'] using bad' j
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have h := van (kill i)
  rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
  exact (mul_ne_zero hLp (pow_ne_zero N hi)) h

theorem generic_hyperplane_open_cone : OMA.R_wp_hodge_conjecture_R3.H1 := by
  intro n k Y hY
  obtain ⟨⟨A, hom, hy⟩, M, hM⟩ := hY
  let L₀ : Fin (k + 1) × Fin (n + 1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p, hp, good⟩ := cone_certificate A hom L₀
    (fun z hn hz => hM z hn ((hy _).2 ⟨z, hn, rfl, hz⟩))
  refine ⟨p, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hp
    exact zero_ne_one hp
  · intro T hT z _ hz
    obtain ⟨w, hw, he, hwA⟩ := (hy _).1 hz
    obtain ⟨r, hr⟩ := good T hT w hw hwA
    exact ⟨r, fun h => hr (dot_eq_zero_of_projPt_eq hw he.symm (fun i => T (r, i)) h)⟩

end WP.GenericHyperplaneConeCertificate

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3.H1 :=
  WP.GenericHyperplaneConeCertificate.generic_hyperplane_open_cone
