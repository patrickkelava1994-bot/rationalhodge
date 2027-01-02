import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2_H1_R1
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic

-- Reduction wp-hodge-conjecture.R2.H1.R2.H1.R1.H1.R1 of step
-- wp-hodge-conjecture.R2.H1.R2.H1.R1.H1
-- Proves finite-union SmallSupport assembly inline via Hilbert Nullstellensatz
-- and graded Nakayama elimination, separating single-morphism proper image
-- SmallSupport preservation (H1) from Deligne resolution and cycle lifting (H2).
-- Adapts the Nullstellensatz-Nakayama cone certificate pattern of @William7743 and @zxcipo753.

open Set MvPolynomial OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R2 (projAlg_empty' projAlg_union dot_eq_zero_of_projPt_eq)
open scoped BigOperators Pointwise Classical

namespace OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H1_R1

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
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using hz (row j) (.inr (Set.mem_range_self j))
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
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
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

private theorem open_rows {n k : ℕ} {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ p : MvPolynomial (Fin (k + 1) × Fin (n + 1)) ℂ, p ≠ 0 ∧
      ∀ L : Fin (k + 1) × Fin (n + 1) → ℂ, eval L p ≠ 0 →
        ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ r, (∑ i, L (r, i) * z i) ≠ 0 := by
  obtain ⟨⟨A, hom, hy⟩, M, hM⟩ := hY
  let L : Fin (k + 1) × Fin (n + 1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p, hp, good⟩ := cone_certificate A hom L
    (fun z hn hz => hM z hn ((hy _).2 ⟨z, hn, rfl, hz⟩))
  refine ⟨p, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hp
    exact zero_ne_one hp
  intro T hT z _ hz
  obtain ⟨w, hw, he, hwA⟩ := (hy _).1 hz
  obtain ⟨r, hr⟩ := good T hT w hw hwA
  exact ⟨r, fun h => hr (dot_eq_zero_of_projPt_eq hw he.symm (fun i => T (r, i)) h)⟩

private theorem smallSupport_union {n k : ℕ} {Y Z : Set (HSpace n)}
    (hY : SmallSupport n k Y) (hZ : SmallSupport n k Z) : SmallSupport n k (Y ∪ Z) := by
  obtain ⟨p, hp, yp⟩ := open_rows hY
  obtain ⟨q, hq, zq⟩ := open_rows hZ
  have existsL : ∃ L, eval L (p * q) ≠ 0 := by
    by_contra! he
    apply mul_ne_zero hp hq
    apply MvPolynomial.funext
    intro L
    rw [he L, map_zero]
  obtain ⟨L, hL⟩ := existsL
  rw [map_mul] at hL
  refine ⟨projAlg_union hY.1 hZ.1, fun r i => L (r, i), ?_⟩
  rintro z hn (hy | hz)
  · exact yp L (left_ne_zero_of_mul hL) z hn hy
  · exact zq L (right_ne_zero_of_mul hL) z hn hz

private theorem smallSupport_empty (n k : ℕ) : SmallSupport n k (∅ : Set (HSpace n)) :=
  ⟨projAlg_empty' n, 0, fun _ _ hz => False.elim hz⟩

private theorem smallSupport_biUnion_finset {ι : Type} {n k : ℕ} (s : Finset ι)
    (B : ι → Set (HSpace n)) (hB : ∀ i ∈ s, SmallSupport n k (B i)) :
    SmallSupport n k (⋃ i ∈ s, B i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (⋃ i ∈ (∅ : Finset ι), B i) = ∅ := by simp
    rw [h0]
    exact smallSupport_empty n k
  | @insert a s ha ih =>
    have hins : (⋃ i ∈ insert a s, B i) = B a ∪ ⋃ i ∈ s, B i := by
      ext x; simp
    rw [hins]
    exact smallSupport_union (hB a (Finset.mem_insert_self a s))
      (ih (fun i hi => hB i (Finset.mem_insert_of_mem hi)))

/-- Single-morphism proper image preservation of SmallSupport. -/
def H1 : Prop :=
  ∀ (m n k : ℕ) (Z : Set (HSpace m)) (F : C(HSpace m, HSpace n)),
    SmoothProj m (k + 1) Z →
    (∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (T : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ),
        (∀ j, (T j).IsHomogeneous e) ∧ (fun j => MvPolynomial.eval z (T j)) ≠ 0 ∧
        ∀ w : Fin (m + 1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun j => MvPolynomial.eval w (T j)) ≠ 0 →
          projPt (fun j => MvPolynomial.eval w (T j)) = F (projPt w)) →
    ∀ A : Set (HSpace m), A ⊆ Z → SmallSupport m k A → SmallSupport n k (F '' A)

/-- Deligne smooth (k+1)-fold resolution and cycle lifting without the union SmallSupport clause. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, 1 ≤ k → k + 1 ≤ d →
    ∀ Y, Y ⊆ X → SmallSupport n (k + 1) Y →
    ∃ (r m : ℕ) (Z : Fin r → Set (HSpace m)) (F : Fin r → C(HSpace m, HSpace n)),
      (∀ i, SmoothProj m (k + 1) (Z i) ∧ MapsTo (F i) (Z i) Y ∧
        (∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ Z i →
          ∃ (e : ℕ) (T : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ),
            (∀ j, (T j).IsHomogeneous e) ∧ (fun j => MvPolynomial.eval z (T j)) ≠ 0 ∧
            ∀ w : Fin (m + 1) → ℂ, w ≠ 0 → projPt w ∈ Z i →
              (fun j => MvPolynomial.eval w (T j)) ≠ 0 →
              projPt (fun j => MvPolynomial.eval w (T j)) = F i (projPt w))) ∧
      ∀ a : Chain (2 * k) (HSpace n), ChainIn Y a → IsCycle a →
        ∃ u : Fin r → Chain (2 * k) (HSpace m),
          (∀ i, ChainIn (Z i) (u i) ∧ IsCycle (u i)) ∧
          ∃ b, ChainIn X b ∧ boundary (2 * k) b =
            a - ∑ i, Finsupp.mapDomain (fun s : Simplex (2 * k) (HSpace m) => (F i).comp s) (u i)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1.H1 := by
  intro hImg hLift n d X hX k hk hkd Y hYX hY
  obtain ⟨r, m, Z, F, hZ, hOnto⟩ := hLift n d X hX k hk hkd Y hYX hY
  refine ⟨r, m, Z, F, hZ, ?_, hOnto⟩
  intro A hAZ hASm
  have heq : (⋃ i : Fin r, (F i) '' (A i)) = ⋃ i ∈ (Finset.univ : Finset (Fin r)), (F i) '' (A i) := by
    ext x; simp
  rw [heq]
  exact smallSupport_biUnion_finset Finset.univ (fun i => (F i) '' (A i))
    (fun i _ => hImg m n k (Z i) (F i) (hZ i).1 (hZ i).2.2 (A i) (hAZ i) (hASm i))

end OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H1_R1
