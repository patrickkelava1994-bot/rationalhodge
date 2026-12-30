import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R2.H3.R3.H1.R1.H2.R1.H1.R1.H2

/-!
# Segre Product `X × ℙ¹` and Partial-Trace Projections

Proves `OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1.H2` unconditionally:
for any `ProjAlg n X`, sets `N := 2 * n + 1`, identifies `Fin (n + 1) × Fin 2 ≃ Fin (N + 1)`,
constructs the projective Segre product `T = Segre(X × ℙ¹)` cut out by the `2 × 2` minors
and column equations of `X`, and verifies that the continuous partial-trace maps
`F : C(HSpace N, HSpace n)` and `P : C(HSpace N, HSpace 1)` recover `projPt z` and
`projPt w` on every pure tensor.
-/

namespace WP.SegreProductAmbient

open OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators

private noncomputable def normSqSum {n : ℕ} (z : Fin (n + 1) → ℂ) : ℂ :=
  ∑ i : Fin (n + 1), z i * star (z i)

private theorem normSqSum_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    normSqSum z ≠ 0 :=
  OMA.R_wp_hodge_conjecture_R2.normSum_ne_zero' hz

private theorem matrixTrace_projPt {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ i : Fin (n + 1), projPt z (i, i)) = 1 := by
  have hne : normSqSum z ≠ 0 := normSqSum_ne_zero hz
  unfold projPt
  rw [← Finset.sum_div]
  exact div_self hne

private noncomputable def factorMap {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) (A : HSpace N) : HSpace n :=
  fun ij => ∑ a : Fin 2, A (e (ij.1, a), e (ij.2, a))

private noncomputable def paramMap {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) (A : HSpace N) : HSpace 1 :=
  fun ab => ∑ i : Fin (n + 1), A (e (i, ab.1), e (i, ab.2))

private noncomputable def factorMapC {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) : C(HSpace N, HSpace n) :=
  ⟨factorMap e, continuous_pi fun ij =>
    continuous_finsetSum Finset.univ fun a _ => continuous_apply (e (ij.1, a), e (ij.2, a))⟩

private noncomputable def paramMapC {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) : C(HSpace N, HSpace 1) :=
  ⟨paramMap e, continuous_pi fun ab =>
    continuous_finsetSum Finset.univ fun i _ => continuous_apply (e (i, ab.1), e (i, ab.2))⟩

private noncomputable def kronMap {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) (v : HSpace 1) (x : HSpace n) : HSpace N :=
  fun hk => x ((e.symm hk.1).1, (e.symm hk.2).1) * v ((e.symm hk.1).2, (e.symm hk.2).2)

private theorem normSqSum_segre_flatten {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (z : Fin (n + 1) → ℂ) (w : Fin 2 → ℂ) :
    normSqSum (fun h : Fin (N + 1) => z (e.symm h).1 * w (e.symm h).2) =
      normSqSum z * normSqSum w := by
  unfold normSqSum
  rw [Equiv.sum_comp e.symm (fun p : Fin (n + 1) × Fin 2 => (z p.1 * w p.2) * star (z p.1 * w p.2))]
  rw [Fintype.sum_prod_type]
  calc
    (∑ i : Fin (n + 1), ∑ a : Fin 2, (z i * w a) * star (z i * w a))
        = ∑ i : Fin (n + 1), (z i * star (z i)) * (∑ a : Fin 2, w a * star (w a)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [star_mul']; ring
    _ = (∑ i : Fin (n + 1), z i * star (z i)) * (∑ a : Fin 2, w a * star (w a)) := by
          rw [← Finset.sum_mul]

private theorem projPt_segre_eq_kron {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (z : Fin (n + 1) → ℂ) (w : Fin 2 → ℂ) :
    projPt (fun h => z (e.symm h).1 * w (e.symm h).2) =
      kronMap e (projPt w) (projPt z) := by
  funext hk
  have hden := normSqSum_segre_flatten e z w
  unfold normSqSum at hden
  dsimp only [projPt, kronMap]
  rw [hden, div_mul_div_comm]
  congr 1
  simp only [star_mul']
  ring

private theorem factorMap_kron {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    {w : Fin 2 → ℂ} (hw : w ≠ 0) (x : HSpace n) :
    factorMapC e (kronMap e (projPt w) x) = x := by
  funext ij
  change (∑ a : Fin 2, kronMap e (projPt w) x (e (ij.1, a), e (ij.2, a))) = x ij
  simp only [kronMap, Equiv.symm_apply_apply, ← Finset.mul_sum,
    matrixTrace_projPt hw, mul_one]

private theorem paramMap_kron {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (v : HSpace 1) {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    paramMapC e (kronMap e v (projPt z)) = v := by
  funext ab
  change (∑ i : Fin (n + 1), kronMap e v (projPt z) (e (i, ab.1), e (i, ab.2))) = v ab
  simp only [kronMap, Equiv.symm_apply_apply, ← Finset.sum_mul,
    matrixTrace_projPt hz, one_mul]

private theorem partial_traces_recover {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    {z : Fin (n + 1) → ℂ} {w : Fin 2 → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    factorMapC e (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt z ∧
    paramMapC e (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt w := by
  rw [projPt_segre_eq_kron]
  exact ⟨factorMap_kron e hw (projPt z), paramMap_kron e (projPt w) hz⟩

private def segreP1Set {n N : ℕ} (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (X : Set (HSpace n)) : Set (HSpace N) :=
  {y : HSpace N | ∃ (z : Fin (n + 1) → ℂ) (w : Fin 2 → ℂ),
    z ≠ 0 ∧ w ≠ 0 ∧ projPt z ∈ X ∧
    projPt (fun h => z (e.symm h).1 * w (e.symm h).2) = y}

private theorem isHomogeneous_rename_fin {σ τ : Type*} {d : ℕ}
    {f : MvPolynomial σ ℂ} (hf : f.IsHomogeneous d) (φ : σ → τ) :
    (MvPolynomial.rename φ f).IsHomogeneous d := by
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : (Finsupp.weight 1) m = d := hf (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.rename_monomial]
  intro k hk
  rw [MvPolynomial.coeff_monomial] at hk
  split_ifs at hk with hkm
  · subst hkm
    rw [Finsupp.weight_apply] at hdeg ⊢
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp)]
    exact hdeg
  · exact absurd rfl hk

private theorem projAlg_segre_P1 {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    {X : Set (HSpace n)} (hX : ProjAlg n X) :
    ProjAlg N (segreP1Set e X) := by
  obtain ⟨EX, hEX_hom, hEX_iff⟩ := hX
  let minors : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    {F | ∃ i₁ i₂ : Fin (n + 1),
      F = MvPolynomial.X (e (i₁, 0)) * MvPolynomial.X (e (i₂, 1)) -
          MvPolynomial.X (e (i₁, 1)) * MvPolynomial.X (e (i₂, 0))}
  let cols : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    {F | ∃ (a : Fin 2) (f : MvPolynomial (Fin (n + 1)) ℂ),
      f ∈ EX ∧ F = MvPolynomial.rename (fun i => e (i, a)) f}
  refine ⟨minors ∪ cols, ?_, ?_⟩
  · intro F hF
    rcases hF with ⟨i₁, i₂, rfl⟩ | ⟨a, f, hf, rfl⟩
    · exact ⟨2, ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
        ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _))⟩
    · obtain ⟨d, hd⟩ := hEX_hom f hf
      exact ⟨d, isHomogeneous_rename_fin hd _⟩
  · intro y
    constructor
    · rintro ⟨z, w, _, hw, hzX, rfl⟩
      obtain ⟨z', hz', hpz', hfz'⟩ := (hEX_iff (projPt z)).mp hzX
      let q : Fin (N + 1) → ℂ := fun h => z' (e.symm h).1 * w (e.symm h).2
      have hq_ne : q ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz'
        obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hw
        intro h0
        have := congrFun h0 (e (i₀, a₀))
        simp only [q, Equiv.symm_apply_apply, Pi.zero_apply] at this
        exact mul_ne_zero hi₀ ha₀ this
      have hp_eq : projPt q = projPt (fun h => z (e.symm h).1 * w (e.symm h).2) := by
        rw [projPt_segre_eq_kron, projPt_segre_eq_kron, hpz']
      refine ⟨q, hq_ne, hp_eq, ?_⟩
      intro F hF
      rcases hF with ⟨i₁, i₂, rfl⟩ | ⟨a, f, hf, rfl⟩
      · simp only [map_sub, map_mul, MvPolynomial.eval_X, q, Equiv.symm_apply_apply]
        ring
      · obtain ⟨d, hd⟩ := hEX_hom f hf
        rw [MvPolynomial.eval_rename]
        have hcol : (q ∘ fun i => e (i, a)) = (w a) • z' := by
          funext i; simp [q, mul_comm]
        rw [hcol, OMA.R_wp_hodge_conjecture_R2_H3_R3.eval_smul hd, hfz' f hf, mul_zero]
    · rintro ⟨q, hq_ne, rfl, hq_eq⟩
      obtain ⟨h₀, hh₀⟩ := Function.ne_iff.mp hq_ne
      obtain ⟨i₀, a₀, hc⟩ : ∃ (i₀ : Fin (n + 1)) (a₀ : Fin 2), q (e (i₀, a₀)) ≠ 0 :=
        ⟨(e.symm h₀).1, (e.symm h₀).2, by simpa using hh₀⟩
      let z : Fin (n + 1) → ℂ := fun i => q (e (i, a₀))
      let w : Fin 2 → ℂ := fun a => q (e (i₀, a))
      have hz_ne : z ≠ 0 := fun h0 => hc (congrFun h0 i₀)
      have hw_ne : w ≠ 0 := fun h0 => hc (congrFun h0 a₀)
      have hmin : ∀ i₁ i₂ : Fin (n + 1),
          q (e (i₁, 0)) * q (e (i₂, 1)) = q (e (i₁, 1)) * q (e (i₂, 0)) := by
        intro i₁ i₂
        have h0 := hq_eq _ (Or.inl ⟨i₁, i₂, rfl⟩)
        simp only [map_sub, map_mul, MvPolynomial.eval_X] at h0
        exact sub_eq_zero.mp h0
      have hfac : ∀ (i : Fin (n + 1)) (a : Fin 2),
          q (e (i, a)) * q (e (i₀, a₀)) = z i * w a := by
        intro i a
        fin_cases a <;> fin_cases a₀ <;> dsimp [z, w]
        · exact hmin i i₀
        · exact (hmin i i₀).symm
      have hq_smul : q (e (i₀, a₀)) • q = fun h => z (e.symm h).1 * w (e.symm h).2 := by
        funext h
        simp only [Pi.smul_apply, smul_eq_mul]
        have := hfac (e.symm h).1 (e.symm h).2
        rw [Prod.eta, Equiv.apply_symm_apply] at this
        rw [mul_comm]; exact this
      have hz_in : projPt z ∈ X := by
        refine (hEX_iff (projPt z)).mpr ⟨z, hz_ne, rfl, ?_⟩
        intro f hf
        have h0 := hq_eq _ (Or.inr ⟨a₀, f, hf, rfl⟩)
        rwa [MvPolynomial.eval_rename] at h0
      exact ⟨z, w, hz_ne, hw_ne, hz_in,
        by rw [← hq_smul, OMA.R_wp_hodge_conjecture_R2.projPt_smul q hc]⟩

end WP.SegreProductAmbient

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1.H2 := by
  intro n X hX
  let N := 2 * n + 1
  let e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1) :=
    Fintype.equivOfCardEq (by simp [N]; omega)
  refine ⟨N, e, WP.SegreProductAmbient.segreP1Set e X,
    WP.SegreProductAmbient.factorMapC e, WP.SegreProductAmbient.paramMapC e,
    WP.SegreProductAmbient.projAlg_segre_P1 e hX, ?_, ?_, ?_⟩
  · rintro y ⟨z, w, hz, hw, hzX, rfl⟩
    obtain ⟨hF, hP⟩ := WP.SegreProductAmbient.partial_traces_recover e hz hw
    exact ⟨z, w, hz, hw, rfl, hzX, hF, hP⟩
  · intro z w hz hw
    exact (WP.SegreProductAmbient.partial_traces_recover e hz hw).2
  · intro z w hz hw hzX
    exact ⟨z, w, hz, hw, hzX, rfl⟩
