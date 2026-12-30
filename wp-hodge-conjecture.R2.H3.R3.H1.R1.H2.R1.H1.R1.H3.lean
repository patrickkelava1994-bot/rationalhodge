import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R2.H3.R3.H1.R1.H2.R1.H1.R1.H3

/-!
# Moment-Test Extraction of a `SmallSupport N (j + 1)` Algebraic Carrier

Proves `OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1.H3` unconditionally:
in the finite-dimensional homogeneous vector space `V = ℂ[x₀, …, x_N]_{q+1}`,
any pure power `x_r^{q+1}` lies in `U_A ⊔ I_K` (otherwise a separating linear
functional `ψ : V →ₗ[ℂ] ℂ` lies in `span {ev_w | w ∈ K_cone}` by finite-dimensional
double duality, producing a finite weighted moment sample contradicting `hMom`).
Adding the homogeneous degree-`(q+1)` components `g_r ∈ I_K` to the defining
equations of `T` yields a projective algebraic set `Y` with `K ⊆ Y ⊆ T` on which
the `j + 2` linear forms `A` never simultaneously vanish.
-/

namespace WP.MomentTestCarrier

open OMA.S_wp_hodge_conjecture MvPolynomial
open scoped Classical BigOperators

private lemma isHomogeneous_linearForm {N : ℕ} (a : Fin (N + 1) → ℂ) :
    (∑ r : Fin (N + 1), C (a r) * X r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun r _ => isHomogeneous_C_mul_X (a r) r

private lemma mem_sup_of_moment_test {N j q : ℕ}
    {K : Set (HSpace N)} {A : Fin (j + 2) → Fin (N + 1) → ℂ}
    (hMom : ∀ (ι : Type) [Fintype ι] (z : ι → Fin (N + 1) → ℂ) (c : ι → ℂ),
      (∀ i, z i ≠ 0 ∧ projPt (z i) ∈ K) →
      (∀ a (f : MvPolynomial (Fin (N + 1)) ℂ), f.IsHomogeneous q →
        ∑ i, c i * ((∑ r, A a r * z i r) * eval (z i) f) = 0) →
      ∀ r, ∑ i, c i * (z i r) ^ (q + 1) = 0) :
    let V := homogeneousSubmodule (Fin (N + 1)) ℂ (q + 1)
    let KCone := {w : Fin (N + 1) → ℂ // w ≠ 0 ∧ projPt w ∈ K}
    let ev : KCone → (V →ₗ[ℂ] ℂ) := fun w =>
      (MvPolynomial.aeval w.1).toLinearMap.comp V.subtype
    let IK : Submodule ℂ V := ⨅ w : KCone, LinearMap.ker (ev w)
    let UA : Submodule ℂ V := Submodule.span ℂ {v : V |
      ∃ (a : Fin (j + 2)) (f : MvPolynomial (Fin (N + 1)) ℂ),
        f.IsHomogeneous q ∧ v.1 = (∑ r : Fin (N + 1), C (A a r) * X r) * f}
    ∀ r : Fin (N + 1),
      (⟨(X r : MvPolynomial (Fin (N + 1)) ℂ) ^ (q + 1),
        isHomogeneous_X_pow r (q + 1)⟩ : V) ∈ UA ⊔ IK := by
  intro V KCone ev IK UA r
  have : Module.Finite ℂ V :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin (N + 1)) ℂ (q + 1))
  let xr : V := ⟨(X r : MvPolynomial (Fin (N + 1)) ℂ) ^ (q + 1), isHomogeneous_X_pow r (q + 1)⟩
  by_contra hnot
  obtain ⟨ψ, hψ_ne, hψ_ker⟩ := Submodule.exists_le_ker_of_notMem hnot
  have hψ_span : ψ ∈ Submodule.span ℂ (Set.range ev) := by
    by_contra hnot_span
    obtain ⟨Φ, hΦ_ne, hΦ_ker⟩ := Submodule.exists_le_ker_of_notMem hnot_span
    obtain ⟨p, hp⟩ := (Module.evalEquiv ℂ V).surjective Φ
    have hp_IK : p ∈ IK := by
      rw [Submodule.mem_iInf]
      intro w
      rw [LinearMap.mem_ker]
      have h0 : Φ (ev w) = 0 := hΦ_ker (Submodule.subset_span ⟨w, rfl⟩)
      rw [← hp] at h0
      exact h0
    have h0 : ψ p = 0 := hψ_ker (Submodule.mem_sup_right hp_IK)
    apply hΦ_ne
    rw [← hp]
    exact h0
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hψ_span
  let ι : Type := {w : KCone // w ∈ c.support}
  let z : ι → Fin (N + 1) → ℂ := fun i => i.1.1
  let wt : ι → ℂ := fun i => c i.1
  have hψ_eval : ∀ v : V, ψ v = ∑ i : ι, wt i * eval (z i) v.1 := by
    intro v
    have hv := DFunLike.congr_fun hc.symm v
    rw [hv, Finsupp.sum, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.sum_attach (s := c.support)]
    rfl
  have hvan : ∀ a (f : MvPolynomial (Fin (N + 1)) ℂ), f.IsHomogeneous q →
      ∑ i : ι, wt i * ((∑ r', A a r' * z i r') * eval (z i) f) = 0 := by
    intro a f hf
    let La : MvPolynomial (Fin (N + 1)) ℂ := ∑ r' : Fin (N + 1), C (A a r') * X r'
    have hprod_hom : (La * f).IsHomogeneous (q + 1) := by
      simpa [Nat.add_comm] using (isHomogeneous_linearForm (A a)).mul hf
    let v : V := ⟨La * f, hprod_hom⟩
    have hv_UA : v ∈ UA := Submodule.subset_span ⟨a, f, hf, rfl⟩
    have h0 : ψ v = 0 := hψ_ker (Submodule.mem_sup_left hv_UA)
    rw [hψ_eval v] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [v, La]
  have hzero := hMom ι z wt (fun i => i.1.2) hvan r
  apply hψ_ne
  rw [hψ_eval xr]
  simpa [xr] using hzero

end WP.MomentTestCarrier

open OMA.S_wp_hodge_conjecture in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1.H3 := by
  intro N j T K hT hKT ⟨q, A, hMom⟩
  let V := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ (q + 1)
  let KCone := {w : Fin (N + 1) → ℂ // w ≠ 0 ∧ projPt w ∈ K}
  let ev : KCone → (V →ₗ[ℂ] ℂ) := fun w =>
    (MvPolynomial.aeval w.1).toLinearMap.comp V.subtype
  let IK : Submodule ℂ V := ⨅ w : KCone, LinearMap.ker (ev w)
  let UA : Submodule ℂ V := Submodule.span ℂ {v : V |
    ∃ (a : Fin (j + 2)) (f : MvPolynomial (Fin (N + 1)) ℂ),
      f.IsHomogeneous q ∧ v.1 = (∑ r : Fin (N + 1), MvPolynomial.C (A a r) * MvPolynomial.X r) * f}
  have hdecomp : ∀ r : Fin (N + 1),
      ∃ u g : V, u ∈ UA ∧ g ∈ IK ∧
        u + g = ⟨(MvPolynomial.X r : MvPolynomial (Fin (N + 1)) ℂ) ^ (q + 1),
          MvPolynomial.isHomogeneous_X_pow r (q + 1)⟩ := by
    intro r
    rcases Submodule.mem_sup.mp (WP.MomentTestCarrier.mem_sup_of_moment_test hMom r) with
      ⟨u, hu, g, hg, hug⟩
    exact ⟨u, g, hu, hg, hug⟩
  choose u g hu hg hug using hdecomp
  obtain ⟨ET, hET_hom, hET_iff⟩ := hT
  let EY : Set (MvPolynomial (Fin (N + 1)) ℂ) := ET ∪ Set.range (fun r : Fin (N + 1) => (g r).1)
  let Y : Set (HSpace N) :=
    {y : HSpace N | ∃ z : Fin (N + 1) → ℂ, z ≠ 0 ∧ projPt z = y ∧
      ∀ F ∈ EY, MvPolynomial.eval z F = 0}
  have hEY_hom : ∀ F ∈ EY, ∃ d : ℕ, F.IsHomogeneous d := by
    intro F hF
    rcases hF with hFT | ⟨r, rfl⟩
    · exact hET_hom F hFT
    · exact ⟨q + 1, (g r).2⟩
  refine ⟨Y, ?_, ?_, ⟨EY, hEY_hom, fun _ => Iff.rfl⟩, A, ?_⟩
  · intro y hyK
    obtain ⟨z, hz, hpz, hzET⟩ := (hET_iff y).mp (hKT hyK)
    refine ⟨z, hz, hpz, ?_⟩
    intro F hF
    rcases hF with hFT | ⟨r, rfl⟩
    · exact hzET F hFT
    · have hgr : ev ⟨z, hz, hpz.symm ▸ hyK⟩ (g r) = 0 :=
        LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (hg r) ⟨z, hz, hpz.symm ▸ hyK⟩)
      exact hgr
  · rintro y ⟨z, hz, hpz, hzEY⟩
    exact (hET_iff y).mpr ⟨z, hz, hpz, fun F hF => hzEY F (Or.inl hF)⟩
  · intro z hz hzY
    rcases hzY with ⟨z', hz', hp_eq, hz'EY⟩
    obtain ⟨α, _, hsmul⟩ :=
      (OMA.R_wp_hodge_conjecture_R2_H3_R3.projPt_eq_iff hz hz').mp hp_eq.symm
    have hzeq : z = α • z' := funext hsmul
    have hgz : ∀ r : Fin (N + 1), MvPolynomial.eval z (g r).1 = 0 := by
      intro r
      rw [hzeq, OMA.R_wp_hodge_conjecture_R2_H3_R3.eval_smul (g r).2,
        hz'EY _ (Or.inr ⟨r, rfl⟩), mul_zero]
    by_contra hall
    push Not at hall
    let evz : V →ₗ[ℂ] ℂ := (MvPolynomial.aeval z).toLinearMap.comp V.subtype
    have hUA_ker : UA ≤ LinearMap.ker evz := by
      refine Submodule.span_le.mpr ?_
      rintro v ⟨a, f, _, hfv⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change MvPolynomial.eval z v.1 = 0
      rw [hfv, map_mul, map_sum]
      simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hall a, zero_mul]
    have huz : ∀ r : Fin (N + 1), MvPolynomial.eval z (u r).1 = 0 := fun r =>
      LinearMap.mem_ker.mp (hUA_ker (hu r))
    have hzr : ∀ r : Fin (N + 1), z r = 0 := by
      intro r
      have hpow : (z r) ^ (q + 1) = 0 := by
        have hsum : MvPolynomial.eval z ((u r).1 + (g r).1) =
            MvPolynomial.eval z ((MvPolynomial.X r : MvPolynomial (Fin (N + 1)) ℂ) ^ (q + 1)) := by
          have := congrArg Subtype.val (hug r)
          exact congrArg (MvPolynomial.eval z) this
        rw [map_add, huz r, hgz r, add_zero, map_pow, MvPolynomial.eval_X] at hsum
        exact hsum.symm
      exact eq_zero_of_pow_eq_zero hpow
    exact hz (funext hzr)
