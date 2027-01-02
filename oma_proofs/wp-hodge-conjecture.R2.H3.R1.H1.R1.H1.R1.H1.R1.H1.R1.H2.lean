import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R2.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2

/-!
# Analytic Arc Propagation from Non-Meagre Zero Sets

Proves `OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2` unconditionally:
if a countable family `F : ℕ → T → ℂ` inside `Algebra.adjoin ℂ (Set.range (fun i t => z t i))`
has a non-meagre union of zero sets on `T`, then some `F j` has a closed zero set with
nonempty interior, hits a point `x₀ ∈ interior Z ∩ D`, propagates identically along real-analytic
arcs to all of `D`, and extends by continuity to vanish everywhere on `T`.
-/

open Set Filter
open scoped Topology Classical

namespace WP.AnalyticArcZeroPropagation

private lemma mem_adjoin_continuous {T : Type*} [TopologicalSpace T] {m : ℕ}
    {z : T → Fin m → ℂ} (hcont : ∀ i, Continuous (fun t => z t i))
    {f : T → ℂ} (hf : f ∈ Algebra.adjoin ℂ (Set.range (fun i t => z t i))) :
    Continuous f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    exact hcont i
  | algebraMap r =>
    exact continuous_const
  | add x y _ _ hx hy =>
    exact hx.add hy
  | mul x y _ _ hx hy =>
    exact hx.mul hy

private lemma mem_adjoin_analytic_comp {T : Type*} [TopologicalSpace T] {m : ℕ}
    {z : T → Fin m → ℂ} {γ : ℝ → T}
    (han : ∀ i, AnalyticOnNhd ℝ (fun u => z (γ u) i) Set.univ)
    {f : T → ℂ} (hf : f ∈ Algebra.adjoin ℂ (Set.range (fun i t => z t i))) :
    AnalyticOnNhd ℝ (fun u => f (γ u)) Set.univ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    exact han i
  | algebraMap r =>
    exact analyticOnNhd_const
  | add x y _ _ hx hy =>
    exact hx.add hy
  | mul x y _ _ hx hy =>
    exact hx.mul hy

end WP.AnalyticArcZeroPropagation

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro T _ m z hcont ⟨D, hD_dense, harcs⟩ F hF hbig
  have hex : ∃ j, ¬ IsMeagre {t : T | F j t = 0} := by
    by_contra hall
    push Not at hall
    apply hbig
    change ({t : T | ∃ j, F j t = 0})ᶜ ∈ residual T
    have hEq : ({t : T | ∃ j, F j t = 0})ᶜ = ⋂ j, ({t : T | F j t = 0})ᶜ := by
      ext t
      simp
    rw [hEq]
    exact countable_iInter_mem.mpr fun j => hall j
  obtain ⟨j, hj_not⟩ := hex
  have hFj_cont : Continuous (F j) :=
    WP.AnalyticArcZeroPropagation.mem_adjoin_continuous hcont (hF j)
  let Z : Set T := {t : T | F j t = 0}
  have hZ_closed : IsClosed Z := isClosed_singleton.preimage hFj_cont
  have hInt_ne : (interior Z).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hnd : IsNowhereDense Z := by
      unfold IsNowhereDense
      rw [hZ_closed.closure_eq]
      exact hemp
    exact hj_not hnd.isMeagre
  obtain ⟨x₀, hx₀_int, hx₀_D⟩ :=
    hD_dense.inter_open_nonempty (interior Z) isOpen_interior hInt_ne
  have hD_zero : ∀ y ∈ D, F j y = 0 := by
    intro y hy
    obtain ⟨γ, hγ_cont, hγ0, hγ1, hγ_an⟩ := harcs x₀ hx₀_D y hy
    let g : ℝ → ℂ := fun u => F j (γ u)
    have hg_an : AnalyticOnNhd ℝ g Set.univ :=
      WP.AnalyticArcZeroPropagation.mem_adjoin_analytic_comp hγ_an (hF j)
    have hopen : IsOpen (γ ⁻¹' interior Z) := isOpen_interior.preimage hγ_cont
    have h0_mem : (0 : ℝ) ∈ γ ⁻¹' interior Z := by
      change γ 0 ∈ interior Z
      rw [hγ0]
      exact hx₀_int
    have hg_zero : g =ᶠ[𝓝 (0 : ℝ)] 0 := by
      refine Filter.eventually_of_mem (hopen.mem_nhds h0_mem) fun u hu => ?_
      change F j (γ u) = 0
      exact interior_subset (s := Z) hu
    have h1 := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (0 : ℝ)) hg_zero (Set.mem_univ (1 : ℝ))
    simpa [g, hγ1] using h1
  have hEq : F j = fun _ => (0 : ℂ) :=
    Continuous.ext_on hD_dense hFj_cont continuous_const hD_zero
  exact ⟨j, fun t => congrFun hEq t⟩
