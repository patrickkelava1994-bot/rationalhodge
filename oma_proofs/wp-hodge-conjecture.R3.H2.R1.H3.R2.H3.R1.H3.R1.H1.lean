import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H3_R1_H3_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H3.R1.H3.R1.H1

/-!
# Unconditional Degree-Zero Support Inclusion (`R3.H2.R1.H3.R2.H3.R1.H3.R1.H1`)

Proves `OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H3_R1_H3_R1.H1` unconditionally:
for any `SmoothProj n 0 Z`, `Fin 0 → ℂ` is a subsingleton, so every holomorphic chart
neighborhood isolates a single point `Z ∩ V_x = {x}`. Connectedness (`hZ.2.1`) then forces
`Z = {x₀} = {projPt z₀}` for some `z₀ ≠ 0`, yielding `SmallSupport n 0 Z` via a single
coordinate hyperplane `L 0 i = δ_{i, i₀}` where `z₀ i₀ ≠ 0`. Therefore every generator of
`U` lies in `S` (with carrier `V = Z`), giving `U ≤ U ⊓ S ≤ B W ⊔ (U ⊓ S)`.
-/

namespace WP.DegreeZeroAmbientSupport

open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators

private lemma normSqSum_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re =
      ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

private lemma singleton_of_smoothProj_zero {n : ℕ} {Z : Set (HSpace n)}
    (hZ : SmoothProj n 0 Z) :
    ∃ x₀ ∈ Z, Z = {x₀} ∧ ∃ z₀ : Fin (n + 1) → ℂ, z₀ ≠ 0 ∧ projPt z₀ = x₀ := by
  obtain ⟨x₀, hx₀⟩ := hZ.2.1.nonempty
  have hisol : ∀ x ∈ Z, ∃ V : Set (HSpace n), IsOpen V ∧ x ∈ V ∧ Z ∩ V = {x} := by
    intro x hx
    obtain ⟨U, V, g, _, _, hVopen, hxV, himg, _, _, _⟩ := hZ.2.2 x hx
    refine ⟨V, hVopen, hxV, ?_⟩
    have hxU : x ∈ (fun u => projPt (g u)) '' U := by
      rw [himg]
      exact ⟨hx, hxV⟩
    obtain ⟨u₀, _, rfl⟩ := hxU
    ext y
    constructor
    · intro hy
      rw [← himg] at hy
      obtain ⟨u, _, rfl⟩ := hy
      have hu : u = u₀ := Subsingleton.elim u u₀
      rw [hu, Set.mem_singleton_iff]
    · rintro rfl
      exact ⟨hx, hxV⟩
  obtain ⟨V₀, hV₀open, hx₀V₀, hV₀eq⟩ := hisol x₀ hx₀
  have hrest_open : ∀ x ∈ Z \ {x₀}, ∃ V : Set (HSpace n), IsOpen V ∧ x ∈ V ∧ x₀ ∉ V := by
    intro x hx
    obtain ⟨V, hVopen, hxV, hVeq⟩ := hisol x hx.1
    refine ⟨V, hVopen, hxV, fun hx₀V => ?_⟩
    have hmem : x₀ ∈ Z ∩ V := ⟨hx₀, hx₀V⟩
    rw [hVeq, Set.mem_singleton_iff] at hmem
    exact hx.2 hmem.symm
  let W_rest : Set (HSpace n) := ⋃ x : {y // y ∈ Z \ {x₀}}, (hrest_open x.1 x.2).choose
  have hWopen : IsOpen W_rest := isOpen_iUnion fun x => (hrest_open x.1 x.2).choose_spec.1
  have hcov : Z ⊆ V₀ ∪ W_rest := by
    intro y hy
    by_cases hy0 : y = x₀
    · exact Or.inl (hy0 ▸ hx₀V₀)
    · refine Or.inr (Set.mem_iUnion.mpr ⟨⟨y, hy, hy0⟩, ?_⟩)
      exact (hrest_open y ⟨hy, hy0⟩).choose_spec.2.1
  have hZeq : Z = {x₀} := by
    ext y
    constructor
    · intro hy
      by_contra hne
      have hne1 : (Z ∩ V₀).Nonempty := ⟨x₀, hx₀, hx₀V₀⟩
      have hne2 : (Z ∩ W_rest).Nonempty :=
        ⟨y, hy, Set.mem_iUnion.mpr ⟨⟨y, hy, hne⟩, (hrest_open y ⟨hy, hne⟩).choose_spec.2.1⟩⟩
      obtain ⟨z, hzZ, hzV₀, hzW⟩ := hZ.2.1.isPreconnected V₀ W_rest hV₀open hWopen hcov hne1 hne2
      have hzx₀ : z = x₀ := by
        have hmem : z ∈ Z ∩ V₀ := ⟨hzZ, hzV₀⟩
        rwa [hV₀eq, Set.mem_singleton_iff] at hmem
      subst hzx₀
      obtain ⟨⟨x, hx⟩, hx₀Vx⟩ := Set.mem_iUnion.mp hzW
      exact (hrest_open x hx).choose_spec.2.2 hx₀Vx
    · rintro rfl
      exact hx₀
  obtain ⟨U, V, g, _, hhol, _, hx₀V, himg, _, _, _⟩ := hZ.2.2 x₀ hx₀
  have hx₀U : x₀ ∈ (fun u => projPt (g u)) '' U := by
    rw [himg]
    exact ⟨hx₀, hx₀V⟩
  obtain ⟨u₀, hu₀U, hgu₀⟩ := hx₀U
  exact ⟨x₀, hx₀, hZeq, g u₀, (hhol.2.2 u₀ hu₀U).1, hgu₀⟩

private lemma smallSupport_zero_of_smoothProj_zero {n : ℕ} {Z : Set (HSpace n)}
    (hZ : SmoothProj n 0 Z) :
    SmallSupport n 0 Z := by
  obtain ⟨x₀, _, hZeq, z₀, hz₀, rfl⟩ := singleton_of_smoothProj_zero hZ
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (n + 1), z₀ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz₀ (funext h)
  refine ⟨hZ.1, fun _ i => if i = i₀ then 1 else 0, ?_⟩
  intro z _ hzZ
  rw [hZeq, Set.mem_singleton_iff] at hzZ
  have hentry : projPt z (i₀, i₀) = projPt z₀ (i₀, i₀) := congrFun hzZ (i₀, i₀)
  have hdiag0 : projPt z₀ (i₀, i₀) ≠ 0 := by
    unfold projPt
    refine div_ne_zero (mul_ne_zero hi₀ (star_ne_zero.mpr hi₀)) (normSqSum_ne_zero hz₀)
  have hdiag : projPt z (i₀, i₀) ≠ 0 := hentry.symm ▸ hdiag0
  have hzi₀ : z i₀ ≠ 0 := by
    intro h0
    apply hdiag
    simp [projPt, h0]
  refine ⟨0, ?_⟩
  simpa using hzi₀

end WP.DegreeZeroAmbientSupport

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H3_R1_H3_R1.H1 := by
  intro n r W Z _ hZ _
  dsimp only
  intro _
  have hss : OMA.S_wp_hodge_conjecture.SmallSupport n 0 Z :=
    WP.DegreeZeroAmbientSupport.smallSupport_zero_of_smoothProj_zero hZ
  let C := OMA.S_wp_hodge_conjecture.Chain (2 * 0) (OMA.S_wp_hodge_conjecture.HSpace n)
  let B := fun X => Submodule.span ℚ {x : C |
    ∃ b, OMA.S_wp_hodge_conjecture.ChainIn X b ∧
      OMA.S_wp_hodge_conjecture.boundary (2 * 0) b = x}
  let S := B Z ⊔ Submodule.span ℚ {x : C |
    ∃ V ⊆ Z, OMA.S_wp_hodge_conjecture.SmallSupport n 0 V ∧
      OMA.S_wp_hodge_conjecture.ChainIn V x ∧
      OMA.S_wp_hodge_conjecture.IsCycle x}
  let U := Submodule.span ℚ {x : C |
    OMA.S_wp_hodge_conjecture.ChainIn Z x ∧
      OMA.S_wp_hodge_conjecture.IsSmoothChain x ∧
      OMA.S_wp_hodge_conjecture.IsCycle x ∧
      ∀ η, OMA.S_wp_hodge_conjecture.OffDiagonalTest Z (2 * 0) 0 η →
        OMA.S_wp_hodge_conjecture.period η x = 0}
  have hU_le_S : U ≤ S := by
    refine le_trans ?_ le_sup_right
    refine Submodule.span_le.mpr ?_
    rintro x ⟨hxZ, _, hxCyc, _⟩
    exact Submodule.subset_span ⟨Z, Set.Subset.rfl, hss, hxZ, hxCyc⟩
  exact le_trans (le_inf le_rfl hU_le_S) le_sup_right
