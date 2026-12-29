import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# A perfect pairing making a low-rank endomorphism orthogonal to a large subspace
Step wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H3. Credit: @<your-handle>.

Statement (`OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1.H3`): for every
endomorphism `D` of `(Fin h → ℚ)` with `finrank ℚ D.range ≤ 2 * b` there is a
linear equivalence `L : (Fin h → ℚ) ≃ₗ[ℚ] Dual ℚ (Fin h → ℚ)` and a subspace `A`
with `h ≤ finrank ℚ A + b` such that `L (D x) y = 0` for all `x, y ∈ A`.

Proof (over any finite-dimensional rational vector space `V`). Put
`r = finrank (range D)`, `k = finrank (ker D)` (rank–nullity: `k + r = finrank V`)
and `s = r - min r b`, so `2 * s ≤ r` and `r ≤ s + b`. Choose `S ≤ range D`
with `finrank S = s` and let `A = comap D S`. The map `g = D ∘ A.subtype` has
range `S` (surjectivity lifts `S ≤ range D` through `A`) and kernel `ker D`
(viewed inside `A`), so rank–nullity on `g` gives `finrank A = k + s`.
The dual annihilator `W = A.dualAnnihilator ⊆ Dual ℚ V` has
`finrank W = finrank V - (k + s) = r - s ≥ s`, so we may choose `P ≤ W` with
`finrank P = s`. Take complements `T` of `S` in `V` and `Q` of `P` in `Dual ℚ V`;
then `finrank T = finrank Q = finrank V - s`, and dimension-counting
isomorphisms `α : S ≃ P`, `β : T ≃ Q` assemble along the two complement
decompositions (`prodEquivOfIsCompl`) into `L : V ≃ₗ[ℚ] Dual ℚ V` sending `S`
into `P ⊆ W`: for `v ∈ S`, `e₁.symm v = (v, 0)`, so
`L v = e₂ (α v, β 0) = α v ∈ P`. For `x, y ∈ A` we have `D x ∈ S` (as
`map D A ≤ S`), hence `L (D x) ∈ P ⊆ W` is a functional vanishing on `A`,
i.e. `L (D x) y = 0`. Finally
`finrank V = k + r ≤ k + s + b = finrank A + b` since `r ≤ s + b`.
-/

set_option autoImplicit false

namespace WP.HodgeStep

open Module Submodule LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- A subspace of any prescribed dimension at most `finrank N`, inside `N`. -/
private theorem exists_le_finrank_eq {N : Submodule ℚ V} :
    ∀ {s : ℕ}, s ≤ finrank ℚ N → ∃ S : Submodule ℚ V, S ≤ N ∧ finrank ℚ S = s := by
  intro s
  induction s with
  | zero =>
    intro _
    exact ⟨⊥, bot_le, by rw [finrank_bot]⟩
  | succ n ih =>
    intro hn
    obtain ⟨S, hSN, hS⟩ := ih (by omega)
    have hne : S ≠ N := by
      intro hE
      rw [hE] at hS
      omega
    obtain ⟨v, hvN, hvS⟩ : ∃ v : V, v ∈ N ∧ v ∉ S := by
      by_contra hcon
      push_neg at hcon
      exact hne (le_antisymm hSN (Submodule.le_def.mpr hcon))
    refine ⟨S ⊔ span ℚ {v}, sup_le hSN
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvN)), ?_⟩
    rw [Submodule.finrank_sup_span_singleton hvS]
    omega

/-- The main construction, over an abstract finite-dimensional rational space. -/
private theorem key {b : ℕ} (D : Module.End ℚ V)
    (hr : finrank ℚ (LinearMap.range D) ≤ 2 * b) :
    ∃ (L : V ≃ₗ[ℚ] Module.Dual ℚ V) (A : Submodule ℚ V),
      finrank ℚ V ≤ finrank ℚ A + b ∧ ∀ x ∈ A, ∀ y ∈ A, L (D x) y = 0 := by
  classical
  have hrV : finrank ℚ (LinearMap.range D) + finrank ℚ (LinearMap.ker D) = finrank ℚ V :=
    D.finrank_range_add_finrank_ker
  set r := finrank ℚ (LinearMap.range D) with hrr
  set k := finrank ℚ (LinearMap.ker D) with hrk
  set s := r - min r b with hrs
  have hsr : s ≤ r := by omega
  have h2s : 2 * s ≤ r := by omega
  have hsb : r ≤ s + b := by omega
  -- Choose `S ≤ range D` of dimension `s`.
  obtain ⟨S, hS_le, hS_dim⟩ := exists_le_finrank_eq (N := LinearMap.range D) hsr
  -- `A := comap D S`; then `D '' A ⊆ S` and `finrank A = k + s`.
  set A := Submodule.comap D S with hA
  have hDA : Submodule.map D A ≤ S := Submodule.map_le_iff_le_comap.mpr (le_refl A)
  set g : A →ₗ[ℚ] V := D.comp A.subtype with hg
  have h_rangeg : LinearMap.range g = S := by
    ext t
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨a, rfl⟩
      exact Submodule.mem_comap.mp a.2
    · intro ht
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (hS_le ht)
      refine ⟨⟨x, Submodule.mem_comap.mpr ?_⟩, ?_⟩
      · rw [hx]; exact ht
      · simpa [hg, LinearMap.comp_apply] using hx
  have h_kerg : LinearMap.ker g = Submodule.comap A.subtype (LinearMap.ker D) :=
    LinearMap.ker_comp
  have h_le : LinearMap.ker D ≤ A := by
    intro x hx
    exact Submodule.mem_comap.mpr (by rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem S)
  have h_kg : finrank ℚ (LinearMap.ker g) = k := by
    rw [h_kerg]
    exact ((Submodule.comapSubtypeEquivOfLe h_le).finrank_eq.symm).trans hrk.symm
  have h_rg := g.finrank_range_add_finrank_ker
  rw [h_rangeg, hS_dim] at h_rg
  have hAdim : finrank ℚ A = k + s := by omega
  -- The dual annihilator `W` has dimension `r - s ≥ s`; choose `P ≤ W` of dim `s`.
  have hW : finrank ℚ A + finrank ℚ A.dualAnnihilator = finrank ℚ V :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq A
  have hWdim : finrank ℚ A.dualAnnihilator = r - s := by omega
  obtain ⟨P, hP_le, hP_dim⟩ := exists_le_finrank_eq (N := A.dualAnnihilator) (by omega)
  -- Complements `T` of `S` in `V` and `Q` of `P` in the dual.
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P
  have hVT : finrank ℚ S + finrank ℚ T = finrank ℚ V :=
    Submodule.finrank_add_finrank_eq_of_isCompl hT
  have hVdual : finrank ℚ (Module.Dual ℚ V) = finrank ℚ V := Subspace.dual_finrank_eq
  have hVQ : finrank ℚ P + finrank ℚ Q = finrank ℚ V := by
    rw [← hVdual]
    exact Submodule.finrank_add_finrank_eq_of_isCompl hQ
  -- Dimension-counting isomorphisms and the assembled pairing.
  set α : ↥S ≃ₗ[ℚ] ↥P := LinearEquiv.ofFinrankEq _ _ (by rw [hS_dim, hP_dim]) with hα
  set β : ↥T ≃ₗ[ℚ] ↥Q := LinearEquiv.ofFinrankEq _ _ (by omega) with hβ
  set e₁ : (↥S × ↥T) ≃ₗ[ℚ] V := Submodule.prodEquivOfIsCompl S T hT with he₁
  set e₂ : (↥P × ↥Q) ≃ₗ[ℚ] Module.Dual ℚ V := Submodule.prodEquivOfIsCompl P Q hQ with he₂
  set L : V ≃ₗ[ℚ] Module.Dual ℚ V :=
    (e₁.symm.trans (LinearEquiv.prodCongr α β)).trans e₂ with hL
  refine ⟨L, A, ?_, ?_⟩
  · omega
  · intro x hx y hy
    have hDx : D x ∈ S := hDA (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    have h1 : e₁.symm (D x) = (⟨D x, hDx⟩, (0 : ↥T)) := by
      have hs := Submodule.prodEquivOfIsCompl_symm_apply_left hT ⟨D x, hDx⟩
      simpa using hs
    have hLval : L (D x) = ((α ⟨D x, hDx⟩ : ↥P) : Module.Dual ℚ V) := by
      have h2 : LinearEquiv.prodCongr α β (⟨D x, hDx⟩, (0 : ↥T))
          = (α ⟨D x, hDx⟩, (0 : ↥Q)) := by
        show (α ⟨D x, hDx⟩, β (0 : ↥T)) = (α ⟨D x, hDx⟩, (0 : ↥Q))
        rw [LinearEquiv.map_zero]
      rw [hL, LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1, h2,
        Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero]
    have hmem : L (D x) ∈ A.dualAnnihilator := by
      rw [hLval]
      exact hP_le (Submodule.coe_mem _)
    exact (Submodule.mem_dualAnnihilator _).mp hmem y hy

end WP.HodgeStep

open WP.HodgeStep

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1.H3 := by
  intro h b D hr
  have hV : finrank ℚ (Fin h → ℚ) = h := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  obtain ⟨L, A, hdim, hcond⟩ := key D hr
  refine ⟨L, A, ?_, hcond⟩
  omega
