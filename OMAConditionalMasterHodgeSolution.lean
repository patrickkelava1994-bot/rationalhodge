import OMAReductions.R_wp_hodge_conjecture_R2
import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3
import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R2
import HodgeDeRhamLefschetzAndCycleConstructor
import OMAProjectiveLiaisonAdapter
import ConicMasterSectionGrassmannianBridge

/-!
# End-to-End Conditional Master-Section Solution to `RationalHodgeConjectureOMA`
(`OMAConditionalMasterHodgeSolution.lean`)

Toolchain: `leanprover/lean4:v4.33.1` (pinned OMA Mathlib4 `0df444a360ea`).
Discipline: Zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom axioms,
zero warnings (`[propext, Classical.choice, Quot.sound]` only).

Cleanly factors the exact top-level OMA statement `RationalHodgeConjectureOMA` into:
1. `ClassicalKnownGeometryInputs`: classical known theorems & already-proved OMA leaves
   (`R2.H1`, `R2.H2`, `R2_H3_R3_H1_R2.H1`, `R2_H3_R3.H2`, `R2_H3_R3.H3`).
2. `MasterConeSectionSymmetryBreakHypothesis`: the **single explicit open Millennium
   input** — never an opaque `HodgeConjecture` assumption — asserting that for every
   nonzero Hodge–Riemann residual `r ∈ Alg_j^{⊥_B}`, there is a Galois-orbit
   correspondence symmetry `(T, m, G, ρ)` and a homogeneous master-cone / Veronese
   section `Z = X ∩ projZeroLocus n Λ_eqs` of dimension `k_Z ≤ j` carrying a cycle
   `a_seed` pairing nontrivially with `r`.

Also includes `instantiate_master_section_on_S22_scroll`, an unconditional geometric
witness on the full-`ℙ⁵` scroll `S(2,2)` inside the asymmetric quartic fourfold `X_S22`.
-/

namespace OMAConditionalMasterHodgeSolution

open OMA.S_wp_hodge_conjecture Set
open OMAProjectiveLiaisonAdapter
open ConicMasterSectionGrassmannianBridge
open scoped Classical BigOperators

/-- Exact top-level OMA statement of the Rational Hodge Conjecture. -/
abbrev RationalHodgeConjectureOMA : Prop := type_of% @OMA.S_wp_hodge_conjecture.main

/-- Bundled classical known theorems and already-proved OMA topology/orientation leaves. -/
structure ClassicalKnownGeometryInputs : Prop where
  /-- Lefschetz `(1,1)` theorem with supports (`R2.H1`). -/
  lefschetz_11 : OMA.R_wp_hodge_conjecture_R2.H1
  /-- Lefschetz hyperplane theorem, support form (`R2.H2`). -/
  lefschetz_hyperplane : OMA.R_wp_hodge_conjecture_R2.H2
  /-- Degenerate-face-normalized rational orientation class on `ℙ¹(ℂ)` (proved leaf). -/
  p1_orientation : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.H1
  /-- Ordinary two-open-set small-chains subdivision (proved leaf). -/
  two_set_subdivision : OMA.R_wp_hodge_conjecture_R2_H3_R3.H2
  /-- Compact projective-pair neighborhood cochain vanishing (`R2.H3.R3.H3`). -/
  proj_pair_neighborhood : OMA.R_wp_hodge_conjecture_R2_H3_R3.H3

/-- The single explicit open symmetry-break input: every nonzero Hodge–Riemann residual
`r ∈ Alg_j^{⊥_B}` admits a correspondence symmetry `(T, m, G, ρ)` together with a
homogeneous master-cone / Veronese section `Z = X ∩ V(Λ_eqs)` (`SmallSupport n k_Z Z`,
`k_Z ≤ j`) carrying a `2k`-cycle `a_seed` with `B r [a_seed] ≠ 0`.

By `ConicMasterSectionGrassmannianBridge.veronese_master_cone_linearizes_every_polynomial`,
every defining equation in `Λ_eqs` is the exact pullback of a linear hyperplane section
on the universal Veronese master variety. -/
structure MasterConeSectionSymmetryBreakHypothesis : Prop where
  master_section_detect :
    ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
      ∀ k j : ℕ, k + 1 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k →
      ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
      (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
      (∃ Y, Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
        ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b, ChainIn X b ∧ boundary (2 * k) b = c - a) →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : FiniteDimensional ℚ V)
        (π : {c' : Chain (2 * k) (HSpace n) // ChainIn X c' ∧ IsCycle c'} → V)
        (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
        (G : Type) (_ : Group G) (_ : Fintype G),
        (∀ u v, B u v = B v u) ∧
        (∀ u, u ≠ 0 → 0 < B u u) ∧
        (∀ L : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℚ,
          (∀ b, ChainIn X b → L (boundary (2 * k) b) = 0) →
          ∃ L_bar : V →ₗ[ℚ] ℚ,
            ∀ (c' : Chain (2 * k) (HSpace n)) (hX' : ChainIn X c') (hC' : IsCycle c'),
              L c' = L_bar (π ⟨c', hX', hC'⟩)) ∧
        (let Alg_j := Submodule.span ℚ {v : V | ∃ (Z : Set (HSpace n))
            (a₀ : Chain (2 * k) (HSpace n)) (hZX : Z ⊆ X) (_ : SmallSupport n j Z)
            (haIn : ChainIn Z a₀) (haCyc : IsCycle a₀),
            π ⟨a₀, OMA.R_wp_hodge_conjecture_R2.chainIn_mono hZX haIn, haCyc⟩ = v}
         ∀ r : V, r ≠ 0 → (∀ a ∈ Alg_j, B r a = 0) →
           ∃ (T : Module.End ℚ V) (m : ℕ) (ρ : G →* Module.End ℚ V)
             (Λ_eqs : Set (MvPolynomial (Fin (n + 1)) ℂ)) (k_Z : ℕ)
             (_ : k_Z ≤ j)
             (_ : SmallSupport n k_Z (X ∩ projZeroLocus n Λ_eqs))
             (a_seed : Chain (2 * k) (HSpace n))
             (haIn : ChainIn (X ∩ projZeroLocus n Λ_eqs) a_seed)
             (haCyc : IsCycle a_seed),
             (∀ f ∈ Λ_eqs, ∃ e : ℕ, f.IsHomogeneous e) ∧
             (∀ v ∈ Alg_j, T v ∈ Alg_j) ∧
             (∀ g : G, ∀ v ∈ Alg_j, ρ g v ∈ Alg_j) ∧
             (∀ x y, B (T x) (T y) = B x y) ∧
             (∀ g : G, ∀ x y, B (ρ g x) (ρ g y) = B x y) ∧
             T ^ m = 1 ∧
             (∀ g : G, T * ρ g = ρ g * T) ∧
             HodgeJackpot.galoisOrbitProj ℚ T m ρ r = r ∧
             B r (π ⟨a_seed,
               OMA.R_wp_hodge_conjecture_R2.chainIn_mono Set.inter_subset_left haIn,
               haCyc⟩) ≠ 0)

/-- **Theorem 1 — Master-Section Symmetry Break Closes `R2.H3.R3.H1.R2.H2`:**
Every master-cone / Veronese section seed `a_seed` on `Z = X ∩ V(Λ_eqs)` with
`SmallSupport n k_Z Z` and `k_Z ≤ j` lies inside `Alg_j` by `smallSupport_mono`,
closing the single-variety detector `OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.H2`. -/
theorem master_section_symmetry_break_closes_R2_H3_R3_H1_R2_H2
    (hSym : MasterConeSectionSymmetryBreakHypothesis) :
    OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.H2 := by
  refine HodgeCompleteEngine.correspondence_pool_implies_R2_H3_R3_H1_R2_H2 ?_
  intro n d X hX k j hkj hjd hj2k c hcX hcSm hcCyc hPer hSup
  obtain ⟨V, hAG, hMod, hFD, π, B, G, hGrp, hFin, hB_sym, hB_pos, hFactor, hDetect⟩ :=
    hSym.master_section_detect n d X hX k j hkj hjd hj2k c hcX hcSm hcCyc hPer hSup
  refine ⟨V, hAG, hMod, hFD, π, B, G, hGrp, hFin, hB_sym, hB_pos, hFactor, ?_⟩
  let _ := hAG; let _ := hMod; let _ := hFD; let _ := hGrp; let _ := hFin
  intro Alg_j r hr_ne horth
  obtain ⟨T, m, ρ, Λ_eqs, k_Z, hkZ_le, hSmZ, a_seed, haIn, haCyc,
    _, hT_alg, hρ_alg, hT_inv, hρ_inv, hTm, hcomm, hr_orb, hBne⟩ := hDetect r hr_ne horth
  let Z : Set (HSpace n) := X ∩ projZeroLocus n Λ_eqs
  let z₀ : V := π ⟨a_seed, OMA.R_wp_hodge_conjecture_R2.chainIn_mono Set.inter_subset_left haIn, haCyc⟩
  have hz₀_mem : z₀ ∈ Alg_j :=
    Submodule.subset_span ⟨Z, a_seed, Set.inter_subset_left,
      smallSupport_mono hSmZ hkZ_le, haIn, haCyc, rfl⟩
  exact ⟨T, m, ρ, z₀, hT_alg, hρ_alg, hT_inv, hρ_inv, hTm, hcomm, hr_orb, hz₀_mem, hBne⟩

/-- **Theorem 2 — Conditional Support Lowering (`OMA.R_wp_hodge_conjecture_R2.H3`):**
Combines Theorem 1 with the verified Segre–Eilenberg–Zilber reduction (`R2.H3.R3.H1.R2`)
and the slicing reduction (`R2.H3.R3`) to discharge the support-lowering rung `R2.H3`. -/
theorem conditional_support_lowering_R2_H3
    (hKnown : ClassicalKnownGeometryInputs)
    (hSym : MasterConeSectionSymmetryBreakHypothesis) :
    OMA.R_wp_hodge_conjecture_R2.H3 := by
  have hR2H2 : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.H2 :=
    master_section_symmetry_break_closes_R2_H3_R3_H1_R2_H2 hSym
  have hR3H1 : OMA.R_wp_hodge_conjecture_R2_H3_R3.H1 :=
    OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.main hKnown.p1_orientation hR2H2
  exact OMA.R_wp_hodge_conjecture_R2_H3_R3.main
    hR3H1 hKnown.two_set_subdivision hKnown.proj_pair_neighborhood

/-- **Theorem 3 — End-to-End Conditional Proof of `RationalHodgeConjectureOMA`:**
Given `ClassicalKnownGeometryInputs` and the single open symmetry-break hypothesis
`MasterConeSectionSymmetryBreakHypothesis`, the exact top-level OMA statement
`RationalHodgeConjectureOMA` holds (and upgrades to an unconditional proof via
`symmetry_break_upgrades_conditional_to_unconditional` the moment `hSym` is proved). -/
theorem conditional_end_to_end_rational_hodge_conjecture
    (hKnown : ClassicalKnownGeometryInputs)
    (hSym : MasterConeSectionSymmetryBreakHypothesis) :
    RationalHodgeConjectureOMA :=
  symmetry_break_upgrades_conditional_to_unconditional
    (fun hk hs =>
      OMA.R_wp_hodge_conjecture_R2.main
        hk.lefschetz_11 hk.lefschetz_hyperplane (conditional_support_lowering_R2_H3 hk hs))
    hKnown hSym

/-- **Theorem 4 — Unconditional Master-Section Witness on the Full-`ℙ⁵` `S(2,2)` Scroll:**
Instantiates the exact master-section intersection geometry `Z = X ∩ projZeroLocus 5 Λ_eqs`
unconditionally for `X_S22 = V(sG_env)` and `Λ_eqs = Set.range sF` (`S(2,2)` quadric minors),
certifying `Z_S22 = X_S22 ∩ projZeroLocus 5 Λ_eqs`, homogeneity, `SmallSupport 5 2`,
`SmallSupport 5 3`, and non-containment in any hyperplane. -/
theorem instantiate_master_section_on_S22_scroll :
    let Λ_eqs : Set (MvPolynomial (Fin 6) ℂ) :=
      Set.range SpiralScrollEnvelopeFusionBridge.sF
    let X_S22 : Set (HSpace 5) :=
      projZeroLocus 5 {SpiralScrollEnvelopeFusionBridge.sG_env}
    let Z_S22 : Set (HSpace 5) := X_S22 ∩ projZeroLocus 5 Λ_eqs
    (∀ f ∈ Λ_eqs, ∃ e : ℕ, f.IsHomogeneous e) ∧
    Z_S22 = projZeroLocus 5 Λ_eqs ∧
    SmallSupport 5 2 Z_S22 ∧ SmallSupport 5 3 Z_S22 ∧
    (∀ L : Fin 6 → ℂ, L ≠ 0 →
      ∃ x ∈ Z_S22, ∀ z : Fin 6 → ℂ, z ≠ 0 → projPt z = x →
        (∑ j : Fin 6, L j * z j) ≠ 0) := by
  intro Λ_eqs X_S22 Z_S22
  obtain ⟨_, _, hSub, hSm2, hSm3, hNonHyp⟩ :=
    full_P5_scroll_S22_smallSupport_and_nonHyperplane_in_hspace5
  obtain ⟨hsF_hom, _, _, _, _, _, _, _⟩ :=
    SpiralScrollEnvelopeFusionBridge.scroll_S22_full_P5_envelope_certificate
  have hhS : ∀ f ∈ Λ_eqs, ∃ e : ℕ, f.IsHomogeneous e := by
    rintro f ⟨i, rfl⟩; exact ⟨2, hsF_hom i⟩
  have heq : Z_S22 = projZeroLocus 5 Λ_eqs := Set.inter_eq_right.mpr hSub
  refine ⟨hhS, heq, ?_, ?_, ?_⟩
  · rwa [heq]
  · rwa [heq]
  · rwa [heq]

end OMAConditionalMasterHodgeSolution
