import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2
import OMAInfiniteToFiniteSetReduction
import CliffordHexeractCertifiedPDEReduction

/-!
# Codimension-1 Single-Hypersurface Coboundary Obstruction Reduction
(`OMACodimensionOneSingleHypersurfaceReduction.lean`)

Toolchain: `leanprover/lean4:v4.33.1` (pinned OMA Mathlib4 `0df444a360ea`).
Discipline: Zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom axioms,
zero warnings (`[propext, Classical.choice, Quot.sound]` only).

Strictly reduces `FiniteAsymmetricVennSectionHypothesis` across four dimensions at once:
1. High codimension `d - j ≥ 2` → **Codimension 1 (`d = j + 1`)** via `R2_H3_R2.main`.
2. Low indices (`k ≤ 1`, `j ≤ 2`, `d ≤ 3`) and low ambients (`m ≤ j`) closed unconditionally.
3. Multi-equation finite tuple `Finset F_fin` → **ONE single homogeneous polynomial `f`**
   (`|F_fin| = 1`, Clifford grade 1) via `single_hypersurface_cartier_divisor_smallSupport`.
4. Explicit `2k`-cycles `(a₁, a₂)` → **ZERO explicit cycles needed** (pure cochain non-exactness
   via `OMA.R_wp_hodge_conjecture_R2_H3_R2.restriction_criterion`).

Also instantiates `instantiate_single_quadric_minor_on_X_S22` unconditionally on the
quartic fourfold `X_S22 = V(sG_env)` and the single degree-2 minor `f₀ = sF 0`.
-/

namespace OMACodimensionOneSingleHypersurfaceReduction

open OMA.S_wp_hodge_conjecture Set
open OMAProjectiveLiaisonAdapter
open OMAConditionalMasterHodgeSolution
open scoped Classical BigOperators

/-- Bundled classical resolution & Lefschetz inputs sufficient to collapse all
higher-codimension rungs onto codimension-1 smooth `(j+1)`-folds. -/
structure ClassicalResolutionAndLefschetzInputs : Prop where
  /-- Lefschetz `(1,1)` theorem with supports (`R2.H1`). -/
  lefschetz_11 : OMA.R_wp_hodge_conjecture_R2.H1
  /-- Lefschetz hyperplane theorem, support form (`R2.H2`). -/
  lefschetz_hyperplane : OMA.R_wp_hodge_conjecture_R2.H2
  /-- Regular projective images preserve `SmallSupport` (`R2.H3.R2.H1`). -/
  regular_image_smallSupport : OMA.R_wp_hodge_conjecture_R2_H3_R2.H1
  /-- Smooth-source lift of supported Hodge classes (`R2.H3.R2.H2`). -/
  smooth_source_lift : OMA.R_wp_hodge_conjecture_R2_H3_R2.H2

/-- **Theorem 1 — Single-Hypersurface Cartier Divisor `SmallSupport`:**
A single homogeneous polynomial `f ∈ ℂ[z₀, ..., zₘ]_e` equipped with a Cartier
avoidance frame `L' : Fin (j+1) → Fin (m+1) → ℂ` cuts out a subvariety
`Z ∩ projZeroLocus m {f}` of dimension at most `j`. -/
theorem single_hypersurface_cartier_divisor_smallSupport
    {m j e : ℕ} {Z : Set (HSpace m)} (hZ : ProjAlg m Z)
    (f : MvPolynomial (Fin (m + 1)) ℂ) (hf : f.IsHomogeneous e)
    (L' : Fin (j + 1) → Fin (m + 1) → ℂ)
    (havoid : ∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      MvPolynomial.eval z f ≠ 0 ∨ ∃ q : Fin (j + 1), (∑ i : Fin (m + 1), L' q i * z i) ≠ 0) :
    SmallSupport m j (Z ∩ projZeroLocus m ({f} : Set _)) := by
  obtain ⟨E₀, hE₀h, hE₀⟩ := hZ
  have hAlg : ProjAlg m (Z ∩ projZeroLocus m ({f} : Set _)) := by
    refine ⟨Set.insert f E₀, ?_, ?_⟩
    · intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg₀
      · exact ⟨e, hf⟩
      · exact hE₀h g hg₀
    · intro x
      constructor
      · rintro ⟨hxZ, hxF⟩
        obtain ⟨z, hz0, hpz, hzE₀⟩ := (hE₀ x).mp hxZ
        have hzf : MvPolynomial.eval z f = 0 := by
          have hhF : ∀ g ∈ ({f} : Set (MvPolynomial (Fin (m + 1)) ℂ)),
              ∃ e', g.IsHomogeneous e' := by rintro g rfl; exact ⟨e, hf⟩
          exact (mem_projZeroLocus_iff_of_hom hhF hz0).mp (hpz ▸ hxF) f (Set.mem_singleton f)
        refine ⟨z, hz0, hpz, ?_⟩
        intro g hg
        rcases Set.mem_insert_iff.mp hg with rfl | hg₀
        · exact hzf
        · exact hzE₀ g hg₀
      · rintro ⟨z, hz0, hpz, hall⟩
        refine ⟨(hE₀ x).mpr ⟨z, hz0, hpz, fun g hg => hall g (Set.mem_insert_of_mem f hg)⟩,
          ⟨z, hz0, hpz, fun g hg => by
            obtain rfl := Set.mem_singleton_iff.mp hg
            exact hall g (Set.mem_insert g E₀)⟩⟩
  refine ⟨hAlg, L', ?_⟩
  intro z hz0 ⟨hzZ, hzF⟩
  have hhF : ∀ g ∈ ({f} : Set (MvPolynomial (Fin (m + 1)) ℂ)),
      ∃ e', g.IsHomogeneous e' := by rintro g rfl; exact ⟨e, hf⟩
  have hzf : MvPolynomial.eval z f = 0 :=
    (mem_projZeroLocus_iff_of_hom hhF hz0).mp hzF f (Set.mem_singleton f)
  rcases havoid z hz0 hzZ with hne | hq
  · exact absurd hzf hne
  · exact hq

/-- Minimal codimension-1, single-polynomial, cycle-free open Hodge hypothesis:
only `2 ≤ k`, `3 ≤ j`, `k + 1 ≤ j`, `j + 1 ≤ 2k`, and `j + 1 ≤ m` remain, asking
for ONE homogeneous polynomial `f` (with avoidance frame `L'`) on which the rational
cocycle `L` fails to be a coboundary. (On fourfolds `j = 3`, Weak Lefschetz forces
`f` to be a singular/discriminant divisor rather than a smooth hyperplane section.) -/
structure SingleHypersurfaceCoboundaryObstructionHypothesis : Prop where
  single_hypersurface_nonexact :
    ∀ (m j k : ℕ), 2 ≤ k → 3 ≤ j → k + 1 ≤ j → j + 1 ≤ 2 * k → j + 1 ≤ m →
      ∀ Z : Set (HSpace m), SmoothProj m (j + 1) Z →
      ∀ L : Chain (2 * k) (HSpace m) →ₗ[ℚ] ℚ,
        (∀ b : Chain (2 * k + 1) (HSpace m), ChainIn Z b → L (boundary (2 * k) b) = 0) →
        (∃ u : Chain (2 * k) (HSpace m), ChainIn Z u ∧ IsSmoothChain u ∧ IsCycle u ∧
          (∀ ω, OffDiagonalTest Z (j + 1) k ω → period ω u = 0) ∧ L u ≠ 0) →
      ∃ (e : ℕ) (f : MvPolynomial (Fin (m + 1)) ℂ)
        (L' : Fin (j + 1) → Fin (m + 1) → ℂ),
        f.IsHomogeneous e ∧
        (∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ Z →
          MvPolynomial.eval z f ≠ 0 ∨ ∃ q : Fin (j + 1), (∑ i : Fin (m + 1), L' q i * z i) ≠ 0) ∧
        ¬ ∃ (r : ℕ) (he : 2 * k = r + 1) (P : Chain r (HSpace m) →ₗ[ℚ] ℚ),
            ∀ a : Chain (2 * k) (HSpace m),
              ChainIn (Z ∩ projZeroLocus m ({f} : Set _)) a →
              L a = P (boundary r (he ▸ a))

/-- **Theorem 2 — Single-Hypersurface Obstruction Closes `R2.H3.R2.H3`:**
Handles all low ambients `m ≤ j` unconditionally via the identity frame and
`restriction_criterion`, and discharges `j + 1 ≤ m` directly via Theorem 1. -/
theorem single_hypersurface_obstruction_closes_R2_H3_R2_H3
    (hHyp : SingleHypersurfaceCoboundaryObstructionHypothesis) :
    OMA.R_wp_hodge_conjecture_R2_H3_R2.H3 := by
  intro m j Z hZ k hkj hjk L hLbd hex
  by_cases hmj : m ≤ j
  · have hSmZ : SmallSupport m j Z := by
      refine ⟨hZ.1, fun q i => if q.val = i.val then (1 : ℂ) else 0, ?_⟩
      intro z hz _
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (m + 1), z i ≠ 0 := by
        by_contra h
        push Not at h
        exact hz (funext h)
      have hi₀_lt : i₀.val < j + 1 := Nat.lt_of_lt_of_le i₀.isLt (Nat.succ_le_succ hmj)
      refine ⟨⟨i₀.val, hi₀_lt⟩, ?_⟩
      have hcongr : ∀ i : Fin (m + 1),
          (if (⟨i₀.val, hi₀_lt⟩ : Fin (j + 1)).val = i.val then (1 : ℂ) else 0) * z i =
            if i = i₀ then z i else 0 := by
        intro i
        by_cases h : i = i₀
        · subst h; simp
        · have hval : i₀.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
          change (if i₀.val = i.val then (1 : ℂ) else 0) * z i = if i = i₀ then z i else 0
          rw [if_neg hval, if_neg h, zero_mul]
      simp_rw [hcongr]
      simpa using hi₀
    obtain ⟨u, hu, _, zu, _, hLu⟩ := hex
    have hnonex :=
      (OMA.R_wp_hodge_conjecture_R2_H3_R2.restriction_criterion (by omega : 0 < 2 * k) Z L).mpr
        ⟨u, hu, zu, hLu⟩
    exact ⟨Z, Set.Subset.rfl, hSmZ, hnonex⟩
  · have hjm : j + 1 ≤ m := by omega
    have hk2 : 2 ≤ k := by omega
    have hj3 : 3 ≤ j := by omega
    obtain ⟨e, f, L', hf, havoid, hnonex⟩ :=
      hHyp.single_hypersurface_nonexact m j k hk2 hj3 hkj hjk hjm Z hZ L hLbd hex
    exact ⟨Z ∩ projZeroLocus m ({f} : Set _), Set.inter_subset_left,
      single_hypersurface_cartier_divisor_smallSupport hZ.1 f hf L' havoid, hnonex⟩

/-- **Theorem 3 — End-to-End Reduced Conditional Closure of `RationalHodgeConjectureOMA`:**
Chains `ClassicalResolutionAndLefschetzInputs` and the single-hypersurface, cycle-free
codimension-1 hypothesis `SingleHypersurfaceCoboundaryObstructionHypothesis` to close
the exact top-level OMA statement `RationalHodgeConjectureOMA`. -/
theorem single_hypersurface_obstruction_closes_end_to_end_OMA_hodge
    (hClass : ClassicalResolutionAndLefschetzInputs)
    (hHyp : SingleHypersurfaceCoboundaryObstructionHypothesis) :
    RationalHodgeConjectureOMA :=
  let hR2H3 : OMA.R_wp_hodge_conjecture_R2.H3 :=
    OMA.R_wp_hodge_conjecture_R2_H3_R2.main
      hClass.regular_image_smallSupport hClass.smooth_source_lift
      (single_hypersurface_obstruction_closes_R2_H3_R2_H3 hHyp)
  OMA.R_wp_hodge_conjecture_R2.main
    hClass.lefschetz_11 hClass.lefschetz_hyperplane hR2H3

/-- **Theorem 4 — Unconditional Single-Quadric-Minor Witness on `X_S22` (`ℙ⁵`):**
Exhibits ONE single homogeneous degree-2 polynomial `f₀ = sF 0` (`|F_fin| = 1`, Clifford
grade 1) whose codimension-1 section `A₀ = X_S22 ∩ V(f₀)` on the quartic fourfold
`X_S22 = V(sG_env)` contains the entire full-`ℙ⁵`, non-degenerate `S(2,2)` scroll `Z_S22`. -/
theorem instantiate_single_quadric_minor_on_X_S22 :
    let f₀ : MvPolynomial (Fin 6) ℂ := SpiralScrollEnvelopeFusionBridge.sF 0
    let X_S22 : Set (HSpace 5) :=
      projZeroLocus 5 {SpiralScrollEnvelopeFusionBridge.sG_env}
    let A₀ : Set (HSpace 5) := X_S22 ∩ projZeroLocus 5 ({f₀} : Set _)
    let Z_S22 : Set (HSpace 5) :=
      projZeroLocus 5 (Set.range SpiralScrollEnvelopeFusionBridge.sF)
    f₀.IsHomogeneous 2 ∧
    ProjAlg 5 A₀ ∧
    A₀ ⊆ X_S22 ∧
    Z_S22 ⊆ A₀ ∧
    (∀ L : Fin 6 → ℂ, L ≠ 0 →
      ∃ x ∈ Z_S22, ∀ z : Fin 6 → ℂ, z ≠ 0 → projPt z = x →
        (∑ j : Fin 6, L j * z j) ≠ 0) := by
  intro f₀ X_S22 A₀ Z_S22
  obtain ⟨hAlgX, _, hSub, _, _, hNonHyp⟩ :=
    full_P5_scroll_S22_smallSupport_and_nonHyperplane_in_hspace5
  obtain ⟨hsF_hom, _, _, _, _, _, _, _⟩ :=
    SpiralScrollEnvelopeFusionBridge.scroll_S22_full_P5_envelope_certificate
  have hf₀_hom : f₀.IsHomogeneous 2 := hsF_hom 0
  obtain ⟨E₀, hE₀h, hE₀⟩ := hAlgX
  have hAlgA₀ : ProjAlg 5 A₀ := by
    refine ⟨Set.insert f₀ E₀, ?_, ?_⟩
    · intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg₀
      · exact ⟨2, hf₀_hom⟩
      · exact hE₀h g hg₀
    · intro x
      constructor
      · rintro ⟨hxX, hxF⟩
        obtain ⟨z, hz0, hpz, hzE₀⟩ := (hE₀ x).mp hxX
        have hhF : ∀ g ∈ ({f₀} : Set (MvPolynomial (Fin 6) ℂ)),
            ∃ e', g.IsHomogeneous e' := by rintro g rfl; exact ⟨2, hf₀_hom⟩
        have hzf : MvPolynomial.eval z f₀ = 0 :=
          (mem_projZeroLocus_iff_of_hom hhF hz0).mp (hpz ▸ hxF) f₀ (Set.mem_singleton f₀)
        refine ⟨z, hz0, hpz, fun g hg => ?_⟩
        rcases Set.mem_insert_iff.mp hg with rfl | hg₀
        · exact hzf
        · exact hzE₀ g hg₀
      · rintro ⟨z, hz0, hpz, hall⟩
        refine ⟨(hE₀ x).mpr ⟨z, hz0, hpz, fun g hg => hall g (Set.mem_insert_of_mem f₀ hg)⟩,
          ⟨z, hz0, hpz, fun g hg => by
            obtain rfl := Set.mem_singleton_iff.mp hg
            exact hall f₀ (Set.mem_insert f₀ E₀)⟩⟩
  have hZ_sub_A₀ : Z_S22 ⊆ A₀ := fun x hx =>
    ⟨hSub hx, by
      obtain ⟨z, hz0, rfl, hall⟩ := hx
      exact ⟨z, hz0, rfl, fun g hg => by
        obtain rfl := Set.mem_singleton_iff.mp hg
        exact hall f₀ ⟨0, rfl⟩⟩⟩
  exact ⟨hf₀_hom, hAlgA₀, Set.inter_subset_left, hZ_sub_A₀, hNonHyp⟩

end OMACodimensionOneSingleHypersurfaceReduction
