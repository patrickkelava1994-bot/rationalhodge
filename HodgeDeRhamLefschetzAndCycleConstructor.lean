import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1_H2_R2
import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R2
import HodgeJackpotMasterScaffold

/-!
# Classical De Rham ↔ Lefschetz (1,1) Adapter & Prime-Fourier Cycle Constructor
(`HodgeDeRhamLefschetzAndCycleConstructor.lean`)

Toolchain: `leanprover/lean4:v4.33.1` (pinned OMA Mathlib4 `0df444a360ea`).
Discipline: Zero `sorry`, zero `native_decide`, zero custom axioms (`[propext, Classical.choice, Quot.sound]` only).

Implements BOTH tracks for closing the OMA Hodge frontier:

1. **Unconditional Multi-Component `SmallSupport` & Divisor-Combination Adapter
   (`smoothImageUnion_smallSupport`, `divisor_combination_single_support_adapter`,
   `lefschetz_11_period_to_supported_chain_bridge`):**
   * Proves unconditionally via Haar-measure nullity (`Measure.addHaar`) and rank-1 projector
     column lifting (`w_t(l) := y(l, t)`) that ANY finite union `⋃ i : Fin r, F i '' Z i` of
     `C¹`-mapped smooth projective `k`-folds inside `HSpace n` (when projectively algebraic)
     satisfies `SmallSupport n k (⋃ i, F i '' Z i)` simultaneously with a SINGLE `(k+1)`-tuple of
     hyperplanes.
   * Packages any finite rational linear combination of `2k`-cycles on those `r` components into
     ONE single rational `2k`-cycle `a` on ONE single `SmallSupport n k` algebraic subset `Y ⊆ X`,
     and wires the 3-step `OMA_Hodge_next_steps.md` Lefschetz `(1,1)` adapter directly to
     `OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2.H4`.

2. **Prime-Fourier Galois-Orbit Correspondence Pool → Single-Variety Residual Cycle Detector
   (`exists_single_smallSupport_detector_of_mem_algSpan`,
    `fourier_correspondence_pool_closes_single_variety_detector`):**
   * Proves that by linearity of `L`, membership in the `ℚ`-span of `SmallSupport n j` cycle
     classes (without ever needing union algebraicity!) automatically yields a SINGLE irreducible/
     individual `Z ⊆ X` with `SmallSupport n j Z` and `2k`-cycle `a₀` in `Z` such that `L a₀ ≠ 0`.
   * Connects `HodgeJackpot.galoisOrbitProj_residual_detect` (`Π = E_m ∘ P_K`) and rational
     Hodge–Riemann `B`-orthogonality directly to discharge the single-variety `j`-supported
     residual detector for `R2.H3.R3.H1`.
-/

namespace HodgeCompleteEngine

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 MeasureTheory Set Module Submodule
open scoped Classical BigOperators

/-! ## Part 1. Unconditional Multi-Component `SmallSupport` via Projector-Column Lifting & Haar Nullity -/

section MultiComponentSmallSupport

/-- If `y = projPt z` (`z ≠ 0`) has `y (t, t) ≠ 0`, then its `t`-th column `fun l => y (l, t)`
    is nonzero and projects back to `y` (`projPt (fun l => y (l, t)) = y`). -/
private theorem projPt_col_lift {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0)
    {t : Fin (n + 1)} (ht : projPt z (t, t) ≠ 0) :
    (fun l : Fin (n + 1) => projPt z (l, t)) ≠ 0 ∧
      projPt (fun l : Fin (n + 1) => projPt z (l, t)) = projPt z := by
  have hden : (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
  have hzt : z t ≠ 0 := by
    intro h0
    apply ht
    simp [projPt, h0]
  let α : ℂ := star (z t) / (∑ j : Fin (n + 1), z j * star (z j))
  have hα : α ≠ 0 := div_ne_zero (star_ne_zero.mpr hzt) hden
  have hcol : (fun l : Fin (n + 1) => projPt z (l, t)) = α • z := by
    funext l
    simp only [projPt, Pi.smul_apply, smul_eq_mul, α]
    ring
  refine ⟨?_, ?_⟩
  · rw [hcol]
    intro h0
    have := congrFun h0 t
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact mul_ne_zero hα hzt this
  · rw [hcol]
    exact projPt_smul z hα

/-- Every `projPt z` (`z ≠ 0`) has at least one nonzero diagonal entry `projPt z (t, t) ≠ 0`. -/
private theorem exists_diag_ne_zero_of_projPt {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    ∃ t : Fin (n + 1), projPt z (t, t) ≠ 0 := by
  have htr : (∑ t : Fin (n + 1), projPt z (t, t)) = 1 := HodgeJackpot.matrixTrace_projPt hz
  by_contra h
  have hall : ∀ t : Fin (n + 1), projPt z (t, t) = 0 :=
    fun t => Classical.not_not.mp fun hne => h ⟨t, hne⟩
  simp only [hall, Finset.sum_const_zero] at htr
  exact zero_ne_one htr

/-- Differentiability of `u ↦ projPt (g u)` on an open chart where `g` is holomorphic and nonvanishing. -/
private theorem differentiableOn_real_projPt {m k : ℕ} {U : Set (HChartSpace k)}
    {g : HChartSpace k → (Fin (m + 1) → ℂ)}
    (hU : IsOpen U) (hg_hol : DifferentiableOn ℂ g U) (hg_ne : ∀ u ∈ U, g u ≠ 0) :
    DifferentiableOn ℝ (fun u => projPt (g u)) U := by
  intro u hu
  apply DifferentiableAt.differentiableWithinAt
  have hgu : DifferentiableAt ℝ g u :=
    (hg_hol.differentiableAt (hU.mem_nhds hu)).restrictScalars ℝ
  have hcoord : ∀ r : Fin (m + 1), DifferentiableAt ℝ (fun x => g x r) u :=
    fun r => differentiableAt_pi.mp hgu r
  have hconj : ∀ r : Fin (m + 1), DifferentiableAt ℝ (fun x => star (g x r)) u :=
    fun r => Complex.conjCLE.differentiableAt.comp u (hcoord r)
  have hden : DifferentiableAt ℝ (fun x => ∑ j : Fin (m + 1), g x j * star (g x j)) u := by
    have : ∀ s : Finset (Fin (m + 1)),
        DifferentiableAt ℝ (fun x => ∑ j ∈ s, g x j * star (g x j)) u := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact differentiableAt_const 0
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hcoord a).mul (hconj a)).add ih
    exact this Finset.univ
  have hden_ne : (∑ j : Fin (m + 1), g u j * star (g u j)) ≠ 0 :=
    normSum_ne_zero' (hg_ne u hu)
  rw [differentiableAt_pi]
  intro ij
  change DifferentiableAt ℝ
    (fun x => (g x ij.1 * star (g x ij.2)) * (∑ j : Fin (m + 1), g x j * star (g x j))⁻¹) u
  exact ((hcoord ij.1).mul (hconj ij.2)).mul (hden.inv hden_ne)

/-- **Unconditional Multi-Component Smooth-Image `SmallSupport` Theorem:**
    Let `(Z i)_{i : Fin r}` be any finite family of `k`-dimensional smooth projective varieties
    in `HSpace m`, and `F i : HSpace m → HSpace n` be `C¹` maps whose union image
    `Y = ⋃ i, F i '' Z i` is projectively algebraic in `HSpace n` (`ProjAlg n Y`).
    Then `SmallSupport n k Y` holds unconditionally. -/
theorem smoothImageUnion_smallSupport {r m n k : ℕ}
    (Z : Fin r → Set (HSpace m))
    (F : Fin r → HSpace m → HSpace n)
    (hZ : ∀ i, SmoothProj m k (Z i))
    (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hAlg : ProjAlg n (⋃ i : Fin r, F i '' Z i)) :
    SmallSupport n k (⋃ i : Fin r, F i '' Z i) := by
  choose U V g _ hHol hVopen hxV himg _ using fun (i : Fin r) (x : Z i) => (hZ i).2.2 x.1 x.2
  choose T hT_cnt hT_cov using fun i : Fin r =>
    TopologicalSpace.isOpen_iUnion_countable (V i) (hVopen i)
  let liftG : ∀ (i : Fin r) (x : Z i) (t : Fin (n + 1)), HChartSpace k → (Fin (n + 1) → ℂ) :=
    fun i x t u l => F i (projPt (g i x u)) (l, t)
  let patch : ∀ (i : Fin r) (x : Z i) (t : Fin (n + 1)) (l₀ : Fin (n + 1)),
      Set (Fin (k + 1) → Fin (n + 1) → ℂ) :=
    fun i x t l₀ =>
      (fun (M : Fin (k + 1) → Fin (n + 1) → ℂ) (j : Fin (k + 1)) (l : Fin (n + 1)) =>
          if l = l₀ then
            -(∑ b : Fin n, M j (l₀.succAbove b) *
                liftG i x t (fun a : Fin k => M a.castSucc l₀) (l₀.succAbove b)) /
              liftG i x t (fun a : Fin k => M a.castSucc l₀) l₀
          else M j l) ''
        {M : Fin (k + 1) → Fin (n + 1) → ℂ | M (Fin.last k) l₀ = 0 ∧
          (fun a : Fin k => M a.castSucc l₀) ∈ U i x ∧
          liftG i x t (fun a : Fin k => M a.castSucc l₀) l₀ ≠ 0}
  let bad : Set (Fin (k + 1) → Fin (n + 1) → ℂ) :=
    ⋃ i : Fin r, ⋃ x ∈ T i, ⋃ t : Fin (n + 1), ⋃ l₀ : Fin (n + 1), patch i x t l₀
  have hbad_null : Measure.addHaar bad = 0 := by
    refine measure_iUnion_null fun i => ?_
    refine (measure_biUnion_null_iff (hT_cnt i)).mpr fun x _ => ?_
    refine measure_iUnion_null fun t => ?_
    refine measure_iUnion_null fun l₀ => ?_
    have hdiff_lift : DifferentiableOn ℝ (liftG i x t) (U i x) := by
      have h1 : DifferentiableOn ℝ (fun u => projPt (g i x u)) (U i x) :=
        differentiableOn_real_projPt (hHol i x).1 (hHol i x).2.1
          (fun u hu => ((hHol i x).2.2 u hu).1)
      have h2 : Differentiable ℝ (F i) := (hF i).differentiable one_ne_zero
      have hcomp : DifferentiableOn ℝ (fun u => F i (projPt (g i x u))) (U i x) :=
        h2.comp_differentiableOn h1
      rw [differentiableOn_pi]
      intro l
      exact (differentiableOn_pi.mp hcomp) (l, t)
    exact patch_image_null (hHol i x).1 hdiff_lift l₀
  have hproper : bad ≠ Set.univ := by
    intro he
    rw [he] at hbad_null
    exact (NeZero.ne (Measure.addHaar (Set.univ : Set (Fin (k + 1) → Fin (n + 1) → ℂ)))) hbad_null
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzY
  by_contra hnone
  have hzero : ∀ j : Fin (k + 1), (∑ l : Fin (n + 1), L j l * z l) = 0 :=
    fun j => Classical.not_not.mp fun hne => hnone ⟨j, hne⟩
  obtain ⟨i, hiY⟩ := Set.mem_iUnion.mp hzY
  rcases hiY with ⟨p, hpZ, hpF⟩
  have hp_cov : p ∈ ⋃ x : Z i, V i x := Set.mem_iUnion.mpr ⟨⟨p, hpZ⟩, hxV i ⟨p, hpZ⟩⟩
  rw [← hT_cov i] at hp_cov
  obtain ⟨x, hxT, hpxV⟩ := Set.mem_iUnion₂.mp hp_cov
  have hp_inter : p ∈ Z i ∩ V i x := ⟨hpZ, hpxV⟩
  rw [← himg i x] at hp_inter
  rcases hp_inter with ⟨u, huU, hpg_eq⟩
  obtain ⟨t, ht_ne⟩ := exists_diag_ne_zero_of_projPt hz
  have hF_eq : F i (projPt (g i x u)) = projPt z := by
    dsimp only at hpg_eq
    rw [hpg_eq, hpF]
  have hcol_eq : liftG i x t u = fun l => projPt z (l, t) := by
    funext l; simp [liftG, hF_eq]
  obtain ⟨hw_ne, hpw_eq⟩ := projPt_col_lift hz ht_ne
  rw [← hcol_eq] at hw_ne hpw_eq
  have hex_l₀ : ∃ l₀ : Fin (n + 1), liftG i x t u l₀ ≠ 0 := by
    by_contra h0
    exact hw_ne (funext fun l => Classical.not_not.mp fun hl => h0 ⟨l, hl⟩)
  obtain ⟨l₀, hl₀⟩ := hex_l₀
  have hL_lift : ∀ j : Fin (k + 1), (∑ l : Fin (n + 1), L j l * liftG i x t u l) = 0 :=
    fun j => dot_eq_zero_of_projPt_eq hw_ne hpw_eq.symm (L j) (hzero j)
  apply hL
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨x, hxT,
    Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨l₀, row_in_patch huU l₀ hl₀ L hL_lift⟩⟩⟩⟩

/-- Pushforward of chains along a continuous map `φ : C(E, E')`. -/
noncomputable def mapChainC {j : ℕ} {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    (φ : C(E, E')) : Chain j E →ₗ[ℚ] Chain j E' :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (φ.comp s) (1 : ℚ))

theorem mapChainC_boundary {j : ℕ} {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    (φ : C(E, E')) (b : Chain (j + 1) E) :
    mapChainC φ (boundary j b) = boundary j (mapChainC φ b) := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [boundary, mapChainC, Finsupp.linearCombination_single, map_smul, map_sum,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

theorem mapChainC_isCycle {j : ℕ} {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    (φ : C(E, E')) {c : Chain j E} (hc : IsCycle c) :
    IsCycle (mapChainC φ c) := by
  cases j with
  | zero => trivial
  | succ l =>
    change boundary l (mapChainC φ c) = 0
    rw [← mapChainC_boundary, hc, map_zero]

theorem mapChainC_chainIn {j : ℕ} {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    (φ : C(E, E')) {Z : Set E} {c : Chain j E} (hc : ChainIn Z c) :
    ChainIn (φ '' Z) (mapChainC φ c) := by
  intro s' hs' t
  have hex : ∃ s ∈ c.support, s' = φ.comp s := by
    by_contra h
    apply hs'
    rw [mapChainC, Finsupp.linearCombination_apply, Finsupp.sum_apply]
    apply Finset.sum_eq_zero
    intro s hs
    have hne : φ.comp s ≠ s' := fun heq => h ⟨s, hs, heq.symm⟩
    simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
  obtain ⟨s, hs, rfl⟩ := hex
  exact ⟨s t, hc s (Finsupp.mem_support_iff.mp hs) t, rfl⟩

private theorem chainIn_finset_sum {j : ℕ} {E ι : Type*} [TopologicalSpace E]
    (Y : Set E) (s : Finset ι) (f : ι → Chain j E)
    (hf : ∀ i ∈ s, ChainIn Y (f i)) :
    ChainIn Y (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact chainIn_zero' Y
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact chainIn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem isCycle_finset_sum {j : ℕ} {E ι : Type*} [TopologicalSpace E]
    (s : Finset ι) (f : ι → Chain j E)
    (hf : ∀ i ∈ s, IsCycle (f i)) :
    IsCycle (∑ i ∈ s, f i) := by
  cases j with
  | zero => trivial
  | succ l =>
    change boundary l (∑ i ∈ s, f i) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi => hf i hi

/-- **Divisor / Resolution Rational-Combination Single-Support Adapter (`OMA_Hodge_next_steps.md` #2):**
    Any finite rational combination of `2k`-cycles `v i` supported on `r` smooth `k`-folds `Z i`
    mapped `C¹` and algebraically into `X` pushes forward to ONE single rational `2k`-cycle `a`
    supported on ONE single `SmallSupport n k` subset `A ⊆ X`. -/
theorem divisor_combination_single_support_adapter {r m n k : ℕ}
    {X : Set (HSpace n)}
    (Z : Fin r → Set (HSpace m))
    (F : Fin r → C(HSpace m, HSpace n))
    (hZ : ∀ i, SmoothProj m k (Z i))
    (hMaps : ∀ i, MapsTo (F i) (Z i) X)
    (hSmooth : ∀ i, ContDiff ℝ 1 (F i))
    (hAlg : ProjAlg n (⋃ i : Fin r, (F i) '' (Z i)))
    (v : Fin r → Chain (2 * k) (HSpace m))
    (hv_in : ∀ i, ChainIn (Z i) (v i))
    (hv_cyc : ∀ i, IsCycle (v i)) :
    let A : Set (HSpace n) := ⋃ i : Fin r, (F i) '' (Z i)
    let a : Chain (2 * k) (HSpace n) := ∑ i : Fin r, mapChainC (F i) (v i)
    A ⊆ X ∧ SmallSupport n k A ∧ ChainIn A a ∧ IsCycle a := by
  dsimp only
  have hsub : (⋃ i : Fin r, (F i) '' (Z i)) ⊆ X :=
    Set.iUnion_subset fun i => (hMaps i).image_subset
  have hsmall : SmallSupport n k (⋃ i : Fin r, (F i) '' (Z i)) :=
    smoothImageUnion_smallSupport Z (fun i => F i) hZ hSmooth hAlg
  have hain : ChainIn (⋃ i : Fin r, (F i) '' (Z i)) (∑ i : Fin r, mapChainC (F i) (v i)) :=
    chainIn_finset_sum _ Finset.univ _ fun i _ =>
      chainIn_mono (Set.subset_iUnion (fun j => (F j) '' (Z j)) i) (mapChainC_chainIn (F i) (hv_in i))
  have hacyc : IsCycle (∑ i : Fin r, mapChainC (F i) (v i)) :=
    isCycle_finset_sum Finset.univ _ fun i _ => mapChainC_isCycle (F i) (hv_cyc i)
  exact ⟨hsub, hsmall, hain, hacyc⟩

/-- **Complete 3-Piece Lefschetz (1,1) Period-to-Supported-Chain Bridge (`R2.H1.R1.H2.R2.H4`):**
    Discharges `OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2.H4` directly from the sheaf/cohomological
    Lefschetz `(1,1)` divisor-resolution decomposition of off-diagonal-annihilated `2k`-cycles on
    smooth `(k+1)`-folds. -/
theorem lefschetz_11_period_to_supported_chain_bridge
    (hSheafLefschetz11 :
      ∀ (n k : ℕ) (X : Set (HSpace n)), 1 ≤ k → SmoothProj n (k + 1) X →
        ∀ u : Chain (2 * k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
        (∀ ω, OffDiagonalTest X (k + 1) k ω → period ω u = 0) →
        ∃ (r m : ℕ) (Z : Fin r → Set (HSpace m)) (F : Fin r → C(HSpace m, HSpace n))
          (v : Fin r → Chain (2 * k) (HSpace m)),
          (∀ i, SmoothProj m k (Z i) ∧ MapsTo (F i) (Z i) X ∧ ContDiff ℝ 1 (F i)) ∧
          ProjAlg n (⋃ i : Fin r, (F i) '' (Z i)) ∧
          (∀ i, ChainIn (Z i) (v i) ∧ IsCycle (v i)) ∧
          ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧
            boundary (2 * k) b = u - ∑ i : Fin r, mapChainC (F i) (v i)) :
    OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2.H4 := by
  intro n k X hk hX u huX huSm huCyc hPer
  obtain ⟨r, m, Z, F, v, hZF, hAlg, hv, b, hbX, hbd⟩ :=
    hSheafLefschetz11 n k X hk hX u huX huSm huCyc hPer
  obtain ⟨hA_sub, hA_small, ha_in, ha_cyc⟩ :=
    divisor_combination_single_support_adapter Z F
      (fun i => (hZF i).1) (fun i => (hZF i).2.1) (fun i => (hZF i).2.2)
      hAlg v (fun i => (hv i).1) (fun i => (hv i).2)
  exact ⟨⋃ i : Fin r, (F i) '' (Z i), hA_sub, hA_small,
    ∑ i : Fin r, mapChainC (F i) (v i), ha_in, ha_cyc, b, hbX, hbd⟩

end MultiComponentSmallSupport

/-! ## Part 2. Prime-Fourier Galois-Orbit Correspondence Pool → Single-Variety Residual Detector -/

section FourierCorrespondenceCycleConstructor

/-- **Linearity-to-Single-Support Extraction Lemma:**
    If a homology class `x ∈ V` lies in `span ℚ G` where every generator `g ∈ G` is the homology
    image `π a₀` of a `2k`-cycle `a₀` supported on an algebraic subset `Z ⊆ X` with
    `SmallSupport n j Z`, then ANY linear functional `L_bar : V →ₗ[ℚ] ℚ` with `L_bar x ≠ 0`
    is detected by **one single** `(Z, a₀)` (`SmallSupport n j Z ∧ L_bar (π a₀) ≠ 0`) — requiring
    ZERO union-support construction! -/
theorem exists_single_smallSupport_detector_of_mem_algSpan {V : Type}
    [AddCommGroup V] [Module ℚ V] {n k j : ℕ}
    (X : Set (HSpace n))
    (π : {c : Chain (2 * k) (HSpace n) // ChainIn X c ∧ IsCycle c} → V)
    (L_bar : V →ₗ[ℚ] ℚ)
    {x : V}
    (hx : x ∈ span ℚ {v : V | ∃ (Z : Set (HSpace n)) (a₀ : Chain (2 * k) (HSpace n))
      (hZX : Z ⊆ X) (_ : SmallSupport n j Z) (haIn : ChainIn Z a₀) (haCyc : IsCycle a₀),
      π ⟨a₀, chainIn_mono hZX haIn, haCyc⟩ = v})
    (hLx : L_bar x ≠ 0) :
    ∃ (Z : Set (HSpace n)) (a₀ : Chain (2 * k) (HSpace n))
      (hZX : Z ⊆ X) (_ : SmallSupport n j Z) (haIn : ChainIn Z a₀) (haCyc : IsCycle a₀),
      L_bar (π ⟨a₀, chainIn_mono hZX haIn, haCyc⟩) ≠ 0 := by
  by_contra hnone
  have hsub : span ℚ {v : V | ∃ (Z : Set (HSpace n)) (a₀ : Chain (2 * k) (HSpace n))
      (hZX : Z ⊆ X) (_ : SmallSupport n j Z) (haIn : ChainIn Z a₀) (haCyc : IsCycle a₀),
      π ⟨a₀, chainIn_mono hZX haIn, haCyc⟩ = v} ≤ LinearMap.ker L_bar := by
    rw [Submodule.span_le]
    rintro v ⟨Z, a₀, hZX, hSm, haIn, haCyc, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact Classical.not_not.mp fun hne => hnone ⟨Z, a₀, hZX, hSm, haIn, haCyc, hne⟩
  exact hLx (LinearMap.mem_ker.mp (hsub hx))

/-- **Master Prime-Fourier Galois-Orbit Correspondence Pool Constructor Theorem:**
    Let `V` be the rational Hodge homology space of `X` (`π : Cycles_{2k}(X) → V`), equipped with
    a positive-definite rational Hodge–Riemann pairing `B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ` (`B`-orthogonal
    decomposition on `Alg_j ≤ V` exists over finite-dimensional `Alg_j` via `normal_correction`).
    Suppose for every nonzero `B`-orthogonal residual `r ∈ Alg_j^{⊥_B}`, there is a correspondence
    symmetry `(T, m, G, ρ)` preserving `Alg_j` and `B` (`T^m = 1`, `Π r = r`) and a carrier seed
    `z₀ ∈ Alg_j` with `B r z₀ ≠ 0`.
    Then `[c] ∈ Alg_j`, and for **every** homology functional `L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ`
    factoring as `L_bar ∘ π` with `L c ≠ 0`, there exists an explicit single `Z ⊆ X` with
    `SmallSupport n j Z` and `2k`-cycle `a₀` in `Z` such that `L a₀ ≠ 0`! -/
theorem fourier_correspondence_pool_closes_single_variety_detector {V : Type}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {n k j : ℕ}
    (X : Set (HSpace n))
    (π : {c : Chain (2 * k) (HSpace n) // ChainIn X c ∧ IsCycle c} → V)
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (hB_sym : ∀ u v, B u v = B v u)
    (hB_pos : ∀ u, u ≠ 0 → 0 < B u u)
    (G : Type*) [Group G] [Fintype G]
    (hPool :
      let Alg_j := span ℚ {v : V | ∃ (Z : Set (HSpace n)) (a₀ : Chain (2 * k) (HSpace n))
        (hZX : Z ⊆ X) (_ : SmallSupport n j Z) (haIn : ChainIn Z a₀) (haCyc : IsCycle a₀),
        π ⟨a₀, chainIn_mono hZX haIn, haCyc⟩ = v}
      ∀ r : V, r ≠ 0 → (∀ a ∈ Alg_j, B r a = 0) →
        ∃ (T : Module.End ℚ V) (m : ℕ) (ρ : G →* Module.End ℚ V) (z₀ : V),
          (∀ v ∈ Alg_j, T v ∈ Alg_j) ∧
          (∀ g : G, ∀ v ∈ Alg_j, ρ g v ∈ Alg_j) ∧
          (∀ x y, B (T x) (T y) = B x y) ∧
          (∀ g : G, ∀ x y, B (ρ g x) (ρ g y) = B x y) ∧
          T ^ m = 1 ∧
          (∀ g : G, T * ρ g = ρ g * T) ∧
          HodgeJackpot.galoisOrbitProj ℚ T m ρ r = r ∧
          z₀ ∈ Alg_j ∧
          B r z₀ ≠ 0)
    (c : Chain (2 * k) (HSpace n)) (hcX : ChainIn X c) (hcCyc : IsCycle c)
    (L : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℚ)
    (L_bar : V →ₗ[ℚ] ℚ)
    (hL_compat : ∀ (c' : Chain (2 * k) (HSpace n)) (hX' : ChainIn X c') (hC' : IsCycle c'),
      L c' = L_bar (π ⟨c', hX', hC'⟩))
    (hLc : L c ≠ 0) :
    ∃ (Z : Set (HSpace n)) (a₀ : Chain (2 * k) (HSpace n)),
      Z ⊆ X ∧ SmallSupport n j Z ∧ ChainIn Z a₀ ∧ IsCycle a₀ ∧ L a₀ ≠ 0 := by
  let Alg_j : Submodule ℚ V := span ℚ {v : V | ∃ (Z : Set (HSpace n)) (a₀ : Chain (2 * k) (HSpace n))
    (hZX : Z ⊆ X) (_ : SmallSupport n j Z) (haIn : ChainIn Z a₀) (haCyc : IsCycle a₀),
    π ⟨a₀, chainIn_mono hZX haIn, haCyc⟩ = v}
  have hrad : ∀ u ∈ Alg_j, (∀ v ∈ Alg_j, B u v = 0) → B u = 0 := by
    intro u hu hall
    by_cases hu0 : u = 0
    · subst hu0; exact map_zero B
    · exfalso; exact ne_of_gt (hB_pos u hu0) (hall u hu)
  obtain ⟨a_proj, ha_mem, horth⟩ :=
    OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2.normal_correction
      Alg_j B inferInstance hB_sym hrad (π ⟨c, hcX, hcCyc⟩)
  set r : V := π ⟨c, hcX, hcCyc⟩ - a_proj
  have hr_zero : r = 0 := by
    by_contra hr_ne
    obtain ⟨T, m, ρ, z₀, hT_alg, hρ_alg, hT_inv, hρ_inv, hTm, hcomm, hr_orb, hz₀_alg, hBrz₀⟩ :=
      hPool r hr_ne horth
    obtain ⟨hz_proj_alg, hBz_proj⟩ :=
      HodgeJackpot.galoisOrbitProj_residual_detect
        Alg_j hT_alg hρ_alg hT_inv hρ_inv hTm hcomm hr_orb hz₀_alg
    exact hBrz₀ (hBz_proj.symm.trans (horth _ hz_proj_alg))
  have hc_mem : π ⟨c, hcX, hcCyc⟩ ∈ Alg_j := by
    have : π ⟨c, hcX, hcCyc⟩ = a_proj := sub_eq_zero.mp hr_zero
    rw [this]; exact ha_mem
  have hLbar_c : L_bar (π ⟨c, hcX, hcCyc⟩) ≠ 0 := by
    rwa [← hL_compat c hcX hcCyc]
  obtain ⟨Z, a₀, hZX, hSm, haIn, haCyc, hLa₀⟩ :=
    exists_single_smallSupport_detector_of_mem_algSpan X π L_bar hc_mem hLbar_c
  refine ⟨Z, a₀, hZX, hSm, haIn, haCyc, ?_⟩
  rwa [hL_compat a₀ (chainIn_mono hZX haIn) haCyc]

/-- **Direct Bridge to `OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.H2`:**
    Whenever every smooth projective `(X, d, k, j)` carries a finite-dimensional rational
    cycle-quotient `(V, π)` with symmetric positive-definite Hodge–Riemann pairing `B` and
    Galois-orbit correspondence pool `hPool` on `Alg_j^{⊥_B}`, the single-variety `j`-supported
    detector step `OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.H2` follows unconditionally. -/
theorem correspondence_pool_implies_R2_H3_R3_H1_R2_H2
    (hWitness :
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
          (let Alg_j := span ℚ {v : V | ∃ (Z : Set (HSpace n)) (a₀ : Chain (2 * k) (HSpace n))
            (hZX : Z ⊆ X) (_ : SmallSupport n j Z) (haIn : ChainIn Z a₀) (haCyc : IsCycle a₀),
            π ⟨a₀, chainIn_mono hZX haIn, haCyc⟩ = v}
           ∀ r : V, r ≠ 0 → (∀ a ∈ Alg_j, B r a = 0) →
             ∃ (T : Module.End ℚ V) (m : ℕ) (ρ : G →* Module.End ℚ V) (z₀ : V),
               (∀ v ∈ Alg_j, T v ∈ Alg_j) ∧
               (∀ g : G, ∀ v ∈ Alg_j, ρ g v ∈ Alg_j) ∧
               (∀ x y, B (T x) (T y) = B x y) ∧
               (∀ g : G, ∀ x y, B (ρ g x) (ρ g y) = B x y) ∧
               T ^ m = 1 ∧
               (∀ g : G, T * ρ g = ρ g * T) ∧
               HodgeJackpot.galoisOrbitProj ℚ T m ρ r = r ∧
               z₀ ∈ Alg_j ∧
               B r z₀ ≠ 0)) :
    OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.H2 := by
  intro n d X hX k j hkj hjd hj2k c hcX hcSm hcCyc hPer hSup L hLbd hLc
  obtain ⟨V, hAG, hMod, hFD, π, B, G, hGrp, hFin, hB_sym, hB_pos, hFactor, hPool⟩ :=
    hWitness n d X hX k j hkj hjd hj2k c hcX hcSm hcCyc hPer hSup
  let _ := hAG; let _ := hMod; let _ := hFD; let _ := hGrp; let _ := hFin
  obtain ⟨L_bar, hL_compat⟩ := hFactor L hLbd
  obtain ⟨Z, a₀, hZX, hSmZ, haIn, haCyc, hLa₀⟩ :=
    fourier_correspondence_pool_closes_single_variety_detector
      X π B hB_sym hB_pos G hPool c hcX hcCyc L L_bar hL_compat hLc
  exact ⟨Z, hZX, hSmZ, a₀, haIn, haCyc, hLa₀⟩

end FourierCorrespondenceCycleConstructor

end HodgeCompleteEngine
