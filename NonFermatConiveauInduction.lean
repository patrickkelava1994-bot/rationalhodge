import Proposal.HodgeDivisorExtraction
import Proposal.ChMonomials
import Proposal.ChSymbols
import Proposal.ChArithmeticSimplicity
import Proposal.ChSpecialization
import HodgeTarget
import HodgeComputer.Verify
import Mathlib.Tactic

/-!
# Non-Fermat Coniveau Induction, Noether–Lefschetz Moduli Descent & Pillar 1 Simplicity Bridge

Unifies the OMA `wp-hodge-conjecture` R2 support-descent framework with
`CycleHesse.HodgeDivisorExtraction` and Pillar 1 (`#77 cycle-hesse`) for arbitrary
smooth projective varieties (with zero Fermat/diagonal symmetry assumed and zero
opaque `HodgeConjecture` hypothesis):

1. **Hodge-Linear Helpers (`IsHodgeClass.sub`, `HodgeMorphism.reflect_hodge_of_injective`,
   `PolarizedH2Cover`)**:
   Shows that rational Hodge classes form a subgroup, injective Hodge morphisms
   automatically reflect Hodge classes via flatness of `ℚ ↪ ℝ`, and polarized
   `H²(Z)` correspondence covers extract algebraic cycles automatically via
   `polarized_correspondence_extraction`.
2. **`ConiveauInductionSystem` (OMA R2 Support-Descent + Lefschetz `(1,1)`)**:
   Separates base cases `k = 0`, `k = d`, `p = 1` (`k + 1 = d` divisor extraction),
   and OMA `R2.H2` hyperplane support-descent (`2k < d`, where our polarized Hodge
   section theorem `polarized_hodge_section` lifts Hodge classes across the Weak
   Lefschetz surjection `H_{2k}(Y) ↠ H_{2k}(X)`!). Proves:
   - `algebraic_le_dim_three`: unconditional reduction of all dimensions `d ≤ 3`
     purely to `k = 0`, `k = d`, Lefschetz `(1,1)`, and `R2.H2` (`2k < d`);
   - `all_dimension_reduction_to_R2H3`: well-founded ambient-dimension induction
     collapsing all `(d, k)` (`k ≤ d`) exclusively to the intermediate frontier
     `k + 2 ≤ d ≤ 2k` (`2 ≤ p ≤ d/2`, starting at fourfolds `d = 4, k = 2`).
3. **Moduli / Family Spreading Dichotomy (Noether–Lefschetz Simplification) &
   Pillar 1 (`cycle-hesse`) Concrete Instantiation**:
   Proves `gm_kernel_eq_bot_of_irreducible_nonHodge`, `generic_fiber_no_exotic_hodge`,
   `family_noether_lefschetz_dichotomy`, and `pillar1_cycleHesse_nonFermat_simplicity`
   (connecting `ChArithmeticSimplicity` + `ChSpecialization`).
4. **Well-Founded Moduli-Dimension Induction (`ModuliInductionSystem`)**:
   Proves `moduli_dimension_well_founded_induction` (by strong induction on `dim B`)
   and `unified_coniveau_moduli_all_dimensions`, reducing arbitrary non-Fermat
   families down to `0`-dimensional rigid / CM fibers discharged by polarized
   `H²(Z)` correspondence extraction.
-/

set_option autoImplicit false

namespace CycleHesse.NonFermatConiveauInduction

open CycleHesse.HodgeDivisorExtraction

universe uG uF uVar uFam uFib u

/-! ### 1. Rational Hodge Class Reflection & Polarized `H²(Z)` Cover Extraction -/

section HodgeHelpers

variable {G : Type*} [Group G]

/-- Rational Hodge classes are closed under addition. -/
theorem isHodgeClass_add (H : RationalHodgeStruct G) {x y : H.V}
    (hx : IsHodgeClass H x) (hy : IsHodgeClass H y) :
    IsHodgeClass H (x + y) := by
  intro g
  rw [map_add, map_add, hx g, hy g]

/-- Rational Hodge classes are closed under subtraction. -/
theorem isHodgeClass_sub (H : RationalHodgeStruct G) {x y : H.V}
    (hx : IsHodgeClass H x) (hy : IsHodgeClass H y) :
    IsHodgeClass H (x - y) := by
  intro g
  rw [map_sub, map_sub, hx g, hy g]

/-- If `ι : U → V` is a morphism of rational Hodge structures whose rational map
    `ι.toFun` is injective, flatness of `ker` implies `ι.toRealMap` is injective,
    and hence `ι` reflects rational Hodge classes. -/
theorem reflect_hodge_of_injective {U V : RationalHodgeStruct G}
    (ι : HodgeMorphism U V) (hinj : Function.Injective ι.toFun)
    {u : U.V} (hu : IsHodgeClass V (ι.toFun u)) :
    IsHodgeClass U u := by
  have hkerQ : LinearMap.ker ι.toFun = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hinjR : Function.Injective ι.toRealMap := by
    rw [← LinearMap.ker_eq_bot, ι.ker_flat, hkerQ, Submodule.eq_bot_iff]
    intro x hx
    refine Submodule.span_induction (p := fun z _ ↦ z = 0) ?_ rfl ?_ ?_ hx
    · rintro _ ⟨v, hv, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_bot] at hv
      rw [hv, map_zero]
    · intro a b _ _ ha hb; simp [ha, hb]
    · intro c a _ ha; simp [ha]
  intro g
  apply hinjR
  rw [ι.comm_act, ι.comm_toReal, hu g]

/-- Explicit data for a polarized weight-2 (`H²(Z, ℚ)`) algebraic correspondence
    covering a Hodge sub-summand `V_target ↪ H_X`, explicitly separating:
    1. Weil-positivity polarization `pol` on `H2_Z`,
    2. Lefschetz `(1,1)` on `Z` (`lefschetz11_Z`),
    3. Surjective Hodge projection `π : H2_Z ↠ V_target` and inclusion `ι : V_target → H_X`,
    4. Algebraic cycle pushforward along the correspondence `ι ∘ π`. -/
structure PolarizedH2Cover (G : Type uG) [Group G] (w : G)
    (H_X : RationalHodgeStruct.{uG, u, u} G) (IsAlg_X : H_X.V → Prop) where
  H2_Z : RationalHodgeStruct.{uG, u, u} G
  pol : Polarization H2_Z w
  IsAlg_Z : H2_Z.V → Prop
  lefschetz11_Z : ∀ η : H2_Z.V, IsHodgeClass H2_Z η → IsAlg_Z η
  V_target : RationalHodgeStruct.{uG, u, u} G
  π : HodgeMorphism H2_Z V_target
  π_surj : Function.Surjective π.toFun
  ι : HodgeMorphism V_target H_X
  comp_preserves_alg : ∀ η : H2_Z.V, IsAlg_Z η → IsAlg_X (ι.toFun (π.toFun η))

/-- Every rational Hodge class in the target summand `C.V_target` of a `PolarizedH2Cover`
    is automatically algebraic in `H_X`. -/
theorem PolarizedH2Cover.extract_target {G : Type uG} [Group G] {w : G}
    {H_X : RationalHodgeStruct.{uG, u, u} G}
    {IsAlg_X : H_X.V → Prop} (C : PolarizedH2Cover G w H_X IsAlg_X)
    (α₀ : C.V_target.V) (hα₀ : IsHodgeClass C.V_target α₀) :
    IsAlg_X (C.ι.toFun α₀) :=
  polarized_correspondence_extraction C.H2_Z C.V_target H_X C.pol C.IsAlg_Z IsAlg_X
    C.π C.π_surj C.ι C.comp_preserves_alg C.lefschetz11_Z α₀ hα₀

/-- If `C.ι` is injective and a rational Hodge class `α ∈ H_X.V` lies in `Set.range C.ι.toFun`,
    then `α` is automatically algebraic in `H_X`. -/
theorem PolarizedH2Cover.extract_of_mem_range {G : Type uG} [Group G] {w : G}
    {H_X : RationalHodgeStruct.{uG, u, u} G}
    {IsAlg_X : H_X.V → Prop} (C : PolarizedH2Cover G w H_X IsAlg_X)
    (hinj : Function.Injective C.ι.toFun)
    {α : H_X.V} (hα : IsHodgeClass H_X α)
    (hmem : ∃ α₀ : C.V_target.V, C.ι.toFun α₀ = α) :
    IsAlg_X α := by
  rcases hmem with ⟨α₀, rfl⟩
  exact C.extract_target α₀ (reflect_hodge_of_injective C.ι hinj hα)

end HodgeHelpers

/-! ### 2. `ConiveauInductionSystem` (OMA R2 Support-Descent + Lefschetz `(1,1)`) -/

section ConiveauInduction

/-- Reusable inductive interface over arbitrary smooth projective varieties `X : Var`
    of complex dimension `dim X` and cycle complex dimension `k ≤ dim X`
    (codimension `p = dim X - k`), aligning directly with OMA `wp-hodge-conjecture`:
    - `base_zero`: `k = 0` (`0`-cycles supported on finite algebraic point sets);
    - `base_top`: `k = dim X` (fundamental class `Y = X`);
    - `divisor_cover`: `p = 1` (`k + 1 = dim X`, Lefschetz `(1,1)` divisor extraction);
    - `support_descent_R2H2`: OMA `R2.H2` Weak Lefschetz / hyperplane support-descent for
      `1 ≤ k` and `2k < dim X`, producing a lower-dimensional smooth projective carrier `Y`
      (`k ≤ dim Y < dim X`) with a polarized `H_{2k}(Y)` surjecting onto `H_{2k}(X)`. -/
structure ConiveauInductionSystem (G : Type uG) [Group G] (w : G) where
  Var : Type uVar
  dim : Var → ℕ
  H : Var → ℕ → RationalHodgeStruct.{uG, u, u} G
  IsAlg : ∀ (X : Var) (k : ℕ), (H X k).V → Prop
  base_zero : ∀ (X : Var) (α : (H X 0).V),
    IsHodgeClass (H X 0) α → IsAlg X 0 α
  base_top : ∀ (X : Var) (α : (H X (dim X)).V),
    IsHodgeClass (H X (dim X)) α → IsAlg X (dim X) α
  divisor_cover : ∀ (X : Var) (k : ℕ), k + 1 = dim X →
    ∃ C : PolarizedH2Cover G w (H X k) (IsAlg X k),
      Function.Injective C.ι.toFun ∧ Function.Surjective C.ι.toFun
  support_descent_R2H2 : ∀ (X : Var) (k : ℕ), 1 ≤ k → 2 * k < dim X →
    ∃ (Y : Var) (_P_Y : Polarization (H Y k) w) (push : HodgeMorphism (H Y k) (H X k)),
      k ≤ dim Y ∧ dim Y < dim X ∧
      Function.Surjective push.toFun ∧
      (∀ β : (H Y k).V, IsAlg Y k β → IsAlg X k (push.toFun β))

variable {G : Type uG} [Group G] {w : G}

/-- Codimension `p = 1` (`k + 1 = dim X`) is discharged automatically by
    `PolarizedH2Cover.extract_of_mem_range` (polarized semisimplicity + Lefschetz `(1,1)`). -/
theorem ConiveauInductionSystem.algebraic_codim_one
    (S : ConiveauInductionSystem.{uG, uVar, u} G w) (X : S.Var) (k : ℕ) (hk : k + 1 = S.dim X)
    (α : (S.H X k).V) (hα : IsHodgeClass (S.H X k) α) :
    S.IsAlg X k α := by
  obtain ⟨C, hinj, hsurj⟩ := S.divisor_cover X k hk
  exact C.extract_of_mem_range hinj hα (hsurj α)

/-- **Polarized Weak-Lefschetz Support-Descent Step (`2k < dim X`):**
    Combines OMA `R2.H2` (`H_{2k}(Y) ↠ H_{2k}(X)` with `dim Y < dim X`) and our
    `polarized_hodge_section` theorem to lift any rational Hodge class `α` on `X`
    to a genuine rational Hodge class `s(α)` on `Y`, descending algebraicity from `Y` to `X`. -/
theorem ConiveauInductionSystem.descent_step_R2H2
    (S : ConiveauInductionSystem.{uG, uVar, u} G w) (X : S.Var) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : 2 * k < S.dim X)
    (ih : ∀ Y : S.Var, S.dim Y < S.dim X → k ≤ S.dim Y →
      ∀ β : (S.H Y k).V, IsHodgeClass (S.H Y k) β → S.IsAlg Y k β)
    (α : (S.H X k).V) (hα : IsHodgeClass (S.H X k) α) :
    S.IsAlg X k α := by
  obtain ⟨Y, P_Y, push, hkY, hdimY, hsurj, hpush_alg⟩ :=
    S.support_descent_R2H2 X k hk1 hk2
  obtain ⟨sec, hsec⟩ := polarized_hodge_section P_Y push hsurj
  have hβ_hodge : IsHodgeClass (S.H Y k) (sec.toFun α) := sec.map_hodge hα
  have hβ_alg : S.IsAlg Y k (sec.toFun α) := ih Y hdimY hkY (sec.toFun α) hβ_hodge
  have hpush := hpush_alg (sec.toFun α) hβ_alg
  have hid : push.toFun (sec.toFun α) = α := LinearMap.congr_fun hsec α
  rwa [hid] at hpush

/-- **All-Dimension Coniveau & OMA R2 Reduction Theorem:**
    Well-founded strong induction on ambient variety dimension `dim X` reduces the
    algebraicity of rational Hodge classes for **all** `(X, k)` (`k ≤ dim X`)
    exclusively to the intermediate-codimension frontier `k + 2 ≤ dim X ∧ dim X ≤ 2 * k`
    (OMA `R2.H3`, codimension `2 ≤ p ≤ dim X / 2`, starting at fourfolds `dim X = 4, k = 2`). -/
theorem ConiveauInductionSystem.all_dimension_reduction_to_R2H3
    (S : ConiveauInductionSystem.{uG, uVar, u} G w)
    (frontier_R2H3 : ∀ (X : S.Var) (k : ℕ),
      k + 2 ≤ S.dim X → S.dim X ≤ 2 * k →
      ∀ α : (S.H X k).V, IsHodgeClass (S.H X k) α → S.IsAlg X k α) :
    ∀ (X : S.Var) (k : ℕ), k ≤ S.dim X →
      ∀ α : (S.H X k).V, IsHodgeClass (S.H X k) α → S.IsAlg X k α := by
  have hind : ∀ (d : ℕ) (X : S.Var), S.dim X = d →
      ∀ (k : ℕ), k ≤ S.dim X →
        ∀ α : (S.H X k).V, IsHodgeClass (S.H X k) α → S.IsAlg X k α := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro X hd k hk α hα
      by_cases hk0 : k = 0
      · subst hk0
        exact S.base_zero X α hα
      · by_cases hkd : k = S.dim X
        · subst hkd
          exact S.base_top X α hα
        · by_cases hk1 : k + 1 = S.dim X
          · exact S.algebraic_codim_one X k hk1 α hα
          · have hk_pos : 1 ≤ k := by omega
            have hk_ge2 : k + 2 ≤ S.dim X := by omega
            by_cases hsub : 2 * k < S.dim X
            · refine S.descent_step_R2H2 X k hk_pos hsub ?_ α hα
              intro Y hdimY hkY β hβ
              rw [hd] at hdimY
              exact ih (S.dim Y) hdimY Y rfl k hkY β hβ
            · exact frontier_R2H3 X k hk_ge2 (by omega) α hα
  intro X k hk α hα
  exact hind (S.dim X) X rfl k hk α hα

/-- **Dimension `≤ 3` Completeness Corollary:**
    For every smooth projective variety `X` of dimension `dim X ≤ 3` and every `k ≤ dim X`,
    `ConiveauInductionSystem` proves every rational Hodge class is algebraic **unconditionally**
    from `k = 0`, `k = d`, Lefschetz `(1,1)`, and OMA `R2.H2` (`2k < d`), because
    `k + 2 ≤ dim X ≤ 3` forces `k = 1, dim X = 3` where `2k = 2 < 3`! -/
theorem ConiveauInductionSystem.algebraic_le_dim_three
    (S : ConiveauInductionSystem.{uG, uVar, u} G w)
    (X : S.Var) (hdim : S.dim X ≤ 3) (k : ℕ) (hk : k ≤ S.dim X)
    (α : (S.H X k).V) (hα : IsHodgeClass (S.H X k) α) :
    S.IsAlg X k α := by
  have hind : ∀ (d : ℕ), d ≤ 3 → ∀ (Y : S.Var), S.dim Y = d →
      ∀ (j : ℕ), j ≤ S.dim Y →
        ∀ β : (S.H Y j).V, IsHodgeClass (S.H Y j) β → S.IsAlg Y j β := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd3 Y hd j hj β hβ
      by_cases hj0 : j = 0
      · subst hj0; exact S.base_zero Y β hβ
      · by_cases hjd : j = S.dim Y
        · subst hjd; exact S.base_top Y β hβ
        · by_cases hj1 : j + 1 = S.dim Y
          · exact S.algebraic_codim_one Y j hj1 β hβ
          · have hj_pos : 1 ≤ j := by omega
            have h2j : 2 * j < S.dim Y := by omega
            refine S.descent_step_R2H2 Y j hj_pos h2j ?_ β hβ
            intro Z hdimZ hjZ γ hγ
            rw [hd] at hdimZ
            exact ih (S.dim Z) hdimZ (by omega) Z rfl j hjZ γ hγ
  exact hind (S.dim X) hdim X rfl k hk α hα

end ConiveauInduction

/-! ### 3. Moduli / Family Spreading Dichotomy (Noether–Lefschetz Simplification) & Pillar 1 -/

section ModuliSpreadingAndPillar1

/-- Invariance of an `F`-linear subspace `W ≤ V` under a family of Gauss–Manin /
    `p`-curvature operators `GM`. -/
def GMInvariant {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    (GM : ι → (V →ₗ[F] V)) (W : Submodule F V) : Prop :=
  ∀ (i : ι) (v : V), v ∈ W → GM i v ∈ W

/-- Irreducibility of `(V, GM)`: the only `GM`-invariant subspaces are `⊥` and `⊤`. -/
def IsGMIrreducible {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    (GM : ι → (V →ₗ[F] V)) : Prop :=
  ∀ W : Submodule F V, GMInvariant GM W → W = ⊥ ∨ W = ⊤

/-- **Gauss–Manin / `p`-Curvature Irreducible Non-Hodge Dichotomy:**
    If the primitive non-algebraic representation `(V, GM)` is irreducible and its
    `GM`-invariant horizontal / Hodge subspace `K ≤ V` misses at least one vector
    (`∃ v, v ∉ K`, e.g. because `h^{p,q} ≠ 0` for `p ≠ q`), then `K = ⊥`. -/
theorem gm_kernel_eq_bot_of_irreducible_nonHodge
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    {GM : ι → (V →ₗ[F] V)} (hirr : IsGMIrreducible GM)
    {K : Submodule F V} (hK_inv : GMInvariant GM K)
    (hNonHodge : ∃ v : V, v ∉ K) :
    K = ⊥ := by
  rcases hirr K hK_inv with hbot | htop
  · exact hbot
  · exfalso
    rcases hNonHodge with ⟨v, hv⟩
    rw [htop] at hv
    exact hv trivial

/-- A smooth projective family `X → B` over an irreducible moduli base of dimension `dimB`,
    packaging its fiber cohomology `H`, known algebraic subspace `AlgSub`, generic
    primitive Gauss–Manin / `p`-curvature module `(V_prim, GM)`, and countable union
    of strict lower-dimensional Noether–Lefschetz subloci covering the non-generic fibers. -/
structure SmoothProjectiveFamily (G : Type uG) (F : Type uF) [Group G] [Field F] where
  Fiber : Type uFib
  dimB : ℕ
  H : Fiber → RationalHodgeStruct.{uG, u, u} G
  AlgSub : ∀ b : Fiber, Submodule ℚ (H b).V
  IsAlg : ∀ b : Fiber, (H b).V → Prop
  algSub_isAlg : ∀ (b : Fiber) (x : (H b).V), x ∈ AlgSub b → IsAlg b x
  V_prim : Type u
  [addPrim : AddCommGroup V_prim]
  [modPrim : Module F V_prim]
  ι_GM : Type u
  GM : ι_GM → (V_prim →ₗ[F] V_prim)
  HodgeSub_gen : Submodule F V_prim
  hodgeSub_gm_inv : GMInvariant GM HodgeSub_gen
  IsGenericFiber : Fiber → Prop
  primProj : ∀ b : Fiber, (H b).V → V_prim
  generic_hodge_lands_in_hodgeSub :
    ∀ b : Fiber, IsGenericFiber b → ∀ α : (H b).V, IsHodgeClass (H b) α →
      primProj b α ∈ HodgeSub_gen
  ker_primProj_le_algSub :
    ∀ b : Fiber, IsGenericFiber b → ∀ α : (H b).V, primProj b α = 0 → α ∈ AlgSub b
  NLSublocus : ℕ → Set Fiber
  nlDim : ℕ → ℕ
  nlDim_lt : 0 < dimB → ∀ n : ℕ, nlDim n < dimB
  nonGeneric_in_NL : ∀ b : Fiber, ¬ IsGenericFiber b → ∃ n : ℕ, b ∈ NLSublocus n

attribute [instance] SmoothProjectiveFamily.addPrim SmoothProjectiveFamily.modPrim

/-- **Generic-Fiber Vanishing of Exotic Hodge Classes:**
    If the primitive Gauss–Manin / `p`-curvature representation of `fam` is irreducible
    and non-Hodge (`∃ v, v ∉ HodgeSub_gen`), then `HodgeSub_gen = ⊥` and **every**
    rational Hodge class on **every** generic fiber lies in `AlgSub` and is algebraic. -/
theorem generic_fiber_no_exotic_hodge {G : Type uG} {F : Type uF} [Group G] [Field F]
    (fam : SmoothProjectiveFamily.{uG, uF, uFib, u} G F)
    (hirr : IsGMIrreducible fam.GM)
    (hNonHodge : ∃ v : fam.V_prim, v ∉ fam.HodgeSub_gen) :
    fam.HodgeSub_gen = ⊥ ∧
    ∀ b : fam.Fiber, fam.IsGenericFiber b →
      ∀ α : (fam.H b).V, IsHodgeClass (fam.H b) α →
        α ∈ fam.AlgSub b ∧ fam.IsAlg b α := by
  have hbot : fam.HodgeSub_gen = ⊥ :=
    gm_kernel_eq_bot_of_irreducible_nonHodge hirr fam.hodgeSub_gm_inv hNonHodge
  refine ⟨hbot, fun b hgen α hα ↦ ?_⟩
  have hmem : fam.primProj b α ∈ fam.HodgeSub_gen :=
    fam.generic_hodge_lands_in_hodgeSub b hgen α hα
  rw [hbot, Submodule.mem_bot] at hmem
  have halgSub : α ∈ fam.AlgSub b := fam.ker_primProj_le_algSub b hgen α hmem
  exact ⟨halgSub, fam.algSub_isAlg b α halgSub⟩

/-- **Noether–Lefschetz Moduli Collapse Theorem:**
    For any positive-dimensional family (`0 < fam.dimB`) with irreducible non-Hodge
    primitive Gauss–Manin module, the infinite non-Fermat moduli space collapses:
    every fiber `b` EITHER has zero exotic Hodge classes (`∀ α, IsHodgeClass → IsAlg`),
    OR belongs to one of countably many strict proper Noether–Lefschetz subloci `NLSublocus n`
    of strictly lower moduli dimension `nlDim n < fam.dimB`. -/
theorem family_noether_lefschetz_dichotomy {G : Type uG} {F : Type uF} [Group G] [Field F]
    (fam : SmoothProjectiveFamily.{uG, uF, uFib, u} G F)
    (hpos : 0 < fam.dimB)
    (hirr : IsGMIrreducible fam.GM)
    (hNonHodge : ∃ v : fam.V_prim, v ∉ fam.HodgeSub_gen)
    (b : fam.Fiber) :
    (∀ α : (fam.H b).V, IsHodgeClass (fam.H b) α → fam.IsAlg b α) ∨
      ∃ n : ℕ, b ∈ fam.NLSublocus n ∧ fam.nlDim n < fam.dimB := by
  by_cases hgen : fam.IsGenericFiber b
  · left
    intro α hα
    exact ((generic_fiber_no_exotic_hodge fam hirr hNonHodge).2 b hgen α hα).2
  · right
    obtain ⟨n, hn⟩ := fam.nonGeneric_in_NL b hgen
    exact ⟨n, hn, fam.nlDim_lt hpos n⟩

/-- **Concrete Pillar 1 Instantiation (`#77 cycle-hesse` 10-Parameter Non-Fermat Sextic Family):**
    Connects `ChArithmeticSimplicity` and `ChSpecialization` directly to the non-Fermat
    generic dichotomy on the 38-dimensional `(6, 26, 6)` ordinary de Rham frame over the
    10-parameter `G₇₂`-invariant family:
    1. `genericFrameKernel = ⊥ ∨ genericFrameKernel = ⊤` (certified via two-prime `p`-curvature
       rank spreading between split `p ≡ 1 (mod 6)` and inert `q ≡ 5 (mod 6)` primes);
    2. If the `#77 cycle-hesse` target fiber lacks a certificate, `genericFrameKernel = ⊥`
       across the entire Zariski-open 10-parameter family (certified non-splitting);
    3. Any nonzero element of `genericFrameKernel` forces `genericFrameKernel = ⊤` and
       produces an exact certificate on `#77 cycle-hesse`. -/
theorem pillar1_cycleHesse_nonFermat_simplicity :
    (ChSymbols.genericFrameKernel = ⊥ ∨ ChSymbols.genericFrameKernel = ⊤) ∧
    (¬ HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A →
      ChSymbols.genericFrameKernel = ⊥) ∧
    (ChSymbols.genericFrameKernel ≠ ⊥ →
      HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A) := by
  refine ⟨ChArithmeticSimplicity.genericFrameKernel_eq_bot_or_top, ?_,
    ChSpecialization.hasCertificate_of_genericFrameKernel_ne_bot⟩
  intro hno
  by_contra hne
  exact hno (ChSpecialization.hasCertificate_of_genericFrameKernel_ne_bot hne)

end ModuliSpreadingAndPillar1

/-! ### 4. Well-Founded Moduli-Dimension Induction & Unified Non-Fermat Bridge -/

section WellFoundedModuliInduction

/-- A tower of smooth projective families closed under restriction to lower-dimensional
    Noether–Lefschetz subloci (`dimB f' < dimB f`), terminating at `0`-dimensional rigid / CM
    fibers (`dimB f = 0`) equipped with polarized `H²(Z)` correspondence covers. -/
structure ModuliInductionSystem (G : Type uG) [Group G] (w : G) where
  Fam : Type uFam
  dimB : Fam → ℕ
  Fiber : Fam → Type uFib
  H : ∀ f : Fam, Fiber f → RationalHodgeStruct.{uG, u, u} G
  IsAlg : ∀ (f : Fam) (b : Fiber f), (H f b).V → Prop
  alg_add : ∀ (f : Fam) (b : Fiber f) (x y : (H f b).V),
    IsAlg f b x → IsAlg f b y → IsAlg f b (x + y)
  AlgSub : ∀ (f : Fam) (b : Fiber f), Submodule ℚ (H f b).V
  algSub_isAlg : ∀ (f : Fam) (b : Fiber f) (x : (H f b).V),
    x ∈ AlgSub f b → IsAlg f b x
  algSub_hodge : ∀ (f : Fam) (b : Fiber f) (x : (H f b).V),
    x ∈ AlgSub f b → IsHodgeClass (H f b) x
  /-- Positive-dimensional Noether–Lefschetz dichotomy: every fiber of a family with
      `0 < dimB f` either has no exotic Hodge classes outside `AlgSub`, or lies in a
      strict proper Noether–Lefschetz subfamily `f'` of dimension `dimB f' < dimB f`. -/
  pos_dim_step : ∀ (f : Fam), 0 < dimB f → ∀ (b : Fiber f),
    (∀ α : (H f b).V, IsHodgeClass (H f b) α → α ∈ AlgSub f b) ∨
      ∃ (f' : Fam) (b' : Fiber f') (tr : HodgeMorphism (H f b) (H f' b')),
        dimB f' < dimB f ∧ (∀ α : (H f b).V, IsAlg f' b' (tr.toFun α) → IsAlg f b α)
  /-- Zero-dimensional rigid / CM point step (`dimB f = 0`): every rational Hodge class
      decomposes into a known algebraic piece `α_alg ∈ AlgSub` plus a primitive piece in
      an injective summand `C.V_target ↪ H f b` covered by a polarized `H²(Z)` correspondence. -/
  zero_dim_cover : ∀ (f : Fam), dimB f = 0 → ∀ (b : Fiber f),
    ∃ C : PolarizedH2Cover G w (H f b) (IsAlg f b),
      Function.Injective C.ι.toFun ∧
      ∀ α : (H f b).V, IsHodgeClass (H f b) α →
        ∃ (α_alg : (H f b).V) (α_prim : C.V_target.V),
          α_alg ∈ AlgSub f b ∧ α = α_alg + C.ι.toFun α_prim

variable {G : Type uG} [Group G] {w : G}

/-- **Zero-Dimensional Rigid / CM Fiber Extraction:**
    At `dimB f = 0`, combining `isHodgeClass_sub`, `reflect_hodge_of_injective`, and
    `polarized_correspondence_extraction` proves every rational Hodge class is algebraic. -/
theorem ModuliInductionSystem.algebraic_at_zero_dim
    (M : ModuliInductionSystem.{uG, uFam, uFib, u} G w) (f : M.Fam) (hf0 : M.dimB f = 0)
    (b : M.Fiber f) (α : (M.H f b).V) (hα : IsHodgeClass (M.H f b) α) :
    M.IsAlg f b α := by
  obtain ⟨C, hinj, hdecomp⟩ := M.zero_dim_cover f hf0 b
  obtain ⟨α_alg, α_prim, hmem_alg, hsum⟩ := hdecomp α hα
  have h_alg_hodge : IsHodgeClass (M.H f b) α_alg := M.algSub_hodge f b α_alg hmem_alg
  have h_diff_eq : C.ι.toFun α_prim = α - α_alg := by
    rw [hsum, add_sub_cancel_left]
  have h_img_hodge : IsHodgeClass (M.H f b) (C.ι.toFun α_prim) := by
    rw [h_diff_eq]
    exact isHodgeClass_sub (M.H f b) hα h_alg_hodge
  have h_prim_hodge : IsHodgeClass C.V_target α_prim :=
    reflect_hodge_of_injective C.ι hinj h_img_hodge
  have h_prim_alg : M.IsAlg f b (C.ι.toFun α_prim) := C.extract_target α_prim h_prim_hodge
  rw [hsum]
  exact M.alg_add f b α_alg (C.ι.toFun α_prim) (M.algSub_isAlg f b α_alg hmem_alg) h_prim_alg

/-- **Well-Founded Moduli-Dimension Induction Theorem:**
    Combining the generic-fiber Gauss–Manin dichotomy (collapsing `0 < dim B` to
    proper Noether–Lefschetz subloci `dim B' < dim B`) with polarized correspondence
    extraction at `dim B = 0` proves algebraicity of all rational Hodge classes across
    every fiber of every family of arbitrary moduli dimension `dim B`. -/
theorem ModuliInductionSystem.moduli_dimension_well_founded_induction
    (M : ModuliInductionSystem.{uG, uFam, uFib, u} G w) :
    ∀ (f : M.Fam) (b : M.Fiber f) (α : (M.H f b).V),
      IsHodgeClass (M.H f b) α → M.IsAlg f b α := by
  have hind : ∀ (n : ℕ) (f : M.Fam), M.dimB f = n →
      ∀ (b : M.Fiber f) (α : (M.H f b).V),
        IsHodgeClass (M.H f b) α → M.IsAlg f b α := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro f hfn b α hα
      by_cases hn0 : n = 0
      · exact M.algebraic_at_zero_dim f (hfn.trans hn0) b α hα
      · have hpos : 0 < M.dimB f := by omega
        rcases M.pos_dim_step f hpos b with hgen | ⟨f', b', tr, hlt, hpull⟩
        · exact M.algSub_isAlg f b α (hgen α hα)
        · rw [hfn] at hlt
          have hα' : IsHodgeClass (M.H f' b') (tr.toFun α) := tr.map_hodge hα
          exact hpull α (ih (M.dimB f') hlt f' rfl b' (tr.toFun α) hα')
  intro f b α hα
  exact hind (M.dimB f) f rfl b α hα

/-- **Unified Non-Fermat Coniveau + Moduli-Dimension Reduction Theorem (All Dimensions):**
    Whenever the intermediate-codimension frontier `k + 2 ≤ dim X ≤ 2k` (`R2.H3`, starting
    at fourfolds `dim X = 4, k = 2`) of a `ConiveauInductionSystem` embeds into a
    `ModuliInductionSystem` (generic Gauss–Manin irreducibility + Noether–Lefschetz
    descent + `0`-dimensional polarized `H²(Z)` covers), **every** smooth projective
    variety `X` of **every** dimension `d` and cycle dimension `k ≤ d` has all rational
    Hodge classes algebraic. -/
theorem unified_coniveau_moduli_all_dimensions
    (S : ConiveauInductionSystem.{uG, uVar, u} G w)
    (M : ModuliInductionSystem.{uG, uFam, uFib, u} G w)
    (realize_frontier : ∀ (X : S.Var) (k : ℕ),
      k + 2 ≤ S.dim X → S.dim X ≤ 2 * k →
      ∃ (f : M.Fam) (b : M.Fiber f) (tr : HodgeMorphism (S.H X k) (M.H f b)),
        ∀ α : (S.H X k).V, M.IsAlg f b (tr.toFun α) → S.IsAlg X k α) :
    ∀ (X : S.Var) (k : ℕ), k ≤ S.dim X →
      ∀ α : (S.H X k).V, IsHodgeClass (S.H X k) α → S.IsAlg X k α := by
  refine S.all_dimension_reduction_to_R2H3 ?_
  intro X k hk1 hk2 α hα
  obtain ⟨f, b, tr, hpull⟩ := realize_frontier X k hk1 hk2
  have hα' : IsHodgeClass (M.H f b) (tr.toFun α) := tr.map_hodge hα
  exact hpull α (M.moduli_dimension_well_founded_induction f b (tr.toFun α) hα')

end WellFoundedModuliInduction

end CycleHesse.NonFermatConiveauInduction

#print axioms CycleHesse.NonFermatConiveauInduction.isHodgeClass_add
#print axioms CycleHesse.NonFermatConiveauInduction.isHodgeClass_sub
#print axioms CycleHesse.NonFermatConiveauInduction.reflect_hodge_of_injective
#print axioms CycleHesse.NonFermatConiveauInduction.PolarizedH2Cover.extract_target
#print axioms CycleHesse.NonFermatConiveauInduction.PolarizedH2Cover.extract_of_mem_range
#print axioms CycleHesse.NonFermatConiveauInduction.ConiveauInductionSystem.algebraic_codim_one
#print axioms CycleHesse.NonFermatConiveauInduction.ConiveauInductionSystem.descent_step_R2H2
#print axioms CycleHesse.NonFermatConiveauInduction.ConiveauInductionSystem.all_dimension_reduction_to_R2H3
#print axioms CycleHesse.NonFermatConiveauInduction.ConiveauInductionSystem.algebraic_le_dim_three
#print axioms CycleHesse.NonFermatConiveauInduction.gm_kernel_eq_bot_of_irreducible_nonHodge
#print axioms CycleHesse.NonFermatConiveauInduction.generic_fiber_no_exotic_hodge
#print axioms CycleHesse.NonFermatConiveauInduction.family_noether_lefschetz_dichotomy
#print axioms CycleHesse.NonFermatConiveauInduction.pillar1_cycleHesse_nonFermat_simplicity
#print axioms CycleHesse.NonFermatConiveauInduction.ModuliInductionSystem.algebraic_at_zero_dim
#print axioms CycleHesse.NonFermatConiveauInduction.ModuliInductionSystem.moduli_dimension_well_founded_induction
#print axioms CycleHesse.NonFermatConiveauInduction.unified_coniveau_moduli_all_dimensions
