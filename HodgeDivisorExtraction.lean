import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Polarized Hodge Semisimplicity & Lefschetz-(1,1) Divisor Extraction

1. `polarized_hodge_section`: Proves semisimplicity of polarized rational Hodge
   structures from scratch (orthogonal complement `K^\perp` via Weil positivity +
   `S¹`/group invariance), directly discharging the `HodgeCompatibleSection` scope
   boundary of `WST.Fermat114WeightOneSplit`.
2. `hodge_divisor_extraction`: General extraction theorem:
     Hodge lift to `H²(Z)` + algebraic correspondence `Γ_*` + Lefschetz (1,1)
     ⟹ target cohomology class is algebraic.
3. `weight_one_tensor_extraction`: Dimension-4 (Curve × Threefold) and
   dimension-8 (Threefold × Threefold, e.g. `m = 114`) tensor-product extraction
   from two polarized weight-1 surjections + Lefschetz (1,1) on `S × T`.
4. `fourfold_coniveau_one_factorization`: Universal all-degree theorem showing
   every Fermat fourfold Hodge character automatically splits via one glued pair
   into a curve weight-1 character and a coniveau-1 threefold character (`w ∈ {2, 3}`).
-/

set_option autoImplicit false

namespace CycleHesse.HodgeDivisorExtraction

/-- A rational Hodge structure modeled via its Deligne circle / symmetry group `G`
    acting `ℝ`-linearly on its realification `VR`. -/
structure RationalHodgeStruct (G : Type*) [Group G] where
  V : Type*
  [addV : AddCommGroup V]
  [modV : Module ℚ V]
  [finV : FiniteDimensional ℚ V]
  VR : Type*
  [addVR : AddCommGroup VR]
  [modVR : Module ℝ VR]
  [modQVR : Module ℚ VR]
  [towerVR : IsScalarTower ℚ ℝ VR]
  toReal : V →ₗ[ℚ] VR
  toReal_injective : Function.Injective toReal
  span_toReal : Submodule.span ℝ (Set.range toReal) = ⊤
  act : G → (VR →ₗ[ℝ] VR)
  act_one : act 1 = LinearMap.id
  act_mul : ∀ g h, act (g * h) = (act g).comp (act h)

attribute [instance] RationalHodgeStruct.addV RationalHodgeStruct.modV
  RationalHodgeStruct.finV RationalHodgeStruct.addVR RationalHodgeStruct.modVR
  RationalHodgeStruct.modQVR RationalHodgeStruct.towerVR

/-- A rational Hodge class in `H` is an element fixed by the Deligne circle action. -/
def IsHodgeClass {G : Type*} [Group G] (H : RationalHodgeStruct G) (x : H.V) : Prop :=
  ∀ g : G, H.act g (H.toReal x) = H.toReal x

/-- A morphism of rational Hodge structures: a `ℚ`-linear map whose real extension
    commutes with `toReal`, is `G`-equivariant, and satisfies flatness of `ℚ ↪ ℝ` on `ker`. -/
structure HodgeMorphism {G : Type*} [Group G]
    (U V : RationalHodgeStruct G) where
  toFun : U.V →ₗ[ℚ] V.V
  toRealMap : U.VR →ₗ[ℝ] V.VR
  comm_toReal : ∀ u, toRealMap (U.toReal u) = V.toReal (toFun u)
  comm_act : ∀ g x, toRealMap (U.act g x) = V.act g (toRealMap x)
  ker_flat : LinearMap.ker toRealMap =
    Submodule.span ℝ (U.toReal '' (LinearMap.ker toFun : Set U.V))

/-- Morphisms of rational Hodge structures preserve Hodge classes. -/
theorem HodgeMorphism.map_hodge {G : Type*} [Group G]
    {U V : RationalHodgeStruct G} (f : HodgeMorphism U V)
    {u : U.V} (hu : IsHodgeClass U u) : IsHodgeClass V (f.toFun u) := by
  intro g
  rw [← f.comm_toReal, ← f.comm_act, hu g]

/-- A polarization on `U` with distinguished Weil element `w : G` (e.g. `i ∈ S¹`):
    a `ℚ`-bilinear form `Q` extending to a `G`-invariant `ℝ`-bilinear form `QR`
    satisfying Weil positivity `QR x (act w x) > 0` for all `x ≠ 0`. -/
structure Polarization {G : Type*} [Group G]
    (U : RationalHodgeStruct G) (w : G) where
  Q : U.V →ₗ[ℚ] U.V →ₗ[ℚ] ℚ
  QR : U.VR →ₗ[ℝ] U.VR →ₗ[ℝ] ℝ
  QR_toReal : ∀ u v, QR (U.toReal u) (U.toReal v) = (Q u v : ℝ)
  QR_act_inv : ∀ g x y, QR (U.act g x) (U.act g y) = QR x y
  weil_pos : ∀ x : U.VR, x ≠ 0 → 0 < QR x (U.act w x)

section PolarizedSemisimplicity

variable {G : Type*} [Group G] {w : G}

/-- The `ℚ`-orthogonal complement of a submodule `K ≤ U.V` under `P.Q`. -/
def qOrth {U : RationalHodgeStruct G} (P : Polarization U w)
    (K : Submodule ℚ U.V) : Submodule ℚ U.V where
  carrier := { u | ∀ k ∈ K, P.Q u k = 0 }
  zero_mem' k _ := by simp
  add_mem' ha hb k hk := by simp [ha k hk, hb k hk]
  smul_mem' c a ha k hk := by simp [ha k hk]

/-- **Polarized Rational Hodge Semisimplicity (Section Theorem):**
    Every surjective morphism `f : U ↠ V` of rational Hodge structures with `U`
    polarized admits a canonical **Hodge-compatible** section `s : V → U`
    with `f ∘ s = id`. -/
noncomputable def polarized_hodge_section
    {U V : RationalHodgeStruct G}
    (P : Polarization U w)
    (f : HodgeMorphism U V)
    (hsurj : Function.Surjective f.toFun) :
    { s : HodgeMorphism V U // f.toFun.comp s.toFun = LinearMap.id } := by
  classical
  let K : Submodule ℚ U.V := LinearMap.ker f.toFun
  let Kperp : Submodule ℚ U.V := qOrth P K
  let KR : Submodule ℝ U.VR := LinearMap.ker f.toRealMap
  let KperpR : Submodule ℝ U.VR := Submodule.span ℝ (U.toReal '' (Kperp : Set U.V))
  let KRorth : Submodule ℝ U.VR :=
    { carrier := { x | ∀ y ∈ KR, P.QR x y = 0 }
      zero_mem' := fun y _ ↦ by simp
      add_mem' := fun ha hb y hy ↦ by simp [ha y hy, hb y hy]
      smul_mem' := fun c a ha y hy ↦ by simp [ha y hy] }
  -- 1. `KR` is `G`-invariant
  have hKR_act : ∀ g : G, ∀ y ∈ KR, U.act g y ∈ KR := by
    intro g y hy
    change f.toRealMap (U.act g y) = 0
    rw [f.comm_act, show f.toRealMap y = 0 from hy, map_zero]
  -- 2. `KR ⊓ KRorth = ⊥` via Weil positivity
  have hKR_disj : KR ⊓ KRorth = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    have hpos : 0 < P.QR x (U.act w x) := P.weil_pos x hne
    have hzero : P.QR x (U.act w x) = 0 := hx.2 (U.act w x) (hKR_act w x hx.1)
    linarith
  -- 3. `KperpR ≤ KRorth`
  have hKperpR_le : KperpR ≤ KRorth := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    change ∀ y ∈ KR, P.QR (U.toReal u) y = 0
    intro y hy
    have hy' : y ∈ LinearMap.ker f.toRealMap := hy
    rw [f.ker_flat] at hy'
    refine Submodule.span_induction (p := fun y _ ↦ P.QR (U.toReal u) y = 0) ?_ ?_ ?_ ?_ hy'
    · rintro _ ⟨k, hk, rfl⟩
      rw [P.QR_toReal, hu k hk, Rat.cast_zero]
    · simp
    · intro a b _ _ ha hb; simp [ha, hb]
    · intro c a _ ha; simp [ha]
  -- 4. `K ⊓ Kperp = ⊥`
  have hK_disj : K ⊓ Kperp = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxKR : U.toReal x ∈ KR := by
      change f.toRealMap (U.toReal x) = 0
      rw [f.comm_toReal, show f.toFun x = 0 from hx.1, map_zero]
    have hxKperpR : U.toReal x ∈ KperpR :=
      Submodule.subset_span ⟨x, hx.2, rfl⟩
    have hx0 : U.toReal x = 0 := by
      have hmem : U.toReal x ∈ KR ⊓ KRorth := ⟨hxKR, hKperpR_le hxKperpR⟩
      rw [hKR_disj] at hmem
      exact hmem
    exact U.toReal_injective (hx0.trans (map_zero U.toReal).symm)
  -- 5. `K ⊔ Kperp = ⊤` via `ℚ`-rank-nullity on `resQ : U.V →ₗ[ℚ] Module.Dual ℚ K`
  let resQ : U.V →ₗ[ℚ] Module.Dual ℚ K :=
    { toFun := fun u ↦ (P.Q u).comp K.subtype
      map_add' := fun u v ↦ by ext k; simp
      map_smul' := fun c u ↦ by ext k; simp }
  have hker_resQ : LinearMap.ker resQ = Kperp := by
    ext u
    simp only [LinearMap.mem_ker, resQ, Kperp, qOrth, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro h k hk
      have := LinearMap.congr_fun h ⟨k, hk⟩
      simpa using this
    · intro h
      ext ⟨k, hk⟩
      exact h k hk
  have hK_sup : K ⊔ Kperp = ⊤ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker resQ
    rw [hker_resQ] at hrn
    have hdual : Module.finrank ℚ (Module.Dual ℚ K) = Module.finrank ℚ K := by
      let b := Module.finBasis ℚ K
      rw [Module.finrank_eq_card_basis b.dualBasis, Fintype.card_fin]
    have hrange_le : Module.finrank ℚ (LinearMap.range resQ) ≤ Module.finrank ℚ K := by
      rw [← hdual]
      exact Submodule.finrank_le _
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq K Kperp
    rw [hK_disj] at hsum
    simp at hsum
    have htop_le : Module.finrank ℚ ↥(K ⊔ Kperp) ≤ Module.finrank ℚ U.V :=
      Submodule.finrank_le (K ⊔ Kperp)
    apply Submodule.eq_top_of_finrank_eq
    omega
  -- 6. Realification splitting `KR ⊔ KperpR = ⊤` and `KperpR = KRorth`
  have hKR_sup : KR ⊔ KperpR = ⊤ := by
    rw [eq_top_iff, ← U.span_toReal, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    have hu : u ∈ K ⊔ Kperp := by rw [hK_sup]; trivial
    rcases Submodule.mem_sup.mp hu with ⟨k, hk, p, hp, rfl⟩
    rw [map_add]
    refine Submodule.add_mem_sup ?_ (Submodule.subset_span ⟨p, hp, rfl⟩)
    change f.toRealMap (U.toReal k) = 0
    rw [f.comm_toReal, show f.toFun k = 0 from hk, map_zero]
  have hKperpR_eq : KperpR = KRorth := by
    apply le_antisymm hKperpR_le
    intro x hx
    have hmem : x ∈ KR ⊔ KperpR := by rw [hKR_sup]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨k, hk, p, hp, rfl⟩
    have hk_orth : k ∈ KRorth := by
      have : k = (k + p) - p := by abel
      rw [this]
      exact KRorth.sub_mem hx (hKperpR_le hp)
    have hk0 : k = 0 := by
      have : k ∈ KR ⊓ KRorth := ⟨hk, hk_orth⟩
      rw [hKR_disj] at this
      exact this
    simpa [hk0] using hp
  have hKperpR_act : ∀ g : G, ∀ x ∈ KperpR, U.act g x ∈ KperpR := by
    rw [hKperpR_eq]
    intro g x hx y hy
    have hinv : U.act g (U.act g⁻¹ y) = y := by
      have h := LinearMap.congr_fun (U.act_mul g g⁻¹).symm y
      rw [LinearMap.comp_apply, mul_inv_cancel, U.act_one, LinearMap.id_apply] at h
      exact h
    calc
      P.QR (U.act g x) y = P.QR (U.act g x) (U.act g (U.act g⁻¹ y)) := by rw [hinv]
      _ = P.QR x (U.act g⁻¹ y) := P.QR_act_inv g x (U.act g⁻¹ y)
      _ = 0 := hx (U.act g⁻¹ y) (hKR_act g⁻¹ y hy)
  -- 7. Construct the rational isomorphism `e : Kperp ≃ₗ[ℚ] V.V` and real isomorphism `eR : KperpR ≃ₗ[ℝ] V.VR`
  have he_bij : Function.Bijective (f.toFun.comp Kperp.subtype) := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have hsub : a.1 - b.1 ∈ K ⊓ Kperp :=
        ⟨by change f.toFun (a.1 - b.1) = 0; rw [map_sub, sub_eq_zero]; exact hab,
         Kperp.sub_mem a.2 b.2⟩
      rw [hK_disj] at hsub
      exact sub_eq_zero.mp hsub
    · intro v
      obtain ⟨u, rfl⟩ := hsurj v
      have hu : u ∈ K ⊔ Kperp := by rw [hK_sup]; trivial
      rcases Submodule.mem_sup.mp hu with ⟨k, hk, p, hp, rfl⟩
      refine ⟨⟨p, hp⟩, ?_⟩
      have hk0 : f.toFun k = 0 := hk
      change f.toFun p = f.toFun (k + p)
      rw [map_add, hk0, zero_add]
  let e : Kperp ≃ₗ[ℚ] V.V := LinearEquiv.ofBijective (f.toFun.comp Kperp.subtype) he_bij
  let sFun : V.V →ₗ[ℚ] U.V := Kperp.subtype.comp e.symm.toLinearMap
  have hfs : f.toFun.comp sFun = LinearMap.id := by
    ext v
    change (f.toFun.comp Kperp.subtype) (e.symm v) = v
    exact e.apply_symm_apply v
  have hsurjR : Function.Surjective f.toRealMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← V.span_toReal, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, rfl⟩ := hsurj v
    exact ⟨U.toReal u, f.comm_toReal u⟩
  have heR_bij : Function.Bijective (f.toRealMap.comp KperpR.subtype) := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have hsub : a.1 - b.1 ∈ KR ⊓ KRorth :=
        ⟨by change f.toRealMap (a.1 - b.1) = 0; rw [map_sub, sub_eq_zero]; exact hab,
         hKperpR_le (KperpR.sub_mem a.2 b.2)⟩
      rw [hKR_disj] at hsub
      exact sub_eq_zero.mp hsub
    · intro v
      obtain ⟨u, rfl⟩ := hsurjR v
      have hu : u ∈ KR ⊔ KperpR := by rw [hKR_sup]; trivial
      rcases Submodule.mem_sup.mp hu with ⟨k, hk, p, hp, rfl⟩
      refine ⟨⟨p, hp⟩, ?_⟩
      have hk0 : f.toRealMap k = 0 := hk
      change f.toRealMap p = f.toRealMap (k + p)
      rw [map_add, hk0, zero_add]
  let eR : KperpR ≃ₗ[ℝ] V.VR := LinearEquiv.ofBijective (f.toRealMap.comp KperpR.subtype) heR_bij
  let sReal : V.VR →ₗ[ℝ] U.VR := KperpR.subtype.comp eR.symm.toLinearMap
  have hfsR : ∀ x, f.toRealMap (sReal x) = x := fun x ↦ eR.apply_symm_apply x
  have hsR_mem : ∀ x, sReal x ∈ KperpR := fun x ↦ (eR.symm x).2
  -- Helper: uniqueness in `KperpR` under `f.toRealMap`
  have huniq : ∀ x y : U.VR, x ∈ KperpR → y ∈ KperpR → f.toRealMap x = f.toRealMap y → x = y := by
    intro x y hx hy hfeq
    exact congrArg Subtype.val (@heR_bij.1 ⟨x, hx⟩ ⟨y, hy⟩ hfeq)
  -- 8. Verify `s` is a genuine `HodgeMorphism V U`
  refine ⟨{
    toFun := sFun
    toRealMap := sReal
    comm_toReal := fun v ↦ by
      apply huniq _ _ (hsR_mem _) (Submodule.subset_span ⟨sFun v, (e.symm v).2, rfl⟩)
      rw [hfsR, f.comm_toReal]
      exact congrArg V.toReal (LinearMap.congr_fun hfs v).symm
    comm_act := fun g x ↦ by
      apply huniq _ _ (hsR_mem _) (hKperpR_act g _ (hsR_mem x))
      rw [hfsR, f.comm_act, hfsR]
    ker_flat := by
      have hkerR : LinearMap.ker sReal = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        have h0 := congrArg f.toRealMap (show sReal x = 0 from hx)
        rw [hfsR, map_zero] at h0
        exact h0
      have hkerQ : LinearMap.ker sFun = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        have h0 := congrArg f.toFun (show sFun v = 0 from hv)
        have hfv := LinearMap.congr_fun hfs v
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hfv
        rw [hfv, map_zero] at h0
        exact h0
      rw [hkerR, hkerQ]
      ext x
      simp only [Submodule.mem_bot]
      constructor
      · rintro rfl; exact Submodule.zero_mem _
      · intro hx
        refine Submodule.span_induction (p := fun y _ ↦ y = 0) ?_ rfl ?_ ?_ hx
        · rintro _ ⟨v, hv, rfl⟩
          simp only [SetLike.mem_coe, Submodule.mem_bot] at hv
          rw [hv, map_zero]
        · intro a b _ _ ha hb; simp [ha, hb]
        · intro c a _ ha; simp [ha]
  }, hfs⟩

/-- **Direct Discharge of `WST.Fermat114WeightOneSplit.HodgeCompatibleSection`**:
    Given a polarized weight-1 support surjection `supportMap : U ↠ V` and a Hodge
    isomorphism `model : T ≃ V`, produces a genuine **Hodge-compatible** section `T → U`
    with `supportMap ∘ sectionMap = model`. -/
theorem discharges_weightOne_hodge_section
    {T U V : RationalHodgeStruct G}
    (P : Polarization U w)
    (supportMap : HodgeMorphism U V)
    (model : HodgeMorphism T V)
    (supportSurjective : Function.Surjective supportMap.toFun) :
    ∃ sectionMap : HodgeMorphism T U,
      supportMap.toFun.comp sectionMap.toFun = model.toFun := by
  obtain ⟨s, hs⟩ := polarized_hodge_section P supportMap supportSurjective
  refine ⟨{
    toFun := s.toFun.comp model.toFun
    toRealMap := s.toRealMap.comp model.toRealMap
    comm_toReal := fun t ↦ by simp [s.comm_toReal, model.comm_toReal]
    comm_act := fun g x ↦ by simp [s.comm_act, model.comm_act]
    ker_flat := by
      have hsR_inj : Function.Injective s.toRealMap := by
        intro x y hxy
        have h0 : x - y ∈ LinearMap.ker s.toRealMap := by
          change s.toRealMap (x - y) = 0; rw [map_sub, hxy, sub_self]
        rw [s.ker_flat] at h0
        have hsQ_inj : Function.Injective s.toFun := by
          intro a b hab
          have := congrArg supportMap.toFun hab
          have ha := LinearMap.congr_fun hs a
          have hb := LinearMap.congr_fun hs b
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at ha hb
          rw [ha, hb] at this; exact this
        have hkQ : LinearMap.ker s.toFun = ⊥ :=
          LinearMap.ker_eq_bot.mpr hsQ_inj
        rw [hkQ] at h0
        have hxy0 : x - y = 0 := by
          refine Submodule.span_induction (p := fun z _ ↦ z = 0) ?_ rfl ?_ ?_ h0
          · rintro _ ⟨v, hv, rfl⟩
            simp only [SetLike.mem_coe, Submodule.mem_bot] at hv
            rw [hv, map_zero]
          · intro a b _ _ ha hb; simp [ha, hb]
          · intro c a _ ha; simp [ha]
        exact sub_eq_zero.mp hxy0
      have hkerR : LinearMap.ker (s.toRealMap.comp model.toRealMap) =
          LinearMap.ker model.toRealMap := by
        ext x
        simp only [LinearMap.mem_ker, LinearMap.comp_apply]
        exact ⟨fun h ↦ hsR_inj (h.trans (map_zero s.toRealMap).symm),
               fun h ↦ by rw [h, map_zero]⟩
      have hkerQ : LinearMap.ker (s.toFun.comp model.toFun) = LinearMap.ker model.toFun := by
        ext t
        simp only [LinearMap.mem_ker, LinearMap.comp_apply]
        constructor
        · intro h
          have h1 := congrArg supportMap.toFun h
          have h2 := LinearMap.congr_fun hs (model.toFun t)
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
          rw [h2, map_zero] at h1
          exact h1
        · intro h; rw [h, map_zero]
      rw [hkerR, hkerQ, model.ker_flat]
  }, ?_⟩
  rw [← LinearMap.comp_assoc, hs, LinearMap.id_comp]

end PolarizedSemisimplicity

section DivisorExtraction

variable {G : Type*} [Group G]

/-- **General Lefschetz-(1,1) Divisor Extraction Theorem:**
    Explicitly separates:
    1. `Γ`: algebraic correspondence `H²(Z, ℚ) → H^{2p}(X, ℚ)` preserving algebraicity,
    2. `lefschetz11`: Lefschetz (1,1) on `Z` (every rational `(1,1)` class is algebraic),
    3. `η`: a rational `(1,1)` Hodge lift with `Γ(η) = α`.
    Conclusion: `α` is algebraic. -/
theorem hodge_divisor_extraction
    (H2_Z H_X : RationalHodgeStruct G)
    (IsAlg_Z : H2_Z.V → Prop)
    (IsAlg_X : H_X.V → Prop)
    (Γ : HodgeMorphism H2_Z H_X)
    (Γ_preserves_alg : ∀ η, IsAlg_Z η → IsAlg_X (Γ.toFun η))
    (lefschetz11 : ∀ η, IsHodgeClass H2_Z η → IsAlg_Z η)
    (α : H_X.V)
    (hLift : ∃ η : H2_Z.V, IsHodgeClass H2_Z η ∧ Γ.toFun η = α) :
    IsAlg_X α := by
  rcases hLift with ⟨η, hHodge, rfl⟩
  exact Γ_preserves_alg η (lefschetz11 η hHodge)

/-- **Polarized Surjective Extraction (Combined Semisimplicity + Lefschetz (1,1)):**
    If `H2_Z` is polarized and `Γ : H2_Z ↠ V_target` surjects onto a target Hodge
    summand `V_target ↪ H_X` via an algebraic correspondence, then EVERY rational
    Hodge class in `V_target` is automatically algebraic — no manual lift search needed. -/
theorem polarized_correspondence_extraction {w : G}
    (H2_Z V_target H_X : RationalHodgeStruct G)
    (P : Polarization H2_Z w)
    (IsAlg_Z : H2_Z.V → Prop)
    (IsAlg_X : H_X.V → Prop)
    (π : HodgeMorphism H2_Z V_target)
    (hπ_surj : Function.Surjective π.toFun)
    (ι : HodgeMorphism V_target H_X)
    (comp_preserves_alg : ∀ η, IsAlg_Z η → IsAlg_X (ι.toFun (π.toFun η)))
    (lefschetz11 : ∀ η, IsHodgeClass H2_Z η → IsAlg_Z η)
    (α : V_target.V) (hα : IsHodgeClass V_target α) :
    IsAlg_X (ι.toFun α) := by
  obtain ⟨s, hs⟩ := polarized_hodge_section P π hπ_surj
  have hη : IsHodgeClass H2_Z (s.toFun α) := s.map_hodge hα
  have halg : IsAlg_Z (s.toFun α) := lefschetz11 (s.toFun α) hη
  have hpush := comp_preserves_alg (s.toFun α) halg
  have hπs : π.toFun (s.toFun α) = α := LinearMap.congr_fun hs α
  rwa [hπs] at hpush

/-- **Weight-One Tensor-Product Divisor Extraction (`Curve × Threefold` & `Threefold × Threefold`):**
    Given two polarized weight-1 Hodge surjections `πS : H1_S ↠ W_S` and `πT : H1_T ↠ W_T`
    (e.g. `H¹(C)` and `J³(Y)` in dimension 4, or `J³(Y₁)` and `J³(Y₂)` in dimension 8),
    canonical polarized sections `sS : W_S → H1_S` and `sT : W_T → H1_T` exist automatically;
    any Künneth tensor-lift `kunneth : (W_S → H1_S) → (W_T → H1_T) → HodgeMorphism V_target H2_ST`
    factoring `ι : V_target ↪ H_X` through an algebraic correspondence `Γ : H²(S × T) → H_X`
    forces every rational Hodge class in `V_target` to be algebraic by Lefschetz `(1,1)` on `S × T`. -/
theorem weight_one_tensor_extraction {wS wT : G}
    (H1_S W_S H1_T W_T H2_ST V_target H_X : RationalHodgeStruct G)
    (PS : Polarization H1_S wS)
    (PT : Polarization H1_T wT)
    (πS : HodgeMorphism H1_S W_S) (hπS : Function.Surjective πS.toFun)
    (πT : HodgeMorphism H1_T W_T) (hπT : Function.Surjective πT.toFun)
    (IsAlg_ST : H2_ST.V → Prop)
    (IsAlg_X : H_X.V → Prop)
    (kunneth :
      { sS : HodgeMorphism W_S H1_S // πS.toFun.comp sS.toFun = LinearMap.id } →
      { sT : HodgeMorphism W_T H1_T // πT.toFun.comp sT.toFun = LinearMap.id } →
      HodgeMorphism V_target H2_ST)
    (Γ : HodgeMorphism H2_ST H_X)
    (ι : HodgeMorphism V_target H_X)
    (hFactor : ∀ sS sT, Γ.toFun.comp (kunneth sS sT).toFun = ι.toFun)
    (Γ_preserves_alg : ∀ η, IsAlg_ST η → IsAlg_X (Γ.toFun η))
    (lefschetz11_ST : ∀ η, IsHodgeClass H2_ST η → IsAlg_ST η)
    (α : V_target.V) (hα : IsHodgeClass V_target α) :
    IsAlg_X (ι.toFun α) := by
  let sS := polarized_hodge_section PS πS hπS
  let sT := polarized_hodge_section PT πT hπT
  let lift := kunneth sS sT
  refine hodge_divisor_extraction H2_ST H_X IsAlg_ST IsAlg_X Γ Γ_preserves_alg
    lefschetz11_ST (ι.toFun α) ⟨lift.toFun α, lift.map_hodge hα, ?_⟩
  exact LinearMap.congr_fun (hFactor sS sT) α

end DivisorExtraction

section UniversalFourfoldConiveau

/-- **Universal All-Degree Fourfold Coniveau-1 Factorization:**
    For EVERY degree `m ≥ 3` and EVERY fourfold Hodge 6-tuple `(a₀, ..., a₅)`
    in `{1, ..., m-1}⁶`, gluing ANY non-cancelling pair `(a₀, a₁)` via
    `c = (2m - (a₀ + a₁) % m) % m` produces:
    * a curve character `(a₀, a₁, c)` of weight `1` or `2`, and
    * a threefold character `(a₂, a₃, a₄, a₅, m - c)` whose Shioda Hodge weight
      is **automatically** `2` or `3` (pure coniveau 1: `H^{2,1} ⊕ H^{1,2}`)
      at EVERY unit `u` coprime to `m`. -/
theorem fourfold_coniveau_one_factorization (m : ℕ) (hm : 3 ≤ m)
    (a0 a1 a2 a3 a4 a5 : ℕ)
    (ha0 : 0 < a0 ∧ a0 < m) (ha1 : 0 < a1 ∧ a1 < m)
    (_ha2 : 0 < a2 ∧ a2 < m) (_ha3 : 0 < a3 ∧ a3 < m)
    (_ha4 : 0 < a4 ∧ a4 < m) (_ha5 : 0 < a5 ∧ a5 < m)
    (hHodge : ∀ u : ℕ, Nat.Coprime u m →
      (u * a0) % m + (u * a1) % m + (u * a2) % m +
      (u * a3) % m + (u * a4) % m + (u * a5) % m = 3 * m)
    (hnc : (a0 + a1) % m ≠ 0) :
    let c := m - (a0 + a1) % m
    (0 < c ∧ c < m) ∧
    (a0 + a1 + c) % m = 0 ∧
    ∀ u : ℕ, Nat.Coprime u m →
      ((u * a0) % m + (u * a1) % m + (u * c) % m = m ∨
       (u * a0) % m + (u * a1) % m + (u * c) % m = 2 * m) ∧
      ((u * a2) % m + (u * a3) % m + (u * a4) % m +
       (u * a5) % m + (u * (m - c)) % m = 2 * m ∨
       (u * a2) % m + (u * a3) % m + (u * a4) % m +
       (u * a5) % m + (u * (m - c)) % m = 3 * m) := by
  intro c
  have hmod_lt : (a0 + a1) % m < m := Nat.mod_lt _ (by omega)
  have hc_bounds : 0 < c ∧ c < m := by omega
  have hsum_c : (a0 + a1 + c) % m = 0 := by
    have hdiv := Nat.div_add_mod (a0 + a1) m
    have hmul : a0 + a1 + c = m * ((a0 + a1) / m + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    rw [hmul, Nat.mul_mod_right]
  refine ⟨hc_bounds, hsum_c, fun u hu ↦ ?_⟩
  have hpos_mod : ∀ x : ℕ, 0 < x → x < m → 0 < (u * x) % m := by
    intro x hx1 hx2
    by_contra h0
    have hz : (u * x) % m = 0 := by omega
    have hdvd : m ∣ u * x := Nat.dvd_of_mod_eq_zero hz
    have hdvd_x : m ∣ x := hu.symm.dvd_of_dvd_mul_left hdvd
    have := Nat.le_of_dvd hx1 hdvd_x
    omega
  have hr0 : 0 < (u * a0) % m ∧ (u * a0) % m < m := ⟨hpos_mod a0 ha0.1 ha0.2, Nat.mod_lt _ (by omega)⟩
  have hr1 : 0 < (u * a1) % m ∧ (u * a1) % m < m := ⟨hpos_mod a1 ha1.1 ha1.2, Nat.mod_lt _ (by omega)⟩
  have hrc : 0 < (u * c) % m ∧ (u * c) % m < m := ⟨hpos_mod c hc_bounds.1 hc_bounds.2, Nat.mod_lt _ (by omega)⟩
  -- `(u*a0)%m + (u*a1)%m + (u*c)%m` is a multiple of `m` strictly between `0` and `3*m`
  have hcurve_dvd : m ∣ (u * a0) % m + (u * a1) % m + (u * c) % m := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 : ((u * a0) % m + (u * a1) % m + (u * c) % m) % m =
        (u * (a0 + a1 + c)) % m := by
      rw [Nat.mul_add, Nat.mul_add]
      simp [Nat.add_mod]
    rw [h1, Nat.mul_mod, hsum_c, mul_zero, Nat.zero_mod]
  rcases hcurve_dvd with ⟨k, hk⟩
  have hk_cases : k = 1 ∨ k = 2 := by
    have hlo : 0 < m * k := by omega
    have hhi : m * k < m * 3 := by omega
    have hk0 : 0 < k := by nlinarith
    have hk3 : k < 3 := by nlinarith
    omega
  have hcurve : (u * a0) % m + (u * a1) % m + (u * c) % m = m ∨
      (u * a0) % m + (u * a1) % m + (u * c) % m = 2 * m := by
    rcases hk_cases with rfl | rfl
    · left; omega
    · right; omega
  -- Complement identity `(u * (m - c)) % m + (u * c) % m = m`
  have hcomp : (u * (m - c)) % m + (u * c) % m = m := by
    have hsum : u * (m - c) + u * c = u * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hc_bounds.2)]
    have hmod0 : ((u * (m - c)) % m + (u * c) % m) % m = 0 := by
      have : ((u * (m - c)) % m + (u * c) % m) % m = (u * (m - c) + u * c) % m := by
        simp [Nat.add_mod]
      rw [this, hsum, Nat.mul_mod_left]
    have hlt2 : (u * (m - c)) % m < m := Nat.mod_lt _ (by omega)
    have hpos2 : 0 < (u * (m - c)) % m := hpos_mod (m - c) (by omega) (by omega)
    rcases Nat.dvd_of_mod_eq_zero hmod0 with ⟨q, hq⟩
    have hq1 : q = 1 := by
      have : 0 < m * q := by omega
      have : m * q < m * 2 := by omega
      nlinarith
    rw [hq, hq1, mul_one]
  have hH := hHodge u hu
  refine ⟨hcurve, ?_⟩
  rcases hcurve with hc1 | hc2
  · right; omega
  · left; omega

end UniversalFourfoldConiveau

end CycleHesse.HodgeDivisorExtraction

#print axioms CycleHesse.HodgeDivisorExtraction.polarized_hodge_section
#print axioms CycleHesse.HodgeDivisorExtraction.discharges_weightOne_hodge_section
#print axioms CycleHesse.HodgeDivisorExtraction.hodge_divisor_extraction
#print axioms CycleHesse.HodgeDivisorExtraction.polarized_correspondence_extraction
#print axioms CycleHesse.HodgeDivisorExtraction.weight_one_tensor_extraction
#print axioms CycleHesse.HodgeDivisorExtraction.fourfold_coniveau_one_factorization
