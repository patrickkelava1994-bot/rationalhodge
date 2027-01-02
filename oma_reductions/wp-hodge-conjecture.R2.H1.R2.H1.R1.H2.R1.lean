import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2_H1_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R2.H1.R2.H1.R1.H2.R1 of step
-- wp-hodge-conjecture.R2.H1.R2.H1.R1.H2
-- Proves smooth differential-form pullback, (a,b)-bidegree and exterior-derivative
-- preservation, boundary pushforward commutation, and simplex Bochner-integral
-- period pullback inline, separating single-variety Hodge decomposition on X (H1)
-- from smooth ambient extension of regular maps F : Z -> X (H2).
-- Adapts smooth pullback and simplex lemmas from @William7743 (R2.H3.R2.H3.R1)
-- and @tharunekam.

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff

namespace OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H2_R1

private lemma eval_smooth {n : ℕ} {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

private theorem from_evaluations {q : ℕ} {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ E] {r : ℕ∞ω}
    {a : D → E [⋀^Fin q]→L[ℝ] ℂ} (s : ∀ v, ContDiff ℝ r (fun x => a x v)) :
    ContDiff ℝ r a := by
  let I := Fin (Module.finrank ℝ E)
  let b : Module.Basis I ℝ E := Module.finBasis ℝ E
  let L : (E [⋀^Fin q]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin q → I) → ℂ) :=
    LinearMap.pi (fun v => (ContinuousAlternatingMap.apply ℝ E ℂ (fun i => b (v i))).toLinearMap)
  have inj : Function.Injective L := by
    intro u v he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    exact congrFun he w
  obtain ⟨G, hG⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have cd : ContDiff ℝ r (fun x => L (a x)) :=
    contDiff_pi.mpr (fun w => s (fun i => b (w i)))
  have eq : a = G.toContinuousLinearMap ∘ (fun x => L (a x)) := by
    funext x
    exact (DFunLike.congr_fun hG (a x)).symm
  rw [eq]
  exact G.toContinuousLinearMap.contDiff.comp cd

private theorem back_smooth {q : ℕ} {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ E]
    {f : E → D} (df : ContDiff ℝ ∞ f)
    {a : AmbientForm D q} (h : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun x => (a (f x)).compContinuousLinearMap (fderiv ℝ f x)) := by
  apply from_evaluations
  intro v
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := df.fderiv_right (by simp)
  exact eval_smooth (v := fun x i => fderiv ℝ f x (v i)) (h.comp df)
    (fun i => d.clm_apply contDiff_const)

private theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

private lemma convex_domain {n : ℕ} : Convex ℝ (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

private lemma inside_ae {n : ℕ} :
    ∀ᵐ x ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex n),
      x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx, hn⟩

private lemma period_formula {N n : ℕ} (η : AmbientForm (HSpace N) n) (s : Simplex n (HSpace N))
    (g : Param n → HSpace N) (hg : ContDiff ℝ ∞ g)
    (he : ∀ t : BarySimplex n, g (fun i => t.val i.succ) = s t) :
    simplexPeriod η s = ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex n,
      η (g x) (fun i => fderiv ℝ g x (Pi.single i (1 : ℝ))) := by
  have hs : IsSmoothSimplex s := ⟨g, contDiff_infty.mp hg, he⟩
  have same : EqOn (simplexExtension s) g (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    intro u hu
    let t : BarySimplex n :=
      ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
        (fun i => hu.1 i) i, by
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          exact sub_add_cancel _ _⟩
    have e : (fun i => t.val i.succ) = u := by
      funext i
      exact Fin.cons_succ (α := fun _ : Fin (n + 1) => ℝ) (1 - ∑ b, u b) u i
    rw [simplexExtension, dif_pos hs]
    simpa only [e] using (hs.choose_spec.2 t).trans (he t).symm
  apply integral_congr_ae
  filter_upwards [inside_ae (n := n)] with x hx
  have germ : simplexExtension s =ᶠ[𝓝 x] g :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx) fun _ h => same (interior_subset h)
  simp only [germ.eq_of_nhds, germ.fderiv_eq]

private lemma smooth_push {n N q : ℕ} {c : Chain q (HSpace n)}
    {F : C(HSpace n, HSpace N)} (d : ContDiff ℝ ∞ F) (hs : IsSmoothChain c) :
    IsSmoothChain (Finsupp.mapDomain (fun s : Simplex q (HSpace n) => F.comp s) c) := by
  classical
  intro s h
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr h))
  obtain ⟨g, dg, e⟩ := hs u (Finsupp.mem_support_iff.mp hu)
  exact ⟨F ∘ g, contDiff_infty.mp (d.comp (contDiff_infty.mpr dg)), fun t => congrArg F (e t)⟩

private theorem simplex_push {n N q : ℕ} {F : C(HSpace n, HSpace N)} (d : ContDiff ℝ ∞ F)
    {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s) (a : AmbientForm (HSpace N) q) :
    simplexPeriod a (F.comp s) =
      simplexPeriod (fun x => (a (F x)).compContinuousLinearMap (fderiv ℝ F x)) s := by
  obtain ⟨g, h, e⟩ := hs
  have dg := contDiff_infty.mpr h
  rw [period_formula a (F.comp s) (F ∘ g) (d.comp dg) (fun t => congrArg F (e t)),
    period_formula _ _ _ dg e]
  apply integral_congr_ae
  filter_upwards with t
  rw [fderiv_comp _ (d.differentiable (by simp) _) (dg.differentiable (by simp) _)]
  rfl

private theorem period_push {n N q : ℕ} {c : Chain q (HSpace n)}
    {F : C(HSpace n, HSpace N)} (d : ContDiff ℝ ∞ F)
    (hs : IsSmoothChain c) (a : AmbientForm (HSpace N) q) :
    period a (Finsupp.mapDomain (fun s : Simplex q (HSpace n) => F.comp s) c) =
      period (fun x => (a (F x)).compContinuousLinearMap (fderiv ℝ F x)) c := by
  unfold period
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul])]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro s m
  dsimp only
  rw [simplex_push d (hs s (Finsupp.mem_support_iff.mp m))]

private lemma pull_type {m n h d k : ℕ} {X : Set (HSpace n)} {Z : Set (HSpace m)}
    {F : C(HSpace m, HSpace n)} (df : ContDiff ℝ ∞ F)
    (tangent : ∀ (V : Set (HChartSpace h)) g, HolLiftInto Z V g → ∀ y ∈ V,
      ∃ (W : Set (HChartSpace d)), ∃ p u, HolLiftInto X W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace h, ∃ w : HChartSpace d, ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w))
    {p q : ℕ} {α : AmbientForm (HSpace n) (2 * k)}
    (ds : ContDiff ℝ ∞ α)
    (pure : ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2 * k + 1) → HChartSpace d, extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace d,
        α (f y) (fun j => D (z • v j)) =
          (z ^ p * (star z) ^ q) * α (f y) (fun j => D (v j))) :
    ∀ (V : Set (HChartSpace h)) g, HolLiftInto Z V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2 * k + 1) → HChartSpace h,
        extDeriv (fun x => (α (F x)).compContinuousLinearMap (fderiv ℝ F x)) (f y)
          (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace h,
        (fun x => (α (F x)).compContinuousLinearMap (fderiv ℝ F x)) (f y)
          (fun j => D (z • v j)) =
          (z ^ p * (star z) ^ q) *
            (fun x => (α (F x)).compContinuousLinearMap (fderiv ℝ F x)) (f y)
              (fun j => D (v j)) := by
  intro V g hg y hy
  obtain ⟨W, l, u, hl, hu, e, all⟩ := tangent V g hg y hy
  obtain ⟨closed, weight⟩ := pure W l hl u hu
  choose w hw using all
  have base (v) : fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y v) =
      fderiv ℝ (fun t => projPt (l t)) u (w v) := by
    simpa only [one_smul] using hw v 1
  constructor
  · intro v
    rw [extDeriv_pullback (ds.differentiable (by simp) _) df.contDiffAt (by simp; decide)]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, base, e]
    exact closed (fun i => w (v i))
  · intro z norm v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hw, base, e]
    exact weight z norm (fun i => w (v i))

private lemma mapDomain_congr_on_chain {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {q : ℕ} {Z : Set E₁} {F G : C(E₁, E₂)} (hFG : ∀ x ∈ Z, G x = F x)
    {u : Chain q E₁} (hu : ChainIn Z u) :
    Finsupp.mapDomain (fun s : Simplex q E₁ => F.comp s) u =
      Finsupp.mapDomain (fun s : Simplex q E₁ => G.comp s) u := by
  have hexp : u = ∑ s ∈ u.support, u s • Finsupp.single s (1 : ℚ) := by
    have h := (Finsupp.sum_single u).symm
    rw [Finsupp.sum] at h
    conv_lhs => rw [h]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hexp]
  conv_rhs => rw [hexp]
  simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
  refine Finset.sum_congr rfl fun s hs => ?_
  have heq : F.comp s = G.comp s := ContinuousMap.ext fun t =>
    (hFG (s t) (hu s (Finsupp.mem_support_iff.mp hs) t)).symm
  rw [heq]

private lemma chainIn_mapDomain {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {q : ℕ} {Z : Set E₁} {X : Set E₂} {G : C(E₁, E₂)} (hGX : MapsTo G Z X)
    {u : Chain q E₁} (hu : ChainIn Z u) :
    ChainIn X (Finsupp.mapDomain (fun s : Simplex q E₁ => G.comp s) u) := by
  classical
  intro s hs t
  obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact hGX (hu u₀ (Finsupp.mem_support_iff.mp hu₀) t)

private lemma isCycle_mapDomain {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {q : ℕ} {G : C(E₁, E₂)} {u : Chain q E₁} (hu : IsCycle u) :
    IsCycle (Finsupp.mapDomain (fun s : Simplex q E₁ => G.comp s) u) := by
  cases q with
  | zero => trivial
  | succ j =>
    change boundary j (Finsupp.mapDomain (fun s : Simplex (j + 1) E₁ => G.comp s) u) = 0
    have hcomm :
        boundary j (Finsupp.mapDomain (fun s : Simplex (j + 1) E₁ => G.comp s) u) =
          Finsupp.mapDomain (fun s : Simplex j E₁ => G.comp s) (boundary j u) := by
      have hexp : u = ∑ s ∈ u.support, u s • Finsupp.single s (1 : ℚ) := by
        have h := (Finsupp.sum_single u).symm
        rw [Finsupp.sum] at h
        conv_lhs => rw [h]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      conv_lhs => rw [hexp]
      conv_rhs => rw [hexp]
      simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul, Finsupp.mapDomain_single,
        map_sum, map_smul, boundary, Finsupp.linearCombination_single, one_smul]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
    rw [hcomm, hu, Finsupp.mapDomain_zero]

/-- Single-variety Hodge (a,b) decomposition and Weil-signed off-diagonal cochain on X. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, 1 ≤ k → k ≤ d →
    ∀ L : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → L (boundary (2 * k) b) = 0) →
    ∃ (P : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℂ)
      (t : ℕ) (a b : Fin t → ℕ) (eta : Fin t → AmbientForm (HSpace n) (2 * k)),
      (∀ b', ChainIn X b' → P (boundary (2 * k) b') = 0) ∧
      (∀ i, (∀ l : ℕ, ContDiff ℝ l (eta i)) ∧ a i + b i = 2 * k ∧
        ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
          let f := fun τ => projPt (g τ)
          let D := fderiv ℝ f y
          (∀ v : Fin (2 * k + 1) → HChartSpace d,
            extDeriv (eta i) (f y) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace d,
            eta i (f y) (fun j => D (z • v j)) =
              (z ^ (a i) * (star z) ^ (b i)) * eta i (f y) (fun j => D (v j))) ∧
      ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
        (L c : ℂ) = ∑ i, period (eta i) c ∧
        P c = ∑ i, if a i = b i then 0 else (-1 : ℂ) ^ (a i + k) * period (eta i) c

/-- Smooth ambient extension of a regular morphism F : Z -> X preserving holomorphic tangents. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ (m h : ℕ) (Z : Set (HSpace m)), SmoothProj m h Z →
    ∀ F : C(HSpace m, HSpace n), MapsTo F Z X →
    (∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (T : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ),
        (∀ i, (T i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (T i)) ≠ 0 ∧
        ∀ w : Fin (m + 1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun i => MvPolynomial.eval w (T i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (T i)) = F (projPt w)) →
    ∃ G : C(HSpace m, HSpace n),
      MapsTo G Z X ∧ (∀ x ∈ Z, G x = F x) ∧ (∀ l : ℕ, ContDiff ℝ l G) ∧
      ∀ (V : Set (HChartSpace h)) g, HolLiftInto Z V g → ∀ y ∈ V,
        ∃ (W : Set (HChartSpace d)) (p : HChartSpace d → Fin (n + 1) → ℂ) (u : HChartSpace d),
          HolLiftInto X W p ∧ u ∈ W ∧ G (projPt (g y)) = projPt (p u) ∧
          ∀ v : HChartSpace h, ∃ w : HChartSpace d, ∀ z : ℂ,
            fderiv ℝ G (projPt (g y)) (fderiv ℝ (fun τ => projPt (g τ)) y (z • v)) =
              fderiv ℝ (fun τ => projPt (p τ)) u (z • w)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1.H2 := by
  intro hDecomp hExt n d X hX k hk hkd L hL
  obtain ⟨P, t, a, b, η, hPbd, hη, hη_eval⟩ := hDecomp n d X hX k hk hkd L hL
  refine ⟨P, hPbd, ?_⟩
  intro m h Z hZ _ F hFX hReg
  obtain ⟨G, hGX, hGF, hGsm, hGtan⟩ := hExt n d X hX m h Z hZ F hFX hReg
  have dG : ContDiff ℝ ∞ G := contDiff_infty.mpr hGsm
  let form : Fin t → AmbientForm (HSpace m) (2 * k) :=
    fun i x => (η i (G x)).compContinuousLinearMap (fderiv ℝ G x)
  refine ⟨t, a, b, form, ?_, ?_⟩
  · intro i
    have dη : ContDiff ℝ ∞ (η i) := contDiff_infty.mpr (hη i).1
    refine ⟨contDiff_infty.mp (back_smooth dG dη), (hη i).2.1, ?_⟩
    exact pull_type dG hGtan dη (hη i).2.2
  · intro u huZ huSm huC
    let w := Finsupp.mapDomain (fun s : Simplex (2 * k) (HSpace m) => G.comp s) u
    have hw_eq : Finsupp.mapDomain (fun s : Simplex (2 * k) (HSpace m) => F.comp s) u = w :=
      mapDomain_congr_on_chain hGF huZ
    have hwX : ChainIn X w := chainIn_mapDomain hGX huZ
    have hwSm : IsSmoothChain w := smooth_push dG huSm
    have hwC : IsCycle w := isCycle_mapDomain huC
    obtain ⟨hLw, hPw⟩ := hη_eval w hwX hwSm hwC
    rw [hw_eq]
    refine ⟨?_, ?_⟩
    · rw [hLw]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact period_push dG huSm (η i)
    · rw [hPw]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hab : a i = b i
      · simp [hab]
      · simp only [if_neg hab]
        rw [period_push dG huSm (η i)]

end OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H2_R1
