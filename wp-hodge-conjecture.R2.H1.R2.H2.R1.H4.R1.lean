import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2_H2_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R2.H1.R2.H2.R1.H4.R1 of step
-- wp-hodge-conjecture.R2.H1.R2.H2.R1.H4
-- Eliminates the abstract complex dual functional P via finite-dimensional
-- complex biduality on Cech 2-cocycles, proving closure of pure (k+1,k-1)
-- period cochains under 0, addition, and C-scaling inline. Separates
-- curve (k = 0) holomorphic coboundary exactness (H1) from forward (k+1,k-1)
-- cap-period vanishing implying holomorphic coboundary (H2).

open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff

namespace OMA.R_wp_hodge_conjecture_R2_H1_R2_H2_R1_H4_R1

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

private theorem compact_domain (n : ℕ) : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  apply (show IsCompact (Icc (0 : Param n) 1) from isCompact_Icc).of_isClosed_subset (closed_domain n)
  intro u hu
  refine ⟨hu.1, fun j => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hu.1 i) (Finset.mem_univ j)).trans hu.2

private lemma integrable_simplex {n q : ℕ} {α : AmbientForm (HSpace n) q}
    (d : ContDiff ℝ ∞ α) (s : Simplex q (HSpace n)) :
    IntegrableOn (fun x => α (simplexExtension s x)
      (fun i => fderiv ℝ (simplexExtension s) x (Pi.single i (1 : ℝ))))
      (OMA.S_wp_hodge_conjecture.stdSimplex q) := by
  have dg : ContDiff ℝ ∞ (simplexExtension s) := by
    unfold simplexExtension
    split_ifs with hs
    · exact contDiff_infty.mpr hs.choose_spec.1
    · exact contDiff_const
  have h := back_smooth dg d
  exact ((ContinuousAlternatingMap.apply ℝ (Param q) ℂ
    (fun i => Pi.single i (1 : ℝ))).continuous.comp h.continuous).continuousOn.integrableOn_compact
      (compact_domain q)

private lemma period_add {n q : ℕ} {α β : AmbientForm (HSpace n) q}
    (a : ContDiff ℝ ∞ α) (b : ContDiff ℝ ∞ β) (c : Chain q (HSpace n)) :
    period (α + β) c = period α c + period β c := by
  have eq (s : Simplex q (HSpace n)) :
      simplexPeriod (α + β) s = simplexPeriod α s + simplexPeriod β s := by
    exact integral_add (integrable_simplex a s) (integrable_simplex b s)
  simp only [period, Finsupp.sum, eq, mul_add, Finset.sum_add_distrib]

private lemma period_zero {n q : ℕ} (c : Chain q (HSpace n)) :
    period (0 : AmbientForm (HSpace n) q) c = 0 := by
  simp [period, Finsupp.sum, simplexPeriod]

private lemma period_smul_complex {n q : ℕ} (z : ℂ) (α : AmbientForm (HSpace n) q)
    (c : Chain q (HSpace n)) :
    period (fun x => (ContinuousLinearMap.lsmul ℝ ℂ z).compContinuousAlternatingMap (α x)) c =
      z * period α c := by
  have eq (s : Simplex q (HSpace n)) :
      simplexPeriod (fun x => (ContinuousLinearMap.lsmul ℝ ℂ z).compContinuousAlternatingMap (α x)) s =
        z * simplexPeriod α s := by
    unfold simplexPeriod
    change (∫ t in OMA.S_wp_hodge_conjecture.stdSimplex q,
      z * α (simplexExtension s t) (fun i => fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ)))) = _
    exact integral_const_mul z _
  simp only [period, Finsupp.sum, eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact mul_left_comm _ _ _

private lemma extDeriv_comp_lsmul {n q : ℕ} (z : ℂ) (α : AmbientForm (HSpace n) q)
    (x : HSpace n) (v : Fin (q + 1) → HSpace n) :
    extDeriv (fun y => (ContinuousLinearMap.lsmul ℝ ℂ z).compContinuousAlternatingMap (α y)) x v =
      z * extDeriv α x v := by
  let S : (HSpace n [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ] (HSpace n [⋀^Fin q]→L[ℝ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun f => (ContinuousLinearMap.lsmul ℝ ℂ z).compContinuousAlternatingMap f
        map_add' := fun f g => by ext w; change z * (f w + g w) = z * f w + z * g w; ring
        map_smul' := fun r f => by ext w; change z * (r • f w) = r • (z * f w); rw [Complex.real_smul, Complex.real_smul]; ring }
      ‖z‖
      (fun f => ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun w => by
        change ‖z * f w‖ ≤ ‖z‖ * ‖f‖ * ∏ i, ‖w i‖
        rw [norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (f.le_opNorm w) (norm_nonneg z))
  have hfun : (fun y => (ContinuousLinearMap.lsmul ℝ ℂ z).compContinuousAlternatingMap (α y)) =
      S ∘ α := rfl
  by_cases hd : DifferentiableAt ℝ α x
  · rw [extDeriv, extDeriv, hfun, fderiv_comp x S.differentiableAt hd, S.fderiv]
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (-1 : ℤ) ^ i.val • (z * (fderiv ℝ α x (v i)) (i.removeNth v)) =
      z * ((-1 : ℤ) ^ i.val • (fderiv ℝ α x (v i)) (i.removeNth v))
    simp only [zsmul_eq_mul]
    ring
  · have hnd : ¬ DifferentiableAt ℝ (S ∘ α) x ∨ fderiv ℝ (S ∘ α) x = 0 := by
      by_cases hL : DifferentiableAt ℝ (S ∘ α) x
      · right
        by_cases hz : z = 0
        · subst hz
          have : S ∘ α = 0 := by funext y; ext w; change (0 : ℂ) * α y w = (0 : ℂ); ring
          rw [this, fderiv_zero]
          rfl
        · exfalso
          apply hd
          let Sinv : (HSpace n [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ] (HSpace n [⋀^Fin q]→L[ℝ] ℂ) :=
            LinearMap.mkContinuous
              { toFun := fun f => (ContinuousLinearMap.lsmul ℝ ℂ z⁻¹).compContinuousAlternatingMap f
                map_add' := fun f g => by ext w; change z⁻¹ * (f w + g w) = z⁻¹ * f w + z⁻¹ * g w; ring
                map_smul' := fun r f => by ext w; change z⁻¹ * (r • f w) = r • (z⁻¹ * f w); rw [Complex.real_smul, Complex.real_smul]; ring }
              ‖z⁻¹‖
              (fun f => ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun w => by
                change ‖z⁻¹ * f w‖ ≤ ‖z⁻¹‖ * ‖f‖ * ∏ i, ‖w i‖
                rw [norm_mul, mul_assoc]
                exact mul_le_mul_of_nonneg_left (f.le_opNorm w) (norm_nonneg z⁻¹))
          have hrec : α = Sinv ∘ (S ∘ α) := by
            funext y; ext w
            change α y w = z⁻¹ * (z * α y w)
            rw [inv_mul_cancel_left₀ hz]
          rw [hrec]
          exact Sinv.differentiableAt.comp x hL
      · left; exact hL
    rw [extDeriv, extDeriv, fderiv_zero_of_not_differentiableAt hd]
    rcases hnd with hnd | hz0
    · rw [hfun, fderiv_zero_of_not_differentiableAt hnd]
      simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    · rw [hfun, hz0]
      simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

private lemma finite_complex_bidual_surjective {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (Ψ : Module.Dual ℂ (Module.Dual ℂ W)) :
    ∃ w : W, ∀ φ : Module.Dual ℂ W, φ w = Ψ φ := by
  let ev : W →ₗ[ℂ] Module.Dual ℂ (Module.Dual ℂ W) := Module.Dual.eval ℂ W
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    by_contra hne
    have hnot : w ∉ (⊥ : Submodule ℂ W) := hne
    obtain ⟨φ, hφ_ne, _⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have h0 : φ w = 0 := DFunLike.congr_fun hw φ
    exact hφ_ne h0
  have hsurj : Function.Surjective ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq])).mp hinj
  obtain ⟨w, hw⟩ := hsurj Ψ
  exact ⟨w, fun φ => DFunLike.congr_fun hw φ⟩

/-- Curve (k = 0) Cech 2-cocycle holomorphic coboundary exactness on projector-ball good covers. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (HSpace n)), SmoothProj n 1 X →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)),
    (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    (∀ S : Set (Fin r), S.Nonempty → (X ∩ ⋂ i ∈ S, U i).Nonempty →
      ContractibleSpace (↥(X ∩ ⋂ i ∈ S, U i))) →
    (∀ i, ∃ x ∈ X, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ U i = {y | ∑ a, ‖y a - x a‖ ^ 2 < ρ}) →
    ∀ d : Fin r → Fin r → Fin r → ℂ,
      (∀ i j a b, ∀ x ∈ X ∩ U i ∩ U j ∩ U a ∩ U b,
        d j a b - d i a b + d i j b - d i j a = 0) →
      ∃ f : Fin r → Fin r → HSpace n → ℂ,
        (∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j)) ∧
        (∀ i j (V : Set (HChartSpace 1)) g, HolLiftInto X V g →
          ∀ y ∈ V, projPt (g y) ∈ U i ∩ U j →
            DifferentiableAt ℂ (fun w => f i j (projPt (g w))) y) ∧
        (∀ i j a, ∀ x ∈ X ∩ U i ∩ U j ∩ U a, f j a x - f i a x + f i j x = d i j a)

/-- Forward (k+1,k-1) cap-period vanishing implies holomorphic coboundary for 1 ≤ k. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), 1 ≤ k → SmoothProj n (k+1) X →
  ∀ (r : ℕ) (U : Fin r → Set (HSpace n)) (l : HSpace n → Fin r)
    (t : Chain (2*k+2) (HSpace n)),
  (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
  (∀ S : Set (Fin r), S.Nonempty → (X ∩ ⋂ i ∈ S, U i).Nonempty →
    ContractibleSpace (↥(X ∩ ⋂ i ∈ S, U i))) →
  (∀ i, ∃ x ∈ X, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ U i = {y | ∑ a, ‖y a - x a‖^2 < ρ}) →
  ChainIn X t → IsCycle t → (¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = t) →
  (∀ s, t s ≠ 0 → ∀ x i, s x ∈ U (l (s (_root_.stdSimplex.vertex i)))) →
  ∀ d : Fin r → Fin r → Fin r → ℂ,
  (∀ i j a b, ∀ x ∈ X ∩ U i ∩ U j ∩ U a ∩ U b, d j a b - d i a b + d i j b - d i j a = 0) →
  (∀ (L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℂ) (α : AmbientForm (HSpace n) (2*k)),
    (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
    (∀ m : ℕ, ContDiff ℝ m α) →
    (∀ (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun τ => projPt (g τ)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace (k+1), extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (k+1),
        α (f y) (fun j => D (z • v j)) =
          (z^(k+1) * (star z)^(k-1)) * α (f y) (fun j => D (v j))) →
    (∀ c, ChainIn X c → IsSmoothChain c → IsCycle c → L c = period α c) →
    let fc : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val, by omega⟩ : Fin (2*k+3))),
        _root_.stdSimplex.continuous_map _⟩
    let v := fun s i => l (s (_root_.stdSimplex.vertex i))
    (∑ s ∈ t.support, ((t s : ℂ) * L (Finsupp.single (s.comp fc) 1)) *
      d (v s 0) (v s 1) (v s 2)) = 0) →
  ∃ f : Fin r → Fin r → HSpace n → ℂ,
    (∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j)) ∧
    (∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
      ∀ y ∈ V, projPt (g y) ∈ U i ∩ U j → DifferentiableAt ℂ (fun w => f i j (projPt (g w))) y) ∧
    (∀ i j a, ∀ x ∈ X ∩ U i ∩ U j ∩ U a, f j a x - f i a x + f i j x = d i j a)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H1_R2_H2_R1.H4 := by
  intro hCurve hCap n k X hX r U l t hOpen hCov hContr hBall htX htC htNB htLab P hP
  cases k with
  | zero =>
    refine ⟨0, fun _ _ => rfl, .inl rfl, ?_⟩
    intro d hd
    obtain ⟨f, hfC, hfH, hfCob⟩ := hCurve n X hX r U hOpen hCov hContr hBall d hd
    simpa using hP d f hfC hfH hfCob
  | succ k' =>
    let k := k' + 1
    have hk : 1 ≤ k := Nat.succ_pos k'
    let face : C(BarySimplex (2 * k), BarySimplex (2 * k + 2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (2 * k + 1) => (⟨2 + i.val, by omega⟩ : Fin (2 * k + 3))),
        _root_.stdSimplex.continuous_map _⟩
    let v := fun (s : Simplex (2 * k + 2) (HSpace n)) (i : Fin (2 * k + 3)) =>
      l (s (_root_.stdSimplex.vertex i))
    let Z2 : Submodule ℂ (Fin r → Fin r → Fin r → ℂ) :=
      { carrier := {d | ∀ i j a b, ∀ x ∈ X ∩ U i ∩ U j ∩ U a ∩ U b,
          d j a b - d i a b + d i j b - d i j a = 0}
        zero_mem' := by intro _ _ _ _ _ _; simp
        add_mem' := by
          intro d₁ d₂ h₁ h₂ i j a b x hx
          have e1 := h₁ i j a b x hx
          have e2 := h₂ i j a b x hx
          simp only [Pi.add_apply]
          linear_combination e1 + e2
        smul_mem' := by
          intro z d hd i j a b x hx
          have e := hd i j a b x hx
          simp only [Pi.smul_apply, smul_eq_mul]
          linear_combination z * e }
    let GoodPair (L : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℂ) (α : AmbientForm (HSpace n) (2 * k)) : Prop :=
      (∀ b, ChainIn X b → L (boundary (2 * k) b) = 0) ∧
      (∀ m : ℕ, ContDiff ℝ m α) ∧
      (∀ (V : Set (HChartSpace (k + 1))) g, HolLiftInto X V g → ∀ y ∈ V,
        let f := fun τ => projPt (g τ)
        let D := fderiv ℝ f y
        (∀ w : Fin (2 * k + 1) → HChartSpace (k + 1),
          extDeriv α (f y) (fun j => D (w j)) = 0) ∧
        ∀ z : ℂ, ‖z‖ = 1 → ∀ w : Fin (2 * k) → HChartSpace (k + 1),
          α (f y) (fun j => D (z • w j)) =
            (z ^ (k + 1) * (star z) ^ (k - 1)) * α (f y) (fun j => D (w j))) ∧
      (∀ c, ChainIn X c → IsSmoothChain c → IsCycle c → L c = period α c)
    let evalCap (L : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℂ) : Module.Dual ℂ Z2 :=
      { toFun := fun d => ∑ s ∈ t.support,
          ((t s : ℂ) * L (Finsupp.single (s.comp face) 1)) * d.1 (v s 0) (v s 1) (v s 2)
        map_add' := fun d₁ d₂ => by
          simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun z d => by
          simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring }
    let M : Submodule ℂ (Module.Dual ℂ Z2) :=
      { carrier := {φ | ∃ L α, GoodPair L α ∧ evalCap L = φ}
        zero_mem' := by
          refine ⟨0, 0, ⟨fun _ _ => rfl, fun _ => contDiff_const, ?_, ?_⟩, ?_⟩
          · intro V g _ y _
            refine ⟨fun _ => ?_, fun _ _ _ => ?_⟩
            · simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
            · simp
          · intro c _ _ _
            simp [period_zero]
          · apply LinearMap.ext; intro d; simp [evalCap]
        add_mem' := by
          rintro φ₁ φ₂ ⟨L₁, ω₁, h₁, rfl⟩ ⟨L₂, ω₂, h₂, rfl⟩
          refine ⟨L₁ + L₂, ω₁ + ω₂, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
          · intro b hb
            simp [h₁.1 b hb, h₂.1 b hb]
          · intro m
            exact (h₁.2.1 m).add (h₂.2.1 m)
          · intro V g hg y hy
            obtain ⟨hc₁, hw₁⟩ := h₁.2.2.1 V g hg y hy
            obtain ⟨hc₂, hw₂⟩ := h₂.2.2.1 V g hg y hy
            have d₁ : DifferentiableAt ℝ ω₁ (projPt (g y)) :=
              (contDiff_infty.mpr h₁.2.1).differentiable (by simp) _
            have d₂ : DifferentiableAt ℝ ω₂ (projPt (g y)) :=
              (contDiff_infty.mpr h₂.2.1).differentiable (by simp) _
            refine ⟨fun w => ?_, fun z hz w => ?_⟩
            · rw [extDeriv_add d₁ d₂]
              simp [hc₁ w, hc₂ w]
            · simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, hw₁ z hz w, hw₂ z hz w,
                mul_add]
          · intro c hcX hcS hcC
            have d₁ : ContDiff ℝ ∞ ω₁ := contDiff_infty.mpr h₁.2.1
            have d₂ : ContDiff ℝ ∞ ω₂ := contDiff_infty.mpr h₂.2.1
            simp [h₁.2.2.2 c hcX hcS hcC, h₂.2.2.2 c hcX hcS hcC, period_add d₁ d₂ c]
          · apply LinearMap.ext; intro d
            simp only [evalCap, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
        smul_mem' := by
          rintro z φ ⟨L, α, h, rfl⟩
          let Lz : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℂ :=
            { toFun := fun c => z * L c
              map_add' := fun c₁ c₂ => by rw [map_add, mul_add]
              map_smul' := fun q c => by
                rw [map_smul, Rat.smul_def, Rat.smul_def, RingHom.id_apply]
                ring }
          let αz : AmbientForm (HSpace n) (2 * k) :=
            fun x => (ContinuousLinearMap.lsmul ℝ ℂ z).compContinuousAlternatingMap (α x)
          refine ⟨Lz, αz, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
          · intro b hb
            simp [Lz, h.1 b hb]
          · intro m
            let S : (HSpace n [⋀^Fin (2 * k)]→L[ℝ] ℂ) →L[ℝ] (HSpace n [⋀^Fin (2 * k)]→L[ℝ] ℂ) :=
              LinearMap.mkContinuous
                { toFun := fun f => (ContinuousLinearMap.lsmul ℝ ℂ z).compContinuousAlternatingMap f
                  map_add' := fun f g => by ext w; change z * (f w + g w) = z * f w + z * g w; ring
                  map_smul' := fun r f => by ext w; change z * (r • f w) = r • (z * f w); rw [Complex.real_smul, Complex.real_smul]; ring }
                ‖z‖
                (fun f => ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun w => by
                  change ‖z * f w‖ ≤ ‖z‖ * ‖f‖ * ∏ i, ‖w i‖
                  rw [norm_mul, mul_assoc]
                  exact mul_le_mul_of_nonneg_left (f.le_opNorm w) (norm_nonneg z))
            exact S.contDiff.comp (h.2.1 m)
          · intro V g hg y hy
            obtain ⟨hc, hw⟩ := h.2.2.1 V g hg y hy
            refine ⟨fun w => ?_, fun u hu w => ?_⟩
            · rw [extDeriv_comp_lsmul z α]
              simp [hc w]
            · change z * α (projPt (g y)) _ = _
              rw [hw u hu w]
              change _ = (u ^ (k + 1) * star u ^ (k - 1)) * (z * α (projPt (g y)) _)
              ring
          · intro c hcX hcS hcC
            simp only [Lz, αz, LinearMap.coe_mk, AddHom.coe_mk, h.2.2.2 c hcX hcS hcC,
              period_smul_complex z α c]
          · apply LinearMap.ext; intro d
            simp only [evalCap, Lz, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
              smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring }
    have hmem : P.comp Z2.subtype ∈ M := by
      by_contra hnot
      obtain ⟨Ψ, hΨ_ne, hΨ_ker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
      obtain ⟨d₀, hd₀⟩ := finite_complex_bidual_surjective Ψ
      have hvan : ∀ L α, GoodPair L α → evalCap L d₀ = 0 := by
        intro L α hpair
        have hM_mem : evalCap L ∈ M := ⟨L, α, hpair, rfl⟩
        have hmap : Ψ (evalCap L) ∈ Submodule.map Ψ M := ⟨evalCap L, hM_mem, rfl⟩
        rw [hΨ_ker] at hmap
        rw [hd₀ (evalCap L)]
        exact hmap
      obtain ⟨f, hfC, hfH, hfCob⟩ := hCap n k X hk hX r U l t hOpen hCov hContr hBall
        htX htC htNB htLab d₀.1 d₀.2 (fun L α h1 h2 h3 h4 => hvan L α ⟨h1, h2, h3, h4⟩)
      have hP0 : P d₀.1 = 0 := hP d₀.1 f hfC hfH hfCob
      have hΨ0 : Ψ (P.comp Z2.subtype) = 0 := by
        rw [← hd₀]
        exact hP0
      exact hΨ_ne hΨ0
    obtain ⟨L, α, ⟨hLbd, hαsm, hαpure, hαev⟩, hLeq⟩ := hmem
    refine ⟨L, hLbd, .inr ⟨α, ?_, hαev⟩, ?_⟩
    · refine ⟨hαsm, k + 1, k - 1, by omega, by omega, hαpure⟩
    · intro d hd
      have hval := DFunLike.congr_fun hLeq ⟨d, hd⟩
      exact hval.symm

end OMA.R_wp_hodge_conjecture_R2_H1_R2_H2_R1_H4_R1
