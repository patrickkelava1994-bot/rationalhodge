import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# From pure rational period detection to arbitrary detecting cochains

Credit: @William7743. Statement: @Hennyrick. R2: @matthewalbert-tech.
Parent R2.H3.R2: @William7743. This uses the parent chain lemmas.
The smooth evaluation and simplex arguments adapt my earlier proof:
-- Source: https://github.com/William7743/open-math-agents/blob/dcc287501b45b563c545a2dc9842f6598fe52458/proofs/wp-hodge-conjecture.R1.H3.R2.H4.lean
Simplex coordinates and the two domain lemmas follow @tharunekam,
including the earlier observation by AscentSB cited there.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean#L5029-L5134 (via LTS Wiki)

This is a conditional reduction. The principle of testing restrictions
of rational Hodge classes is classical. See R. P. Thomas, Nodes and the
Hodge conjecture, https://arxiv.org/abs/math/0212216 and P. Brosnan,
H. Fang, Z. Nie and G. Pearlstein, Singularities of admissible normal
functions, section 6, https://arxiv.org/abs/0711.0964. For the duality
inputs compare C. Voisin, Hodge structures and the topology of algebraic
varieties, sections 1.4 and 2.2,
https://cmsa.fas.harvard.edu/media/Voisin_HSTAVharvardrevision.pdf.

H1 asks for finite rank, H2 and H3 for the two pointwise separation
statements in adjacent dimensions. H4 is the outstanding geometric
problem. It tests a single closed (k,k) form with rational periods.
Its witness on a smaller smooth variety need only be an ordinary
smooth cycle. The ambient map is smooth with complex linear tangent
map on that variety. Such ambient extensions can be obtained classically
by extending a smooth map from a closed embedded manifold into a vector
space. No resolution theorem or extension theorem is proved here.

In Lean the rational cochains represented by a single pure form are
shown to form a rational subspace. Finite biduality gives one interpolant
on all diagonal cycles, which must be chosen before the smaller source
is known. Both bidegree and tangent closedness are carried through the
map. We check the simplex integrals with their chosen extensions by
identifying derivatives on the interior, whose complement has measure
zero in the simplex. The input cochain need not itself have pure type.
All four inputs remain hypotheses of this file.
-/

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open OMA.R_wp_hodge_conjecture_R2_H3_R2 Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1

/-- A finite-dimensional system of smooth diagonal representatives.
No pairing or support condition is included. -/
def H1 : Prop :=
  ∀ (n j : ℕ) (X : Set (HSpace n)), SmoothProj n (j+1) X →
    ∀ k : ℕ, k+1 ≤ j → j+1 ≤ 2*k →
    ∃ V : Submodule ℚ (Chain (2*k) (HSpace n)), FiniteDimensional ℚ V ∧
      (∀ v ∈ V, ChainIn X v ∧ IsSmoothChain v ∧ IsCycle v ∧
        ∀ η, OffDiagonalTest X (j+1) k η → period η v = 0) ∧
      ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      (∀ η, OffDiagonalTest X (j+1) k η → period η u = 0) →
        ∃ v ∈ V, ∃ b, ChainIn X b ∧ boundary (2*k) b = u - v

/-- Each nonbounding diagonal cycle is detected by at least one
rational class represented by a pure (k,k) form. -/
def H2 : Prop :=
  ∀ (n j : ℕ) (X : Set (HSpace n)), SmoothProj n (j+1) X →
    ∀ k : ℕ, k+1 ≤ j → j+1 ≤ 2*k →
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
    (∀ η, OffDiagonalTest X (j+1) k η → period η u = 0) →
    (¬ ∃ b, ChainIn X b ∧ boundary (2*k) b = u) →
    ∃ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, ((∀ b, ChainIn X b → L (boundary (2*k) b) = 0) ∧
    ∃ α : AmbientForm (HSpace n) (2*k), (∀ l : ℕ, ContDiff ℝ l α) ∧
    (∀ (V : Set (HChartSpace (j+1))) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace (j+1), extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (j+1),
        α (f y) (fun j => D (z • v j)) =
          (z ^ k * (star z) ^ k) * α (f y) (fun j => D (v j))) ∧
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      (L u : ℂ) = period α u) ∧ L u ≠ 0

/-- On a smooth source of dimension j, each nonzero rational class
represented by a pure (k,k) form detects at least one diagonal cycle. -/
def H3 : Prop :=
  ∀ (n j : ℕ) (X : Set (HSpace n)), SmoothProj n j X →
    ∀ k : ℕ, k+1 ≤ j → j+1 ≤ 2*k →
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, ((∀ b, ChainIn X b → L (boundary (2*k) b) = 0) ∧
    ∃ α : AmbientForm (HSpace n) (2*k), (∀ l : ℕ, ContDiff ℝ l α) ∧
    (∀ (V : Set (HChartSpace j)) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace j, extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace j,
        α (f y) (fun j => D (z • v j)) =
          (z ^ k * (star z) ^ k) * α (f y) (fun j => D (v j))) ∧
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      (L u : ℂ) = period α u) →
    (∃ t : Chain (2*k) (HSpace n), ChainIn X t ∧ IsSmoothChain t ∧ IsCycle t ∧ L t ≠ 0) →
    ∃ u : Chain (2*k) (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      (∀ η, OffDiagonalTest X j k η → period η u = 0) ∧ L u ≠ 0

/-- Geometric detection of one rational pure class. There is no
Hodge-type condition on the witness on the source. The derivative
condition describes complex linearity on lifted tangent vectors. -/
def H4 : Prop :=
  ∀ (n j : ℕ) (X : Set (HSpace n)), SmoothProj n (j+1) X →
    ∀ k : ℕ, k+1 ≤ j → j+1 ≤ 2*k →
    ∀ α : AmbientForm (HSpace n) (2*k), (∀ l : ℕ, ContDiff ℝ l α) →
    (∀ (V : Set (HChartSpace (j+1))) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace (j+1), extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (j+1),
        α (f y) (fun j => D (z • v j)) =
          (z ^ k * (star z) ^ k) * α (f y) (fun j => D (v j))) →
    (∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      ∃ q : ℚ, (q:ℂ) = period α u) →
    (∃ u : Chain (2*k) (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧ period α u ≠ 0) →
    ∃ (A : Set (HSpace n)) (m : ℕ) (Z : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
      A ⊆ X ∧ SmallSupport n j A ∧ SmoothProj m j Z ∧ MapsTo F Z A ∧
      (∀ l : ℕ, ContDiff ℝ l F) ∧
      (∀ (V : Set (HChartSpace j)) g, HolLiftInto Z V g → ∀ y ∈ V,
      ∃ (W : Set (HChartSpace (j+1))), ∃ p u, HolLiftInto X W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace j, ∃ w : HChartSpace (j+1), ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) ∧
      ∃ t : Chain (2*k) (HSpace m), ChainIn Z t ∧ IsSmoothChain t ∧ IsCycle t ∧
        period α (Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => F.comp s) t) ≠ 0

section

variable {q : ℕ}
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

lemma eval_smooth {n : ℕ} {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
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

theorem from_evaluations [FiniteDimensional ℝ E] {r : ℕ∞ω} {a : D → E [⋀^Fin q]→L[ℝ] ℂ}
    (s : ∀ v, ContDiff ℝ r (fun x => a x v)) : ContDiff ℝ r a := by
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
  obtain ⟨G,hG⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have cd : ContDiff ℝ r (fun x => L (a x)) :=
    contDiff_pi.mpr (fun w => s (fun i => b (w i)))
  have eq : a = G.toContinuousLinearMap ∘ (fun x => L (a x)) := by
    funext x
    exact (DFunLike.congr_fun hG (a x)).symm
  rw [eq]
  exact G.toContinuousLinearMap.contDiff.comp cd

theorem back_smooth [FiniteDimensional ℝ E] {f : E → D} (df : ContDiff ℝ ∞ f)
    {a : AmbientForm D q} (h : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (fun x => (a (f x)).compContinuousLinearMap (fderiv ℝ f x)) := by
  apply from_evaluations
  intro v
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := df.fderiv_right (by simp)
  exact eval_smooth (v := fun x i => fderiv ℝ f x (v i)) (h.comp df)
    (fun i => d.clm_apply contDiff_const)


end

section

theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

theorem compact_domain (n : ℕ) : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  apply (show IsCompact (Icc (0 : Param n) 1) from isCompact_Icc).of_isClosed_subset (closed_domain n)
  intro u hu
  refine ⟨hu.1, fun j => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hu.1 i) (Finset.mem_univ j)).trans hu.2


variable {n : ℕ}

lemma convex_domain : Convex ℝ (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae : ∀ᵐ x ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex n), x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩


lemma period_formula {N : ℕ} (η : AmbientForm (HSpace N) n) (s : Simplex n (HSpace N))
    (g : Param n → HSpace N) (hg : ContDiff ℝ ∞ g)
    (he : ∀ t : BarySimplex n, g (fun i => t.val i.succ) = s t) :
    simplexPeriod η s = ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex n,
      η (g x) (fun i => fderiv ℝ g x (Pi.single i (1:ℝ))) := by
  have hs : IsSmoothSimplex s := ⟨g,contDiff_infty.mp hg,he⟩
  have same : EqOn (simplexExtension s) g (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    intro u hu
    let t : BarySimplex n :=
      ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
        (fun i => hu.1 i) i, by
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          exact sub_add_cancel _ _⟩
    have e : (fun i => t.val i.succ) = u := by
      funext i
      exact Fin.cons_succ (α := fun _ : Fin (n+1) => ℝ) (1 - ∑ b, u b) u i
    rw [simplexExtension, dif_pos hs]
    simpa only [e] using (hs.choose_spec.2 t).trans (he t).symm
  apply integral_congr_ae
  filter_upwards [inside_ae (n := n)] with x hx
  have germ : simplexExtension s =ᶠ[𝓝 x] g :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx) fun _ h => same (interior_subset h)
  simp only [germ.eq_of_nhds,germ.fderiv_eq]

end

section
variable {n N q : ℕ} {c : Chain q (HSpace n)}

lemma smooth_push {F : C(HSpace n,HSpace N)} (d : ContDiff ℝ ∞ F)
    (hs : IsSmoothChain c) :
    IsSmoothChain (Finsupp.mapDomain (fun s : Simplex q (HSpace n) => F.comp s) c) := by
  classical
  intro s h
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr h))
  obtain ⟨g,dg,e⟩ := hs u (Finsupp.mem_support_iff.mp hu)
  exact ⟨F ∘ g,contDiff_infty.mp (d.comp (contDiff_infty.mpr dg)),fun t => congrArg F (e t)⟩

theorem simplex_push {F : C(HSpace n,HSpace N)} (d : ContDiff ℝ ∞ F)
    {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s) (a : AmbientForm (HSpace N) q) :
    simplexPeriod a (F.comp s) = simplexPeriod (fun x => (a (F x)).compContinuousLinearMap (fderiv ℝ F x)) s := by
  obtain ⟨g,h,e⟩ := hs
  have dg := contDiff_infty.mpr h
  rw [period_formula a (F.comp s) (F ∘ g) (d.comp dg) (fun t => congrArg F (e t)),
    period_formula _ _ _ dg e]
  apply integral_congr_ae
  filter_upwards with t
  rw [fderiv_comp _ (d.differentiable (by simp) _) (dg.differentiable (by simp) _)]
  rfl

theorem period_push {F : C(HSpace n,HSpace N)} (d : ContDiff ℝ ∞ F)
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

end

section
variable {m n h d k : ℕ} {X : Set (HSpace n)} {Z : Set (HSpace m)}
  {F : C(HSpace m,HSpace n)}

lemma pull_type (df : ContDiff ℝ ∞ F)
    (tangent : (∀ (V : Set (HChartSpace h)) g, HolLiftInto Z V g → ∀ y ∈ V,
      ∃ (W : Set (HChartSpace d)), ∃ p u, HolLiftInto X W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace h, ∃ w : HChartSpace d, ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)))
    {p q : ℕ} {α : AmbientForm (HSpace n) (2*k)}
    (ds : ContDiff ℝ ∞ α) (pure : (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace d, extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
        α (f y) (fun j => D (z • v j)) =
          (z ^ p * (star z) ^ q) * α (f y) (fun j => D (v j)))) :
    (∀ (V : Set (HChartSpace h)) g, HolLiftInto Z V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace h, extDeriv (fun x => (α (F x)).compContinuousLinearMap (fderiv ℝ F x)) (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace h,
        (fun x => (α (F x)).compContinuousLinearMap (fderiv ℝ F x)) (f y) (fun j => D (z • v j)) =
          (z ^ p * (star z) ^ q) * (fun x => (α (F x)).compContinuousLinearMap (fderiv ℝ F x)) (f y) (fun j => D (v j))) := by
  intro V g hg y hy
  obtain ⟨W,l,u,hl,hu,e,all⟩ := tangent V g hg y hy
  obtain ⟨closed,weight⟩ := pure W l hl u hu
  choose w hw using all
  have base (v) : fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y v) =
      fderiv ℝ (fun t => projPt (l t)) u (w v) := by
    simpa only [one_smul] using hw v 1
  constructor
  · intro v
    rw [extDeriv_pullback (ds.differentiable (by simp) _) df.contDiffAt (by simp; decide)]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,base,e]
    exact closed (fun i => w (v i))
  · intro z norm v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,hw,base,e]
    exact weight z norm (fun i => w (v i))

lemma pull_off (df : ContDiff ℝ ∞ F)
    (tangent : (∀ (V : Set (HChartSpace h)) g, HolLiftInto Z V g → ∀ y ∈ V,
      ∃ (W : Set (HChartSpace d)), ∃ p u, HolLiftInto X W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace h, ∃ w : HChartSpace d, ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)))
    {α : AmbientForm (HSpace n) (2*k)} (ht : OffDiagonalTest X d k α) :
    OffDiagonalTest Z h k (fun x => (α (F x)).compContinuousLinearMap (fderiv ℝ F x)) := by
  obtain ⟨c,p,q,total,ne,pure⟩ := ht
  have ds := contDiff_infty.mpr c
  exact ⟨contDiff_infty.mp (back_smooth df ds),p,q,total,ne,pull_type df tangent ds pure⟩

end

section
variable {n q : ℕ}

lemma integrable_simplex {α : AmbientForm (HSpace n) q}
    (d : ContDiff ℝ ∞ α) (s : Simplex q (HSpace n)) :
    IntegrableOn (fun x => α (simplexExtension s x)
      (fun i => fderiv ℝ (simplexExtension s) x (Pi.single i (1:ℝ))))
      (OMA.S_wp_hodge_conjecture.stdSimplex q) := by
  have dg : ContDiff ℝ ∞ (simplexExtension s) := by
    unfold simplexExtension
    split_ifs with hs
    · exact contDiff_infty.mpr hs.choose_spec.1
    · exact contDiff_const
  have h := back_smooth dg d
  exact ((ContinuousAlternatingMap.apply ℝ (Param q) ℂ
    (fun i => Pi.single i (1:ℝ))).continuous.comp h.continuous).continuousOn.integrableOn_compact
      (compact_domain q)

lemma period_add {α β : AmbientForm (HSpace n) q}
    (a : ContDiff ℝ ∞ α) (b : ContDiff ℝ ∞ β) (c : Chain q (HSpace n)) :
    period (α + β) c = period α c + period β c := by
  have eq (s : Simplex q (HSpace n)) :
      simplexPeriod (α + β) s = simplexPeriod α s + simplexPeriod β s := by
    exact integral_add (integrable_simplex a s) (integrable_simplex b s)
  simp only [period,Finsupp.sum,eq,mul_add,Finset.sum_add_distrib]

lemma period_scale (r : ℚ) (α : AmbientForm (HSpace n) q) (c : Chain q (HSpace n)) :
    period ((r:ℝ) • α) c = (r:ℂ) * period α c := by
  have eq (s : Simplex q (HSpace n)) :
      simplexPeriod ((r:ℝ) • α) s = (r:ℂ) * simplexPeriod α s := by
    unfold simplexPeriod
    simp only [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,Complex.real_smul,Complex.ofReal_ratCast]
    exact integral_const_mul _ _
  simp only [period,Finsupp.sum,eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact mul_left_comm _ _ _

lemma period_zero (c : Chain q (HSpace n)) :
    period (0 : AmbientForm (HSpace n) q) c = 0 := by
  simp [period,Finsupp.sum,simplexPeriod]

end

lemma rational_submodule {n d k : ℕ} (X : Set (HSpace n)) :
    ∃ W : Submodule ℚ (Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ),
      ∀ L, L ∈ W ↔ ((∀ b, ChainIn X b → L (boundary (2*k) b) = 0) ∧
    ∃ α : AmbientForm (HSpace n) (2*k), (∀ l : ℕ, ContDiff ℝ l α) ∧
    (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace d, extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
        α (f y) (fun j => D (z • v j)) =
          (z ^ k * (star z) ^ k) * α (f y) (fun j => D (v j))) ∧
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      (L u : ℂ) = period α u) := by
  let B := {L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ | ((∀ b, ChainIn X b → L (boundary (2*k) b) = 0) ∧
    ∃ α : AmbientForm (HSpace n) (2*k), (∀ l : ℕ, ContDiff ℝ l α) ∧
    (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace d, extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
        α (f y) (fun j => D (z • v j)) =
          (z ^ k * (star z) ^ k) * α (f y) (fun j => D (v j))) ∧
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      (L u : ℂ) = period α u)}
  have zero : 0 ∈ B := by
    refine ⟨fun _ _ => rfl,0,fun _ => contDiff_const,?_,?_⟩
    · intro V g hg y hy
      constructor
      · intro v
        have e := extDeriv_smul (0:ℝ) (0 : AmbientForm (HSpace n) (2*k)) (x:=projPt (g y))
        simp only [zero_smul] at e
        rw [e]
        rfl
      · intro z _ v
        simp
    · intro u _ _ _
      simp [period_zero]
  have add : ∀ {L M}, L ∈ B → M ∈ B → L + M ∈ B := by
    rintro L M ⟨cl,α,a,t,r⟩ ⟨cm,β,b,s,q⟩
    refine ⟨fun f hf => by rw [LinearMap.add_apply,cl f hf,cm f hf,zero_add],
      α+β,fun l => (a l).add (b l),?_,?_⟩
    · intro V g hg y hy
      obtain ⟨ct,wt⟩ := t V g hg y hy
      obtain ⟨cs,ws⟩ := s V g hg y hy
      constructor
      · intro v
        rw [extDeriv_add ((a 1).differentiable one_ne_zero _)
          ((b 1).differentiable one_ne_zero _)]
        exact (congrArg₂ (· + ·) (ct v) (cs v)).trans (zero_add _)
      · intro z hz v
        simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply,wt z hz v,ws z hz v,mul_add]
    · intro u hu su zu
      rw [LinearMap.add_apply,Rat.cast_add,r u hu su zu,q u hu su zu,
        period_add (contDiff_infty.mpr a) (contDiff_infty.mpr b)]
  have scale : ∀ (r : ℚ) {L}, L ∈ B → r • L ∈ B := by
    rintro r L ⟨cl,α,a,t,e⟩
    refine ⟨fun f hf => by rw [LinearMap.smul_apply,cl f hf,smul_zero],
      (r:ℝ) • α,fun l => (a l).const_smul (r:ℝ),?_,?_⟩
    · intro V g hg y hy
      obtain ⟨ct,wt⟩ := t V g hg y hy
      constructor
      · intro v
        rw [extDeriv_smul]
        exact (congrArg ((r:ℝ) • ·) (ct v)).trans (smul_zero _)
      · intro z hz v
        simp only [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,wt z hz v,
          Complex.real_smul]
        exact mul_left_comm _ _ _
    · intro u hu su zu
      rw [LinearMap.smul_apply,smul_eq_mul,Rat.cast_mul,e u hu su zu,period_scale]
  exact ⟨{carrier := B,zero_mem' := zero,add_mem' := add,smul_mem' := scale},fun _ => Iff.rfl⟩


/-- Convert pointwise rational separation into one rational functional
agreeing with the given functional on the whole finite space. -/
lemma interpolate {C : Type} [AddCommGroup C] [Module ℚ C]
    (V : Submodule ℚ C) [FiniteDimensional ℚ V]
    (W : Submodule ℚ (C →ₗ[ℚ] ℚ)) (L : C →ₗ[ℚ] ℚ)
    (separate : ∀ x ∈ V, L x ≠ 0 → ∃ M ∈ W, M x ≠ 0) :
    ∃ M ∈ W, ∀ x ∈ V, L x = M x := by
  let R : (C →ₗ[ℚ] ℚ) →ₗ[ℚ] Module.Dual ℚ V :=
    { toFun := fun f => f.comp V.subtype
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  suffices hit : R L ∈ W.map R by
    obtain ⟨M,m,e⟩ := hit
    exact ⟨M,m,fun x hx => (DFunLike.congr_fun e (⟨x,hx⟩ : V)).symm⟩
  by_contra bad
  obtain ⟨f,ne,kill⟩ := Submodule.exists_le_ker_of_notMem bad
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℚ V).surjective f
  obtain ⟨M,m,nz⟩ := separate x x.property ne
  exact nz (kill ⟨M,m,rfl⟩)

/-- One interpolant works on all diagonal cycles. Equality is obtained
on the finite subspace first, then transported by actual bounding chains. -/
lemma agree (finite : H1) (dual : H2)
    {n j k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n (j+1) X)
    (lo : k+1 ≤ j) (hi : j+1 ≤ 2*k)
    (L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ) (closed : ∀ b, ChainIn X b → L (boundary (2*k) b) = 0) :
    ∃ M : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, ((∀ b, ChainIn X b → M (boundary (2*k) b) = 0) ∧
    ∃ α : AmbientForm (HSpace n) (2*k), (∀ l : ℕ, ContDiff ℝ l α) ∧
    (∀ (V : Set (HChartSpace (j+1))) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace (j+1), extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (j+1),
        α (f y) (fun j => D (z • v j)) =
          (z ^ k * (star z) ^ k) * α (f y) (fun j => D (v j))) ∧
    ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
      (M u : ℂ) = period α u) ∧
      ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
        (∀ η, OffDiagonalTest X (j+1) k η → period η u = 0) → L u = M u := by
  obtain ⟨V,fd,inV,rep⟩ := finite n j X hX k lo hi
  let _ : FiniteDimensional ℚ V := fd
  obtain ⟨W,desc⟩ := rational_submodule (d:=j+1) (k:=k) X
  have sep (x) (hx : x ∈ V) (ne : L x ≠ 0) : ∃ M ∈ W, M x ≠ 0 := by
    obtain ⟨inside,smooth,cyc,diag⟩ := inV x hx
    have nb : ¬ ∃ b, ChainIn X b ∧ boundary (2*k) b = x := by
      rintro ⟨b,hb,rfl⟩
      exact ne (closed b hb)
    obtain ⟨M,hM,nz⟩ := dual n j X hX k lo hi x inside smooth cyc diag nb
    exact ⟨M,(desc M).mpr hM,nz⟩
  obtain ⟨M,hM,ag⟩ := interpolate V W L sep
  have p := (desc M).mp hM
  refine ⟨M,p,?_⟩
  intro u hu su zu pu
  obtain ⟨v,hv,b,hb,eb⟩ := rep u hu su zu pu
  have a := closed b hb
  have c := p.1 b hb
  rw [eb,map_sub,sub_eq_zero] at a c
  exact a.trans ((ag v hv).trans c.symm)

/-- The detecting form on X is allowed to see an ordinary cycle on the
source. Pair on that source first, then push the resulting diagonal cycle. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R2_H3_R2.H3 := by
  rintro finite dual reverse detect n j X hX k lo hi L closed ⟨u,hu,su,zu,pu,nz⟩
  obtain ⟨M,⟨closedM,α,sα,tα,rα⟩,ag⟩ := agree finite dual hX lo hi L closed
  have test : period α u ≠ 0 := by
    rw [← rα u hu su zu,← ag u hu su zu pu]
    exact_mod_cast nz
  obtain ⟨A,m,Z,F,sub,size,hZ,maps,sF,tangent,t,ht,st,zt,nt⟩ :=
    detect n j X hX k lo hi α sα tα (fun v hv sv zv => ⟨M v,rα v hv sv zv⟩)
      ⟨u,hu,su,zu,test⟩
  have df := contDiff_infty.mpr sF
  have ds := contDiff_infty.mpr sα
  let T := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) (HSpace m) => F.comp s)
  let N := M.comp T
  have inX {r : ℕ} (v : Chain r (HSpace m)) (hv : ChainIn Z v) :
      ChainIn X (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) v) :=
    chainIn_mono (maps.image_subset.trans sub) (push_in F hv)
  have closedN (b) (hb : ChainIn Z b) : N (boundary (2*k) b) = 0 := by
    change M (Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => F.comp s)
      (boundary (2*k) b)) = 0
    rw [← push_boundary]
    exact closedM _ (inX b hb)
  have valN (v : Chain (2*k) (HSpace m)) (hv : ChainIn Z v)
      (sv : IsSmoothChain v) (zv : IsCycle v) :
      (N v : ℂ) = period (fun x => (α (F x)).compContinuousLinearMap (fderiv ℝ F x)) v :=
    (rα _ (inX v hv) (smooth_push df sv) (push_cycle F zv)).trans (period_push df sv α)
  have ne : N t ≠ 0 := by
    intro e
    apply nt
    rw [period_push df st,← valN t ht st zt,e,Rat.cast_zero]
  obtain ⟨w,hw,sw,zw,pw,nw⟩ := reverse m j Z hZ k lo hi N
    ⟨closedN,_,contDiff_infty.mp (back_smooth df ds),pull_type df tangent ds tα,valN⟩
    ⟨t,ht,st,zt,ne⟩
  have diag : ∀ η, OffDiagonalTest X (j+1) k η → period η (T w) = 0 := by
    intro η hη
    exact (period_push df sw η).trans (pw _ (pull_off df tangent hη))
  refine ⟨A,sub,size,(restriction_criterion (by omega : 0 < 2*k) A L).mpr
    ⟨T w,chainIn_mono maps.image_subset (push_in F hw),push_cycle F zw,?_⟩⟩
  rw [ag (T w) (inX w hw) (smooth_push df sw) (push_cycle F zw) diag]
  exact nw
end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1
end
