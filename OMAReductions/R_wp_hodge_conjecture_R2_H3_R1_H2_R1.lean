import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Approximate holomorphic charts and finite tests for support lowering

-- Credit: @William7743
-- Statement by @Hennyrick. Parent split in
-- https://github.com/lefttosolve2/open-math-agents/pull/172811

H1 is the remaining Hodge-theoretic problem. For each closed cochain
detecting the given class it asks for a fixed chart count. Any finite
list of distance projections and any positive tolerance may then be
challenged with fresh charts and a fresh detected cycle. No fixed
support, exact gluing, or homology from the input to a test cycle is
required. The new cycles need only be continuous.

H2 concerns relative homology of compact projective pairs. H3 is a
dimension criterion for homogeneous equations. Both are independent
of the Hodge condition. The proof below derives a uniform obstruction
over moving charts using finite jet spaces, the Schwarz estimate with
a prescribed zero, and compactness of normalized equation systems.

The classical jet method goes back to Siegel. See A. Andreotti,
Théorèmes de dépendance algébrique sur les espaces complexes
pseudo-concaves, Bull. Soc. Math. France 91 (1963), 1–38,
https://www.numdam.org/item/10.24033/bsmf.1587.pdf .
-/

noncomputable section
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open Filter Asymptotics Metric Set MvPolynomial MeasureTheory
open scoped Topology BigOperators ENNReal

namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R1

/-- The chart count and dense sequence may depend on the detector.
The maps themselves need not take values in X. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j : ℕ, 3 ≤ k → k + 2 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k → j + 1 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, L c ≠ 0 →
    (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
    ∃ (d : ℕ → HSpace n) (N : ℕ), DenseRange d ∧
    ∀ η : ℝ, 0 < η → ∀ K : Finset (Fin (2*k+1) → ℕ),
      ∃ g : Fin N → (Fin j → ℂ) → (Fin (n+1) → ℂ),
        (∀ i x, ‖x‖ ≤ 1 → ∀ t, AnalyticAt ℂ (fun y => g i y t) x) ∧
        (∀ i x, ‖x‖ ≤ 1 → 1 ≤ ‖g i x‖ ∧ ‖g i x‖ ≤ 2) ∧
        (∀ i x, ‖x‖ = 1 → ∃ (l : Fin N) (y : Fin j → ℂ) (b : ℂ),
          ‖y‖ ≤ 1/2 ∧ ‖b‖ ≤ 2 ∧ dist (g i x) (b • g l y) < η) ∧
        ∃ a : Chain (2*k) (HSpace n), ChainIn X a ∧ IsCycle a ∧ L a ≠ 0 ∧
          let Z := {z | ∃ i x, ‖x‖ ≤ 1 ∧ dist z (projPt (g i x)) < η}
          let E := (⋃ s ∈ a.support, range s) \ Z
          ∀ f ∈ K, volume ((fun z (i : Fin (2*k)) =>
            dist (d (f i.succ)) z - dist (d (f 0)) z) '' E) < ENNReal.ofReal η

/-- A finite family of projections detects escape from a projective
subset. Volume counts the image of the trace without multiplicity. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X T : Set (HSpace n)), ProjAlg n X → T ⊆ X → ProjAlg n T →
    ∀ m : ℕ, 0 < m → ∀ d : ℕ → HSpace n, DenseRange d →
    ∃ P, IsOpen P ∧ T ⊆ P ∧ ∃ ε : ℝ≥0∞, 0 < ε ∧
    ∃ K : Finset (Fin (m+1) → ℕ), ∀ a : Chain m (HSpace n), ChainIn X a → IsCycle a →
      (∀ f ∈ K, volume ((fun z (i : Fin m) =>
        dist (d (f i.succ)) z - dist (d (f 0)) z) ''
        ((⋃ s ∈ a.support, range s) \ P)) < ε) →
      ∃ z : Chain m (HSpace n), ChainIn T z ∧ IsCycle z ∧
        ∃ b : Chain (m+1) (HSpace n), ChainIn X b ∧ boundary m b = a - z

/-- Algebraic closure of the test, in the common-hyperplane language.
Every set of k+2 coordinates satisfies a nonzero homogeneous equation. -/
def H3 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), ProjAlg n X →
    ∀ p : (Fin (k+2) ↪ Fin (n+1)) → MvPolynomial (Fin (k+2)) ℂ,
      (∀ e, p e ≠ 0 ∧ ∃ d, (p e).IsHomogeneous d) →
        SmallSupport n k (X ∩ projPt '' {z : Fin (n+1) → ℂ |
          z ≠ 0 ∧ ∀ e : Fin (k+2) ↪ Fin (n+1), MvPolynomial.eval (z ∘ e) (p e) = 0})

-- Credit: @William7743, adapted from the projective compactness proof in
-- https://github.com/lefttosolve2/open-math-agents/blob/ae2e96786e4636af67cda17f8e67ccd491ea3383/reductions/wp-hodge-conjecture.R1.H3.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L851-L862 (via LTS Wiki)
/-- Evaluation of a homogeneous form is equivariant for scalar multiplication,
also at the zero scalar and in degree zero. -/
lemma eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

section Decay
variable {k r : ℕ} {A I : Type} [Fintype I]

lemma in_span {t : ℕ} (ht : t < r)
    (u : ContinuousMultilinearMap ℂ (fun _ : Fin t => Fin k → ℂ) ℂ) :
    (fun x : Fin k → ℂ => u (fun _ => x)) ∈
      Submodule.span ℂ (Set.range (fun (a : Fin k → Fin r) (x : Fin k → ℂ) => ∏ i, x i ^ (a i).val)) := by
  classical
  let basis (i : Fin k) : Fin k → ℂ := Pi.single i (1 : ℂ)
  have decomp (x : Fin k → ℂ) : x = ∑ i, x i • basis i := by
    ext j
    simp [Finset.sum_apply,basis,Pi.single_apply]
  have total (x : Fin k → ℂ) :
      u (fun _ => x) =
        ∑ f : Fin t → Fin k, (∏ j, x (f j)) * u (fun j => basis (f j)) := by
    calc
      _ = u (fun _ => ∑ i, x i • basis i) := congrArg u (funext fun _ => decomp x)
      _ = _ := by
        rw [u.map_sum (fun _ i => x i • basis i)]
        apply Finset.sum_congr rfl
        intro f _
        exact u.map_smul_univ (fun j => x (f j)) (fun j => basis (f j))
  let part (f : Fin t → Fin k) (x : Fin k → ℂ) :=
    (∏ j, x (f j)) * u (fun j => basis (f j))
  have eq : (fun x : Fin k → ℂ => u (fun _ => x)) = ∑ f, part f := by
    ext x
    rw [Finset.sum_apply]
    exact total x
  rw [eq]
  apply Submodule.sum_mem
  intro f _
  let e : (Fin k → Fin r) := fun i =>
    ⟨(Finset.univ.filter fun j => f j = i).card,
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (by simp)) ht⟩
  have ep : part f = u (fun j => basis (f j)) • (fun x : Fin k → ℂ => ∏ i, x i ^ (e i).val) := by
    ext x
    change (∏ j, x (f j)) * u (fun j => basis (f j)) =
      u (fun j => basis (f j)) * (∏ i, x i ^ (e i).val)
    rw [mul_comm,← Finset.prod_fiberwise' Finset.univ f x]
    simp only [Finset.prod_const,e]
  rw [ep]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self e))

/-- Bounding the finite jet space using monomials, without any
symmetry assumption on the multilinear coefficients. -/
theorem jet (p : FormalMultilinearSeries ℂ (Fin k → ℂ) ℂ) (r : ℕ) :
    ∃ v : (Fin k → Fin r) → ℂ, ∀ x, p.partialSum r x = ∑ a, v a * ∏ i, x i ^ (a i).val := by
  have mem : p.partialSum r ∈ Submodule.span ℂ (Set.range (fun (a : Fin k → Fin r) (x : Fin k → ℂ) => ∏ i, x i ^ (a i).val)) := by
    rw [show p.partialSum r = ∑ t ∈ Finset.range r, (fun x : Fin k → ℂ => p t (fun _ => x)) by
      ext x
      rw [Finset.sum_apply]
      rfl]
    exact Submodule.sum_mem _ fun t ht => in_span (Finset.mem_range.mp ht) (p t)
  obtain ⟨v,ev⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp mem
  refine ⟨v,fun x => ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun ev.symm x

/-- A common zero jet for every member of a finite cover. The
coefficients of the linear combination are independent of the chart. -/
theorem simultaneous [Fintype A]
    (f : A → I → (Fin k → ℂ) → ℂ)
    (hf : ∀ a i, AnalyticAt ℂ (f a i) 0)
    (lt : Fintype.card I * r^k < Fintype.card A) :
    ∃ c : A → ℂ, c ≠ 0 ∧ ∀ i,
      (fun x => ∑ a, c a * f a i x) =O[𝓝 0] fun x => ‖x‖ ^ r := by
  classical
  choose p hp using hf
  choose v hv using fun a i => jet (p a i) r
  let V (a : A) (s : I × (Fin k → Fin r)) := v a s.1 s.2
  have dep : ¬ LinearIndependent ℂ V := by
    intro lin
    have dim := lin.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_prod] at dim
    have e : Fintype.card ((Fin k → Fin r)) = r^k := by
      simp only [Fintype.card_fun,Fintype.card_fin]
    exact lt.not_ge (e ▸ dim)
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨c,killed,b,nz⟩ := dep
  refine ⟨c,fun eq => nz (congrFun eq b),?_⟩
  intro i
  have zero (x) : (∑ a, c a * (p a i).partialSum r x) = 0 := by
    simp_rw [hv, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    rw [← Finset.sum_mul]
    have h : (∑ a, c a * v a i e) = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,V]
        using congrFun killed (i,e)
    rw [h,zero_mul]
  let F (a : A) (x : Fin k → ℂ) := c a * (f a i x - (p a i).partialSum r x)
  have eq : (fun x => ∑ a, c a * f a i x) = ∑ a, F a := by
    ext x
    simp only [Finset.sum_apply,F,mul_sub,Finset.sum_sub_distrib,zero,sub_zero]
  rw [eq]
  refine Asymptotics.IsBigO.sum fun a _ => ?_
  simpa only [zero_add] using ((hp a i).isBigO_sub_partialSum_pow r).const_mul_left (c a)

/-- The one-variable Schwarz estimate with a zero of prescribed order. -/
theorem schwarz {f : ℂ → ℂ} {M : ℝ} (r : ℕ)
    (hd : DifferentiableOn ℂ f (closedBall 0 2))
    (bound : ∀ z ∈ sphere (0:ℂ) 2, ‖f z‖ ≤ M)
    (small : f =O[𝓝 0] fun z => ‖z‖ ^ r) :
    2^r * ‖f 1‖ ≤ M := by
  let g (z : ℂ) := f z / z^r
  have dg : DifferentiableOn ℂ g (closedBall 0 2 \ {0}) := by
    intro z hz
    have nz : z ≠ 0 := hz.2
    exact (hd z hz.1).mono sdiff_subset |>.div
      ((differentiableAt_id.pow r).differentiableWithinAt) (pow_ne_zero r nz)
  have lim : (fun z => g z - g 0) =o[𝓝[≠] (0:ℂ)] fun z => (z - 0)⁻¹ := by
    apply Filter.IsBoundedUnder.isLittleO_sub_self_inv
    obtain ⟨C,hC⟩ := isBigO_iff.mp small
    refine ⟨C + ‖g 0‖,eventually_map.mpr ?_⟩
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z h hz
    have nz : z ≠ (0:ℂ) := hz
    have le : ‖g z‖ ≤ C := by
      unfold g
      rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr nz) r)]
      simpa using h
    exact norm_sub_le_of_le le le_rfl
  have ext := Complex.differentiableOn_update_limUnder_of_isLittleO
    (closedBall_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 2)) dg lim
  have inside : (1:ℂ) ∈ closure (ball (0:ℂ) 2) := by
    rw [closure_ball _ (by norm_num),mem_closedBall_zero_iff]
    norm_num
  let G := Function.update g 0 (limUnder (𝓝[≠] 0) g)
  have rim (z) (hz : z ∈ frontier (ball (0:ℂ) 2)) : ‖G z‖ ≤ M / 2^r := by
    rw [frontier_ball _ (by norm_num)] at hz
    have h : ‖z‖ = 2 := mem_sphere_zero_iff_norm.mp hz
    have nz : z ≠ 0 := norm_pos_iff.mp (h.symm ▸ (by norm_num : (0:ℝ) < 2))
    rw [show G z = g z from Function.update_of_ne nz _ _,show g z = f z / z^r from rfl,
      norm_div,norm_pow,h]
    exact div_le_div_of_nonneg_right (bound z hz) (by positivity)
  have le : ‖G 1‖ ≤ M / 2^r :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (ext.diffContOnCl_ball Subset.rfl) rim inside
  rw [show G 1 = f 1 by simp [G,g], le_div_iff₀ (by positivity),mul_comm] at le
  exact le

theorem shrink {f : (Fin k → ℂ) → ℂ} {M : ℝ} (r : ℕ)
    (hd : DifferentiableOn ℂ f (closedBall 0 1))
    (bound : ∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M)
    (small : f =O[𝓝 0] fun z => ‖z‖ ^ r)
    {x : Fin k → ℂ} (hx : ‖x‖ ≤ 1/2) :
    2^r * ‖f x‖ ≤ M := by
  let p (z : ℂ) := z • x
  have maps : MapsTo p (closedBall (0:ℂ) 2) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [show p z = z • x from rfl,norm_smul]
    exact (mul_le_mul hz hx (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have tp : Tendsto p (𝓝 0) (𝓝 0) := by
    simpa [p] using (show Continuous p by unfold p; fun_prop).tendsto 0
  have sh : (f ∘ p) =O[𝓝 0] fun z => ‖z‖ ^ r := by
    apply (small.comp_tendsto tp).trans
    refine isBigO_iff.mpr ⟨‖x‖^r,Eventually.of_forall fun z => ?_⟩
    simp [p,norm_smul,mul_pow,mul_comm]
  have h := schwarz r (hd.comp (differentiable_id.smul_const x).differentiableOn maps)
    (fun z hz => bound _ (maps (sphere_subset_closedBall hz))) sh
  simpa [p] using h

/-- Jet order d+1 compensates for a factor 2^d on the boundary.
An additive error η gives a uniform bound 2η on all the charts. -/
theorem propagate_le (η : ℝ) (hk : 0 < k) (d : ℕ) (f : I → (Fin k → ℂ) → ℂ)
    (reg : ∀ i x, ‖x‖ ≤ 1 → AnalyticAt ℂ (f i) x)
    (edge : ∀ i x, ‖x‖ = 1 → ∃ l y, ‖y‖ ≤ 1/2 ∧ ‖f i x‖ ≤ 2^d * ‖f l y‖ + η)
    (zero : ∀ i, f i =O[𝓝 0] fun x => ‖x‖ ^ (d+1)) :
    ∀ i x, ‖x‖ ≤ 1 → ‖f i x‖ ≤ 2*η := by
  classical
  intro i x hx
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let _ : Nonempty I := ⟨i⟩
  let S := closedBall (0 : Fin k → ℂ) 1
  have dh (l : I) : DifferentiableOn ℂ (f l) S :=
    fun y hy => (reg l y (mem_closedBall_zero_iff.mp hy)).differentiableAt.differentiableWithinAt
  have peak (l : I) : ∃ z ∈ S, IsMaxOn (fun y => ‖f l y‖) S z :=
    (isCompact_closedBall _ _).exists_isMaxOn ⟨0,mem_closedBall_self zero_le_one⟩
      (dh l).continuousOn.norm
  choose w hw maxw using peak
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_max_image (fun l => ‖f l (w l)‖)
    Finset.univ_nonempty
  let M := ‖f a (w a)‖
  have ub (l : I) (y) (hy : y ∈ S) : ‖f l y‖ ≤ M :=
    (maxw l hy).trans (ha l (Finset.mem_univ l))
  have rim (z) (hz : z ∈ frontier (ball (0 : Fin k → ℂ) 1)) : ‖f a z‖ ≤ M/2 + η := by
    rw [frontier_ball _ one_ne_zero] at hz
    obtain ⟨l,y,hy,h⟩ := edge a z (mem_sphere_zero_iff_norm.mp hz)
    have s := shrink (d+1) (dh l) (ub l) (zero l) hy
    rw [pow_succ] at s
    exact h.trans (by linarith)
  have small : M ≤ M/2 + η := Complex.norm_le_of_forall_mem_frontier_norm_le
    isBounded_ball ((dh a).diffContOnCl_ball Subset.rfl) rim (z:=w a)
    (by rw [closure_ball _ one_ne_zero]; exact hw a)
  have h := ub i x (mem_closedBall_zero_iff.mpr hx)
  linarith

end Decay

section Equations
variable {k n : ℕ} {A I : Type} [Fintype I]

lemma capacity (I : Type) [Fintype I] (k : ℕ) :
    ∃ q : ℕ, Fintype.card I * ((k+1)*q+1)^k < Fintype.card (Fin (k+1) → Fin (q+1)) := by
  let q := Fintype.card I * (k+1)^k
  refine ⟨q,?_⟩
  simp only [Fintype.card_fun,Fintype.card_fin]
  calc
    _ ≤ Fintype.card I * ((k+1)*(q+1))^k := by
      gcongr
      rw [Nat.mul_succ]
      omega
    _ = q * (q+1)^k := by rw [mul_pow,← mul_assoc]
    _ < (q+1)^(k+1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self q) (by positivity)

/-- Homogenize the grid in k+1 affine coordinates, keeping the degree
independent of the particular monomial. -/
theorem grid (k q : ℕ) :
    ∃ term : (Fin (k+1) → Fin (q+1)) → MvPolynomial (Fin (k+2)) ℂ,
      (∀ a, (term a).IsHomogeneous ((k+1)*q)) ∧
      ∀ c : (Fin (k+1) → Fin (q+1)) → ℂ, c ≠ 0 → (∑ a, C (c a) * term a) ≠ 0 := by
  classical
  let term (a : Fin (k+1) → Fin (q+1)) : MvPolynomial (Fin (k+2)) ℂ :=
    ∏ j : Fin (k+1), X j.succ ^ (a j).val * X 0 ^ (q - (a j).val)
  refine ⟨term,?_,?_⟩
  · intro a
    let g (j : Fin (k+1)) : MvPolynomial (Fin (k+2)) ℂ :=
      X j.succ ^ (a j).val * X 0 ^ (q - (a j).val)
    have h (j : Fin (k+1)) : (g j).IsHomogeneous q := by
      have h1 := (isHomogeneous_X ℂ j.succ).pow (a j).val
      have h2 := (isHomogeneous_X ℂ (0 : Fin (k+2))).pow (q - (a j).val)
      simpa only [one_mul,Nat.add_sub_of_le (Nat.le_of_lt_succ (a j).isLt),g] using h1.mul h2
    simpa only [term,g,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      IsHomogeneous.prod Finset.univ g (fun _ => q) (fun j _ => h j)
  intro c hc
  let idx (a : Fin (k+1) → Fin (q+1)) : Fin (k+1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun j => (a j).val
  have inj : Function.Injective idx := by
    intro a b eq
    have e := Finsupp.equivFunOnFinite.symm.injective eq
    exact funext fun j => Fin.ext (congrFun e j)
  let p : MvPolynomial (Fin (k+1)) ℂ := ∑ a, monomial (idx a) (c a)
  intro vanish
  have pe : p = 0 := by
    apply MvPolynomial.funext
    intro x
    have e := congrArg (eval (Fin.cons (1:ℂ) x)) vanish
    simpa [term,p,eval_monomial,Finsupp.prod_fintype,idx,
      show ∀ t : Fin (k+1), x t ^ (0:ℕ) = 1 from fun _ => pow_zero _] using e
  apply hc
  ext a
  have e := congrArg (coeff (idx a)) pe
  simpa [p,coeff_sum,coeff_monomial,inj.eq_iff] using e

lemma analytic_eval {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (p : MvPolynomial A ℂ) (u : D → A → ℂ)
    (x : D) (h : ∀ i, AnalyticAt ℂ (fun y => u y i) x) :
    AnalyticAt ℂ (fun y => eval (u y) p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (analyticAt_const (v := c) (x := x) (𝕜 := ℂ))
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.fun_mul (h i)

variable [Fintype A]

lemma continuous_grid (term : A → MvPolynomial (Fin (k+2)) ℂ)
    (e : Fin (k+2) ↪ Fin (n+1)) :
    Continuous (fun t : (A → ℂ) × (Fin (n+1) → ℂ) =>
      eval (t.2 ∘ e) (∑ a, C (t.1 a) * term a)) := by
  simp only [map_sum,map_mul,eval_C]
  apply continuous_finsetSum
  intro a _
  exact ((continuous_apply a).comp continuous_fst).mul
    ((term a).continuous_eval.comp (continuous_pi fun i =>
      (continuous_apply (e i)).comp continuous_snd))

/-- A normalized equation which is uniformly small on every chart.
The choice of the positive tolerance precedes all choices of maps. -/
theorem small_value (hk : 0 < k) (d : ℕ)
    (term : A → MvPolynomial (Fin (k+2)) ℂ)
    (homogeneous : ∀ a, (term a).IsHomogeneous d)
    (hq : Fintype.card I * (d+1)^k < Fintype.card A)
    (e : Fin (k+2) ↪ Fin (n+1)) {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : I → (Fin k → ℂ) → (Fin (n+1) → ℂ),
      (∀ i x, ‖x‖ ≤ 1 → ∀ t, AnalyticAt ℂ (fun y => g i y t) x) →
      (∀ i x, ‖x‖ ≤ 1 → 1 ≤ ‖g i x‖ ∧ ‖g i x‖ ≤ 2) →
      (∀ i x, ‖x‖ = 1 → ∃ (l : I) (y : Fin k → ℂ) (b : ℂ),
        ‖y‖ ≤ 1/2 ∧ ‖b‖ ≤ 2 ∧ dist (g i x) (b • g l y) < δ) →
      ∃ c : A → ℂ, ‖c‖ = 1 ∧
        ∀ i x, ‖x‖ ≤ 1 → ‖eval (g i x ∘ e) (∑ a, C (c a) * term a)‖ ≤ ε := by
  let B := closedBall (0 : A → ℂ) 1 ×ˢ closedBall (0 : Fin (n+1) → ℂ) 4
  have compact : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨δ,dp,near⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous (continuous_grid term e).continuousOn) (ε/2) (half_pos ep)
  refine ⟨δ,dp,?_⟩
  intro g reg thick edge
  let encode (c : A → ℂ) := ∑ a, C (c a) * term a
  let f (a : A) (i : I) (x : Fin k → ℂ) :=
    eval (g i x ∘ e) (term a)
  have fan (a : A) (i) (x) (hx : ‖x‖ ≤ 1) :
      AnalyticAt ℂ (f a i) x := by
    exact analytic_eval (term a) (fun y => g i y ∘ e) x (fun j => reg i x hx (e j))
  obtain ⟨v,nz,van⟩ := simultaneous f (fun a i => fan a i 0 (by simp)) hq
  let z : ℂ := (‖v‖ : ℂ)⁻¹
  let c : A → ℂ := z • v
  have normc : ‖c‖ = 1 := by
    rw [show c = z • v from rfl,norm_smul,show z = (‖v‖ : ℂ)⁻¹ from rfl,
      norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
  let P := encode c
  have hom : P.IsHomogeneous d := by
    apply IsHomogeneous.sum
    intro a _
    simpa only [zero_add] using (isHomogeneous_C _ (c a)).mul (homogeneous a)
  let u (i : I) (x : Fin k → ℂ) := eval (g i x ∘ e) P
  have ue (i) : u i = fun x => ∑ a, c a * f a i x := by
    funext x
    simp only [u,P,encode,map_sum,map_mul,eval_C,f]
  refine ⟨c,normc,?_⟩
  rw [show ε = 2*(ε/2) by ring]
  apply propagate_le (ε/2) hk d u
  · intro i x hx
    rw [ue i]
    exact Finset.analyticAt_fun_sum _ fun a _ =>
      analyticAt_const.fun_mul (fan a i x hx)
  · intro i x hx
    obtain ⟨l,y,b,hy,hb,eq⟩ := edge i x hx
    refine ⟨l,y,hy,?_⟩
    have mc : c ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr normc.le
    have left : g i x ∈ closedBall 0 4 := mem_closedBall_zero_iff.mpr
      ((thick i x hx.le).2.trans (by norm_num))
    have right : b • g l y ∈ closedBall 0 4 := by
      rw [mem_closedBall_zero_iff,norm_smul]
      exact (mul_le_mul hb (thick l y (by linarith)).2 (norm_nonneg _) (by norm_num)).trans
        (by norm_num)
    have close := near (c,g i x) ⟨mc,left⟩ (c,b • g l y) ⟨mc,right⟩
      (by rw [Prod.dist_eq]; exact max_lt (by simpa using dp) eq)
    change dist (u i x) (eval ((b • g l y) ∘ e) P) < ε/2 at close
    rw [show (b • g l y) ∘ e = b • (g l y ∘ e) from rfl,eval_smul hom] at close
    rw [dist_eq_norm] at close
    have diff := (abs_norm_sub_norm_le _ _).trans_lt close
    rw [norm_mul,norm_pow] at diff
    have cmp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg b) hb d)
      (norm_nonneg (u l y))
    change |‖u i x‖ - ‖b‖^d * ‖u l y‖| < _ at diff
    linarith [(abs_lt.mp diff).2]
  · intro i
    rw [ue i]
    simpa only [c,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum] using
      (van i).const_mul_left z

end Equations
section Compression
variable {A : Type}

lemma robust_aux {C Z H : Type} [MetricSpace C] [TopologicalSpace Z] [MetricSpace H]
    {S : Set Z} (sz : IsCompact S) (F : Z → H) (cf : ContinuousOn F S)
    (G : A → C → Z → ℝ) (cg : ∀ e, Continuous (fun t : C × Z => G e t.1 t.2))
    {D : Set H} (cd : IsCompact D)
    (p : C) (inc : ∀ z ∈ S, ∀ x ∈ D, dist x (F z) ≤ 0 → (∀ e, G e p z ≤ 0) → False) :
    ∃ U ∈ 𝓝 p, ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ U, ∀ z ∈ S, ∀ x ∈ D,
      dist x (F z) ≤ δ → (∀ e, G e w z ≤ δ) → False := by
  let _ : CompactSpace ↥S := isCompact_iff_compactSpace.mp sz
  let R : Set (↥S × H) := univ ×ˢ D
  have cr : IsCompact R := isCompact_univ.prod cd
  let a (t : (C × ℝ) × (↥S × H)) := dist t.2.2 (F t.2.1.val)
  have ca : Continuous a := (continuous_snd.comp continuous_snd).dist
    ((continuousOn_iff_continuous_domRestrict.mp cf).comp (continuous_fst.comp continuous_snd))
  let b (e : A) (t : (C × ℝ) × (↥S × H)) := G e t.1.1 t.2.1.val
  have cb (e) : Continuous (b e) := (cg e).comp
    ((continuous_fst.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  let L : Set ((C × ℝ) × (↥S × H)) := {t | a t ≤ t.1.2} ∩ ⋂ e, {t | b e t ≤ t.1.2}
  have cl : IsClosed L := (isClosed_le ca (continuous_snd.comp continuous_fst)).inter
    (isClosed_iInter fun e => isClosed_le (cb e) (continuous_snd.comp continuous_fst))
  have avoid : {(p,(0:ℝ))} ×ˢ R ⊆ Lᶜ := by
    rintro ⟨t,z,x⟩ ⟨ht,_,hx⟩ ⟨hd,hv⟩
    change t = (p,0) at ht
    subst t
    have H := mem_iInter.mp hv
    exact inc z.val z.property x hx hd H
  obtain ⟨U,V,ou,_,base,r,good⟩ :=
    generalized_tube_lemma isCompact_singleton cr cl.isOpen_compl avoid
  obtain ⟨a',ap,aa⟩ := Metric.isOpen_iff.mp ou (p,0) (base rfl)
  refine ⟨ball p a',ball_mem_nhds _ ap,a'/2,half_pos ap,?_⟩
  intro w hw z hz x hx d f
  have hu : (w,a'/2) ∈ U := by
    apply aa
    rw [mem_ball,Prod.dist_eq]
    exact max_lt hw (by simpa [Real.dist_eq,abs_of_pos ap] using half_lt_self ap)
  have ok : ((w,a'/2),((⟨z,hz⟩ : ↥S),x)) ∈ Lᶜ := good ⟨hu,r ⟨mem_univ _,hx⟩⟩
  exact ok ⟨d,mem_iInter.mpr f⟩

/-- Finitely many simultaneous challenges suffice on a compact set. -/
lemma compact_collect {C B : Type} [TopologicalSpace C] {S : Set C} (cs : IsCompact S)
    (P : C → ℝ → Finset B → Prop)
    (mono : ∀ c x y K J, x ≤ y → K ⊆ J → P c y K → P c x J)
    (loc : ∀ c ∈ S, ∃ U ∈ 𝓝 c, ∃ δ, 0 < δ ∧ ∃ K, ∀ w ∈ U, P w δ K) :
    ∃ δ, 0 < δ ∧ ∃ K, ∀ w ∈ S, P w δ K := by
  classical
  apply cs.induction_on (p := fun T => ∃ δ, 0 < δ ∧ ∃ K, ∀ w ∈ T, P w δ K)
  · exact ⟨1,one_pos,∅,fun _ h => h.elim⟩
  · rintro _ _ sub ⟨δ,dp,K,ok⟩
    exact ⟨δ,dp,K,fun w h => ok w (sub h)⟩
  · rintro _ _ ⟨x,xp,K,a⟩ ⟨y,yp,J,b⟩
    refine ⟨min x y,lt_min xp yp,K ∪ J,?_⟩
    rintro w (h|h)
    · exact mono _ _ _ _ _ (min_le_left _ _) Finset.subset_union_left (a w h)
    · exact mono _ _ _ _ _ (min_le_right _ _) Finset.subset_union_right (b w h)
  · intro c hc
    obtain ⟨U,hU,h⟩ := loc c hc
    exact ⟨U,nhdsWithin_le_nhds hU,h⟩

end Compression

section Separation

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/492ab6121f0e67154c468105d5533e6857ba7b45/reductions/wp-hodge-conjecture.R2.H1.R1.H2.R1.lean
-- Basic identities used in the rational submodule argument.
lemma add_cycles {n r : ℕ} {a b : Chain r (HSpace n)} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a+b) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r b = 0 at hb
    change boundary r (a+b) = 0
    rw [map_add, ha, hb, add_zero]

lemma scale_cycle {n r : ℕ} {a : Chain r (HSpace n)} (q : ℚ) (ha : IsCycle a) :
    IsCycle (q • a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r (q • a) = 0
    rw [map_smul, ha, smul_zero]

lemma scale_in {n r : ℕ} {X : Set (HSpace n)} {a : Chain r (HSpace n)}
    (q : ℚ) (ha : ChainIn X a) : ChainIn X (q • a) := by
  intro s hs
  apply ha
  intro h
  exact hs (by rw [Finsupp.smul_apply, h, smul_zero])

/-- Products, coordinate by coordinate, give a common system of
equations for a sum. This permits separation without assuming any
additivity theorem about SmallSupport. -/
theorem separate {n m k : ℕ} (X : Set (HSpace n)) (hX : ProjAlg n X)
    (c : Chain m (HSpace n)) (algebra : H3)
    (bad : ¬ ∃ Y ⊆ X, SmallSupport n k Y ∧ ∃ a : Chain m (HSpace n),
      ChainIn Y a ∧ IsCycle a ∧ ∃ b, ChainIn X b ∧ boundary m b = c-a) :
    ∃ L : Chain m (HSpace n) →ₗ[ℚ] ℚ, L c ≠ 0 ∧
      (∀ b, ChainIn X b → L (boundary m b) = 0) ∧
      ∀ p : (Fin (k+2) ↪ Fin (n+1)) → MvPolynomial (Fin (k+2)) ℂ,
        (∀ e, p e ≠ 0 ∧ ∃ d, (p e).IsHomogeneous d) →
        ∀ a, ChainIn (X ∩ projPt '' {z : Fin (n+1) → ℂ | z ≠ 0 ∧
          ∀ e : Fin (k+2) ↪ Fin (n+1), eval (z ∘ e) (p e) = 0}) a → IsCycle a → L a = 0 := by
  let good (Y : Set (HSpace n)) :=
    ∃ p : (Fin (k+2) ↪ Fin (n+1)) → MvPolynomial (Fin (k+2)) ℂ,
      (∀ e, p e ≠ 0 ∧ ∃ d, (p e).IsHomogeneous d) ∧
      Y ⊆ projPt '' {z : Fin (n+1) → ℂ | z ≠ 0 ∧
        ∀ e : Fin (k+2) ↪ Fin (n+1), eval (z ∘ e) (p e) = 0}
  have emp : good ∅ :=
    ⟨fun _ => 1,fun _ => ⟨one_ne_zero,0,isHomogeneous_one _ _⟩,empty_subset _⟩
  have join {A B : Set (HSpace n)} (a : good A) (b : good B) : good (A ∪ B) := by
    obtain ⟨p,hp,ap⟩ := a
    obtain ⟨q,hq,bq⟩ := b
    refine ⟨fun e => p e * q e,?_,?_⟩
    · intro e
      obtain ⟨m,hm⟩ := (hp e).2
      obtain ⟨d,hd⟩ := (hq e).2
      exact ⟨mul_ne_zero (hp e).1 (hq e).1,_,hm.mul hd⟩
    rintro y (hy|hy)
    · obtain ⟨z,⟨nz,hz⟩,eq⟩ := ap hy
      exact ⟨z,⟨nz,fun e => by rw [map_mul,hz e,zero_mul]⟩,eq⟩
    obtain ⟨z,⟨nz,hz⟩,eq⟩ := bq hy
    exact ⟨z,⟨nz,fun e => by rw [map_mul,hz e,mul_zero]⟩,eq⟩
  let W : Submodule ℚ (Chain m (HSpace n)) :=
    { carrier := {v | ∃ A : Set (HSpace n), A ⊆ X ∧ good A ∧
          ∃ a : Chain m (HSpace n), ChainIn A a ∧ IsCycle a ∧
            ∃ b : Chain (m+1) (HSpace n), ChainIn X b ∧ boundary m b = v-a}
      zero_mem' := ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',
        0,chainIn_zero' _,by rw [map_zero,sub_zero]⟩
      add_mem' := by
        rintro v w ⟨A,hA,sA,a,ha,za,b,hb,eb⟩ ⟨B,hB,sB,u,hu,zu,f,hf,ef⟩
        refine ⟨A ∪ B,Set.union_subset hA hB,join sA sB,a+u,?_,
          add_cycles za zu,b+f,chainIn_add hb hf,?_⟩
        · exact chainIn_add (chainIn_mono Set.subset_union_left ha)
            (chainIn_mono Set.subset_union_right hu)
        · rw [map_add, eb, ef]
          abel
      smul_mem' := by
        rintro q v ⟨A,hA,sA,a,ha,za,b,hb,eb⟩
        refine ⟨A,hA,sA,q • a,scale_in q ha,scale_cycle q za,q • b,scale_in q hb,?_⟩
        rw [map_smul, eb, smul_sub] }
  have mem : c ∉ W := by
    rintro ⟨A,hA,⟨p,hp,sub⟩,a,ha,za,b,hb,eb⟩
    exact bad ⟨_,inter_subset_left,algebra n k X hX p hp,a,
      chainIn_mono (subset_inter hA sub) ha,za,b,hb,eb⟩
  obtain ⟨L,nz,hL⟩ := Submodule.exists_le_ker_of_notMem mem
  refine ⟨L,nz,fun b hb =>
    hL ⟨∅,empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',b,hb,(sub_zero _).symm⟩,?_⟩
  intro p hp a ha za
  exact hL ⟨_,inter_subset_left,⟨p,hp,inter_subset_right⟩,a,ha,za,
    0,chainIn_zero' _,by rw [map_zero,sub_self]⟩

end Separation

section UniformGap
variable {n m k : ℕ} {X : Set (HSpace n)} {A : Type} [Fintype A]

/-- For a fixed grid size the same projections and tolerance work for
every normalized equation system. The systems need not vary continuously. -/
theorem polynomial_gap (topology : H2) (algebra : H3) (hX : ProjAlg n X) (hm : 0 < m)
    (d : ℕ → HSpace n) (hd : DenseRange d)
    (D : ℕ) (term : A → MvPolynomial (Fin (k+2)) ℂ)
    (homogeneous : ∀ a, (term a).IsHomogeneous D)
    (indep : ∀ c : A → ℂ, c ≠ 0 → (∑ a, C (c a) * term a) ≠ 0)
    (L : Chain m (HSpace n) →ₗ[ℚ] ℚ)
    (closed : ∀ b, ChainIn X b → L (boundary m b) = 0)
    (van : ∀ p : (Fin (k+2) ↪ Fin (n+1)) → MvPolynomial (Fin (k+2)) ℂ,
        (∀ e, p e ≠ 0 ∧ ∃ d, (p e).IsHomogeneous d) →
        ∀ a, ChainIn (X ∩ projPt '' {z : Fin (n+1) → ℂ | z ≠ 0 ∧
          ∀ e : Fin (k+2) ↪ Fin (n+1), eval (z ∘ e) (p e) = 0}) a → IsCycle a → L a = 0) :
    let B := (Fin (k+2) ↪ Fin (n+1)) → A → ℂ
    let W (p : B) (δ : ℝ) := {x | ∃ z : Fin (n+1) → ℂ,
      1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ dist x (projPt z) ≤ δ ∧
      ∀ e : Fin (k+2) ↪ Fin (n+1), ‖eval (z ∘ e) (∑ a, C (p e a) * term a)‖ ≤ δ}
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : Finset (Fin (m+1) → ℕ), ∀ p : B, (∀ e, ‖p e‖ = 1) →
      ∀ a : Chain m (HSpace n), ChainIn X a → IsCycle a →
      (∀ f ∈ K, volume ((fun z (i : Fin m) => dist (d (f i.succ)) z - dist (d (f 0)) z) ''
        ((⋃ s ∈ a.support, range s) \ W p δ)) < ENNReal.ofReal δ) → L a = 0 := by
  intro B W
  let S : Set B := {p | ∀ e, ‖p e‖ = 1}
  have cs : IsCompact S :=
    isCompact_pi_infinite (X := fun _ : Fin (k+2) ↪ Fin (n+1) => A → ℂ)
      (s := fun _ => {v | ‖v‖ = (1:ℝ)}) fun _ => by
        simpa only [sphere,dist_zero_right] using isCompact_sphere (0 : A → ℂ) 1
  let tr (a : Chain m (HSpace n)) := ⋃ s ∈ a.support, range s
  let P (p : B) (δ : ℝ) (K : Finset (Fin (m+1) → ℕ)) :=
    ∀ a : Chain m (HSpace n), ChainIn X a → IsCycle a →
      (∀ f ∈ K, volume ((fun z (i : Fin m) => dist (d (f i.succ)) z - dist (d (f 0)) z) ''
        (tr a \ W p δ)) < ENNReal.ofReal δ) → L a = 0
  have mono (p : B) {x y : ℝ} (h : x ≤ y) : W p x ⊆ W p y := by
    rintro a ⟨z,l,u,r,f⟩
    exact ⟨z,l,u,r.trans h,fun e => (f e).trans h⟩
  apply compact_collect cs P
  · intro p x y K J xy kj ok a ha za small
    apply ok a ha za
    intro f hf
    exact (measure_mono (image_mono (sdiff_subset_sdiff Subset.rfl (mono p xy)))).trans_lt
      ((small f (kj hf)).trans_le (ENNReal.ofReal_le_ofReal xy))
  intro p hp
  let eqs (e : Fin (k+2) ↪ Fin (n+1)) := ∑ a, C (p e a) * term a
  have good (e) : eqs e ≠ 0 ∧ ∃ u, (eqs e).IsHomogeneous u := by
    have nz : p e ≠ 0 := norm_ne_zero_iff.mp (by rw [hp e]; exact one_ne_zero)
    refine ⟨indep _ nz,D,?_⟩
    apply IsHomogeneous.sum
    intro a _
    simpa only [zero_add] using (isHomogeneous_C _ (p e a)).mul (homogeneous a)
  obtain ⟨V,vo,yv,ε,ep,K,test⟩ :=
    topology n X _ hX inter_subset_left (algebra n k X hX eqs good).1 m hm d hd
  obtain ⟨r,_,rp,re⟩ := ENNReal.lt_iff_exists_real_btwn.mp ep
  let Z := {z : Fin (n+1) → ℂ | 1 ≤ ‖z‖} ∩ closedBall 0 2
  have cz : IsCompact Z :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have pc : ContinuousOn projPt Z := by
    intro z hz
    have nz : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hz.1)
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro ij
    exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
      (continuous_finsetSum _ (fun i _ =>
        (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)
  let G (e : Fin (k+2) ↪ Fin (n+1)) (w : B) (z : Fin (n+1) → ℂ) :=
    ‖eval (z ∘ e) (∑ a, C (w e a) * term a)‖
  have cg (e) : Continuous (fun t : B × (Fin (n+1) → ℂ) => G e t.1 t.2) := by
    have h : Continuous (fun t : B × (Fin (n+1) → ℂ) => (t.1 e,t.2)) :=
      ((continuous_apply e).comp continuous_fst).prodMk continuous_snd
    exact ((continuous_grid term e).comp h).norm
  have avoid (z) (hz : z ∈ Z) (x) (hx : x ∈ X \ V) (dx : dist x (projPt z) ≤ 0)
      (h : ∀ e, G e p z ≤ 0) : False := by
    have nz : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hz.1)
    exact hx.2 (yv ⟨hx.1,z,⟨nz,fun e => norm_le_zero_iff.mp (h e)⟩,(dist_le_zero.mp dx).symm⟩)
  obtain ⟨U,hu,b,bp,rob⟩ := robust_aux cz projPt pc G cg ((projective_compact hX).diff vo) p avoid
  refine ⟨U,hu,min b r,lt_min bp (ENNReal.ofReal_pos.mp rp),K,?_⟩
  intro w hw a ha za small
  have safe : tr a \ V ⊆ tr a \ W w (min b r) := by
    rintro x ⟨hx,out⟩
    refine ⟨hx,fun h => ?_⟩
    obtain ⟨z,lo,hi,dx,hz⟩ := mono w (min_le_left b r) h
    obtain ⟨s,hs,t,rfl⟩ := mem_iUnion₂.mp hx
    exact rob w hw z ⟨lo,mem_closedBall_zero_iff.mpr hi⟩ _
      ⟨ha s (Finsupp.mem_support_iff.mp hs) t,out⟩ dx hz
  obtain ⟨z,hz,cz',g,hg,eg⟩ := test a ha za (fun f hf =>
    (measure_mono (image_mono safe)).trans_lt ((small f hf).trans
      (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (min_le_right _ _)) re)))
  have z0 := closed g hg
  rw [eg,map_sub,van eqs good z hz cz',sub_zero] at z0
  exact z0

/-- Uniform separation at the level of approximate boundary matching
and projected volumes, with a fixed number of charts. -/
theorem incompatible (topology : H2) (algebra : H3) (hX : ProjAlg n X)
    (hm : 0 < m) (hk : 0 < k) (N : ℕ) (d : ℕ → HSpace n) (hd : DenseRange d)
    (L : Chain m (HSpace n) →ₗ[ℚ] ℚ)
    (closed : ∀ b, ChainIn X b → L (boundary m b) = 0)
    (van : ∀ p : (Fin (k+2) ↪ Fin (n+1)) → MvPolynomial (Fin (k+2)) ℂ,
        (∀ e, p e ≠ 0 ∧ ∃ d, (p e).IsHomogeneous d) →
        ∀ a, ChainIn (X ∩ projPt '' {z : Fin (n+1) → ℂ | z ≠ 0 ∧
          ∀ e : Fin (k+2) ↪ Fin (n+1), eval (z ∘ e) (p e) = 0}) a → IsCycle a → L a = 0)
    (tests : ∀ η : ℝ, 0 < η → ∀ K : Finset (Fin (m+1) → ℕ),
      ∃ g : Fin N → (Fin k → ℂ) → (Fin (n+1) → ℂ),
        (∀ i x, ‖x‖ ≤ 1 → ∀ t, AnalyticAt ℂ (fun y => g i y t) x) ∧
        (∀ i x, ‖x‖ ≤ 1 → 1 ≤ ‖g i x‖ ∧ ‖g i x‖ ≤ 2) ∧
        (∀ i x, ‖x‖ = 1 → ∃ (l : Fin N) (y : Fin k → ℂ) (b : ℂ),
          ‖y‖ ≤ 1/2 ∧ ‖b‖ ≤ 2 ∧ dist (g i x) (b • g l y) < η) ∧
        ∃ a : Chain m (HSpace n), ChainIn X a ∧ IsCycle a ∧ L a ≠ 0 ∧
          let Z := {z | ∃ i x, ‖x‖ ≤ 1 ∧ dist z (projPt (g i x)) < η}
          let E := (⋃ s ∈ a.support, range s) \ Z
          ∀ f ∈ K, volume ((fun z (i : Fin m) =>
            dist (d (f i.succ)) z - dist (d (f 0)) z) '' E) < ENNReal.ofReal η) : False := by
  obtain ⟨q,hq⟩ := capacity (Fin N) k
  obtain ⟨term,hom,indep⟩ := grid k q
  obtain ⟨δ,dp,K,test⟩ :=
    polynomial_gap topology algebra hX hm d hd ((k+1)*q) term hom indep L closed van
  choose ε ep small using fun e : Fin (k+2) ↪ Fin (n+1) =>
    small_value hk ((k+1)*q) term hom hq e dp
  have below : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ δ ∧ ∀ e, t ≤ ε e :=
    ((eventually_lt_nhds dp).filter_mono nhdsWithin_le_nhds).mono
      (fun _ h => h.le) |>.and (eventually_all.mpr fun e =>
        ((eventually_lt_nhds (ep e)).filter_mono nhdsWithin_le_nhds).mono (fun _ h => h.le))
  obtain ⟨η,ηp,u,v⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and below).exists

  obtain ⟨g,reg,thick,edge,a,ha,za,hit,leakage⟩ := tests η ηp K
  have compat (e) (i) (x) (hx : ‖x‖ = 1) :
      ∃ (l : Fin N) (y : Fin k → ℂ) (b : ℂ),
        ‖y‖ ≤ 1/2 ∧ ‖b‖ ≤ 2 ∧ dist (g i x) (b • g l y) < ε e := by
    obtain ⟨l,y,b,hy,hb,close⟩ := edge i x hx
    exact ⟨l,y,b,hy,hb,close.trans_le (v e)⟩
  choose p unit eqs using fun e => small e g reg thick (compat e)
  apply hit
  apply test p unit a ha za
  intro f hf
  refine (measure_mono (image_mono (sdiff_subset_sdiff Subset.rfl ?_))).trans_lt
    ((leakage f hf).trans_le (ENNReal.ofReal_le_ofReal u))
  rintro x ⟨i,y,hy,near⟩
  exact ⟨g i y,(thick i y hy).1,(thick i y hy).2,near.le.trans u,fun e => eqs e i y hy⟩

end UniformGap

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R1.H2 := by
  intro charts topology algebra n d X hX k j hk hkj hjd hj2k hjn c hc hs hz periods _ old
  by_contra bad
  obtain ⟨L,nz,closed,van⟩ := separate (k := j) X hX.1 c algebra bad
  obtain ⟨seq,N,hd,tests⟩ :=
    charts n d X hX k j hk hkj hjd hj2k hjn c hc hs hz periods old L nz closed
  exact incompatible topology algebra hX.1 (by omega) (by omega) N seq hd L closed van tests

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R1
