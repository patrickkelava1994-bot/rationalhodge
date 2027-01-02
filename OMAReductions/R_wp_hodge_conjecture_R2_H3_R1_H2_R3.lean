import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# An incidence matrix criterion for intermediate support

Reduction wp-hodge-conjecture.R2.H3.R1.H2.R3. Credit @William7743.
Based on the merged parent in PR 172811. H1 is open.

For a rational functional detecting the input, fix a finite set S of
monomials of one degree in the entries of a matrix of j+1 rows.
After at most card S test matrices and a precision are supplied,
choose a fine rational cycle and unit coefficients on S. The sum of
squared polynomial values at the incidences below must be small
relative to the absolute pairing. A simplex is weighted by the
absolute value of its coefficient times its image diameter raised
to its dimension. The new cycle can be in another homology class.
No bound on the total weight is imposed.

H2 is an independent quantitative topology step. It has no Hodge
premise. A closed functional zero on cycles in an algebraic subset
is bounded on fine cycles by their weight away from a neighborhood
of the subset. The intended proof rounds vertices to the first
covering ball in a finite net and averages the radii independently.
In a word with distinct labels all but the last label must cut the
simplex. A separate local verification uses the ordered words and
prisms of tharunekam in R2.H2. H2 stays explicit in this submission.

The reduction proves that a failure of support implies one fixed
finite test and a positive uniform gap. The separating functional
uses finite unions. An interpolation argument supplies the panels.
For each coefficient vector one good panel suffices to give a
projective support with the required center. A pivot factor handles
zero columns. Compactness is used twice, without taking a limit
of the cycles. Letting the exponents depend on precision would be
vacuous since every cycle has only finitely many first vertices.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open Set
open scoped BigOperators Topology

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j : ℕ, 3 ≤ k → k + 2 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k → j + 1 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∀ φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → φ (boundary (2*k) b) = 0) → φ c ≠ 0 →
  ∃ (e : ℕ) (S : Finset ((Fin (j+1) × Fin (n+1)) →₀ ℕ)), (∀ t ∈ S, t.degree = e) ∧
  ∀ F : Finset (Fin (j+1) × Fin (n+1) → ℂ), F.card ≤ S.card → ∀ ε : ℝ, 0 < ε →
    ∃ (a : Chain (2*k) (HSpace n)) (v : ↥S → ℂ), ChainIn X a ∧ IsCycle a ∧
      (∀ s ∈ a.support, Metric.diam (range s) < ε) ∧ ‖v‖ = 1 ∧
      (∑ s ∈ a.support, |(a s : ℝ)| * Metric.diam (range s)^(2*k) *
        (∑ A ∈ F, ∑ b : Fin (n+1),
          ‖MvPolynomial.eval (fun r : Fin (j+1) × Fin (n+1) =>
            s (_root_.stdSimplex.vertex 0) (b,b) * A r -
              if r.2 = b then ∑ i, A (r.1,i) * s (_root_.stdSimplex.vertex 0) (i,b) else 0)
            (∑ t : ↥S, MvPolynomial.monomial t.val (v t))‖^2)) < ε * |(φ a : ℝ)|

open scoped Classical in
/-- Relative bound on arbitrary continuous rational cycles. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (X Y : Set (HSpace n)), 0 < m → ProjAlg n X → Y ⊆ X → ProjAlg n Y →
  ∀ φ : Chain m (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → φ (boundary m b) = 0) →
    (∀ a, ChainIn Y a → IsCycle a → φ a = 0) →
    ∃ (Z : Set (HSpace n)) (ε C : ℝ), IsOpen Z ∧ Y ⊆ Z ∧ 0 < ε ∧ 0 < C ∧
      ∀ a, ChainIn X a → IsCycle a → (∀ s ∈ a.support, Metric.diam (range s) < ε) →
        |(φ a : ℝ)| ≤ C * (∑ s ∈ a.support,
          if s (_root_.stdSimplex.vertex 0) ∈ Zᶜ then
            |(a s : ℝ)| * Metric.diam (range s)^m else 0)

-- Reused from @William7743 in PR 326797, including the good-row certificate.
section Avoidance

open MvPolynomial
open scoped Pointwise

variable {σ τ : Type}

/-- An empty projective fibre forces a power of the irrelevant ideal into the
ideal of the fibre equations. No finite list of defining equations is required. -/
theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

/-- The degree N component is contained in the Nth power of the irrelevant
ideal, by evaluating a second copy of the polynomial ring. -/
theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

/-- A single coefficient polynomial works for the whole degree N piece.
The determinant trick is used in the form of Nakayama's lemma for finite
submodules, without assuming a choice of basis. -/
theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh


/-- An open set of detecting tuples containing the given good tuple. -/
theorem cone_certificate [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (L₀ : τ × σ → ℂ)
    (good : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
      ∃ j, (∑ i : σ, L₀ (j,i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (τ × σ) ℂ, eval L₀ p = 1 ∧
      ∀ L : τ × σ → ℂ, eval L p ≠ 0 →
        ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
          ∃ j, (∑ i : σ, L (j,i) * z i) ≠ 0 := by
  let row := fun j : τ => ∑ i : σ, C (L₀ (j,i)) * X i
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ A ∪ Set.range row, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨j,hj⟩ := good z hn (fun f hf => hz f (.inl hf))
    apply hj
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using hz (row j) (.inr (Set.mem_range_self j))
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  let R := MvPolynomial (τ × σ) ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let U := fun j : τ => ∑ i : σ, C (X (j,i) : R) * X i
  let J := Ideal.span (F '' A ∪ Set.range U)
  let I := RingHom.ker (eval L₀)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · obtain ⟨d,hd⟩ := hom f hf
      exact ⟨d,hd.map C⟩
    · exact ⟨1,IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      simp only [Function.comp_def, F, map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro f (hf | ⟨j, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f,hf,rfl⟩))
    change F (row j) ∈ J ⊔ B
    have ht : U j ∈ J := Ideal.subset_span (.inr (Set.mem_range_self j))
    have hd : F (row j) - U j ∈ B := by
      simp only [row, F, U, map_sum, map_mul, map_C, map_X, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul, ← map_sub]
      apply Ideal.mul_mem_right
      have hker : C (L₀ (j,i)) - X (j,i) ∈ I := by
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hker
    exact (sub_add_cancel (F (row j)) (U j)) ▸
      (show F (row j) - U j + U j ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left ht))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval L₀) at hp
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro L hLp z hn hz
  by_contra bad
  have bad' : ∀ j, (∑ i : σ, L (j,i) * z i) = 0 := by
    intro j
    by_contra hj
    exact bad ⟨j,hj⟩
  have van : J ≤ RingHom.ker (eval₂Hom (eval L) z) := by
    rw [show J = Ideal.span (F '' A ∪ Set.range U) from rfl, Ideal.span_le]
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, F, eval₂Hom_map_hom]
      have hcomp : (eval L).comp (C : ℂ →+* R) = RingHom.id ℂ :=
        RingHom.ext fun r => eval_C r
      rw [hcomp]
      exact hz f hf
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simpa only [U, map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X'] using bad' j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h := van (kill i)
  rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
  exact (mul_ne_zero hLp (pow_ne_zero N hi)) h

theorem open_rows {n j : ℕ} {Y : Set (HSpace n)} (hY : SmallSupport n j Y) :
    ∃ p : MvPolynomial (Fin (j+1) × Fin (n+1)) ℂ, p ≠ 0 ∧
      ∀ L : Fin (j+1) × Fin (n+1) → ℂ, eval L p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ r, (∑ i, L (r,i) * z i) ≠ 0 := by
  obtain ⟨⟨A,hom,hy⟩,M,hM⟩ := hY
  let L : Fin (j+1) × Fin (n+1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p,hp,good⟩ := cone_certificate A hom L
    (fun z hn hz => hM z hn ((hy _).2 ⟨z,hn,rfl,hz⟩))
  refine ⟨p,?_,?_⟩
  · intro he
    rw [he, map_zero] at hp
    exact zero_ne_one hp
  intro T hT z _ hz
  obtain ⟨w,hw,he,hwA⟩ := (hy _).1 hz
  obtain ⟨r,hr⟩ := good T hT w hw hwA
  exact ⟨r,fun h => hr (dot_eq_zero_of_projPt_eq hw he.symm (fun i => T (r,i)) h)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3dcaf7b8ad8a30b948d9be5816fad227a16bd8f6/reductions/wp-hodge-conjecture.R3.lean (via LTS Wiki)
-- The common_projection argument of @zxcipo753, now with the certificate above.
lemma union_support {n j : ℕ} {Y Z : Set (HSpace n)}
    (hY : SmallSupport n j Y) (hZ : SmallSupport n j Z) : SmallSupport n j (Y ∪ Z) := by
  obtain ⟨p,hp,yp⟩ := open_rows hY
  obtain ⟨q,hq,zq⟩ := open_rows hZ
  have existsL : ∃ L, eval L (p*q) ≠ 0 := by
    by_contra! he
    apply mul_ne_zero hp hq
    apply MvPolynomial.funext
    intro L
    rw [he L, map_zero]
  obtain ⟨L,hL⟩ := existsL
  rw [map_mul] at hL
  refine ⟨projAlg_union hY.1 hZ.1,fun r i => L (r,i),?_⟩
  rintro z hn (hy | hz)
  · exact yp L (left_ne_zero_of_mul hL) z hn hy
  · exact zq L (right_ne_zero_of_mul hL) z hn hz

end Avoidance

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

theorem obstruction_iff {n t j : ℕ} (X : Set (HSpace n)) (c : Chain t (HSpace n)) :
    (¬ ∃ A : Set (HSpace n), A ⊆ X ∧ SmallSupport n j A ∧
      ∃ a : Chain t (HSpace n), ChainIn A a ∧ IsCycle a ∧
        ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = c-a) ↔
    ∃ L : Chain t (HSpace n) →ₗ[ℚ] ℚ, L c ≠ 0 ∧
      (∀ b : Chain (t+1) (HSpace n), ChainIn X b → L (boundary t b) = 0) ∧
      ∀ A : Set (HSpace n), A ⊆ X → SmallSupport n j A →
        ∀ a : Chain t (HSpace n), ChainIn A a → IsCycle a → L a = 0 := by
  have emp : SmallSupport n j ∅ := ⟨projAlg_empty' n,0,fun _ _ h => h.elim⟩
  constructor
  · intro hn
    let W : Submodule ℚ (Chain t (HSpace n)) :=
      { carrier := {v | ∃ A : Set (HSpace n), A ⊆ X ∧ SmallSupport n j A ∧
            ∃ a : Chain t (HSpace n), ChainIn A a ∧ IsCycle a ∧
              ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = v-a}
        zero_mem' := ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',
          0,chainIn_zero' _,by rw [map_zero,sub_zero]⟩
        add_mem' := by
          rintro v w ⟨A,hA,sA,a,ha,za,b,hb,eb⟩ ⟨B,hB,sB,u,hu,zu,f,hf,ef⟩
          refine ⟨A ∪ B,Set.union_subset hA hB,union_support sA sB,a+u,?_,
            add_cycles za zu,b+f,chainIn_add hb hf,?_⟩
          · exact chainIn_add (chainIn_mono Set.subset_union_left ha)
              (chainIn_mono Set.subset_union_right hu)
          · rw [map_add, eb, ef]
            abel
        smul_mem' := by
          rintro q v ⟨A,hA,sA,a,ha,za,b,hb,eb⟩
          refine ⟨A,hA,sA,q • a,scale_in q ha,scale_cycle q za,q • b,scale_in q hb,?_⟩
          rw [map_smul, eb, smul_sub] }
    have nc : c ∉ W := hn
    obtain ⟨L,ne,hL⟩ := Submodule.exists_le_ker_of_notMem nc
    refine ⟨L,ne,?_,?_⟩
    · intro b hb
      exact hL ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',
        b,hb,(sub_zero _).symm⟩
    · intro A hA sA a ha za
      exact hL ⟨A,hA,sA,a,ha,za,0,chainIn_zero' _,by rw [map_zero,sub_self]⟩
  · rintro ⟨L,ne,hb,ha⟩ ⟨A,hA,sA,a,h,za,b,hb',e⟩
    have hzero := hb b hb'
    rw [e,map_sub,ha A hA sA a h za,sub_zero] at hzero
    exact ne hzero
open MvPolynomial
variable {n j : ℕ}
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L851-L862 (via LTS Wiki)
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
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

-- Finite sampling adapted from @William7743 in PR 327251.

section Interpolation
open Module
lemma samples {I M : Type} [AddCommGroup M] [Module ℂ M]
    (S : Set I) (f : I → M →ₗ[ℂ] ℂ)
    (V : Submodule ℂ M) [FiniteDimensional ℂ V] :
    ∃ A : Finset I, (∀ i ∈ A, i ∈ S) ∧ A.card ≤ finrank ℂ V ∧
      ∀ x ∈ V, (∀ i ∈ A, f i x = 0) → ∀ i ∈ S, f i x = 0 := by
  classical
  suffices h : ∀ t : ℕ, ∀ W : Submodule ℂ M, W ≤ V → finrank ℂ W ≤ t →
      ∃ A : Finset I, (∀ i ∈ A, i ∈ S) ∧ A.card ≤ t ∧
        ∀ x ∈ W, (∀ i ∈ A, f i x = 0) → ∀ i ∈ S, f i x = 0 from
    h _ _ le_rfl le_rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro W wv le
    by_cases zero : ∀ x ∈ W, ∀ i ∈ S, f i x = 0
    · exact ⟨∅,by simp,by simp,fun x hx _ => zero x hx⟩
    push Not at zero
    obtain ⟨x,hx,i,hi,nz⟩ := zero
    let Z := W ⊓ LinearMap.ker (f i)
    have lt : Z < W := lt_of_le_not_ge inf_le_left (fun h => nz ((h hx).2))
    let : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le wv
    have less := (Submodule.finrank_lt_finrank_of_lt lt).trans_le le
    obtain ⟨A,ins,card,kill⟩ := ih _ less Z (lt.le.trans wv) le_rfl
    refine ⟨insert i A,?_,?_,?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact hi
      exact ins u hu
    · exact (Finset.card_insert_le _ _).trans
        ((Nat.succ_le_succ card).trans (Nat.succ_le_iff.mpr less))
    intro y hy vanish
    exact kill y ⟨hy,vanish i (Finset.mem_insert_self _ _)⟩
      (fun u hu => vanish u (Finset.mem_insert_of_mem hu))



/-- Tests chosen before the coefficient vector and the cycle. -/
theorem panels {I : Type} (S : Finset (I →₀ ℕ)) :
    ∃ F : Finset (I → ℂ), F.card ≤ S.card ∧ ∀ v : ↥S → ℂ, ‖v‖ = 1 →
      ∃ L ∈ F, eval L (∑ t : ↥S, monomial t.val (v t)) ≠ 0 := by
  classical
  let P : (↥S → ℂ) →ₗ[ℂ] MvPolynomial I ℂ :=
    { toFun := fun v => ∑ t : ↥S, monomial t.val (v t)
      map_add' := by intro x y; simp [Pi.add_apply,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        change (∑ t : ↥S, monomial t.val (a • x t)) =
          a • ∑ t : ↥S, monomial t.val (x t)
        simp only [map_smul, Finset.smul_sum] }
  let f (L : I → ℂ) := (aeval (R:=ℂ) L).toLinearMap.comp P
  obtain ⟨F,_,card,hit⟩ := samples univ f ⊤
  refine ⟨F,by simpa using card,?_⟩
  intro v hv
  by_contra! bad
  have h : ∀ L ∈ F, f L v = 0 := by
    intro L hL
    change aeval L (∑ t : ↥S, monomial t.val (v t)) = 0
    rw [aeval_eq_eval,bad L hL]
  have iz : P v = 0 := by
    apply MvPolynomial.funext
    intro L
    rw [map_zero]
    have z := hit v Submodule.mem_top h L (mem_univ _)
    change aeval L (P v) = 0 at z
    rwa [aeval_eq_eval] at z
  have nv : v ≠ 0 := norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)
  apply nv
  funext t
  have e : coeff t.val (P v) = v t := by
    change coeff t.val (∑ u : ↥S, monomial u.val (v u)) = _
    rw [coeff_sum,Finset.sum_eq_single t]
    · simp
    · intro u _ ne
      rw [coeff_monomial, if_neg]
      exact fun eq => ne (Subtype.ext eq)
    · simp
  rw [← e,iz,coeff_zero]
  rfl

end Interpolation

section Shadow
variable {d : ℕ} {X : Set (HSpace n)}
/-- An incident panel vanishes along a prescribed direction.
Use a coordinate factor to allow a zero column of the projector. -/
theorem row_shadow (hX : ProjAlg n X) {p : MvPolynomial ((Fin (j+1) × Fin (n+1))) ℂ}
    (hp : p.IsHomogeneous d) {L : (Fin (j+1) × Fin (n+1) → ℂ)} (good : eval L p ≠ 0) :
    ∃ Y ⊆ X, SmallSupport n j Y ∧
      ∀ x ∈ X, (∀ b : Fin (n+1), eval (fun r : (Fin (j+1) × Fin (n+1)) =>
        x (b,b) * L r - if r.2 = b then ∑ i, L (r.1,i) * x (i,b) else 0) p = 0) → x ∈ Y := by
  let slide (b : Fin (n+1)) (z : Fin (n+1) → ℂ) (r : (Fin (j+1) × Fin (n+1))) :=
    z b * L r - if r.2 = b then ∑ i, L (r.1,i) * z i else 0
  have eqs (b : Fin (n+1)) :
      ∃ q : MvPolynomial (Fin (n+1)) ℂ, q.IsHomogeneous (1+d) ∧
      ∀ z : Fin (n+1) → ℂ, eval z q = z b * eval (slide b z) p := by
    let g (r : (Fin (j+1) × Fin (n+1))) : MvPolynomial (Fin (n+1)) ℂ :=
      MvPolynomial.X b * C (L r) - if r.2 = b then
        ∑ i, C (L (r.1,i)) * MvPolynomial.X i else 0
    have hg (r) : (g r).IsHomogeneous 1 := by
      unfold g
      apply IsHomogeneous.sub
      · simpa using (isHomogeneous_X ℂ b).mul (isHomogeneous_C (Fin (n+1)) (L r))
      split
      · apply IsHomogeneous.sum
        intro i _
        simpa using (isHomogeneous_C (Fin (n+1)) (L (r.1,i))).mul (isHomogeneous_X ℂ i)
      · exact isHomogeneous_zero _ _ _
    have v : (aeval g p).IsHomogeneous d := by simpa using hp.aeval g hg
    refine ⟨MvPolynomial.X b * aeval g p,(isHomogeneous_X ℂ b).mul v,?_⟩
    intro z
    rw [map_mul,eval_X,← aeval_eq_eval,← AlgHom.comp_apply,comp_aeval,aeval_eq_eval]
    congr 1
    apply congrArg (fun y => eval y p)
    funext r
    by_cases h : r.2 = b <;> simp [g,slide,aeval_eq_eval,h]
  have eval_probe (b : Fin (n+1)) (z : Fin (n+1) → ℂ) :
      eval (fun r : (Fin (j+1) × Fin (n+1)) => projPt z (b,b) * L r -
        if r.2 = b then ∑ i, L (r.1,i) * projPt z (i,b) else 0) p =
      (star (z b) / ∑ a, z a * star (z a)) ^ d * eval (slide b z) p := by
    rw [← eval_smul hp]
    apply congrArg (fun v => eval v p)
    funext r
    simp only [slide,projPt,Pi.smul_apply,smul_eq_mul]
    split
    · rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i _
        ring
    · ring
  choose q hq eq using eqs
  obtain ⟨A,hom,pts⟩ := hX
  let D := A ∪ range q
  let Y := {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ ∀ f ∈ D, eval z f = 0}
  have py : ProjAlg n Y := by
    refine ⟨D,?_,fun _ => Iff.rfl⟩
    rintro f (h|⟨b,rfl⟩)
    · exact hom f h
    · exact ⟨_, hq _⟩
  have yx : Y ⊆ X := by
    rintro x ⟨z,nz,ez,van⟩
    exact (pts x).mpr ⟨z,nz,ez,fun f hf => van f (Or.inl hf)⟩
  refine ⟨Y,yx,⟨py,(fun i l => L (i,l)),?_⟩,?_⟩
  · rintro z nz ⟨w,nw,ew,van⟩
    by_contra! null
    have kill (i : Fin (j+1)) : ∑ a, L (i,a) * w a = 0 :=
      dot_eq_zero_of_projPt_eq nw ew.symm (fun a => L (i,a)) (null i)
    obtain ⟨b,hb⟩ : ∃ i, w i ≠ 0 := by
      by_contra! bad
      exact nw (funext bad)
    have e : slide b w = w b • L := by
      funext r
      simp [slide,kill]
    have zq := van (q b) (Or.inr ⟨b,rfl⟩)
    rw [eq,e,eval_smul hp] at zq
    exact mul_ne_zero hb (mul_ne_zero (pow_ne_zero d hb) good) zq
  · intro x hx zero
    obtain ⟨z,nz,ex,van⟩ := (pts x).mp hx
    refine ⟨z,nz,ex,?_⟩
    rintro f (h|⟨b,rfl⟩)
    · exact van f h
    · rw [eq]
      by_cases e : z b = 0
      · rw [e,zero_mul]
      have h := zero b
      rw [← ex,eval_probe] at h
      have nzs := div_ne_zero (star_ne_zero.mpr e) (normSum_ne_zero' nz)
      rw [(mul_eq_zero.mp h).resolve_left (pow_ne_zero d nzs),mul_zero]

end Shadow

section Uniform
variable {P E : Type} [MetricSpace P] [TopologicalSpace E]

lemma lower_near (p : P) {D : Set E} (dc : IsCompact D)
    (g : P → E → ℝ) (cg : Continuous (fun y : P × E => g y.1 y.2))
    (nz : ∀ x ∈ D, 0 < g p x) :
    ∃ V ∈ 𝓝 p, ∃ t : ℝ, 0 < t ∧ ∀ q ∈ V, ∀ x ∈ D, t ≤ g q x := by
  let W := {z : (P × ℝ) × E | z.1.2 < g z.1.1 z.2}
  have wo : IsOpen W := isOpen_lt (continuous_snd.comp continuous_fst)
    (cg.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have sub : {(p,(0:ℝ))} ×ˢ D ⊆ W := by
    rintro ⟨y,x⟩ ⟨e,hx⟩
    change y = (p,0) at e
    subst y
    exact nz x hx
  obtain ⟨U,V,ou,_,base,r,good⟩ := generalized_tube_lemma isCompact_singleton dc wo sub
  obtain ⟨s,ps,bs⟩ := Metric.isOpen_iff.mp ou (p,0) (base rfl)
  refine ⟨Metric.ball p s,Metric.ball_mem_nhds _ ps,s/2,half_pos ps,?_⟩
  intro q hq x hx
  have hu : (q,s/2) ∈ U := by
    apply bs
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt hq (by simpa [Real.dist_eq,abs_of_pos ps] using half_lt_self ps)
  exact le_of_lt (show s/2 < g q x from @good ((q,s/2),x) ⟨hu,r hx⟩)


variable {m : ℕ} {X : Set (HSpace n)}
open scoped Classical

/-- Obtain a uniform gap without a uniform upper bound on total weight. -/
theorem gap (loc : H2) (hm : 0 < m) (hX : ProjAlg n X)
    {φ : Chain m (HSpace n) →ₗ[ℚ] ℚ}
    (cl : ∀ b, ChainIn X b → φ (boundary m b) = 0)
    (van : ∀ Y ⊆ X, SmallSupport n j Y → ∀ a, ChainIn Y a → IsCycle a → φ a = 0)
    {S : Set P} (cs : IsCompact S) (g : P → HSpace n → ℝ)
    (cg : Continuous (fun t : P × HSpace n => g t.1 t.2))
    (ng : ∀ p x, 0 ≤ g p x)
    (shadow : ∀ p ∈ S, ∃ Y ⊆ X, SmallSupport n j Y ∧ ∀ x ∈ X, g p x = 0 → x ∈ Y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ S, ∀ a, ChainIn X a → IsCycle a →
      (∀ s ∈ a.support, Metric.diam (range s) < δ) →
      δ * |(φ a : ℝ)| ≤ ∑ s ∈ a.support, |(a s : ℝ)| * Metric.diam (range s)^m *
        g p (s (_root_.stdSimplex.vertex 0)) := by
  let w (a : Chain m (HSpace n)) (s : Simplex m (HSpace n)) :=
    |(a s : ℝ)| * Metric.diam (range s)^m
  let f (s : Simplex m (HSpace n)) := s (_root_.stdSimplex.vertex 0)
  let ok (δ : ℝ) (p : P) := ∀ a, ChainIn X a → IsCycle a →
    (∀ s ∈ a.support, Metric.diam (range s) < δ) →
    δ * |(φ a : ℝ)| ≤ ∑ s ∈ a.support, w a s * g p (f s)
  have mono {x y : ℝ} {p : P} (h : x ≤ y) (u : ok y p) : ok x p :=
    fun a ha za sa => (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
      (u a ha za (fun s hs => (sa s hs).trans_le h))
  apply cs.induction_on (p := fun T => ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ T, ok δ p)
  · exact ⟨1,one_pos,fun _ h => h.elim⟩
  · rintro _ _ sub ⟨δ,dp,all⟩
    exact ⟨δ,dp,fun w h => all w (sub h)⟩
  · rintro _ _ ⟨x,xp,a⟩ ⟨y,yp,b⟩
    refine ⟨min x y,lt_min xp yp,?_⟩
    rintro w (h|h)
    · exact mono (min_le_left _ _) (a w h)
    · exact mono (min_le_right _ _) (b w h)
  · intro p hp
    obtain ⟨Y,sub,sm,contain⟩ := shadow p hp
    obtain ⟨Z,ε,C,op,yz,ep,cp,bd⟩ := loc n m X Y hm hX sub sm.1 φ cl (van Y sub sm)
    obtain ⟨V,hn,t,tp,lo⟩ := lower_near p ((projective_compact hX).diff op) g cg
      (fun x hx => lt_of_le_of_ne (ng p x) (fun h => hx.2 (yz (contain x hx.1 h.symm))))
    refine ⟨V,nhdsWithin_le_nhds hn,min ε (t/C),lt_min ep (div_pos tp cp),?_⟩
    intro q hq a ia za sa
    let Vw := ∑ s ∈ a.support, if f s ∈ Zᶜ then w a s else 0
    have bd' : |(φ a : ℝ)| ≤ C * Vw := bd a ia za
      (fun s hs => (sa s hs).trans_le (min_le_left _ _))
    calc
      _ ≤ t/C * |(φ a : ℝ)| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ ≤ t/C * (C * Vw) := mul_le_mul_of_nonneg_left bd' (div_pos tp cp).le
      _ = t * Vw := by rw [← mul_assoc,div_mul_cancel₀ _ cp.ne']
      _ ≤ _ := by
        unfold Vw
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro s hs
        have wn : 0 ≤ w a s := mul_nonneg (abs_nonneg _) (pow_nonneg Metric.diam_nonneg _)
        split
        · next h =>
          rw [mul_comm t]
          exact mul_le_mul_of_nonneg_left
            (lo q hq (f s) ⟨ia s (Finsupp.mem_support_iff.mp hs) _,h⟩) wn
        · rw [mul_zero]
          exact mul_nonneg wn (ng _ _)

end Uniform

section Assembly
variable {m : ℕ} {X : Set (HSpace n)}

/-- From the two independent hypotheses to small support.
Here m is any positive degree. -/
theorem support (loc : H2) (hm : 0 < m) (hX : ProjAlg n X)
    (c : Chain m (HSpace n)) (test : ∀ φ : Chain m (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → φ (boundary m b) = 0) → φ c ≠ 0 →
  ∃ (e : ℕ) (S : Finset ((Fin (j+1) × Fin (n+1)) →₀ ℕ)), (∀ t ∈ S, t.degree = e) ∧
  ∀ F : Finset (Fin (j+1) × Fin (n+1) → ℂ), F.card ≤ S.card → ∀ ε : ℝ, 0 < ε →
    ∃ (a : Chain (m) (HSpace n)) (v : ↥S → ℂ), ChainIn X a ∧ IsCycle a ∧
      (∀ s ∈ a.support, Metric.diam (range s) < ε) ∧ ‖v‖ = 1 ∧
      (∑ s ∈ a.support, |(a s : ℝ)| * Metric.diam (range s)^(m) *
        (∑ A ∈ F, ∑ b : Fin (n+1),
          ‖MvPolynomial.eval (fun r : Fin (j+1) × Fin (n+1) =>
            s (_root_.stdSimplex.vertex 0) (b,b) * A r -
              if r.2 = b then ∑ i, A (r.1,i) * s (_root_.stdSimplex.vertex 0) (i,b) else 0)
            (∑ t : ↥S, MvPolynomial.monomial t.val (v t))‖^2)) < ε * |(φ a : ℝ)|) :
    ∃ Y ⊆ X, SmallSupport n j Y ∧
      ∃ a : Chain m (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary m b = c-a := by
  classical
  by_contra denial
  obtain ⟨φ,nz,cl,kill⟩ := (obstruction_iff (j:=j) X c).mp denial
  obtain ⟨e,S,sd,ok⟩ := test φ cl nz
  obtain ⟨F,card,hit⟩ := panels S
  let B (A : Fin (j+1) × Fin (n+1) → ℂ) (b : Fin (n+1)) (x : HSpace n)
      (r : Fin (j+1) × Fin (n+1)) :=
    x (b,b) * A r - if r.2 = b then ∑ i, A (r.1,i) * x (i,b) else 0
  let P (v : ↥S → ℂ) := ∑ t : ↥S, monomial t.val (v t)
  let g (v : ↥S → ℂ) (x : HSpace n) :=
    ∑ A ∈ F, ∑ b : Fin (n+1), ‖eval (B A b x) (P v)‖^2
  have cp : IsCompact {v : ↥S → ℂ | ‖v‖ = 1} := by
    simpa only [Metric.sphere,dist_zero_right] using isCompact_sphere (0 : ↥S → ℂ) 1
  have cg : Continuous (fun t : (↥S → ℂ) × HSpace n => g t.1 t.2) := by
    unfold g
    apply continuous_finsetSum
    intro A _
    apply continuous_finsetSum
    intro b _
    have cb : Continuous (B A b) := by
      apply continuous_pi
      intro r
      unfold B
      by_cases h : r.2 = b <;> simp only [h,↓reduceIte] <;> fun_prop
    have ce : Continuous (fun t : (↥S → ℂ) × (Fin (j+1) × Fin (n+1) → ℂ) =>
        eval t.2 (P t.1)) := by
      simp only [P,map_sum,eval_monomial,Finsupp.prod]
      fun_prop
    exact (ce.comp (continuous_fst.prodMk (cb.comp continuous_snd))).norm.pow _
  have ng (v x) : 0 ≤ g v x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have shadow (v : ↥S → ℂ) (hv : ‖v‖ = 1) :
      ∃ Y ⊆ X, SmallSupport n j Y ∧ ∀ x ∈ X, g v x = 0 → x ∈ Y := by
    obtain ⟨A,ha,hA⟩ := hit v hv
    have hp : (P v).IsHomogeneous e := by
      apply IsHomogeneous.sum
      exact fun t _ => isHomogeneous_monomial _ (sd t.val t.property)
    obtain ⟨Y,yx,sy,inside⟩ := row_shadow hX hp hA
    refine ⟨Y,yx,sy,?_⟩
    intro x hx z
    apply inside x hx
    intro b
    have l : ‖eval (B A b x) (P v)‖^2 ≤ g v x := by
      refine le_trans ?_ (Finset.single_le_sum
        (f:=fun A => ∑ b : Fin (n+1), ‖eval (B A b x) (P v)‖^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ha)
      exact Finset.single_le_sum (f:=fun b => ‖eval (B A b x) (P v)‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (l.trans_eq z) (sq_nonneg _)))
  obtain ⟨δ,dp,bd⟩ := gap loc hm hX cl kill cp g cg ng shadow
  obtain ⟨a,v,ia,za,sa,nv,small⟩ := ok F card δ dp
  exact small.not_ge (bd v nv a ia za sa)

end Assembly

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R1.H2 := by
  intro test loc n d X hx k j hk kj jd jk jn c ic sc zc hc _ orig
  exact support loc (by omega) hx.1 c
    (test n d X hx k j hk kj jd jk jn c ic sc zc hc orig)

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3
