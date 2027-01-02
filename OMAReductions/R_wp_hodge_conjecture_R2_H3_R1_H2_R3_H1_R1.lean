import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R3
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# A finite-dimensional linear criterion for the incidence tests

Reduction wp-hodge-conjecture.R2.H3.R1.H2.R3.H1.R1. Credit @William7743.

H1 is the geometric step and remains open. The coordinate maps D and
the rows L are chosen before the mesh and before any matrix tests.
Taken together, the rows recover the vector at a simplex. Its image
under D is nearly in the projective line of the first vertex tensored
with a fixed vector space, in a weighted mean square sense.

H2 is an independent statement of linear algebra and analysis.
A normalized determinant polynomial for a linear family of maps
bounds the image defect uniformly on every compact parameter set.
The unit vector and its comparison vector can vary with the parameter.

No implication from smoothness alone to H1 is assumed here.
-/

namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1
open OMA.S_wp_hodge_conjecture
open MvPolynomial Set
open scoped Classical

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
  ∃ (m q : ℕ) (D : (Fin (m+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → Fin (q+1) → ℂ))
    (L : Fin (j+1) × Fin (n+1) → ℂ),
    Function.Injective (fun u => fun r : Fin (j+1) => ∑ i, L (r,i) • D u i) ∧
    ∀ η : ℝ, 0 < η →
      ∃ (a : Chain (2*k) (HSpace n)) (u : Simplex (2*k) (HSpace n) → Fin (m+1) → ℂ),
        ChainIn X a ∧ IsCycle a ∧
        (∀ s ∈ a.support, Metric.diam (range s) < η) ∧
        (∀ s ∈ a.support, ‖u s‖ = 1) ∧
        (∑ s ∈ a.support, |(a s : ℝ)| * Metric.diam (range s)^(2*k) *
          ‖fun i => D (u s) i -
            ∑ t, s (_root_.stdSimplex.vertex 0) (i,t) • D (u s) t‖^2) < η * |(φ a : ℝ)|

def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (D : (Fin (m+1) → ℂ) →ₗ[ℂ] E)
    (T : (ι → ℂ) →ₗ[ℂ] (E →ₗ[ℂ] (Fin (m+1) → ℂ))),
    (∃ L : ι → ℂ, (T L).comp D = LinearMap.id) →
    ∃ (S : Finset (ι →₀ ℕ)) (v : ↥S → ℂ), (∀ d ∈ S, d.degree = m+1) ∧ ‖v‖ = 1 ∧
      ∀ K : Set (ι → ℂ), IsCompact K → ∃ B : ℝ, 0 < B ∧
        ∀ t ∈ K, ∀ u : Fin (m+1) → ℂ, ‖u‖ = 1 →
          ∀ w : E, T t (D u) = T t w →
            ‖eval t (∑ d : ↥S, monomial d.val (v d))‖ ≤ B * ‖w‖

lemma assembleRows {n j m q : ℕ}
    (D : (Fin (m+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → Fin (q+1) → ℂ))
    (L : Fin (j+1) × Fin (n+1) → ℂ)
    (inj : Function.Injective (fun u => fun r : Fin (j+1) => ∑ i, L (r,i) • D u i)) :
    ∃ T : (Fin (j+1) × Fin (n+1) → ℂ) →ₗ[ℂ]
          ((Fin (n+1) → Fin (q+1) → ℂ) →ₗ[ℂ] (Fin (m+1) → ℂ)),
      (T L).comp D = LinearMap.id ∧
      ∀ t z, (∀ r, ∑ i, t (r,i) • z i = 0) → T t z = 0 := by
  let J : (Fin (j+1) × Fin (n+1) → ℂ) →ₗ[ℂ]
      ((Fin (n+1) → Fin (q+1) → ℂ) →ₗ[ℂ] (Fin (j+1) → Fin (q+1) → ℂ)) :=
    { toFun := fun t =>
        { toFun := fun z r => ∑ i, t (r,i) • z i
          map_add' := by
            intro u v
            ext r a
            simp [Finset.sum_apply, Finset.sum_add_distrib]
          map_smul' := by
            intro c u
            ext r a
            simp [Finset.sum_apply, Finset.mul_sum, mul_left_comm] }
      map_add' := by
        intro t s
        ext z r a
        simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c t
        ext z r a
        simp [Finset.sum_apply, Finset.mul_sum, mul_assoc] }
  obtain ⟨G,hG⟩ := LinearMap.exists_leftInverse_of_injective ((J L).comp D)
    (LinearMap.ker_eq_bot.mpr inj)
  let T : (Fin (j+1) × Fin (n+1) → ℂ) →ₗ[ℂ]
          ((Fin (n+1) → Fin (q+1) → ℂ) →ₗ[ℂ] (Fin (m+1) → ℂ)) :=
    { toFun := fun t => G.comp (J t)
      map_add' := by intro x y; rw [map_add, LinearMap.comp_add]
      map_smul' := by intro a t; ext z; simp [LinearMap.comp_apply] }
  refine ⟨T,hG,?_⟩
  intro t z h
  have hz : J t z = 0 := funext h
  change G (J t z) = _
  rw [hz,map_zero]


lemma incidenceRows {n j q : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X)
    {x : HSpace n} (hx : x ∈ X)
    (A : Fin (j+1) × Fin (n+1) → ℂ) (b : Fin (n+1))
    (z : Fin (n+1) → Fin (q+1) → ℂ) (r : Fin (j+1)) :
    ∑ i, (x (b,b) * A (r,i) -
      if i = b then ∑ l, A (r,l) * x (l,b) else 0) •
        (∑ t, x (i,t) • z t) = 0 := by
  classical
  have cross (i t : Fin (n+1)) : x (b,b) * x (i,t) = x (i,b) * x (b,t) := by
    obtain ⟨_,_,hx'⟩ := hX
    obtain ⟨w,_,rfl,_⟩ := (hx' x).mp hx
    unfold projPt
    ring
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  rw [← Finset.sum_smul]
  have h : ∑ i, (x (b,b) * A (r,i) -
      if i = b then ∑ l, A (r,l) * x (l,b) else 0) * x (i,t) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [Finset.sum_mul, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = A (r,i) * (x (b,b) * x (i,t)) := by ring
      _ = _ := by rw [cross i t]; ring
  rw [h, zero_smul]


lemma rowsCompact {n j : ℕ} {X : Set (HSpace n)} (hX : IsCompact X)
    (F : Finset (Fin (j+1) × Fin (n+1) → ℂ)) :
    ∃ K : Set (Fin (j+1) × Fin (n+1) → ℂ), IsCompact K ∧
      ∀ x ∈ X, ∀ A ∈ F, ∀ b : Fin (n+1),
        (fun r => x (b,b) * A r -
          if r.2 = b then ∑ i, A (r.1,i) * x (i,b) else 0) ∈ K := by
  classical
  let f (p : ↥F × Fin (n+1)) (x : HSpace n) (r : Fin (j+1) × Fin (n+1)) :=
    x (p.2,p.2) * p.1.val r -
      if r.2 = p.2 then ∑ i, p.1.val (r.1,i) * x (i,p.2) else 0
  refine ⟨⋃ p, f p '' X, ?_, ?_⟩
  · apply isCompact_iUnion
    intro p
    apply hX.image
    apply continuous_pi
    intro r
    by_cases h : r.2 = p.2
    · simp only [f, if_pos h]; fun_prop
    · simp only [f, if_neg h]; fun_prop
  · intro x hx A hA b
    exact mem_iUnion.mpr ⟨(⟨A,hA⟩,b),x,hx,rfl⟩


lemma finiteSquareBound {α β : Type} [Fintype β] (F : Finset α)
    (f : α → β → ℂ) {B r : ℝ} (h : ∀ a ∈ F, ∀ b, ‖f a b‖ ≤ B * r) :
    (∑ a ∈ F, ∑ b, ‖f a b‖ ^ 2) ≤
      (1 + (F.card:ℝ) * Fintype.card β * B^2) * r^2 := by
  calc
    _ ≤ ∑ _a ∈ F, ∑ _b : β, (B * r)^2 :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h a ha b) 2
    _ = (F.card:ℝ) * Fintype.card β * B^2 * r^2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith


theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3.H1 := by
  intro geom det n d X hx k j hk kj jd jk jn c ic sc zc hc orig φ closed detected
  obtain ⟨m,q,D,L,inj,approx⟩ :=
    geom n d X hx k j hk kj jd jk jn c ic sc zc hc orig φ closed detected
  obtain ⟨T,left,rows⟩ := assembleRows D L inj
  obtain ⟨S,v,degree,unit,bounds⟩ :=
    det _ m _ D T ⟨L,left⟩
  refine ⟨m+1, S, degree, ?_⟩
  intro F _ ε he
  obtain ⟨K,hK,mem⟩ := rowsCompact
    (OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3.projective_compact hx.1) F
  obtain ⟨B,pos,bound⟩ := bounds K hK
  let C₀ : ℝ := 1 + (F.card : ℝ) * Fintype.card (Fin (n+1)) * B^2
  have cpos : 0 < C₀ := by unfold C₀; positivity
  let η := min ε (ε / C₀)
  have hη : 0 < η := lt_min he (div_pos he cpos)
  have hce : C₀ * η ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ cpos).mp (min_le_right _ _)
  obtain ⟨a,u,ia,za,mesh,norm,small⟩ := approx η hη
  refine ⟨a,v,ia,za,(fun s hs => (mesh s hs).trans_le (min_le_left _ _)),unit,?_⟩
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le (mul_lt_mul_of_pos_left small cpos)
    (show C₀ * (η * |(φ a : ℝ)|) ≤ ε * |(φ a : ℝ)| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hce (abs_nonneg _)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  rw [mul_left_comm C₀]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let x := s (_root_.stdSimplex.vertex 0)
  have xin : x ∈ X := ia s (Finsupp.mem_support_iff.mp hs) (_root_.stdSimplex.vertex 0)
  let z := D (u s)
  let p : Fin (n+1) → Fin (q+1) → ℂ := fun i => ∑ t, x (i,t) • z t
  let f (A : Fin (j+1) × Fin (n+1) → ℂ) (b : Fin (n+1)) :=
    fun r : Fin (j+1) × Fin (n+1) =>
      x (b,b) * A r - if r.2 = b then ∑ i, A (r.1,i) * x (i,b) else 0
  let P : MvPolynomial (Fin (j+1) × Fin (n+1)) ℂ :=
    ∑ t : ↥S, monomial t.val (v t)
  refine finiteSquareBound F (fun A b => eval (f A b) P)
    (B := B) (r := ‖z - p‖) ?_
  intro A hA b
  refine bound _ (mem x xin A hA b) (u s) (norm s hs) (z - p) ?_
  have killed : T (f A b) p = 0 :=
    rows _ p (incidenceRows hx.1 xin A b z)
  rw [map_sub, killed, sub_zero]

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1
