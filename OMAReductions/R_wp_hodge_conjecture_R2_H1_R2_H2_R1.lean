import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Holomorphic potentials from cap duality and an analytic trace

Credit: @William7743. Original statement by @Hennyrick. Uses R2 by
@matthewalbert-tech and R2.H1.R2 by @William7743.

This reduction separates four inputs. H1 asks for one nonbounding top
cycle. H2 asks for arbitrarily small good covers by ambient Hilbert-Schmidt
balls about projectors. H3 is the onto direction of rational cap duality,
before imposing any period condition. H4 tests linear functionals on
complex ordered two-cochains which vanish on holomorphic coboundaries.
It asks to realize their action on cocycles by closed off-diagonal forms.
There is no prescribed diagonal cycle in H4, and H3 involves no forms.
These four inputs are not proved in this reduction.

For the classical motivation see Hatcher, Algebraic Topology, section 3.3
and Voisin, Hodge structures and the topology of algebraic varieties. See https://pi.math.cornell.edu/~hatcher/AT/AT.pdf and
https://cmsa.fas.harvard.edu/media/Voisin_HSTAVharvardrevision.pdf, section 2.
A projector ball of squared radius less than one centered on the variety
cuts out a Stein open, as is seen by taking its center to the first
coordinate line and using the affine chart. Intersections are Stein by
the diagonal embedding. The usual map of constant cohomology to H^2(O)
on these covers is projection to the (0,2) piece. The dual of its image
pairs by integration with forms of type (k+1,k-1), with normalization
depending on the chosen top class. The zero functional is allowed even
in degree k=0, where the definition admits no off-diagonal type.

We form the actual complex submodule of holomorphically trivial triples
with the specified pullback condition. Failure of membership would give
a complex linear functional separating the rational cap cocycle. Apply
H4 once to that functional. An explicit calculation on the ordered rear
faces identifies its value with a period of the input chain, giving a
contradiction. This uses no alternating convention on repeated indices
and no assumption about integration on nonsmooth simplices.
-/

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H1_R2_H2_R1

/-- The top degree is occupied. No choice of fundamental generator is needed. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∃ t : Chain (2*k+2) (HSpace n), ChainIn X t ∧ IsCycle t ∧
      ¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = t

/-- Small good covers by projector balls. The ball condition is used only for
the analytic comparison. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ δ > (0:ℝ), ∃ (r : ℕ) (U : Fin r → Set (HSpace n)),
      (∀ i, IsOpen (U i)) ∧ (X ⊆ ⋃ i, U i) ∧
      (∀ S : Set (Fin r), S.Nonempty → (X ∩ ⋂ i ∈ S, U i).Nonempty →
        ContractibleSpace (↥(X ∩ ⋂ i ∈ S, U i))) ∧
      (∀ i, ∀ x ∈ X ∩ U i, ∀ y ∈ X ∩ U i, dist x y < δ) ∧
      ∀ i, ∃ x ∈ X, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        U i = {y | ∑ a, ‖y a - x a‖^2 < ρ}

/-- Onto cap duality on small good covers, for arbitrary rational cycles.
Subdivision is allowed before labelling the top representative. -/
def H3 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∃ δ > (0:ℝ), ∀ (r : ℕ) (U : Fin r → Set (HSpace n)),
      (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
      (∀ S : Set (Fin r), S.Nonempty → (X ∩ ⋂ i ∈ S, U i).Nonempty →
        ContractibleSpace (↥(X ∩ ⋂ i ∈ S, U i))) →
      (∀ i, ∀ x ∈ X ∩ U i, ∀ y ∈ X ∩ U i, dist x y < δ) →
      ∀ z : Chain (2*k+2) (HSpace n), ChainIn X z → IsCycle z →
      (¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = z) →
      ∃ (l : HSpace n → Fin r) (t : Chain (2*k+2) (HSpace n)),
        ChainIn X t ∧ IsCycle t ∧ (¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = t) ∧
        (∀ s, t s ≠ 0 → ∀ x i, s x ∈ U (l (s (_root_.stdSimplex.vertex i)))) ∧
        ∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsCycle u →
        ∃ d : Fin r → Fin r → Fin r → ℚ,
          (∀ i j a b, ∀ x ∈ X ∩ U i ∩ U j ∩ U a ∩ U b,
            d j a b - d i a b + d i j b - d i j a = 0) ∧
          let face : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
            ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val, by omega⟩ : Fin (2*k+3))),
              _root_.stdSimplex.continuous_map _⟩
          let v := fun (s : Simplex (2*k+2) (HSpace n)) (i : Fin (2*k+3)) =>
            l (s (_root_.stdSimplex.vertex i))
          ∃ b, ChainIn X b ∧ boundary (2*k) b =
            u - ∑ s ∈ t.support, (t s * d (v s 0) (v s 1) (v s 2)) •
              Finsupp.single (s.comp face) (1:ℚ)

/-- The dual of the image of constants in analytic cohomology, evaluated by
a period cochain. Only its values on smooth cycles are prescribed by integration. -/
def H4 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)) (l : HSpace n → Fin r)
      (t : Chain (2*k+2) (HSpace n)),
    (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    (∀ S : Set (Fin r), S.Nonempty → (X ∩ ⋂ i ∈ S, U i).Nonempty →
      ContractibleSpace (↥(X ∩ ⋂ i ∈ S, U i))) →
    (∀ i, ∃ x ∈ X, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ U i = {y | ∑ a, ‖y a - x a‖^2 < ρ}) →
    ChainIn X t → IsCycle t → (¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = t) →
    (∀ s, t s ≠ 0 → ∀ x i, s x ∈ U (l (s (_root_.stdSimplex.vertex i)))) →
    ∀ P : (Fin r → Fin r → Fin r → ℂ) →ₗ[ℂ] ℂ,
    (∀ (d : Fin r → Fin r → Fin r → ℂ) (f : Fin r → Fin r → HSpace n → ℂ),
      (∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j)) →
      (∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
        ∀ y ∈ V, projPt (g y) ∈ U i ∩ U j →
          DifferentiableAt ℂ (fun w => f i j (projPt (g w))) y) →
      (∀ i j a, ∀ x ∈ X ∩ U i ∩ U j ∩ U a, f j a x - f i a x + f i j x = d i j a) →
      P d = 0) →
    ∃ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℂ,
      (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) ∧
      (L = 0 ∨ ∃ ω, OffDiagonalTest X (k+1) k ω ∧
        ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
          L c = period ω c) ∧
      ∀ d : Fin r → Fin r → Fin r → ℂ,
        (∀ i j a b, ∀ x ∈ X ∩ U i ∩ U j ∩ U a ∩ U b,
          d j a b - d i a b + d i j b - d i j a = 0) →
        let face : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
          ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val, by omega⟩ : Fin (2*k+3))),
            _root_.stdSimplex.continuous_map _⟩
        let v := fun (s : Simplex (2*k+2) (HSpace n)) (i : Fin (2*k+3)) =>
          l (s (_root_.stdSimplex.vertex i))
        P d = ∑ s ∈ t.support, ((t s : ℂ) * L (Finsupp.single (s.comp face) 1)) *
          d (v s 0) (v s 1) (v s 2)

variable {n k r : ℕ}

lemma read_sum {E I : Type} [TopologicalSpace E] {j m : ℕ}
    (face : C(BarySimplex j, BarySimplex m)) (x y z : Simplex m E → I)
    (t : Chain m E) (d : I → I → I → ℚ)
    (L : Chain j E →ₗ[ℚ] ℂ) :
    L (∑ s ∈ t.support, (t s * d (x s) (y s) (z s)) •
        Finsupp.single (s.comp face) (1:ℚ)) =
    ∑ s ∈ t.support, ((t s : ℂ) * L (Finsupp.single (s.comp face) 1)) *
      (d (x s) (y s) (z s) : ℂ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul,Rat.smul_def,Rat.cast_mul]
  ring

lemma read_sum_rat {E I : Type} [TopologicalSpace E] {j m : ℕ}
    (face : C(BarySimplex j, BarySimplex m)) (x y z : Simplex m E → I)
    (t : Chain m E) (d : I → I → I → ℚ)
    (L : Chain j E →ₗ[ℚ] ℚ) :
    (L (∑ s ∈ t.support, (t s * d (x s) (y s) (z s)) •
        Finsupp.single (s.comp face) (1:ℚ)) : ℂ) =
    ∑ s ∈ t.support, ((t s * L (Finsupp.single (s.comp face) 1) : ℚ) : ℂ) *
      (d (x s) (y s) (z s) : ℂ) := by
  rw [map_sum,Rat.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul,smul_eq_mul]
  push_cast
  ring

/-- Separation is over C even though the given cochain came from Q. -/
lemma separate (X : Set (HSpace n)) (U : Fin r → Set (HSpace n))
    (d : Fin r → Fin r → Fin r → ℂ)
    (tests : ∀ P : (Fin r → Fin r → Fin r → ℂ) →ₗ[ℂ] ℂ,
      (∀ (a : Fin r → Fin r → Fin r → ℂ) (f : Fin r → Fin r → HSpace n → ℂ),
        (∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j)) →
        (∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
          ∀ y ∈ V, projPt (g y) ∈ U i ∩ U j →
            DifferentiableAt ℂ (fun w => f i j (projPt (g w))) y) →
        (∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b,
          f j b x - f i b x + f i j x = a i j b) →
        P a = 0) → P d = 0) :
    ∃ f : Fin r → Fin r → HSpace n → ℂ,
      (∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j)) ∧
      (∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
        ∀ y ∈ V, projPt (g y) ∈ U i ∩ U j →
          DifferentiableAt ℂ (fun w => f i j (projPt (g w))) y) ∧
      ∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b,
        f j b x - f i b x + f i j x = d i j b := by
  let S : Submodule ℂ (Fin r → Fin r → Fin r → ℂ) := {
    carrier := {a | ∃ f : Fin r → Fin r → HSpace n → ℂ,
      (∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j)) ∧
      (∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
        ∀ y ∈ V, projPt (g y) ∈ U i ∩ U j →
          DifferentiableAt ℂ (fun w => f i j (projPt (g w))) y) ∧
      ∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b,
        f j b x - f i b x + f i j x = a i j b}
    zero_mem' := by
      exact ⟨fun _ _ _ => 0, fun _ _ => continuousOn_const,
        fun _ _ _ _ _ _ _ _ => differentiableAt_const _, fun _ _ _ _ _ => by simp⟩
    add_mem' := by
      rintro a b ⟨f,cf,hf,df⟩ ⟨g,cg,hg,dg⟩
      refine ⟨fun i j x => f i j x + g i j x,fun i j => (cf i j).add (cg i j),?_,?_⟩
      · intro i j V p hp y hy h
        exact (hf i j V p hp y hy h).add (hg i j V p hp y hy h)
      · intro i j m x h
        simp only [Pi.add_apply, ← df i j m x h, ← dg i j m x h]
        ring
    smul_mem' := by
      rintro t a ⟨f,cf,hf,df⟩
      refine ⟨fun i j x => t * f i j x,fun i j => continuousOn_const.mul (cf i j),?_,?_⟩
      · intro i j V p hp y hy h
        exact (hf i j V p hp y hy h).const_mul t
      · intro i j m x h
        simp only [Pi.smul_apply,smul_eq_mul, ← df i j m x h]
        ring }
  change d ∈ S
  by_contra hn
  obtain ⟨P,nz,ker⟩ := Submodule.exists_le_ker_of_notMem hn
  exact nz (tests P fun _ f cf hf df => ker ⟨f,cf,hf,df⟩)

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R2_H1_R2.H2 := by
  intro top atlas dual trace n k X hX u hu su zu period0
  obtain ⟨z,hz,zz,nz⟩ := top n k X hX
  obtain ⟨δ,pos,cap⟩ := dual n k X hX
  obtain ⟨r,U,op,cov,ct,small,balls⟩ := atlas n k X hX δ pos
  obtain ⟨l,t,ht,zt,nt,hit,onto⟩ := cap r U op cov ct small z hz zz nz
  obtain ⟨d,coc,hom⟩ := onto u hu zu
  let D := fun i j m => (d i j m : ℂ)
  have closed : ∀ i j a b, ∀ x ∈ X ∩ U i ∩ U j ∩ U a ∩ U b,
      D j a b - D i a b + D i j b - D i j a = 0 := by
    intro i j a b x hx
    simpa only [D,Rat.cast_sub,Rat.cast_add,Rat.cast_zero] using
      congrArg (fun q : ℚ => (q : ℂ)) (coc i j a b x hx)
  let face : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
    ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val, by omega⟩ : Fin (2*k+3))),
      _root_.stdSimplex.continuous_map _⟩
  let v := fun (s : Simplex (2*k+2) (HSpace n)) (i : Fin (2*k+3)) =>
    l (s (_root_.stdSimplex.vertex i))
  let w : Chain (2*k) (HSpace n) :=
    ∑ s ∈ t.support, (t s * d (v s 0) (v s 1) (v s 2)) •
      Finsupp.single (s.comp face) (1:ℚ)
  obtain ⟨b,hb,eb⟩ := hom
  change boundary (2*k) b = u - w at eb
  have hol : ∃ f : Fin r → Fin r → HSpace n → ℂ,
      (∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j)) ∧
      (∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
        ∀ y ∈ V, projPt (g y) ∈ U i ∩ U j →
          DifferentiableAt ℂ (fun p => f i j (projPt (g p))) y) ∧
      ∀ i j a, ∀ x ∈ X ∩ U i ∩ U j ∩ U a,
        f j a x - f i a x + f i j x = D i j a := by
    apply separate (k:=k)
    intro P hP
    obtain ⟨L,zero,realize,pair⟩ := trace n k X hX r U l t op cov ct balls ht zt nt hit P hP
    have pairing : P D = L w :=
      (pair D closed).trans (read_sum face (fun s => v s 0) (fun s => v s 1)
        (fun s => v s 2) t d L).symm
    have val := zero b hb
    rw [eb,map_sub,sub_eq_zero] at val
    rw [pairing,← val]
    rcases realize with h | ⟨ω,hω,eval⟩
    · rw [h]; rfl
    · exact (eval u hu su zu).trans (period0 ω hω)
  obtain ⟨f,cf,hf,df⟩ := hol
  refine ⟨r,U,l,t,D,f,op,cov,ct,ht,zt,nt,hit,cf,hf,df,?_⟩
  intro _ _ L hL
  have e := hL b hb
  rw [eb,map_sub,sub_eq_zero] at e
  exact (read_sum_rat face (fun s => v s 0) (fun s => v s 1) (fun s => v s 2)
    t d L).symm.trans (congrArg (fun q : ℚ => (q : ℂ)) e.symm)

end OMA.R_wp_hodge_conjecture_R2_H1_R2_H2_R1
