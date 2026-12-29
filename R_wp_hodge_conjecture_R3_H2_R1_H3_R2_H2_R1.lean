import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H2
-- Credit: @William7743

/-!
# Complementary tests and ranks of the lowering operators

H1 obtains two rational diagonal directions and a family of tests
for complementary diagonal cochains vanishing on small supports.
H2 uses the actual Segre powers. Given those directions it constructs
operators whose lowering rank is bounded by the defect plus the number
of tests, for every such family. It needs no upper-half degree condition.
H3 builds a perfect pairing from the rank bound by aligning the kernels
of two maps to spaces of the prescribed size.

Statement by @Hennyrick, reductions by @zxcipo753, @Falcury and
@William7743. This argument concerns the second hypothesis of the
relative middle-degree reduction. General algebraicity remains open.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1
open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped Classical BigOperators

def H1 : Prop :=
  let p := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest X d k η → period η x=0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
    let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
    let T := fun f : Dual ℚ C => B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k*star z^k*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
    (finrank ℚ (W.map B.mkQ),finrank ℚ (W.map S.mkQ),
      ∃ e ∈ W ⊓ S, ∃ t ∈ W, ∃ u f, T u ∧ T f ∧ u e=1 ∧ u t=0 ∧ f t=1 ∧ S ≤ f.ker,
      fun r => ∃ L : Dual ℚ C →ₗ[ℚ] (Fin r → ℚ),
        ∀ f, T f → S ≤ f.ker → L f=0 → ∀ x, ChainIn X x → IsCycle x → f x=0)
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d, d ≤ 2*k →
  let Y := fun m : ℕ =>
    let N := (n+1)^m-1
    let a : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i,j)=∏ t, x t (a i t,a j t)}
  let δ := (p n d k X).2.1
  (0 < δ → 0 < d ∧ (p _ (1*d) (1*k) (Y 1)).2.2.1) ∧
  (0 < d → (p n d (d-k) X).2.2.2 δ) ∧
  ∀ m > 0, SmoothProj ((n+1)^m-1) (m*d) (Y m)

def H2 : Prop :=
  let p := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest X d k η → period η x=0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
    let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
    let T := fun f : Dual ℚ C => B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k*star z^k*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
    (finrank ℚ (W.map B.mkQ),finrank ℚ (W.map S.mkQ),
      ∃ e ∈ W ⊓ S, ∃ t ∈ W, ∃ u f, T u ∧ T f ∧ u e=1 ∧ u t=0 ∧ f t=1 ∧ S ≤ f.ker,
      fun r => ∃ L : Dual ℚ C →ₗ[ℚ] (Fin r → ℚ),
        ∀ f, T f → S ≤ f.ker → L f=0 → ∀ x, ChainIn X x → IsCycle x → f x=0)
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let Y := fun m : ℕ =>
    let N := (n+1)^m-1
    let a : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i,j)=∏ t, x t (a i t,a j t)}
  let z := fun m => p _ (m*d) (m*k) (Y m)
  (z 1).2.2.1 →
  ∃ u : ℕ → ℕ, u 0=1 ∧ ∀ m > 0,
    (z m).1 = ∑ i ∈ Finset.range (m+1), m.choose i*2^i*u (m-i) ∧
    let I := Fin (z m).1
    ∃ (w : I → ℤ) (D U : Module.End ℚ (I → ℚ)),
      (∀ r, (p _ (m*d) (m*(d-k)) (Y m)).2.2.2 r → finrank ℚ D.range ≤ (z m).2.1+r) ∧
      (∀ x y, ∑ i, D x i*y i = ∑ i, x i*U y i) ∧
      (∀ x i, U (D x) i=D (U x) i+w i*x i) ∧
      (∀ x, (∀ i, -2<w i → x i=0) → ∀ i, 0<w i → U x i=0) ∧
      Fintype.card {i // -2<w i ∧ w i≤0} =
        ∑ i ∈ Finset.range (m+1), m.choose i*i.choose (i/2)*u (m-i)

def H3 : Prop :=
  ∀ h b : ℕ, ∀ D : Module.End ℚ (Fin h → ℚ),
    finrank ℚ D.range ≤ 2*b →
    ∃ (L : (Fin h → ℚ) ≃ₗ[ℚ] Dual ℚ (Fin h → ℚ)) (A : Submodule ℚ (Fin h → ℚ)),
      h ≤ finrank ℚ A + b ∧ ∀ x ∈ A, ∀ y ∈ A, L (D x) y = 0

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2.H2 := by
  intro dir estimate pair n d X s k l p z h a b
  obtain ⟨pos,base⟩ := (dir n d X s k l a).1 b
  obtain ⟨u,f,t⟩ := estimate n d X s k l base
  refine ⟨u,?_,?_⟩
  · intro j
    by_cases h₀ : j=0
    · subst j
      simp [h,f]
    simp only [h,if_neg h₀]
    exact (t j (Nat.pos_of_ne_zero h₀)).1
  intro m v
  let N := (n+1)^m-1
  let E : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
    (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
  let Y := {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
    ∀ i j, y (i,j)=∏ r, x r (E i r,E j r)}
  have j := Nat.mul_le_mul_left m l
  have g : m*d ≤ 2*(m*k) := (Nat.mul_le_mul_left m a).trans_eq (by ring)
  obtain ⟨w,D,U,r,q,y,c,i⟩ := (t m v).2
  have e : finrank ℚ D.range ≤ 2*(z m).2 := by
    rw [two_mul]
    apply r
    rw [Nat.mul_sub]
    exact (dir N (m*d) Y ((dir n d X s k l a).2.2 m v) (m*k) j g).2.1 (Nat.mul_pos v pos)
  obtain ⟨L,A,x,o⟩ := pair _ _ D e
  dsimp only
  rw [show h m = (z m).1 from if_neg v.ne']
  exact ⟨w,D,U,L,A,x,o,q,y,c,i⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1
