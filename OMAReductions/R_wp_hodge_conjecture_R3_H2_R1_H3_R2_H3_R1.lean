import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H3.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H3
-- Credit: @William7743

/-!
# Geometric transfer, simultaneous detection, and supported correction

For the chosen center t, H1 realizes the transfer by actual chain maps
in a neighborhood of any smooth section satisfying a projection avoidance
criterion. H2 constructs one section which detects all diagonal periods
in every positive power and in every smooth specialization dominated by
that section. H3 turns this period criterion into the required support
inclusion by rational separation. These are three independent statements.
This is one step in the reduction by @William7743, following @Falcury,
@zxcipo753 and @Hennyrick.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H3_R1
open OMA.S_wp_hodge_conjecture Set Function Module
open scoped Classical BigOperators ContDiff Topology

def H1 : Prop :=
  let p := fun n d k (X A : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let B := fun Y => Submodule.span ℚ {x : C | ∃ b, ChainIn Y b ∧ boundary (2*k) b=x}
    let S := B X ⊔ Submodule.span ℚ {x : C | ∃ V ⊆ X, SmallSupport n k V ∧ ChainIn V x ∧ IsCycle x}
    let W := Submodule.span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest X d k η → period η x=0}
    (W,S,B A,B X)
  let sg := fun n (X : Set (HSpace n)) (r : ℕ) =>
    let N := (n+1)^r-1
    let a : Fin (N+1) ≃ (Fin r → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow r (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin r → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ q, x q (a i q,a j q)}
  let E := {x | ∃ z : Fin 3 → ℂ, z ≠ 0 ∧ projPt z = x ∧ z 0^3 + z 1^3 + z 2^3 = 0}
  ∀ n d X, SmoothProj n d X → ∀ k, k ≤ d →
    let t := max k (d-k)+1
    let A := sg 2 E (4*t+1)
    let N := 3^(4*t+1)-1
    ∀ D ⊆ A, SmoothProj N (2*t) D →
    (∀ W : Set (HSpace (4*t+1)), SmoothProj (4*t+1) (2*t) W →
      ∃ Q : HChartSpace (N+1) →L[ℂ] HChartSpace (4*t+1+1),
      ∀ z, z ≠ 0 → projPt z ∈ A → projPt z ∉ D → Q z ≠ 0 ∧ projPt (Q z) ∉ W) →
    ∃ Y ⊆ A, SmoothProj N (2*t) Y ∧
    let R := p n d k X X
    let T := p N (2*t) t Y A
    ∃ (I : Chain (2*k) (HSpace n) →ₗ[ℚ] Chain (2*t) (HSpace N))
        (P : Chain (2*t) (HSpace N) →ₗ[ℚ] Chain (2*k) (HSpace n)),
        (∀ c ∈ R.1, I c ∈ T.1 ⊓ T.2.2.1 ∧ P (I c)-c ∈ R.2.2.2) ∧
          (∀ y ∈ T.2.1, P y ∈ R.2.1) ∧
    ∀ m, 0 < m →
    let n := (N+1)^m-1
    let W := sg N A m
    let B := sg N D m
    let Z := sg N Y m
    SmoothProj n (m*(4*t+1)) W ∧ SmoothProj n (2*(m*t)) Z ∧ Z ⊆ W ∧
    ∀ j, ∀ c : Chain j (HSpace n), ChainIn Z c → IsSmoothChain c → IsCycle c →
      ∃ a, ChainIn B a ∧ IsSmoothChain a ∧ IsCycle a ∧ ∃ b, ChainIn W b ∧ boundary j b=c-a

def H2 : Prop :=
  let sg := fun n (X : Set (HSpace n)) (r : ℕ) =>
    let N := (n+1)^r-1
    let a : Fin (N+1) ≃ (Fin r → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow r (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin r → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ q, x q (a i q,a j q)}
  let E := {x | ∃ z : Fin 3 → ℂ, z ≠ 0 ∧ projPt z = x ∧ z 0^3 + z 1^3 + z 2^3 = 0}
  ∀ t : ℕ, 0 < t →
    let A := sg 2 E (4*t+1)
    let N := 3^(4*t+1)-1
    ∃ D ⊆ A, SmoothProj N (2*t) D ∧
    (∀ W : Set (HSpace (4*t+1)), SmoothProj (4*t+1) (2*t) W →
      ∃ Q : HChartSpace (N+1) →L[ℂ] HChartSpace (4*t+1+1),
      ∀ z, z ≠ 0 → projPt z ∈ A → projPt z ∉ D → Q z ≠ 0 ∧ projPt (Q z) ∉ W) ∧
    ∀ m, 0 < m →
    let n := (N+1)^m-1
    let W := sg N A m
    let B := sg N D m
    let r := m*(4*t+1)
    let k := m*t
    ∀ Z ⊆ W, SmoothProj n (2*k) Z →
    (∀ j, ∀ c : Chain j (HSpace n), ChainIn Z c → IsSmoothChain c → IsCycle c →
      ∃ a, ChainIn B a ∧ IsSmoothChain a ∧ IsCycle a ∧ ∃ b, ChainIn W b ∧ boundary j b=c-a) →
    ∀ η : AmbientForm (HSpace n) (2*k), ((∀ l : ℕ, ContDiff ℝ l η) ∧ ∀ (U : Set (HChartSpace r)) g, HolLiftInto W U g → ∀ x ∈ U,
      let f := fun u => projPt (g u)
      let D := fderiv ℝ f x
      (∀ v : Fin (2*k+1) → HChartSpace r, extDeriv η (f x) (D ∘ v) = 0) ∧
      ∀ z : ℂ, ‖z‖=1 → ∀ v : Fin (2*k) → HChartSpace r,
        η (f x) (fun i => D (z • v i)) = z^k * star z^k * η (f x) (D ∘ v)) →
    let C := Chain (2*k) (HSpace n)
    let S := Submodule.span ℚ {x : C | ∃ b, ChainIn Z b ∧ boundary (2*k) b=x} ⊔
      Submodule.span ℚ {x : C | ∃ V ⊆ Z, SmallSupport n k V ∧ ChainIn V x ∧ IsCycle x}
    let T := Submodule.span ℚ {x : C | ChainIn Z x ∧ IsSmoothChain x ∧ IsCycle x}
    (∀ c ∈ T, c ∈ S → period η c=0) → ∀ c ∈ T, period η c=0

def H3 : Prop :=
  ∀ n r k, ∀ W Z : Set (HSpace n), SmoothProj n r W → SmoothProj n (2*k) Z → Z ⊆ W →
    let C := Chain (2*k) (HSpace n)
    let B := fun X => Submodule.span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
    let S := B Z ⊔
      Submodule.span ℚ {x : C | ∃ V ⊆ Z, SmallSupport n k V ∧ ChainIn V x ∧ IsCycle x}
    let T := Submodule.span ℚ {x : C | ChainIn Z x ∧ IsSmoothChain x ∧ IsCycle x}
    let U := Submodule.span ℚ {x : C | ChainIn Z x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest Z (2*k) k η → period η x=0}
    (∀ η : AmbientForm (HSpace n) (2*k), ((∀ l : ℕ, ContDiff ℝ l η) ∧
      ∀ (V : Set (HChartSpace r)) g, HolLiftInto W V g → ∀ x ∈ V,
        let f := fun u => projPt (g u)
        let D := fderiv ℝ f x
        (∀ v : Fin (2*k+1) → HChartSpace r, extDeriv η (f x) (D ∘ v) = 0) ∧
        ∀ z : ℂ, ‖z‖=1 → ∀ v : Fin (2*k) → HChartSpace r,
          η (f x) (fun i => D (z • v i)) = z^k * star z^k * η (f x) (D ∘ v)) →
      (∀ c ∈ T, c ∈ S → period η c=0) → ∀ c ∈ T, period η c=0) →
    U ≤ B W ⊔ (U ⊓ S)

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2.H3 := by
  intro move detect correct n d X sx k le
  let t := max k (d-k)+1
  have p : 0 < t := Nat.succ_pos _
  obtain ⟨D,i,s,a,h⟩ := detect t p
  obtain ⟨Y,l,y,I,P,f,g,motion⟩ := move n d X sx k le D i s a
  refine ⟨t,p,Y,l,y,I,P,f,g,?_⟩
  intro m u
  obtain ⟨sw,sz,sub,b⟩ := motion m u
  dsimp only
  rw [show m*(2*t) = 2*(m*t) by ring]
  exact correct _ _ _ _ _ sw sz sub (h m u _ sub sz b)
end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H3_R1
