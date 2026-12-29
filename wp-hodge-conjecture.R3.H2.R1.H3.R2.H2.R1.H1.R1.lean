import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H1.R1 of step
-- wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H1

/-!
# Orthogonal decomposition of H1 into Segre smoothness, two-Tate directions, and Hard Lefschetz tests

Splits `OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1.H1` cleanly into three
independent subgoals:
* `H1`: Pure projective geometry — every `m`-fold Segre power `Y m` of a smooth
  projective variety `X` is smooth projective of dimension `m * d` (no cohomology
  or Hodge theory required).
* `H2`: Two-Tate direction extraction — a positive algebraic defect `0 < δ` in
  upper-half degree `d ≤ 2k` forces `0 < d` and yields an algebraic class `e`,
  a non-algebraic Hodge class `t`, and separating `(k, k)`-forms `u, f` on `Y 1`.
* `H3`: Complementary-degree Hard Lefschetz + Poincaré duality test bound
  `(p n d (d - k) X).2.2.2 δ` for `0 < d` and `d ≤ 2k`.
-/

set_option autoImplicit false

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H1_R1

open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped Classical BigOperators

/-- **H1 (Segre-power smoothness, pure projective geometry):**
    For any smooth projective variety `X` of dimension `d` in `ℙⁿ` and any `m > 0`,
    the `m`-fold Segre power `Y m` is smooth projective of dimension `m * d`. -/
def H1 : Prop :=
  ∀ n d X, SmoothProj n d X →
  let Y := fun m : ℕ =>
    let N := (n+1)^m-1
    let a : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i,j)=∏ t, x t (a i t,a j t)}
  ∀ m > 0, SmoothProj ((n+1)^m-1) (m*d) (Y m)

/-- **H2 (Two-Tate direction extraction from positive defect):**
    If `0 < δ = dim(W / S)` with `k ≤ d ≤ 2k`, then `0 < d` and `Y 1` carries
    an algebraic Hodge class `e ∈ W ⊓ S`, a Hodge class `t ∈ W`, and closed
    `(k, k)`-forms `u, f` with `u e = 1`, `u t = 0`, `f t = 1`, and `S ≤ ker f`. -/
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
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d, d ≤ 2*k →
  let Y := fun m : ℕ =>
    let N := (n+1)^m-1
    let a : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i,j)=∏ t, x t (a i t,a j t)}
  0 < (p n d k X).2.1 → 0 < d ∧ (p _ (1*d) (1*k) (Y 1)).2.2.1

/-- **H3 (Hard Lefschetz + Poincaré duality complementary test bound):**
    For `0 < d`, `k ≤ d ≤ 2k`, the space of complementary-degree `(d-k, d-k)`-forms
    vanishing on algebraic `(d-k)`-cycles is controlled by `δ = dim(W_k / S_k)` rational
    linear functionals. -/
def H3 : Prop :=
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
  0 < d → (p n d (d-k) X).2.2.2 (p n d k X).2.1

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1.H1 := by
  intro hSegre hDirs hTests n d X hX k hk hupper
  exact ⟨hDirs n d X hX k hk hupper, hTests n d X hX k hk hupper, hSegre n d X hX⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H1_R1

#print axioms OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H1_R1.main
