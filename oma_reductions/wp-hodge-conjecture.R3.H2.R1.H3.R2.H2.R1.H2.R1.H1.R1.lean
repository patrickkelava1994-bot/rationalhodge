import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1
import Mathlib

/-!
# Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H2.R1.H1.R1

Separates the Two-Tate Künneth binomial inversion identity (`R3.H2.R1.H3.R2.H2.R1.H2.R1.H1`) into:
1. `H1`: Purely combinatorial signed binomial inversion on arbitrary nonnegative sequences `f`
   with `f 0 = 1` (proved unconditionally via `Nat.choose_mul` and `add_pow`).
2. `H2`: Nonnegativity of the signed Two-Tate Künneth residual multiplicity sequence on Segre
   powers `Y r` whenever the base variety exhibits a polarized defect witness.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1

open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped Classical BigOperators

/-- Purely combinatorial signed binomial inversion recovering `f m` from its nonnegative
Two-Tate residual counts `U r = ∑ j ≤ r, C(r, j) (-2)^(r - j) f j`. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ), f 0 = 1 →
    let U : ℕ → ℤ := fun r => ∑ j ∈ Finset.range (r + 1),
      (r.choose j : ℤ) * (-2 : ℤ) ^ (r - j) * (f j : ℤ)
    ∀ m : ℕ, (∀ r ≤ m, 0 ≤ U r) →
      f m = ∑ i ∈ Finset.range (m + 1), m.choose i * 2 ^ i * Int.toNat (U (m - i))

/-- Nonnegativity of the signed Two-Tate Künneth residual multiplicity sequence on Segre
powers `Y r` whenever the base variety has a polarized algebraic/Hodge defect direction. -/
def H2 : Prop :=
  let p := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2 * k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest X d k η → period η x = 0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2 * k) b = x}
    let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
    let T := fun f : Dual ℚ C => B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2 * k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v) = 0) ∧ ∀ z : ℂ, ‖z‖ = 1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z ^ k * star z ^ k * η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x : ℂ) = period η x
    (finrank ℚ (W.map B.mkQ),
      ∃ e ∈ W ⊓ S, ∃ t ∈ W, ∃ u f, T u ∧ T f ∧ u e = 1 ∧ u t = 0 ∧ f t = 1 ∧ S ≤ f.ker)
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let Y := fun m : ℕ =>
    let N := (n + 1) ^ m - 1
    let a : Fin (N + 1) ≃ (Fin m → Fin (n + 1)) := Fintype.equivOfCardEq
      (by simp [N, Nat.sub_add_cancel (Nat.one_le_pow m (n + 1) (by omega))])
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i, j) = ∏ t, x t (a i t, a j t)}
  let z := fun m => p _ (m * d) (m * k) (Y m)
  (z 1).2 →
  ∀ r : ℕ, 0 ≤ ∑ j ∈ Finset.range (r + 1),
    (r.choose j : ℤ) * (-2 : ℤ) ^ (r - j) * if j = 0 then 1 else ((z j).1 : ℤ)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro hInv hNonneg n d X hX k hk Y z _ hbase m hm
  let f : ℕ → ℕ := fun r => if r = 0 then 1 else (z r).1
  have hf0 : f 0 = 1 := rfl
  have hcast : ∀ j : ℕ, (if j = 0 then (1 : ℤ) else ((z j).1 : ℤ)) = (f j : ℤ) := by
    intro j; by_cases hj : j = 0 <;> simp [f, hj]
  have hpos : ∀ r ≤ m, 0 ≤ ∑ j ∈ Finset.range (r + 1),
      (r.choose j : ℤ) * (-2 : ℤ) ^ (r - j) * (f j : ℤ) := by
    intro r _
    have hr := hNonneg n d X hX k hk hbase r
    have hsum : (∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℤ) * (-2 : ℤ) ^ (r - j) * (f j : ℤ)) =
        ∑ j ∈ Finset.range (r + 1),
          (r.choose j : ℤ) * (-2 : ℤ) ^ (r - j) *
            if j = 0 then 1 else ((z j).1 : ℤ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcast j]
    exact hsum.symm ▸ hr
  have hres := hInv f hf0 m hpos
  have hfm : f m = (z m).1 := if_neg (Nat.pos_iff_ne_zero.mp hm)
  rw [← hfm, hres]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcast j]

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1
