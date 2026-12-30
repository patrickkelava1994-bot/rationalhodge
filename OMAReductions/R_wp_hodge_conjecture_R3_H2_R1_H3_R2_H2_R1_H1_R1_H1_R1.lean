import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H1_R1
import Mathlib

/-!
# Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H1.R1.H1.R1

Factors the polarized algebraic `(k,k)`-pair existence (`R3.H2.R1.H3.R2.H2.R1.H1.R1.H1`) into:
1. `H1`: Global Chern-normalized Fubini-Study closed `(k,k)`-form on `HSpace n` for every
   `n : ℕ` and `0 < k`, satisfying `ContDiff ℝ r`, closedness and `(k,k)` rotation type on all
   holomorphic lifts, Stokes annihilation on smooth projective boundaries, and exact pointwise
   calibration `k! / π^k` on every orthonormal `k`-frame.
2. `H2`: Bertini `k`-section cycle and rational Chern-period realization: given any smooth
   projective `d`-fold `X` (`0 < d`, `k ≤ d ≤ 2k`) and any closed `(k,k)`-form `η` calibrated
   by `k! / π^k` on orthonormal `k`-frames, produce `e ∈ W ⊓ S` and a rational boundary-vanishing
   functional `u` with `u e ≠ 0` matching `period η` on all smooth cycles in `X`.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1

open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped Classical BigOperators

/-- Existence of the global Chern-normalized Fubini-Study closed `(k,k)`-form on `HSpace n`
with Stokes boundary annihilation and orthonormal `k`-frame calibration `k! / π^k`. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 0 < k →
    ∃ η : AmbientForm (HSpace n) (2 * k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧
      (∀ (d : ℕ) (X : Set (HSpace n)) (U : Set (HChartSpace d)) g, HolLiftInto X U g →
        ∀ x ∈ U,
          let a := fun y => projPt (g y)
          let D := fderiv ℝ a x
          (∀ v, extDeriv η (a x) (D ∘ v) = 0) ∧ ∀ z : ℂ, ‖z‖ = 1 → ∀ v,
            η (a x) (fun i => D (z • v i)) = z ^ k * star z ^ k * η (a x) (D ∘ v)) ∧
      (∀ (d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → k ≤ d →
        ∀ b : Chain (2 * k + 1) (HSpace n), ChainIn X b → IsSmoothChain (boundary (2 * k) b) →
          period η (boundary (2 * k) b) = 0) ∧
      (∀ (z₀ : Fin (n + 1) → ℂ) (w : Fin k → Fin (n + 1) → ℂ),
        (∑ j, z₀ j * star (z₀ j)) = 1 →
        (∀ a, (∑ j, w a j * star (z₀ j)) = 0) →
        (∀ a b, (∑ j, w a j * star (w b j)) = if a = b then 1 else 0) →
        η (projPt z₀) (fun m : Fin (2 * k) =>
          fderiv ℝ (projPt (n := n)) z₀
            ((if m.val % 2 = 0 then (1 : ℂ) else Complex.I) •
              w ⟨m.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩)) =
          ((Nat.factorial k : ℝ) / Real.pi ^ k : ℂ))

/-- Bertini `k`-section cycle and rational Chern-period realization for any smooth projective
variety `X` (`0 < d`, `k ≤ d ≤ 2k`) paired against a calibrated closed `(k,k)`-form `η`. -/
def H2 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d, d ≤ 2 * k → 0 < d →
  let C := Chain (2 * k) (HSpace n)
  let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
    ∀ ω, OffDiagonalTest X d k ω → period ω x = 0}
  let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2 * k) b = x}
  let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
  ∀ η : AmbientForm (HSpace n) (2 * k),
    (∀ r : ℕ, ContDiff ℝ r η) →
    (∀ (d' : ℕ) (X' : Set (HSpace n)) (U : Set (HChartSpace d')) g, HolLiftInto X' U g →
      ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v) = 0) ∧ ∀ z : ℂ, ‖z‖ = 1 → ∀ v,
          η (a x) (fun i => D (z • v i)) = z ^ k * star z ^ k * η (a x) (D ∘ v)) →
    (∀ (z₀ : Fin (n + 1) → ℂ) (w : Fin k → Fin (n + 1) → ℂ),
      (∑ j, z₀ j * star (z₀ j)) = 1 →
      (∀ a, (∑ j, w a j * star (z₀ j)) = 0) →
      (∀ a b, (∑ j, w a j * star (w b j)) = if a = b then 1 else 0) →
      η (projPt z₀) (fun m : Fin (2 * k) =>
        fderiv ℝ (projPt (n := n)) z₀
          ((if m.val % 2 = 0 then (1 : ℂ) else Complex.I) •
            w ⟨m.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩)) =
        ((Nat.factorial k : ℝ) / Real.pi ^ k : ℂ)) →
    ∃ e ∈ W ⊓ S, ∃ u : Dual ℚ C, B ≤ u.ker ∧ u e ≠ 0 ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (u x : ℂ) = period η x

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H1_R1.H1 := by
  intro hFS hBertini n d X hX k hk hupper hd
  have hk_pos : 0 < k := by omega
  obtain ⟨η, hη_sm, hη_type, _, hη_cal⟩ := hFS n k hk_pos
  obtain ⟨e, heWS, u, huB, hue_ne, hu_per⟩ := hBertini n d X hX k hk hupper hd η hη_sm hη_type hη_cal
  let c : ℚ := (u e)⁻¹
  let u' : Dual ℚ (Chain (2 * k) (HSpace n)) := c • u
  let η' : AmbientForm (HSpace n) (2 * k) := fun P => (c : ℂ) • η P
  refine ⟨e, heWS, u', ⟨?_, η', ?_, ?_, ?_⟩, ?_⟩
  · intro b hb
    simp only [u', LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_mul]
    rw [huB hb, mul_zero]
  · intro r
    exact (hη_sm r).const_smul (c : ℂ)
  · intro U g hg x hx
    obtain ⟨hclosed, hrot⟩ := hη_type d X U g hg x hx
    refine ⟨?_, ?_⟩
    · intro v
      have heq : η' = (c : ℝ) • η := by
        funext P; ext w
        change (c : ℂ) * η P w = ((c : ℝ) : ℂ) * η P w
        push_cast; rfl
      rw [heq, extDeriv_smul]
      simp [hclosed v]
    · intro z hz v
      dsimp only [η', ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      rw [hrot z hz v]
      ring
  · intro x hx
    have hlin : period η' x = (c : ℂ) * period η x := by
      unfold period Finsupp.sum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs : simplexPeriod η' s = (c : ℂ) * simplexPeriod η s := by
        unfold simplexPeriod
        simp only [η', ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        exact MeasureTheory.integral_const_mul (c : ℂ) _
      dsimp only
      rw [hs]; ring
    rw [hlin, ← hu_per x hx]
    simp [u', LinearMap.smul_apply, smul_eq_mul]
  · simp [u', c, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hue_ne]

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1
