import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H3_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H3.R1.H3.R1 of step
-- wp-hodge-conjecture.R3.H2.R1.H3.R2.H3.R1.H3

/-!
# Degree-Zero Split, Algebraic Smoothing, and Ambient Hodge-de Rham Separation

Decomposes `OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H3_R1.H3` into three independent steps:
1. `H1`: Degree-zero (`k = 0`) case of `R3.H2.R1.H3.R2.H3.R1.H3` on connected `SmoothProj n 0 Z`.
2. `H2`: Positive-degree (`1 ≤ k`) algebraic-cycle Hodge smoothing on `SmoothProj n (2 * k) Z`:
   `T ⊓ S ≤ B Z ⊔ (U ⊓ S)`.
3. `H3`: Positive-degree (`1 ≤ k`) ambient `(p, q)` period separation on `Z ⊆ W`: any diagonal
   cycle `u ∈ U` outside `B W ⊔ (U ⊓ S)` is separated from `U ⊓ S` by a smooth closed
   `(k, k)`-form `η` on `W` (vanishing on `T ⊓ B Z`) plus finitely many `OffDiagonalTest Z (2*k) k`
   forms `ω_j`.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H3_R1_H3_R1

open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped Classical BigOperators

private noncomputable def periodLinear {n j : ℕ} (ω : AmbientForm (HSpace n) j) :
    Chain j (HSpace n) →ₗ[ℚ] ℂ where
  toFun c := period ω c
  map_add' c₁ c₂ := by
    unfold period
    refine Finsupp.sum_add_index' (fun _ => by simp) (fun _ q₁ q₂ => ?_)
    push_cast
    ring
  map_smul' q c := by
    unfold period
    change (q • c).sum (fun s a => (a : ℂ) * simplexPeriod ω s) =
      (q : ℂ) * c.sum (fun s a => (a : ℂ) * simplexPeriod ω s)
    rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [smul_eq_mul]
    push_cast
    ring

private lemma period_eq_zero_of_mem_U {n k : ℕ} {Z : Set (HSpace n)}
    {ω : AmbientForm (HSpace n) (2 * k)} (hω : OffDiagonalTest Z (2 * k) k ω)
    {v : Chain (2 * k) (HSpace n)}
    (hv : v ∈ Submodule.span ℚ {x : Chain (2 * k) (HSpace n) |
      ChainIn Z x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest Z (2 * k) k η → period η x = 0}) :
    period ω v = 0 := by
  change periodLinear ω v = 0
  have hle : Submodule.span ℚ {x : Chain (2 * k) (HSpace n) |
      ChainIn Z x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest Z (2 * k) k η → period η x = 0} ≤
      LinearMap.ker (periodLinear ω) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨_, _, _, hper⟩
    exact LinearMap.mem_ker.mpr (hper ω hω)
  exact LinearMap.mem_ker.mp (hle hv)

/-- Degree-zero (`k = 0`) case of `R3.H2.R1.H3.R2.H3.R1.H3`. -/
def H1 : Prop :=
  ∀ n r (W Z : Set (HSpace n)), SmoothProj n r W → SmoothProj n (2*0) Z → Z ⊆ W →
    let C := Chain (2*0) (HSpace n)
    let B := fun X => span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*0) b = x}
    let S := B Z ⊔ span ℚ {x : C | ∃ V ⊆ Z, SmallSupport n 0 V ∧ ChainIn V x ∧ IsCycle x}
    let T := span ℚ {x : C | ChainIn Z x ∧ IsSmoothChain x ∧ IsCycle x}
    let U := span ℚ {x : C | ChainIn Z x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest Z (2*0) 0 η → period η x = 0}
    (∀ η : AmbientForm (HSpace n) (2*0), ((∀ l : ℕ, ContDiff ℝ l η) ∧
      ∀ (V : Set (HChartSpace r)) g, HolLiftInto W V g → ∀ x ∈ V,
        let f := fun u => projPt (g u)
        let D := fderiv ℝ f x
        (∀ v : Fin (2*0+1) → HChartSpace r, extDeriv η (f x) (D ∘ v) = 0) ∧
        ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*0) → HChartSpace r,
          η (f x) (fun i => D (z • v i)) = z^0 * star z^0 * η (f x) (D ∘ v)) →
      (∀ c ∈ T, c ∈ S → period η c = 0) → ∀ c ∈ T, period η c = 0) →
    U ≤ B W ⊔ (U ⊓ S)

/-- Positive-degree (`1 ≤ k`) smooth diagonal representative lemma for algebraic cycles in `S`. -/
def H2 : Prop :=
  ∀ n k, 1 ≤ k → ∀ Z : Set (HSpace n), SmoothProj n (2*k) Z →
    let C := Chain (2*k) (HSpace n)
    let B := fun X => span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b = x}
    let S := B Z ⊔ span ℚ {x : C | ∃ V ⊆ Z, SmallSupport n k V ∧ ChainIn V x ∧ IsCycle x}
    let T := span ℚ {x : C | ChainIn Z x ∧ IsSmoothChain x ∧ IsCycle x}
    let U := span ℚ {x : C | ChainIn Z x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest Z (2*k) k η → period η x = 0}
    T ⊓ S ≤ B Z ⊔ (U ⊓ S)

/-- Positive-degree (`1 ≤ k`) ambient Hodge-de Rham period separation. -/
def H3 : Prop :=
  ∀ n r k, 1 ≤ k → ∀ (W Z : Set (HSpace n)), SmoothProj n r W → SmoothProj n (2*k) Z → Z ⊆ W →
    let C := Chain (2*k) (HSpace n)
    let B := fun X => span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b = x}
    let S := B Z ⊔ span ℚ {x : C | ∃ V ⊆ Z, SmallSupport n k V ∧ ChainIn V x ∧ IsCycle x}
    let T := span ℚ {x : C | ChainIn Z x ∧ IsSmoothChain x ∧ IsCycle x}
    let U := span ℚ {x : C | ChainIn Z x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest Z (2*k) k η → period η x = 0}
    ∀ u ∈ U, u ∉ B W ⊔ (U ⊓ S) →
      ∃ (η : AmbientForm (HSpace n) (2*k)) (m : ℕ) (ω : Fin m → AmbientForm (HSpace n) (2*k)),
        ((∀ l : ℕ, ContDiff ℝ l η) ∧ ∀ (V : Set (HChartSpace r)) g, HolLiftInto W V g → ∀ x ∈ V,
          let f := fun u => projPt (g u)
          let D := fderiv ℝ f x
          (∀ v : Fin (2*k+1) → HChartSpace r, extDeriv η (f x) (D ∘ v) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace r,
            η (f x) (fun i => D (z • v i)) = z^k * star z^k * η (f x) (D ∘ v)) ∧
        (∀ j, OffDiagonalTest Z (2*k) k (ω j)) ∧
        (∀ b ∈ T ⊓ B Z, period η b = 0) ∧
        (∀ v ∈ U ⊓ S, period η v + ∑ j, period (ω j) v = 0) ∧
        period η u + ∑ j, period (ω j) u ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H3_R1.H3 := by
  intro hZero hSmooth hSep n r k W Z hW hZ hZW
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact hZero n r W Z hW hZ hZW
  · dsimp only
    intro hDetect u hu
    by_contra hu_not
    let C := Chain (2*k) (HSpace n)
    let B := fun X => span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b = x}
    let S := B Z ⊔ span ℚ {x : C | ∃ V ⊆ Z, SmallSupport n k V ∧ ChainIn V x ∧ IsCycle x}
    let T := span ℚ {x : C | ChainIn Z x ∧ IsSmoothChain x ∧ IsCycle x}
    let U := span ℚ {x : C | ChainIn Z x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest Z (2*k) k η → period η x = 0}
    have hU_le_T : U ≤ T :=
      span_mono fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩
    obtain ⟨η, m, ω, hη_test, hω_test, hη_bdry, hsep_US, hsep_u⟩ :=
      hSep n r k hkpos W Z hW hZ hZW u hu hu_not
    have hη_van_S : ∀ c ∈ T, c ∈ S → period η c = 0 := by
      intro c hcT hcS
      have hmem : c ∈ B Z ⊔ (U ⊓ S) := hSmooth n k hkpos Z hZ ⟨hcT, hcS⟩
      obtain ⟨b, hbB, v, hvUS, hbveq⟩ := Submodule.mem_sup.mp hmem
      have hvT : v ∈ T := hU_le_T hvUS.1
      have hbT : b ∈ T := by
        have hsub : b + v - v ∈ T := T.sub_mem (hbveq.symm ▸ hcT) hvT
        simpa [add_sub_cancel_right] using hsub
      have hη_b : period η b = 0 := hη_bdry b ⟨hbT, hbB⟩
      have hω_v : (∑ j : Fin m, period (ω j) v) = 0 :=
        Finset.sum_eq_zero fun j _ => period_eq_zero_of_mem_U (hω_test j) hvUS.1
      have hη_v : period η v = 0 := by
        have hv0 := hsep_US v hvUS
        rw [hω_v, add_zero] at hv0
        exact hv0
      rw [← hbveq]
      change periodLinear η (b + v) = 0
      rw [map_add]
      change period η b + period η v = 0
      rw [hη_b, hη_v, add_zero]
    have hη_u : period η u = 0 := hDetect η hη_test hη_van_S u (hU_le_T hu)
    have hω_u : (∑ j : Fin m, period (ω j) u) = 0 :=
      Finset.sum_eq_zero fun j _ => period_eq_zero_of_mem_U (hω_test j) hu
    apply hsep_u
    rw [hη_u, hω_u, add_zero]

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H3_R1_H3_R1
