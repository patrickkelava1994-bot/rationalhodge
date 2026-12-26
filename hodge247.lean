import Mathlib

namespace Genus2HumbertH8RealMultiplicationAndThroughInfinityIntersection

/-- **Theorem 1 (Exact `ℤ[√2]` Real-Multiplication Endomorphism & Rosati Symmetry on `H_8`):**
    For EVERY period matrix `Ω = [[2z, w], [w, z]]` on the Humbert surface `H_8` over any
    `CommRing K`, the integral matrix `M = [[0, 1], [2, 0]]` satisfies:
      1. `M² = 2 I` (exact `ℤ[√2]` real multiplication);
      2. `Ω M` is symmetric (`(Ω M)₀₁ = (Ω M)₁₀`, exact Rosati self-adjointness)! -/
theorem humbert_H8_qsqrt2_endomorphism_and_rosati_symmetry
    {K : Type*} [CommRing K] (z w : K) :
    let M : Matrix (Fin 2) (Fin 2) K := !![0, 1; 2, 0]
    let Ω : Matrix (Fin 2) (Fin 2) K := !![2 * z, w; w, z]
    (M * M = !![2, 0; 0, 2]) ∧
    ((Ω * M) 0 1 = (Ω * M) 1 0) := by
  intro M Ω
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Ω, M, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- **Theorem 2 (Through-Infinity Siegel Involution `Ω ↦ -Ω⁻¹` Mapping `H_8 ↔ H_8^dual`):**
    Whenever `det Ω = 2 z² - w² ≠ 0`, setting `Ω_dual = !![-z / det, w / det; w / det, -2z / det]`
    satisfies `Ω * Ω_dual = -I` AND lies on the complementary dual Humbert sheet `z₃' = 2 z₁'`! -/
theorem siegel_through_infinity_involution_H8_to_dual
    {K : Type*} [Field K] (z w : K) (hdet : 2 * z ^ 2 - w ^ 2 ≠ 0) :
    let d := 2 * z ^ 2 - w ^ 2
    let Ω : Matrix (Fin 2) (Fin 2) K := !![2 * z, w; w, z]
    let Ω_dual : Matrix (Fin 2) (Fin 2) K := !![-z / d, w / d; w / d, -(2 * z) / d]
    (Ω * Ω_dual = !![-1, 0; 0, -1]) ∧
    (Ω_dual 1 1 = 2 * Ω_dual 0 0) := by
  intro d Ω Ω_dual
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ω, Ω_dual, d, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hdet] <;> ring
  · simp [Ω_dual, d]; ring

/-- **Theorem 3 (Exact Two-Component Algebraic Intersection Factorization of `H_8 ∩ H_8^dual`):**
    On the Göpel `ℙ³` image of `H_8` (`4 v₀ v₁ = (v₂ + v₃)²`) and its through-infinity Siegel dual
    `H_8^dual` (`4 v₀ v₂ = (v₁ + v₃)²`), ANY common intersection point `(v₀, v₁, v₂, v₃)` splits
    EXACTLY into two algebraic components:
      1. The self-dual symmetric conic `v₁ = v₂ ∧ 4 v₀ v₁ = (v₁ + v₃)²` (CM / split locus); OR
      2. The complementary linear-slice component `4 v₀ + v₁ + v₂ + 2 v₃ = 0`! -/
theorem humbert_H8_and_dual_intersection_factorization
    {K : Type*} [Field K] (v₀ v₁ v₂ v₃ : K)
    (hH8 : 4 * v₀ * v₁ = (v₂ + v₃) ^ 2)
    (hDual : 4 * v₀ * v₂ = (v₁ + v₃) ^ 2) :
    (v₁ = v₂ ∧ 4 * v₀ * v₁ = (v₁ + v₃) ^ 2) ∨
    (4 * v₀ + v₁ + v₂ + 2 * v₃ = 0) := by
  have hfac : (v₁ - v₂) * (4 * v₀ + v₁ + v₂ + 2 * v₃) = 0 := by
    linear_combination hH8 - hDual
  rcases mul_eq_zero.mp hfac with h12 | hlin
  · left
    have heq : v₁ = v₂ := sub_eq_zero.mp h12
    refine ⟨heq, ?_⟩
    rw [← heq] at hH8
    exact hH8
  · right
    exact hlin

end Genus2HumbertH8RealMultiplicationAndThroughInfinityIntersection

#print axioms Genus2HumbertH8RealMultiplicationAndThroughInfinityIntersection.humbert_H8_qsqrt2_endomorphism_and_rosati_symmetry
#print axioms Genus2HumbertH8RealMultiplicationAndThroughInfinityIntersection.siegel_through_infinity_involution_H8_to_dual
#print axioms Genus2HumbertH8RealMultiplicationAndThroughInfinityIntersection.humbert_H8_and_dual_intersection_factorization
