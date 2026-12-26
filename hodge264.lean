import Mathlib

namespace UniversalAllAlphaHeisenbergNonKummerK3

/-- 2-parameter Heisenberg-smoothed Non-Kummer K3 quartic `F_{ψ,α}(X)`. -/
def heisFAlpha {K : Type*} [CommRing K] (alpha psi x0 x1 x2 x3 : K) : K :=
  x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + alpha * (x0 ^ 2 * x1 ^ 2 + x2 ^ 2 * x3 ^ 2) -
    psi * x0 * x1 * x2 * x3

/-- Cubic discriminant of `a₀ + a₁ u + a₂ u² + a₃ u³`. -/
def cubicDisc {K : Type*} [CommRing K] (a0 a1 a2 a3 : K) : K :=
  a2 ^ 2 * a1 ^ 2 - 4 * a3 * a1 ^ 3 - 4 * a2 ^ 3 * a0 - 27 * a3 ^ 2 * a0 ^ 2 +
    18 * a3 * a2 * a1 * a0

/-- Physical 3-conifold cubic discriminant `Δ_phys(u; α)` and apparent factor `A_app(u; α)`. -/
def DphysAlpha {K : Type*} [CommRing K] (alpha u : K) : K :=
  (1 - 4 * (alpha + 2) ^ 2 * u) * (1 - 4 * (alpha - 2) ^ 2 * u) * (1 - 4 * (alpha ^ 2 - 4) * u)

def AappAlpha {K : Type*} [CommRing K] (alpha u : K) : K :=
  1 - 8 * (alpha ^ 2 - 4) * u

/-- **Theorem 1 (Universal All-`α` Three Quadric Splittings of `F_{ψ,α}`):**
    For ALL `(α, ψ)` over any `CommRing K`, `F_{ψ,α}` admits three exact quadric splittings
    whose binary-quadratic discriminants are `ψ² - 4(α+2)²`, `ψ² - 4(α-2)²`, and `ψ² - 4(α²-4)`. -/
theorem heisenberg_all_alpha_three_quadric_splittings
    {K : Type*} [CommRing K] (alpha psi x0 x1 x2 x3 : K) :
    let p := x0 * x1
    let q := x2 * x3
    (heisFAlpha alpha psi x0 x1 x2 x3 =
      (x0 ^ 2 - x1 ^ 2) ^ 2 + (x2 ^ 2 - x3 ^ 2) ^ 2 +
        ((alpha + 2) * p ^ 2 - psi * p * q + (alpha + 2) * q ^ 2)) ∧
    (heisFAlpha alpha psi x0 x1 x2 x3 =
      (x0 ^ 2 + x1 ^ 2) ^ 2 + (x2 ^ 2 + x3 ^ 2) ^ 2 +
        ((alpha - 2) * p ^ 2 - psi * p * q + (alpha - 2) * q ^ 2)) ∧
    (heisFAlpha alpha psi x0 x1 x2 x3 =
      (x0 ^ 2 - x1 ^ 2) ^ 2 + (x2 ^ 2 + x3 ^ 2) ^ 2 +
        ((alpha + 2) * p ^ 2 - psi * p * q + (alpha - 2) * q ^ 2)) := by
  intro p q
  unfold heisFAlpha
  dsimp only [p, q]
  exact ⟨by ring, by ring, by ring⟩

/-- **Theorem 2 (Universal All-`α` Cubic Expansion & Exact-Square Discriminant Law):**
    For EVERY `α`, `Δ_phys(u; α)` expands as `1 + a₁ u + a₂ u² + a₃ u³` with exact cubic
    discriminant `(8192 α (α² - 4))²` — a universal rational square! -/
theorem heisenberg_all_alpha_physical_discriminant_square_law
    {K : Type*} [CommRing K] (alpha u : K) :
    let a1 := -(12 * alpha ^ 2 + 16)
    let a2 := 48 * alpha ^ 4 - 128 * alpha ^ 2 - 256
    let a3 := -64 * alpha ^ 6 + 768 * alpha ^ 4 - 3072 * alpha ^ 2 + 4096
    (DphysAlpha alpha u = 1 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3) ∧
    (cubicDisc 1 a1 a2 a3 = (8192 * alpha * (alpha ^ 2 - 4)) ^ 2) := by
  intro a1 a2 a3
  unfold DphysAlpha cubicDisc
  dsimp only [a1, a2, a3]
  exact ⟨by ring, by ring⟩

/-- **Theorem 3 (Universal All-`α` Cleared-Denominator Abel Wronskian Identity):**
    For the entire 2-parameter Rank-4 Picard–Fuchs operator `L₄(u, θ; α)`, the exact
    cleared-denominator Wronskian relation
      `2 · p₃_inner = 10 · A_app · Δ_phys - 2 u · A_app' · Δ_phys + 5 u · A_app · Δ_phys'`
    holds identically for ALL `(α, u)`! -/
theorem heisenberg_all_alpha_abel_wronskian_cleared_identity
    {K : Type*} [CommRing K] (alpha u : K) :
    let p3_inner :=
      u ^ 4 * (5888 * alpha ^ 8 - 94208 * alpha ^ 6 + 565248 * alpha ^ 4 -
               1507328 * alpha ^ 2 + 1507328) +
      u ^ 3 * (-4256 * alpha ^ 6 + 32640 * alpha ^ 4 - 56832 * alpha ^ 2 - 22528) +
      u ^ 2 * (1104 * alpha ^ 4 - 2944 * alpha ^ 2 - 5888) +
      u * (8 - 122 * alpha ^ 2) + 5
    let Dphys' :=
      u ^ 2 * (-192 * alpha ^ 6 + 2304 * alpha ^ 4 - 9216 * alpha ^ 2 + 12288) +
      u * (96 * alpha ^ 4 - 256 * alpha ^ 2 - 512) - 12 * alpha ^ 2 - 16
    let Aapp' := 32 - 8 * alpha ^ 2
    2 * p3_inner =
      10 * AappAlpha alpha u * DphysAlpha alpha u -
      2 * u * Aapp' * DphysAlpha alpha u +
      5 * u * AappAlpha alpha u * Dphys' := by
  intro p3_inner Dphys' Aapp'
  unfold AappAlpha DphysAlpha
  dsimp only [p3_inner, Dphys', Aapp']
  ring

/-- **Theorem 4 (Boundary Specializations: Dwork K3 at `α = 0` & Degenerate Kummer Wall at `α = ±2`):** -/
theorem heisenberg_all_alpha_dwork_and_kummer_wall_limits {K : Type*} [CommRing K] (u : K) :
    (DphysAlpha 0 u = (1 - 16 * u) ^ 2 * (1 + 16 * u) ∧ AappAlpha 0 u = 1 + 32 * u) ∧
    (DphysAlpha 2 u = 1 - 64 * u ∧ AappAlpha 2 u = 1) ∧
    (DphysAlpha (-2) u = 1 - 64 * u ∧ AappAlpha (-2) u = 1) := by
  unfold DphysAlpha AappAlpha
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

end UniversalAllAlphaHeisenbergNonKummerK3

#print axioms UniversalAllAlphaHeisenbergNonKummerK3.heisenberg_all_alpha_three_quadric_splittings
#print axioms UniversalAllAlphaHeisenbergNonKummerK3.heisenberg_all_alpha_physical_discriminant_square_law
#print axioms UniversalAllAlphaHeisenbergNonKummerK3.heisenberg_all_alpha_abel_wronskian_cleared_identity
#print axioms UniversalAllAlphaHeisenbergNonKummerK3.heisenberg_all_alpha_dwork_and_kummer_wall_limits
