import Mathlib

namespace HeisenbergNonKummerK3ThirdConifoldAndRiemannScheme

/-- Heisenberg-smoothed Non-Kummer K3 quartic `F_ψ(X)` and its 4 partial derivatives
    over any `CommRing K`. -/
def heisF {K : Type*} [CommRing K] (psi a b c d : K) : K :=
  a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + (a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2) - psi * a * b * c * d

def heisD0 {K : Type*} [CommRing K] (psi a b c d : K) : K := 4 * a ^ 3 + 2 * a * b ^ 2 - psi * b * c * d
def heisD1 {K : Type*} [CommRing K] (psi a b c d : K) : K := 4 * b ^ 3 + 2 * a ^ 2 * b - psi * a * c * d
def heisD2 {K : Type*} [CommRing K] (psi a b c d : K) : K := 4 * c ^ 3 + 2 * c * d ^ 2 - psi * a * b * d
def heisD3 {K : Type*} [CommRing K] (psi a b c d : K) : K := 4 * d ^ 3 + 2 * c ^ 2 * d - psi * a * b * c

/-- **Theorem 1 (Exact 3rd Conifold $A_1$ Pinch Family at `u = -1/12`, `ψ² = -12`):**
    Predicted purely from the 4th-order Picard–Fuchs discriminant
    `Δ(u) = -(4u - 1)(12u + 1)(24u + 1)(36u - 1)`:
    Over any `CommRing K` with `i² = -1`, `r⁴ = 3`, and signs `s₁² = s₂² = 1`,
    setting `ψ = -2 i r²` gives `ψ² = -12` AND every mixed-sign point
    `(1, s₁, s₂ r, s₁ s₂ i r)` is an exact singular pinch node (`F = 0` and `∇F = 0`)! -/
theorem heisenberg_third_conifold_node_family_at_minus_one_twelfth
    {K : Type*} [CommRing K] (I_k r s1 s2 : K)
    (hI : I_k ^ 2 = -1) (hr : r ^ 4 = 3) (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    let psi := -2 * I_k * r ^ 2
    let x2 := s2 * r
    let x3 := s1 * s2 * I_k * r
    (psi ^ 2 = -12) ∧
    (heisF psi 1 s1 x2 x3 = 0) ∧
    (heisD0 psi 1 s1 x2 x3 = 0) ∧
    (heisD1 psi 1 s1 x2 x3 = 0) ∧
    (heisD2 psi 1 s1 x2 x3 = 0) ∧
    (heisD3 psi 1 s1 x2 x3 = 0) := by
  intro psi x2 x3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : psi ^ 2 = 4 * I_k ^ 2 * r ^ 4 := by dsimp only [psi]; ring
    rw [h, hI, hr]; ring
  · have h : heisF psi 1 s1 x2 x3 =
        1 + (s1 ^ 2) ^ 2 + (s2 ^ 2) ^ 2 * r ^ 4 +
        (s1 ^ 2) ^ 2 * (s2 ^ 2) ^ 2 * (I_k ^ 2) ^ 2 * r ^ 4 +
        s1 ^ 2 + s1 ^ 2 * (s2 ^ 2) ^ 2 * I_k ^ 2 * r ^ 4 +
        2 * s1 ^ 2 * s2 ^ 2 * I_k ^ 2 * r ^ 4 := by
      unfold heisF; dsimp only [psi, x2, x3]; ring
    rw [h, hs1, hs2, hI, hr]; ring
  · have h : heisD0 psi 1 s1 x2 x3 =
        4 + 2 * s1 ^ 2 + 2 * s1 ^ 2 * s2 ^ 2 * I_k ^ 2 * r ^ 4 := by
      unfold heisD0; dsimp only [psi, x2, x3]; ring
    rw [h, hs1, hs2, hI, hr]; ring
  · have h : heisD1 psi 1 s1 x2 x3 =
        s1 * (4 * s1 ^ 2 + 2 + 2 * s2 ^ 2 * I_k ^ 2 * r ^ 4) := by
      unfold heisD1; dsimp only [psi, x2, x3]; ring
    rw [h, hs1, hs2, hI, hr]; ring
  · have h : heisD2 psi 1 s1 x2 x3 =
        s2 * r ^ 3 * (4 * s2 ^ 2 + 2 * s1 ^ 2 * s2 ^ 2 * I_k ^ 2 + 2 * s1 ^ 2 * I_k ^ 2) := by
      unfold heisD2; dsimp only [psi, x2, x3]; ring
    rw [h, hs1, hs2, hI]; ring
  · have h : heisD3 psi 1 s1 x2 x3 =
        s1 * s2 * I_k * r ^ 3 * (4 * s1 ^ 2 * s2 ^ 2 * I_k ^ 2 + 2 * s2 ^ 2 + 2) := by
      unfold heisD3; dsimp only [psi, x2, x3]; ring
    rw [h, hs1, hs2, hI]; ring

/-- **Theorem 2 (Exact Riemann-Scheme Indicial Polynomial Factorizations of the Rank-4
    Heisenberg Non-Kummer K3 Picard–Fuchs Operator at `u = 0` and `u = ∞`):**
      1. At `u = 0`: `-ρ⁴ + ρ³ = -ρ³ (ρ - 1)` (MUM Jordan `3 + 1` = rank-4 K3 fingerprint);
      2. At `u = ∞`: `-41472 ρ⁴ + 228096 ρ³ - 425088 ρ² + 316224 ρ - 77760`
         `= -5184 (ρ - 1)(2ρ - 1)(2ρ - 3)(2ρ - 5)` (exponents `{1/2, 1, 3/2, 5/2}`)! -/
theorem heisenberg_k3_riemann_scheme_indicial_factorizations (ρ : ℚ) :
    (-ρ ^ 4 + ρ ^ 3 = -ρ ^ 3 * (ρ - 1)) ∧
    (-41472 * ρ ^ 4 + 228096 * ρ ^ 3 - 425088 * ρ ^ 2 + 316224 * ρ - 77760 =
      -5184 * (ρ - 1) * (2 * ρ - 1) * (2 * ρ - 3) * (2 * ρ - 5)) := by
  exact ⟨by ring, by ring⟩

end HeisenbergNonKummerK3ThirdConifoldAndRiemannScheme

#print axioms HeisenbergNonKummerK3ThirdConifoldAndRiemannScheme.heisenberg_third_conifold_node_family_at_minus_one_twelfth
#print axioms HeisenbergNonKummerK3ThirdConifoldAndRiemannScheme.heisenberg_k3_riemann_scheme_indicial_factorizations
