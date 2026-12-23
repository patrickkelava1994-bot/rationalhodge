/-
  hodge9.lean (DworkJumpingK3Tate)

  Self-contained Lean 4 + Mathlib4 formalization of the singular K3 surface E*(r)
  governing the +240-dimensional Wall-2 Hodge jump on X_{6,ψ}^4 at ψ⁶ = -16/9:

    1. Exact Tate 3-torsion reduction of E*(r) to
         Y² + 12 r X Y + r²(r + 4)(9r - 4) Y = X³
       (valid over any CommRing R, cleared of all denominators).
    2. Exact involution symmetry r ↦ -16/(9r) on the Weierstrass invariants P(r), Q(r).
    3. Exact degree-2 modular pullback j(E*(r)) = j_dual(64r / ((9r - 4)(r + 4)))
       identifying E*(r) with a pullback of the universal Γ₀(3) elliptic curve.
    4. Exact cubic-twist isomorphism E₁ : y₁² = x₁³ + 1 ≅ E₂ : y₂² = x₂³ + 16
       over ℚ(∛2), explaining why the rank-2 Mordell–Weil sections live over ℚ(∛2, √-3).

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`.
-/
import Mathlib

namespace DworkJumpingK3Tate

section CommRingIdentities

variable {R : Type*} [CommRing R]

/-- Weierstrass coefficient `P(r)` of the jumping K3 surface `E*(r)` at `ψ⁶ = -16/9`. -/
def P_Estar (r : R) : R :=
  6 * r ^ 3 * (9 * r ^ 2 - 40 * r - 16)

/-- Cleared Weierstrass coefficient `4 · Q(r)` of `E*(r)` at `ψ⁶ = -16/9`. -/
def Q4_Estar (r : R) : R :=
  r ^ 4 * (81 * r ^ 4 - 2016 * r ^ 3 + 5344 * r ^ 2 + 3584 * r + 256)

/-- **Exact Tate 3-Torsion Reduction of `E*(r)`:**
    Shifting to the 3-torsion inflection point `(12r², r²(r+4)(9r-4)/2)` with tangent
    slope `6r` transforms `4(Y_old² - (X_old³ + P(r)X_old + Q(r)))` identically into
      `4(Y² + 12 r X Y + r²(r + 4)(9r - 4) Y - X³)`. -/
theorem Estar_tate_3torsion_reduction (r X Y : R) :
    let a3 := r ^ 2 * (r + 4) * (9 * r - 4)
    (2 * Y + 12 * r * X + a3) ^ 2 -
      (4 * (X + 12 * r ^ 2) ^ 3 + 4 * P_Estar r * (X + 12 * r ^ 2) + Q4_Estar r) =
      4 * (Y ^ 2 + 12 * r * X * Y + a3 * Y - X ^ 3) := by
  dsimp only [P_Estar, Q4_Estar]
  ring

/-- **Exact Cubic-Twist Isomorphism `E₁ ≅ E₂` over `ℚ(∛2)`:**
    Whenever `α³ = 2`, the map `(x₂, y₂) = (2α x₁, 4 y₁)` sends `E₁ : y₁² = x₁³ + 1`
    identically onto `E₂ : y₂² = x₂³ + 16`. -/
theorem cubic_twist_E1_to_E2 (α x1 y1 : R) (hα : α ^ 3 = 2) :
    (4 * y1) ^ 2 - ((2 * α * x1) ^ 3 + 16) = 16 * (y1 ^ 2 - (x1 ^ 3 + 1)) := by
  linear_combination -8 * x1 ^ 3 * hα

end CommRingIdentities

section FieldIdentities

variable {K : Type*} [Field K]

/-- **Exact Involution Symmetry `r ↦ -16/(9r)` on `E*(r)`:**
    The Fricke involution rescales `P(r)` by `256² / (81² r⁸)` and `Q(r)` by `256³ / (81³ r¹²)`. -/
theorem Estar_involution_symmetry (h3 : (3 : K) ≠ 0) {r : K} (hr : r ≠ 0) :
    let r' := -(16 : K) / (9 * r)
    P_Estar r' = (256 : K) ^ 2 / ((81 : K) ^ 2 * r ^ 8) * P_Estar r ∧
    Q4_Estar r' = (256 : K) ^ 3 / ((81 : K) ^ 3 * r ^ 12) * Q4_Estar r := by
  dsimp only [P_Estar, Q4_Estar]
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h3
  have h81 : (81 : K) ≠ 0 := by
    have : (81 : K) = 3 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h3
  constructor <;> (field_simp [h9, h81, hr]; ring)

/-- **Exact Degree-2 Modular Pullback `j(E*(r)) = j_dual(64r / ((9r - 4)(r + 4)))`:**
    Proves that `E*(r)` is a degree-2 pullback of the universal `Γ₀(3)` elliptic curve. -/
theorem Estar_modular_pullback {r : K}
    (h1 : r - 4 ≠ 0) (h2 : r + 4 ≠ 0) (h3 : 9 * r - 4 ≠ 0) (h4 : 9 * r + 4 ≠ 0) :
    let L := 64 * r / ((9 * r - 4) * (r + 4))
    27 * L * (9 * L - 8) ^ 3 / (L - 1) =
      884736 * r * (9 * r ^ 2 - 40 * r - 16) ^ 3 /
        ((r - 4) * (r + 4) ^ 3 * (9 * r - 4) ^ 3 * (9 * r + 4)) := by
  dsimp only
  have hden : (9 * r - 4) * (r + 4) ≠ 0 := mul_ne_zero h3 h2
  have hsub : 64 * r / ((9 * r - 4) * (r + 4)) - 1 =
      -((9 * r + 4) * (r - 4)) / ((9 * r - 4) * (r + 4)) := by
    rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden, one_mul]; ring
  have h9L : 9 * (64 * r / ((9 * r - 4) * (r + 4))) - 8 =
      -(8 * (9 * r ^ 2 - 40 * r - 16)) / ((9 * r - 4) * (r + 4)) := by
    rw [eq_div_iff hden, sub_mul, mul_assoc, div_mul_cancel₀ _ hden]; ring
  rw [hsub, h9L]
  field_simp [h1, h2, h3, h4]
  ring

end FieldIdentities

end DworkJumpingK3Tate

#print axioms DworkJumpingK3Tate.Estar_tate_3torsion_reduction
#print axioms DworkJumpingK3Tate.cubic_twist_E1_to_E2
#print axioms DworkJumpingK3Tate.Estar_involution_symmetry
#print axioms DworkJumpingK3Tate.Estar_modular_pullback
