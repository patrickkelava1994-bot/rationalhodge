/-
  hodge8.lean (DworkEllipticJumpingFiber)

  Self-contained Lean 4 + Mathlib4 formalization of the Wall-2 elliptic-surface
  and Hesse 3-isogeny geometry of the Dwork sextic Calabi–Yau fourfold X_{6,ψ}^4
  and its rational CM jumping fiber ψ⁶ = -16/9:

    1. Exact Weierstrass K3 base locus B_{S_4}(ψ) of the rational quotient Y_{S_4}:
       Y² = 3(U³ - 3ψ²(x₄x₅)²U - (x₄⁶ + x₅⁶)) with U = e₁² + 2ψ x₄x₅.
    2. Rational elliptic surface E_ψ : y² = U³ - 3ψ²t²U - (t⁶ + 1), its exact
       discriminant Δ(t) = 27(t⁶ - 2ψ³t³ + 1)(t⁶ + 2ψ³t³ + 1), genus-2 branch
       curve splitting into E_+(ψ) × E_-(ψ), and exact j-invariant j(E_+(ψ)).
    3. Hesse pencil Γ₀(3)⁺ Fricke 3-isogeny invariance of ψ⁶ = L² / (4(L - 1))
       under L ↦ L / (L - 1), and exact j-invariant of H_λ / ⟨diag(1, ω, ω²)⟩.
    4. Exact CM jumping fiber ψ⁶ = -16/9: rational factorization into L = -8
       (H_{-2} ≅ E₀ via explicit linear isomorphism, j = 0) and L' = 8/9
       (3-isogenous conductor-3 CM curve with j = -12288000).
    5. Direct double-cover branch-locus identity (w · s = 9ψ²) inside X_{6,ψ}^4.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`.
-/
import Mathlib

namespace DworkEllipticJumpingFiber

section CommRingGeometry

variable {R : Type*} [CommRing R]

/-- Constant-in-`e₄` part of the `S₄`-quotient equation `F_{Y_{S_4}}`. -/
def F_YS4_const (e1 e2 e3 x4 x5 : R) : R :=
  e1 ^ 6 - 6 * e1 ^ 4 * e2 + 6 * e1 ^ 3 * e3 + 9 * e1 ^ 2 * e2 ^ 2 -
    12 * e1 * e2 * e3 - 2 * e2 ^ 3 + 3 * e3 ^ 2 + x4 ^ 6 + x5 ^ 6

/-- **K3 Base Locus `B_{S_4}(ψ)` Exact Weierstrass Shift:**
    On the base locus `e₂ = e₁² + ψ x₄ x₅` of `Y_{S_4} ⇢ ℙ(1,2,3,1,1)`, completing the
    square in `e₃` and shifting `U = e₁² + 2ψ x₄ x₅` kills the `U²` and `ψ³` terms identically:
      `3 · F₀ = (3 e₃ - 3 e₁ U)² - 3(U³ - 3ψ²(x₄x₅)²U - (x₄⁶ + x₅⁶))`. -/
theorem k3_base_locus_weierstrass_shift (ψ e1 e3 x4 x5 : R) :
    let U := e1 ^ 2 + 2 * ψ * x4 * x5
    3 * F_YS4_const e1 (e1 ^ 2 + ψ * x4 * x5) e3 x4 x5 =
      (3 * e3 - 3 * e1 * U) ^ 2 -
        3 * (U ^ 3 - 3 * ψ ^ 2 * (x4 * x5) ^ 2 * U - (x4 ^ 6 + x5 ^ 6)) := by
  dsimp only [F_YS4_const]
  ring

/-- **Rational Elliptic Surface `E_ψ : y² = U³ - 3ψ²t²U - (t⁶ + 1)` Discriminant & Branch Locus:**
    1. `Δ(t) = 4(-3ψ²t²)³ + 27(-(t⁶ + 1))² = 27(t⁶ - 2ψ³t³ + 1)(t⁶ + 2ψ³t³ + 1)`.
    2. Setting `U = 2ψt` (`e₁ = 0`) cuts out the genus-2 branch curve `y² = -(t⁶ - 2ψ³t³ + 1)`. -/
theorem elliptic_surface_discriminant_and_branch (ψ t : R) :
    4 * (-3 * ψ ^ 2 * t ^ 2) ^ 3 + 27 * (-(t ^ 6 + 1)) ^ 2 =
      27 * (t ^ 6 - 2 * ψ ^ 3 * t ^ 3 + 1) * (t ^ 6 + 2 * ψ ^ 3 * t ^ 3 + 1) ∧
    (2 * ψ * t) ^ 3 - 3 * ψ ^ 2 * t ^ 2 * (2 * ψ * t) - (t ^ 6 + 1) =
      -(t ^ 6 - 2 * ψ ^ 3 * t ^ 3 + 1) := by
  constructor <;> ring

/-- **Explicit Linear Isomorphism `H_{-2} ≅ E₀` at `λ = -2` (`ψ⁶ = -16/9`):**
    For a primitive cube root of unity `ω² + ω + 1 = 0`, the linear change of variables
    `(u, v, w) = (A + B + C, A + ωB + ω²C, A + ω²B + ωC)` transforms the Hesse cubic
    `H_{-2} : u³ + v³ + w³ + 6uvw = 0` identically into `9(A³ + B³ + C³) = 0`. -/
theorem hesse_neg2_isomorphic_fermat_cubic (A B C ω : R) (hω : ω ^ 2 + ω + 1 = 0) :
    let u := A + B + C
    let v := A + ω * B + ω ^ 2 * C
    let w := A + ω ^ 2 * B + ω * C
    u ^ 3 + v ^ 3 + w ^ 3 + 6 * u * v * w = 9 * (A ^ 3 + B ^ 3 + C ^ 3) := by
  dsimp only
  linear_combination
    ((B + C) *
      (9 * A ^ 2 + 3 * A * B * ω ^ 2 + 3 * A * B * ω + 3 * A * B +
       3 * A * C * ω ^ 2 + 3 * A * C * ω + 3 * A * C +
       B ^ 2 * ω ^ 4 - B ^ 2 * ω ^ 3 + 8 * B ^ 2 * ω - 8 * B ^ 2 -
       B * C * ω ^ 4 + 4 * B * C * ω ^ 3 + 6 * B * C * ω ^ 2 - 11 * B * C * ω + 11 * B * C +
       C ^ 2 * ω ^ 4 - C ^ 2 * ω ^ 3 + 8 * C ^ 2 * ω - 8 * C ^ 2)) * hω

/-- **Type 12+13 Double-Cover Branch Locus Inside `X_{6,ψ}^4`:**
    Splitting `(x₀, x₁, x₂)` and `(x₃, x₄, x₅)`, the Dwork sextic identity
    `S₀₁₂ + S₃₄₅ - 6ψ p₀₁₂ p₃₄₅ = 0` implies `(S₀₁₂ - S₃₄₅)² = 36ψ² p₀₁₂² p₃₄₅² - 4 S₀₁₂ S₃₄₅`,
    exhibiting the double cover of `ℙ² × ℙ²` branched along `w · s = 9ψ²`. -/
theorem type12_dwork_double_cover_branch (ψ x0 x1 x2 x3 x4 x5 : R) :
    let S012 := x0 ^ 6 + x1 ^ 6 + x2 ^ 6
    let S345 := x3 ^ 6 + x4 ^ 6 + x5 ^ 6
    let F := S012 + S345 - 6 * ψ * x0 * x1 * x2 * x3 * x4 * x5
    (S012 - S345) ^ 2 - (36 * ψ ^ 2 * (x0 * x1 * x2) ^ 2 * (x3 * x4 * x5) ^ 2 - 4 * S012 * S345) =
      F * (S012 + S345 + 6 * ψ * x0 * x1 * x2 * x3 * x4 * x5) := by
  dsimp only
  ring

end CommRingGeometry

section FieldIdentities

variable {K : Type*} [Field K]

/-- **Genus-2 Branch Curve Splitting `Jac(C_branch) ~ E_+(ψ) × E_-(ψ)`:**
    Under `s = t + t⁻¹`, the two involution quotients `(t, y) ↦ (t⁻¹, ±y/t³)` give the
    quartic elliptic models `v_±² = -(s ± 2)(s³ - 3s - 2a)` (`a = ψ³`). -/
theorem genus2_branch_splitting {a t : K} (ht : t ≠ 0) :
    let s := t + t⁻¹;
    -(t ^ 6 - 2 * a * t ^ 3 + 1) * (t + 1) ^ 2 / t ^ 4 = -(s + 2) * (s ^ 3 - 3 * s - 2 * a) ∧
    -(t ^ 6 - 2 * a * t ^ 3 + 1) * (t - 1) ^ 2 / t ^ 4 = -(s - 2) * (s ^ 3 - 3 * s - 2 * a) := by
  dsimp only
  constructor <;> (field_simp [ht]; ring)

/-- **Exact `j`-Invariant of the Quotient Elliptic Curve `E_+(ψ)` (`a = ψ³`):**
    From the quartic invariants `I = -9(4a - 5)` and `J = 54(2a² - 14a + 11)` of
    `v₊² = -(s + 2)(s³ - 3s - 2a)`, `j(E_+) = 432(4a - 5)³ / ((a - 1)(a + 1)³)`. -/
theorem quartic_Eplus_j_invariant (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {a : K} (ha1 : a - 1 ≠ 0) (ha2 : a + 1 ≠ 0) :
    let I := -9 * (4 * a - 5)
    let J := 54 * (2 * a ^ 2 - 14 * a + 11)
    1728 * (4 * I ^ 3) / (4 * I ^ 3 - J ^ 2) =
      432 * (4 * a - 5) ^ 3 / ((a - 1) * (a + 1) ^ 3) := by
  dsimp only
  have hden :
      4 * (-9 * (4 * a - 5)) ^ 3 - (54 * (2 * a ^ 2 - 14 * a + 11)) ^ 2 =
        -(2 ^ 4 * 3 ^ 6) * (a - 1) * (a + 1) ^ 3 := by ring
  rw [hden]
  have hc : (-(2 ^ 4 * 3 ^ 6 : K)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 6 h3))
  field_simp [hc, ha1, ha2]
  ring

/-- **Fricke 3-Isogeny Invariance on the Hesse Pencil (`Γ₀(3)⁺`):**
    The Type 12+13 Hauptmodul `z(L) = L² / (4(L - 1))` (`L = λ³`) is identically
    invariant under the 3-isogeny involution `L ↦ L' = L / (L - 1)`. -/
theorem hesse_fricke_3isogeny_invariant (h2 : (2 : K) ≠ 0) {L : K} (hL1 : L - 1 ≠ 0) :
    let L' := L / (L - 1)
    L' ^ 2 / (4 * (L' - 1)) = L ^ 2 / (4 * (L - 1)) := by
  dsimp only
  have hsub : L / (L - 1) - 1 = 1 / (L - 1) := by
    field_simp [hL1]; ring
  rw [hsub]
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h2
  field_simp [h4, hL1]

/-- **Exact `j`-Invariant of the 3-Isogenous Hesse Quotient `H_λ / ⟨diag(1, ω, ω²)⟩`:**
    With cleared Weierstrass invariants `g₂ = 3λ(9λ³ - 8)` and `g₃ = -(27λ⁶ - 36λ³ + 8)`
    of `Y² = 4X³ + 9λ²X² + 6λX + 1`, its `j`-invariant equals `j(H_{λ'})` where `(λ')³ = λ³/(λ³ - 1)`. -/
theorem hesse_quotient_3isogeny_j (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {lam : K} (hlam : lam ^ 3 - 1 ≠ 0) :
    let g2 := 3 * lam * (9 * lam ^ 3 - 8)
    let g3 := -(27 * lam ^ 6 - 36 * lam ^ 3 + 8)
    1728 * g2 ^ 3 / (g2 ^ 3 - 27 * g3 ^ 2) =
      27 * lam ^ 3 * (9 * lam ^ 3 - 8) ^ 3 / (lam ^ 3 - 1) := by
  dsimp only
  have hdisc :
      (3 * lam * (9 * lam ^ 3 - 8)) ^ 3 - 27 * (-(27 * lam ^ 6 - 36 * lam ^ 3 + 8)) ^ 2 =
        (2 ^ 6 * 3 ^ 3) * (lam ^ 3 - 1) := by ring
  rw [hdisc]
  have h1728 : (2 ^ 6 * 3 ^ 3 : K) ≠ 0 := mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
  field_simp [h1728, hlam]
  ring

end FieldIdentities

section JumpingFiberRationalWitness

/-- **Exact Rational CM Jumping Fiber `ψ⁶ = -16/9` on `X_{6,ψ}^4`:**
    1. The Hesse quadratic `L² - 4zL + 4z = 0` at `z = -16/9` factors as `(L + 8)(9L - 8) / 9 = 0`.
    2. The root `L = -8` (`λ = -2`) gives `j(H_{-2}) = 0` (Fermat CM curve `E₀`).
    3. Its 3-isogenous dual `L' = -8 / (-8 - 1) = 8/9` gives `j = -12288000` (conductor-3 CM by `ℚ(√-3)`). -/
theorem jumping_fiber_neg16_over_9_exact (L : ℚ) :
    (L ^ 2 - 4 * (-16 / 9 : ℚ) * L + 4 * (-16 / 9 : ℚ) = (L + 8) * (9 * L - 8) / 9) ∧
    (27 * (-8 : ℚ) * (-8 + 8) ^ 3 / (-8 - 1) ^ 3 = 0) ∧
    ((-8 : ℚ) / (-8 - 1) = 8 / 9) ∧
    (27 * (-2 : ℚ) ^ 3 * (9 * (-2 : ℚ) ^ 3 - 8) ^ 3 / ((-2 : ℚ) ^ 3 - 1) = -12288000) := by
  refine ⟨by ring, by norm_num, by norm_num, by norm_num⟩

end JumpingFiberRationalWitness

end DworkEllipticJumpingFiber

#print axioms DworkEllipticJumpingFiber.k3_base_locus_weierstrass_shift
#print axioms DworkEllipticJumpingFiber.elliptic_surface_discriminant_and_branch
#print axioms DworkEllipticJumpingFiber.hesse_neg2_isomorphic_fermat_cubic
#print axioms DworkEllipticJumpingFiber.type12_dwork_double_cover_branch
#print axioms DworkEllipticJumpingFiber.genus2_branch_splitting
#print axioms DworkEllipticJumpingFiber.quartic_Eplus_j_invariant
#print axioms DworkEllipticJumpingFiber.hesse_fricke_3isogeny_invariant
#print axioms DworkEllipticJumpingFiber.hesse_quotient_3isogeny_j
#print axioms DworkEllipticJumpingFiber.jumping_fiber_neg16_over_9_exact
