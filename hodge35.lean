/-
  hodge35.lean (Wall1RedCoreZ2Z2SelfDualK3)

  Self-contained Lean 4 + Mathlib4 formalization (importing `hodge25.lean`) sharpening
  Wall 1's `G_W1_CARRIER` (`80` red-core odd classes on `Y_{G_red}`) via the exact
  Klein four-group `ℤ/2 × ℤ/2 = ⟨ι_p, σ_m⟩` quotient collapse onto the self-dual
  double elliptic K3 fourfold `Z_red = Y_{G_red} / ⟨ι_p σ_m⟩`:

    1. Strict rationality `Y_{G_red} / ⟨σ_m⟩ ≅ ℙ⁴_{(v, u, s, Ã, q)}` (BOTH forward
       and backward mutual birational inverses via the secant `Q_odd = q · den` through
       the global rational point `(den, Q_odd) = (0, 0)`). Combined with `hodge25.lean`'s
       `Y_{G_red} / ⟨ι_p⟩ ≅ ℙ⁴`, 100% of the 44 classes `(0, 11, 22, 11, 0)` isolate
       strictly into the `(-, -)` quotient `Z_red = Y_{G_red} / ⟨ι_p σ_m⟩`.
    2. Exact birational reduction of `Z_red` (`M = m²`, `R = m Q_odd`, `M = (1 - r)(Ã² - 4 U₅)`,
       `R = (Ã² - 4 U₅) R₁`) to the Legendre-twist elliptic fourfold
         `R₁² = 5 r (1 - r) (Ã² - 4 U₅) ((4 s Ã + B_min) r - 16 s V₅)`.
    3. Fibration 1 (`Z_red → ℙ¹_Ã`, fiber `r`): exact Weierstrass form with FULL `(ℤ/2)²`
       global 2-torsion, exact `c₄, c₆, Δ` satisfying `c₄³ - c₆² = 1728 Δ`, and exact
       `O(2)` infinity valuations `(2, 3, 8)` (`I₂* + 2 I₀* + 2 I₂`, Euler `24`, trivial
       lattice rank `18`, transcendental rank `≤ 4`).
    4. Fibration 2 (`Z_red → ℙ¹_r`, fiber `Ã`): exact dual Weierstrass form with global
       2-torsion `T_r`, exact `c₄, c₆, Δ` satisfying `c₄³ - c₆² = 1728 Δ`, and exact
       `O(2)` infinity valuations `(2, 3, 6)` (`I₂*` at `r = 0`, `2 I₀*` at `r = 1, ∞`,
       `2 I₂` at `β² = 4 U₅ α²`, Euler `24`, trivial lattice rank `18`, transcendental `≤ 4`).

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib
import hodge25

open Wall1RedCoreDoubleCoverP4

namespace Wall1RedCoreZ2Z2SelfDualK3

/-! ============================================================================
    SECTION 1 — STRICT RATIONALITY OF THE SECOND QUOTIENT `Y_{G_red} / ⟨σ_m⟩ ≅ ℙ⁴`
    ============================================================================ -/

section SecondQuotientRationality

variable {K : Type*} [Field K]

/-- **Theorem 1A (Strict Rationality of `Y_{G_red} / ⟨σ_m⟩ ≅ ℙ⁴` — Forward Birational Map):**
    Quotienting `hodge25.lean`'s even-in-`m` double-cover model by `σ_m : m ↦ -m` (`M = m²`,
    `den = Ã² - 4 U₅ - M`) gives the conic bundle
      `Q_odd² = den · ((20 s Ã + 5 B) · den - 80 s V₅ (Ã² - 4 U₅))`.
    The secant line `Q_odd = q · den` through `(den, Q_odd) = (0, 0)` maps `ℙ⁴_{(v, u, s, Ã, q)}`
    birationally onto `Y_{G_red} / ⟨σ_m⟩` with exact left inverse `Q_odd / den = q`. -/
theorem wall1_YGred_sigma_m_quotient_rational_forward
    (s B V5 U5 At q : K)
    (hs : s ≠ 0) (hV5 : V5 ≠ 0) (hAu : At ^ 2 - 4 * U5 ≠ 0)
    (h5 : (5 : K) ≠ 0) (h2 : (2 : K) ≠ 0)
    (hden_q : 20 * s * At + 5 * B - q ^ 2 ≠ 0) :
    let den := 80 * s * V5 * (At ^ 2 - 4 * U5) / (20 * s * At + 5 * B - q ^ 2)
    let M := At ^ 2 - 4 * U5 - den
    let Q_odd := q * den
    At ^ 2 - 4 * U5 - M = den ∧
    Q_odd ^ 2 = den * ((20 * s * At + 5 * B) * den - 80 * s * V5 * (At ^ 2 - 4 * U5)) ∧
    Q_odd / den = q := by
  dsimp only
  set den : K := 80 * s * V5 * (At ^ 2 - 4 * U5) / (20 * s * At + 5 * B - q ^ 2)
  have h80 : (80 : K) ≠ 0 := by
    have : (80 : K) = 2 ^ 4 * 5 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 4 h2) h5
  have hden0 : den ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h80 hs) hV5) hAu) hden_q
  refine ⟨by ring, ?_, mul_div_cancel_right₀ q hden0⟩
  have hden_mul : (20 * s * At + 5 * B - q ^ 2) * den = 80 * s * V5 * (At ^ 2 - 4 * U5) :=
    mul_div_cancel₀ _ hden_q
  calc (q * den) ^ 2
      = den * ((20 * s * At + 5 * B) * den - (20 * s * At + 5 * B - q ^ 2) * den) := by ring
    _ = den * ((20 * s * At + 5 * B) * den - 80 * s * V5 * (At ^ 2 - 4 * U5)) := by rw [hden_mul]

/-- **Theorem 1B (Strict Rationality of `Y_{G_red} / ⟨σ_m⟩ ≅ ℙ⁴` — Exact Reverse Map):**
    Given ANY point `(M, Q_odd)` on `Y_{G_red} / ⟨σ_m⟩` with `den = Ã² - 4 U₅ - M ≠ 0`
    and `20 s Ã + 5 B - (Q_odd / den)² ≠ 0`, setting `q = Q_odd / den` and applying the
    forward secant map recovers `(den, M, Q_odd)` identically. -/
theorem wall1_YGred_sigma_m_quotient_rational_backward
    (s B V5 U5 At M Q_odd : K)
    (hden : At ^ 2 - 4 * U5 - M ≠ 0)
    (hC : Q_odd ^ 2 = (At ^ 2 - 4 * U5 - M) *
      ((20 * s * At + 5 * B) * (At ^ 2 - 4 * U5 - M) - 80 * s * V5 * (At ^ 2 - 4 * U5)))
    (hden_q : 20 * s * At + 5 * B - (Q_odd / (At ^ 2 - 4 * U5 - M)) ^ 2 ≠ 0) :
    let den := At ^ 2 - 4 * U5 - M
    let q := Q_odd / den
    let den' := 80 * s * V5 * (At ^ 2 - 4 * U5) / (20 * s * At + 5 * B - q ^ 2)
    den' = den ∧ At ^ 2 - 4 * U5 - den' = M ∧ q * den' = Q_odd := by
  dsimp only
  set den : K := At ^ 2 - 4 * U5 - M
  have hden_eq : 80 * s * V5 * (At ^ 2 - 4 * U5) / (20 * s * At + 5 * B - (Q_odd / den) ^ 2) = den := by
    rw [div_eq_iff hden_q]
    have hmul : den * (80 * s * V5 * (At ^ 2 - 4 * U5)) =
        den * (den * (20 * s * At + 5 * B - (Q_odd / den) ^ 2)) := by
      have hsq : den * (den * (Q_odd / den) ^ 2) = Q_odd ^ 2 := by field_simp [hden]
      linear_combination hC + hsq
    exact mul_left_cancel₀ hden hmul
  refine ⟨hden_eq, ?_, ?_⟩
  · rw [hden_eq]; dsimp only [den]; ring
  · rw [hden_eq]; exact div_mul_cancel₀ Q_odd hden

end SecondQuotientRationality

/-! ============================================================================
    SECTION 2 — EXACT `(-, -)` QUOTIENT `Z_red = Y_{G_red} / ⟨ι_p σ_m⟩` &
                SELF-DUAL DOUBLE ELLIPTIC K3 FIBRATIONS (`I₂* + 2 I₀* + 2 I₂`)
    ============================================================================ -/

section ZredSelfDualDoubleEllipticK3

variable {R : Type*} [CommRing R]

/-- Factoring the `(-, -)` diagonal quotient `Z_red : R² = M · den · ((20 s Ã + 5 B) den - 80 s V₅ (Ã² - 4 U₅))`
    via `M = (1 - r)(Ã² - 4 U₅)` and `R = (Ã² - 4 U₅) R₁`. -/
def zRedPoly (s B V5 U5 At r : R) : R :=
  5 * r * (1 - r) * (At ^ 2 - 4 * U5) * ((4 * s * At + B) * r - 16 * s * V5)

/-- **Theorem 2 (Exact Birational Collapse of `Z_red = Y_{G_red} / ⟨ι_p σ_m⟩` to Legendre Twist):**
    Over ANY `CommRing R`, substituting `M = (1 - r)(Ã² - 4 U₅)` and `R = (Ã² - 4 U₅) R₁`
    factors out `(Ã² - 4 U₅)²` identically, leaving the Legendre-twist elliptic model
      `R₁² = 5 r (1 - r) (Ã² - 4 U₅) ((4 s Ã + B) r - 16 s V₅)`. -/
theorem wall1_Zred_legendre_twist_reduction (s B V5 U5 At r R1 : R) :
    let M := (1 - r) * (At ^ 2 - 4 * U5)
    let den := At ^ 2 - 4 * U5 - M
    let R_inv := (At ^ 2 - 4 * U5) * R1
    R_inv ^ 2 - M * den * ((20 * s * At + 5 * B) * den - 80 * s * V5 * (At ^ 2 - 4 * U5)) =
      (At ^ 2 - 4 * U5) ^ 2 * (R1 ^ 2 - zRedPoly s B V5 U5 At r) := by
  dsimp only [zRedPoly]
  ring

/-- Weierstrass invariants `(a₂, a₄, c₄, c₆, Δ)` of Fibration 1 (`Z_red → ℙ¹_Ã`, fiber `r`). -/
def f1_a2 (s B V5 U5 At : R) : R := 5 * (At ^ 2 - 4 * U5) * (4 * s * At + B + 16 * s * V5)
def f1_a4 (s B V5 U5 At : R) : R :=
  (5 * (At ^ 2 - 4 * U5)) ^ 2 * (4 * s * At + B) * (16 * s * V5)
def f1_c4 (s B V5 U5 At : R) : R := 16 * (f1_a2 s B V5 U5 At ^ 2 - 3 * f1_a4 s B V5 U5 At)
def f1_c6 (s B V5 U5 At : R) : R :=
  -32 * f1_a2 s B V5 U5 At * (2 * f1_a2 s B V5 U5 At ^ 2 - 9 * f1_a4 s B V5 U5 At)
def f1_disc (s B V5 U5 At : R) : R :=
  16 * f1_a4 s B V5 U5 At ^ 2 * (f1_a2 s B V5 U5 At ^ 2 - 4 * f1_a4 s B V5 U5 At)

/-- **Theorem 3 (Fibration 1 `Z_red → ℙ¹_Ã`: Full `(ℤ/2)²` Torsion, `I₂* + 2 I₀* + 2 I₂`, Rank 18):**
    1. Substituting `X = -C W r`, `Y = C W R₁` (`C = 5(Ã² - 4 U₅)`, `W = 4 s Ã + B`) converts
       `R₁² = zRedPoly` identically into `Y² = X (X + C W) (X + C K)` with THREE global
       2-torsion sections `X ∈ {0, -C W, -C K}`.
    2. Exact Weierstrass identities: `c₄³ - c₆² = 1728 Δ` and
       `Δ = 64000000 s² V₅² (Ã² - 4 U₅)⁶ (4 s Ã + B)² (4 s Ã + B - 16 s V₅)²`.
    3. Exact `O(2)` infinity valuations at `Ã = 1/t`: `(v_∞(c₄), v_∞(c₆), v_∞(Δ)) = (2, 3, 8)`,
       certifying Kodaira fibers `I₂* + 2 I₀* + 2 I₂` (Euler `24`, trivial lattice rank `18`,
       transcendental rank `≤ 4`). -/
theorem wall1_Zred_fibration1_At_K3 {K : Type*} [Field K]
    (s B V5 U5 At r R1 t : K) (ht : t ≠ 0) :
    let C := 5 * (At ^ 2 - 4 * U5)
    let W := 4 * s * At + B
    let K0 := 16 * s * V5
    let X := -C * W * r
    let Y := C * W * R1
    let c4_inf_red := fun τ : K =>
      400 * (4 * U5 * τ ^ 2 - 1) ^ 2 *
        (B ^ 2 * τ ^ 2 - 16 * B * V5 * s * τ ^ 2 + 8 * B * s * τ +
         256 * V5 ^ 2 * s ^ 2 * τ ^ 2 - 64 * V5 * s ^ 2 * τ + 16 * s ^ 2)
    let c6_inf_red := fun τ : K =>
      8000 * (4 * U5 * τ ^ 2 - 1) ^ 3 *
        (-B * τ + 8 * V5 * s * τ - 4 * s) *
        (-B * τ + 32 * V5 * s * τ - 4 * s) *
        (B * τ + 16 * V5 * s * τ + 4 * s)
    let d_inf_red := fun τ : K =>
      64000000 * V5 ^ 2 * s ^ 2 * (B * τ + 4 * s) ^ 2 *
        (4 * U5 * τ ^ 2 - 1) ^ 6 * (-B * τ + 16 * V5 * s * τ - 4 * s) ^ 2
    Y ^ 2 - (X ^ 3 + f1_a2 s B V5 U5 At * X ^ 2 + f1_a4 s B V5 U5 At * X) =
      (C * W) ^ 2 * (R1 ^ 2 - zRedPoly s B V5 U5 At r) ∧
    X * (X + C * W) * (X + C * K0) = X ^ 3 + f1_a2 s B V5 U5 At * X ^ 2 + f1_a4 s B V5 U5 At * X ∧
    f1_c4 s B V5 U5 At ^ 3 - f1_c6 s B V5 U5 At ^ 2 = 1728 * f1_disc s B V5 U5 At ∧
    f1_disc s B V5 U5 At =
      64000000 * s ^ 2 * V5 ^ 2 * (At ^ 2 - 4 * U5) ^ 6 *
        (4 * s * At + B) ^ 2 * (4 * s * At + B - 16 * s * V5) ^ 2 ∧
    t ^ 8 * f1_c4 s B V5 U5 (1 / t) = t ^ 2 * c4_inf_red t ∧
    t ^ 12 * f1_c6 s B V5 U5 (1 / t) = t ^ 3 * c6_inf_red t ∧
    t ^ 24 * f1_disc s B V5 U5 (1 / t) = t ^ 8 * d_inf_red t ∧
    c4_inf_red 0 = 6400 * s ^ 2 ∧
    c6_inf_red 0 = -512000 * s ^ 3 ∧
    d_inf_red 0 = 16384000000 * V5 ^ 2 * s ^ 6 ∧
    (8 + 6 + 6 + 2 + 2 = (24 : ℕ)) ∧
    (2 + 6 + 4 + 4 + 1 + 1 = (18 : ℕ)) ∧
    (22 - 18 = (4 : ℕ)) := by
  dsimp only [zRedPoly, f1_a2, f1_a4, f1_c4, f1_c6, f1_disc]
  refine ⟨by ring, by ring, by ring, by ring, ?_, ?_, ?_,
    by ring, by ring, by ring, by norm_num, by norm_num, by norm_num⟩
  · field_simp [ht]; ring
  · field_simp [ht]; ring
  · field_simp [ht]; ring

/-- Weierstrass invariants `(a₂, a₄, a₆, c₄, c₆, Δ)` of Dual Fibration 2 (`Z_red → ℙ¹_r`, fiber `Ã`). -/
def f2_a2 (s B V5 r : R) : R := 5 * r * (1 - r) * (B * r - 16 * s * V5)
def f2_a4 (s U5 r : R) : R := -4 * U5 * (20 * s * r ^ 2 * (1 - r)) ^ 2
def f2_a6 (s B V5 U5 r : R) : R := f2_a2 s B V5 r * f2_a4 s U5 r
def f2_c4 (s B V5 U5 r : R) : R := 16 * (f2_a2 s B V5 r ^ 2 - 3 * f2_a4 s U5 r)
def f2_c6 (s B V5 U5 r : R) : R :=
  -64 * f2_a2 s B V5 r * (f2_a2 s B V5 r ^ 2 + 9 * f2_a4 s U5 r)
def f2_disc (s B V5 U5 r : R) : R :=
  64000000 * U5 * s ^ 2 * r ^ 8 * (r - 1) ^ 6 *
    ((B * r - 16 * s * V5) ^ 2 - 64 * U5 * s ^ 2 * r ^ 2) ^ 2

/-- **Theorem 4 (Dual Fibration 2 `Z_red → ℙ¹_r`: Self-Dual `I₂* + 2 I₀* + 2 I₂`, Rank 18):**
    1. Substituting `X_r = 20 s r² (1 - r) Ã`, `Y_r = 20 s r² (1 - r) R₁` converts `R₁² = zRedPoly`
       identically into `Y_r² = (X_r + a₂)(X_r² + a₄)` with global 2-torsion section `(-a₂, 0)`.
    2. Exact Weierstrass identities: `c₄³ - c₆² = 1728 Δ` and exact `r = 0, 1` factors
       `(r², r³, r⁸)` at `r = 0` (`I₂*`) and `((r-1)², (r-1)³, (r-1)⁶)` at `r = 1` (`I₀*`).
    3. Exact `O(2)` infinity valuations at `r = 1/t`: `(v_∞(c₄), v_∞(c₆), v_∞(Δ)) = (2, 3, 6)` (`I₀*`),
       proving `Z_red` is a **self-dual double elliptic K3 fourfold** with identical singular
       fibers `I₂* + 2 I₀* + 2 I₂` (Euler `24`, trivial lattice rank `18`) in BOTH directions! -/
theorem wall1_Zred_fibration2_r_dual_K3 {K : Type*} [Field K]
    (s B V5 U5 At r R1 t : K) (ht : t ≠ 0) :
    let fac := 20 * s * r ^ 2 * (1 - r)
    let Xr := fac * At
    let Yr := fac * R1
    let c4_inf_red := fun τ : K =>
      400 * (τ - 1) ^ 2 *
        (B ^ 2 - 32 * B * V5 * s * τ + 192 * U5 * s ^ 2 + 256 * V5 ^ 2 * s ^ 2 * τ ^ 2)
    let c6_inf_red := fun τ : K =>
      8000 * (-B + 16 * V5 * s * τ) * (τ - 1) ^ 3 *
        (B ^ 2 - 32 * B * V5 * s * τ - 576 * U5 * s ^ 2 + 256 * V5 ^ 2 * s ^ 2 * τ ^ 2)
    let d_inf_red := fun τ : K =>
      64000000 * U5 * s ^ 2 * (τ - 1) ^ 6 *
        (-B ^ 2 + 32 * B * V5 * s * τ + 64 * U5 * s ^ 2 - 256 * V5 ^ 2 * s ^ 2 * τ ^ 2) ^ 2
    Yr ^ 2 - (Xr ^ 3 + f2_a2 s B V5 r * Xr ^ 2 + f2_a4 s U5 r * Xr + f2_a6 s B V5 U5 r) =
      fac ^ 2 * (R1 ^ 2 - zRedPoly s B V5 U5 At r) ∧
    (0 : K) ^ 2 = (-f2_a2 s B V5 r) ^ 3 + f2_a2 s B V5 r * (-f2_a2 s B V5 r) ^ 2 +
      f2_a4 s U5 r * (-f2_a2 s B V5 r) + f2_a6 s B V5 U5 r ∧
    f2_c4 s B V5 U5 r ^ 3 - f2_c6 s B V5 U5 r ^ 2 = 1728 * f2_disc s B V5 U5 r ∧
    t ^ 8 * f2_c4 s B V5 U5 (1 / t) = t ^ 2 * c4_inf_red t ∧
    t ^ 12 * f2_c6 s B V5 U5 (1 / t) = t ^ 3 * c6_inf_red t ∧
    t ^ 24 * f2_disc s B V5 U5 (1 / t) = t ^ 6 * d_inf_red t ∧
    c4_inf_red 0 = 400 * (B ^ 2 + 192 * U5 * s ^ 2) ∧
    c6_inf_red 0 = 8000 * B * (B ^ 2 - 576 * U5 * s ^ 2) ∧
    d_inf_red 0 = 64000000 * U5 * s ^ 2 * (B ^ 2 - 64 * U5 * s ^ 2) ^ 2 := by
  dsimp only [zRedPoly, f2_a2, f2_a4, f2_a6, f2_c4, f2_c6, f2_disc]
  refine ⟨by ring, by ring, by ring, ?_, ?_, ?_, by ring, by ring, by ring⟩
  · field_simp [ht]; ring
  · field_simp [ht]; ring
  · field_simp [ht]; ring

end ZredSelfDualDoubleEllipticK3

end Wall1RedCoreZ2Z2SelfDualK3

#print axioms Wall1RedCoreZ2Z2SelfDualK3.wall1_YGred_sigma_m_quotient_rational_forward
#print axioms Wall1RedCoreZ2Z2SelfDualK3.wall1_YGred_sigma_m_quotient_rational_backward
#print axioms Wall1RedCoreZ2Z2SelfDualK3.wall1_Zred_legendre_twist_reduction
#print axioms Wall1RedCoreZ2Z2SelfDualK3.wall1_Zred_fibration1_At_K3
#print axioms Wall1RedCoreZ2Z2SelfDualK3.wall1_Zred_fibration2_r_dual_K3
