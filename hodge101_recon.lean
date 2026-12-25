/-
  hodge101_recon.lean (AlgebraicReconstructionPonceletPorismAndCayleySwissCheese)

  Self-contained Lean 4 + Mathlib4 formalization certifying BOTH halves of
  `algebraic_reconstruction_and_cayley_hunter.py`:

    1. RECONSTRUCTED PONCELET-5 CORRESPONDENCE & UNIVERSAL PORISM ON `E_Ponc` (from `hodge100`):
       * `poncelet5_correspondence_and_universal_porism_on_E_Ponc`:
         Over ANY field `K` (`2 ≠ 0`, `X + 12 ≠ 0`), certifies:
           - The Hermite–Padé reconstructed `(2, 2)` integer polynomial
               `R(t₁, t₂) = 64 t₁² t₂² - 96 t₁² t₂ + 36 t₁² - 96 t₁ t₂² + 96 t₁ t₂ - 9 t₁ + 36 t₂² - 9 t₂ - 27`
             equals `64 · Q_tan(1, (t₁ + t₂)/2, t₁ t₂)` identically and is symmetric `R(t₁, t₂) = R(t₂, t₁)`;
           - Its `t₂`-discriminant equals `-9 (256 t₁³ - 1024 t₁² + 1200 t₁ - 441)`, yielding the
             Weierstrass elliptic curve `E_Ponc : Y² = X³ + 64 X² + 1200 X + 7056` under `X = -16 t₁`;
           - **Universal Algebraic Poncelet-5 Porism:** for EVERY point `(X, Y)` on `E_Ponc`
             (`X + 12 ≠ 0`), translating by `T₅ = (-12, 12)` yields `X_nxt = ((Y - 12)/(X + 12))² - X - 52`
             satisfying `R(-X/16, -X_nxt/16) = 0` identically!
       * `E_Ponc_exact_integer_5torsion_and_branch_orbit`:
         Certifies the pure integer 5-torsion subgroup `T₅ = (-12, 12) → 2 T₅ = (-24, 36) →
         3 T₅ = (-24, -36) = -2 T₅ ⇒ 5 T₅ = O`, AND the exact 5-step integer branch orbit
         `(0, 84) → (-16, 12) → (-36, -12) → (-15, -9) → (12, -180) → (0, 84)` (integer slopes
         `6, 0, 1, 7, -8`) lifting the 5 branch points `{0, 1, 9/4, 15/16, -3/4}` of `C_{2,3}`!

    2. UNIVERSAL CAYLEY ASYMPTOTE ALGEBRAIZATION & SWISS-CHEESE SKIRT EXCLUSION:
       * `cayley_asymptote_universal_algebraization`:
         Over ANY field `K`, proves that mapping `w = (1 - ξ)/(1 + ξ)` (`ξ = tanh(z/2)`)
         converts the 2-parameter broken-symmetry sigmoid `f_{β,γ}(w) = 1 + 4/(1 + β w + γ w²)`
         into an exact degree-2 rational function of `ξ`, specializing at `(β, γ) = (1, 1/2)` to
           `f_{1,1/2}(ξ) = (9 ξ² + 18 ξ + 13) / (ξ² + 2 ξ + 5)`,
         whose entire infinite vortex lattice collapses over `ℂ` into the two Gaussian-integer
         poles `ξ = -1 ± 2 i` (`ξ² + 2 ξ + 5 = (ξ + 1 - 2 i)(ξ + 1 + 2 i)`).
       * `cayley_swiss_cheese_asymptotic_skirt_exclusion`:
         Over `ℂ`, proves the rigorous Swiss-cheese asymptotic-skirt bounds:
           - Right skirt `‖ξ - 1‖ ≤ 1/4 ⇒ ξ² + 2 ξ + 5 ≠ 0 ∧ ‖f_{1,1/2}(ξ) - 5‖ ≤ 68/111`,
             so ANY function `P` with `68/111 < ‖P(ξ) - 5‖` has ZERO roots on the right skirt;
           - Left skirt `‖ξ + 1‖ ≤ 1/2 ⇒ ξ² + 2 ξ + 5 ≠ 0 ∧ ‖f_{1,1/2}(ξ) - 1‖ ≤ 8/15`,
             so ANY function `P` with `8/15 < ‖P(ξ) - 1‖` has ZERO roots on the left skirt!

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

namespace AlgebraicReconstructionPonceletPorismAndCayleySwissCheese

/-! ============================================================================
    SECTION 1 — RECONSTRUCTED PONCELET-5 CORRESPONDENCE & INTEGER 5-TORSION
    ============================================================================ -/

section Poncelet5Reconstruction

/-- Hermite–Padé reconstructed `(2, 2)` Poncelet-5 correspondence polynomial `R(t₁, t₂)`. -/
def R_ponc {K : Type*} [CommRing K] (t1 t2 : K) : K :=
  64 * t1 ^ 2 * t2 ^ 2 - 96 * t1 ^ 2 * t2 + 36 * t1 ^ 2 -
  96 * t1 * t2 ^ 2 + 96 * t1 * t2 - 9 * t1 +
  36 * t2 ^ 2 - 9 * t2 - 27

/-- Weierstrass RHS of the Poncelet discriminant elliptic curve `E_Ponc`. -/
def E_ponc_rhs {K : Type*} [CommRing K] (X : K) : K :=
  X ^ 3 + 64 * X ^ 2 + 1200 * X + 7056

/-- **Theorem 1 (Universal Poncelet-5 Correspondence & Algebraic Porism on `E_Ponc`):**
    Over ANY field `K` (`2 ≠ 0`, `X + 12 ≠ 0`):
      1. `R_ponc t₁ t₂` matches `64 · Q_tan(1, (t₁ + t₂)/2, t₁ t₂)` identically and is symmetric;
      2. Its `t₂`-discriminant transforms under `X = -16 t₁` to `E_Ponc : Y² = X³ + 64 X² + 1200 X + 7056`;
      3. For EVERY point `(X, Y)` on `E_Ponc` (`X + 12 ≠ 0`), translating by `T₅ = (-12, 12)`
         generates an exact root `R_ponc (-X / 16) (-X_nxt / 16) = 0`! -/
theorem poncelet5_correspondence_and_universal_porism_on_E_Ponc {K : Type*} [Field K]
    (t1 t2 X Y : K) (h2 : (2 : K) ≠ 0) (hX12 : X + 12 ≠ 0) :
    -- 1. Exact match with Poncelet conic Q_tan and symmetry
    64 * (-(27 / 64 : K) - 9 / 32 * ((t1 + t2) / 2) + 3 / 8 * (t1 * t2) +
            (3 / 2 * ((t1 + t2) / 2) - t1 * t2) ^ 2) = R_ponc t1 t2 ∧
    R_ponc t1 t2 = R_ponc t2 t1 ∧
    -- 2. Exact t_2-discriminant & elliptic Weierstrass transform X = -16 * t1
    ((-96 * t1 ^ 2 + 96 * t1 - 9) ^ 2 -
       4 * (64 * t1 ^ 2 - 96 * t1 + 36) * (36 * t1 ^ 2 - 9 * t1 - 27) =
     -9 * (256 * t1 ^ 3 - 1024 * t1 ^ 2 + 1200 * t1 - 441)) ∧
    E_ponc_rhs (-16 * t1) = 16 * (-256 * t1 ^ 3 + 1024 * t1 ^ 2 - 1200 * t1 + 441) ∧
    -- 3. Universal Algebraic Poncelet-5 Porism: P |-> P + (-12, 12) solves R(t_1, t_2) = 0!
    (Y ^ 2 = E_ponc_rhs X →
      let X_nxt : K := ((Y - 12) / (X + 12)) ^ 2 - X - 52
      R_ponc (-X / 16) (-X_nxt / 16) = 0) := by
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h8 : (8 : K) ≠ 0 := by rw [show (8 : K) = 2 * 4 by norm_num]; exact mul_ne_zero h2 h4
  have h16 : (16 : K) ≠ 0 := by rw [show (16 : K) = 4 * 4 by norm_num]; exact mul_ne_zero h4 h4
  have h32 : (32 : K) ≠ 0 := by rw [show (32 : K) = 2 * 16 by norm_num]; exact mul_ne_zero h2 h16
  have h64 : (64 : K) ≠ 0 := by rw [show (64 : K) = 2 * 32 by norm_num]; exact mul_ne_zero h2 h32
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold R_ponc; field_simp [h2, h8, h32, h64]; ring
  · unfold R_ponc; ring
  · ring
  · unfold E_ponc_rhs; ring
  · intro hE X_nxt
    dsimp only [X_nxt]
    unfold R_ponc
    field_simp [h16, hX12]
    unfold E_ponc_rhs at hE
    linear_combination -64 * (X + 12) ^ 2 * (X ^ 3 + 64 * X ^ 2 + 1200 * X - Y ^ 2 + 48 * Y + 6480) * hE

/-- **Theorem 2 (Exact Pure-Integer 5-Torsion Subgroup & 5-Cycle Branch Orbit on `E_Ponc`):**
    Certifies via exact chord-tangent laws over `ℚ` that:
      1. `T₅ = (-12, 12)` has exact order 5 on `E_Ponc`: `2 T₅ = (-24, 36)` (slope `4`) and
         `3 T₅ = 2 T₅ + T₅ = (-24, -36) = -2 T₅` (slope `-2`), hence `5 T₅ = O`;
      2. Translating `P₀ = (0, 84)` by `T₅` generates ALL 5 branch points of `hodge100`'s
         `C_{2,3}` as pure integer points with pure integer chord slopes `6, 0, 1, 7, -8`! -/
theorem E_Ponc_exact_integer_5torsion_and_branch_orbit :
    -- 1. Pure integer 5-torsion T_5 = (-12, 12): 2*T_5 = (-24, 36), 3*T_5 = (-24, -36) = -2*T_5
    ((12 : ℚ) ^ 2 = E_ponc_rhs (-12) ∧
     (36 : ℚ) ^ 2 = E_ponc_rhs (-24) ∧
     -- Doubling T_5 -> 2*T_5 = (-24, 36) with integer slope 4
     ((3 * (-12 : ℚ) ^ 2 + 128 * (-12) + 1200) / (2 * 12) = 4 ∧
      (4 : ℚ) ^ 2 - 64 - (-12) - (-12) = -24 ∧
      4 * (-12 - (-24 : ℚ)) - 12 = 36) ∧
     -- Adding 2*T_5 + T_5 -> 3*T_5 = (-24, -36) = -2*T_5 with integer slope -2 (=> 5*T_5 = O!)
     ((12 - 36 : ℚ) / (-12 - (-24)) = -2 ∧
      (-2 : ℚ) ^ 2 - 64 - (-24) - (-12) = -24 ∧
      (-2) * (-24 - (-24 : ℚ)) - 36 = -36)) ∧
    -- 2. Exact 5-step integer branch orbit P_0 + k*T_5 (integer slopes 6, 0, 1, 7, -8)
    ((84 : ℚ) ^ 2 = E_ponc_rhs 0 ∧
     (12 : ℚ) ^ 2 = E_ponc_rhs (-16) ∧
     (-12 : ℚ) ^ 2 = E_ponc_rhs (-36) ∧
     (-9 : ℚ) ^ 2 = E_ponc_rhs (-15) ∧
     (-180 : ℚ) ^ 2 = E_ponc_rhs 12 ∧
     -- Step 0: (0, 84) + (-12, 12) = (-16, 12), slope 6
     ((12 - 84 : ℚ) / (-12 - 0) = 6 ∧ (6 : ℚ) ^ 2 - 64 - 0 - (-12) = -16 ∧ 6 * (0 - (-16 : ℚ)) - 84 = 12) ∧
     -- Step 1: (-16, 12) + (-12, 12) = (-36, -12), slope 0
     ((12 - 12 : ℚ) / (-12 - (-16)) = 0 ∧ (0 : ℚ) ^ 2 - 64 - (-16) - (-12) = -36 ∧ 0 * (-16 - (-36 : ℚ)) - 12 = -12) ∧
     -- Step 2: (-36, -12) + (-12, 12) = (-15, -9), slope 1
     ((12 - (-12) : ℚ) / (-12 - (-36)) = 1 ∧ (1 : ℚ) ^ 2 - 64 - (-36) - (-12) = -15 ∧ 1 * (-36 - (-15 : ℚ)) - (-12) = -9) ∧
     -- Step 3: (-15, -9) + (-12, 12) = (12, -180), slope 7
     ((12 - (-9) : ℚ) / (-12 - (-15)) = 7 ∧ (7 : ℚ) ^ 2 - 64 - (-15) - (-12) = 12 ∧ 7 * (-15 - 12 : ℚ) - (-9) = -180) ∧
     -- Step 4: (12, -180) + (-12, 12) = (0, 84), slope -8 (exact 5-cycle closure!)
     ((12 - (-180) : ℚ) / (-12 - 12) = -8 ∧ (-8 : ℚ) ^ 2 - 64 - 12 - (-12) = 0 ∧ (-8) * (12 - 0 : ℚ) - (-180) = 84)) ∧
    -- 3. All 5 cyclic edges vanish on R_ponc
    (R_ponc (0 : ℚ) 1 = 0 ∧ R_ponc (1 : ℚ) (9 / 4) = 0 ∧ R_ponc (9 / 4 : ℚ) (15 / 16) = 0 ∧
     R_ponc (15 / 16 : ℚ) (-3 / 4) = 0 ∧ R_ponc (-3 / 4 : ℚ) 0 = 0) := by
  unfold E_ponc_rhs R_ponc
  norm_num

end Poncelet5Reconstruction

/-! ============================================================================
    SECTION 2 — CAYLEY ASYMPTOTE ALGEBRAIZATION & SWISS-CHEESE SKIRT EXCLUSION
    ============================================================================ -/

section CayleyAsymptoteAndSwissCheese

/-- Cayley-mapped split-vortex sigmoid `f_{1, 1/2}(ξ) = (9 ξ² + 18 ξ + 13) / (ξ² + 2 ξ + 5)`. -/
def fCayleyHalf {K : Type*} [Field K] (ξ : K) : K :=
  (9 * ξ ^ 2 + 18 * ξ + 13) / (ξ ^ 2 + 2 * ξ + 5)

/-- **Theorem 3A (Universal Cayley Asymptote Algebraization of `f_{β,γ}`):**
    Over ANY field `K`, substituting `w = (1 - ξ)/(1 + ξ)` (`ξ = tanh(z/2)`) algebraizes
    `f_{β,γ}(w) = 1 + 4/(1 + β w + γ w²)` into an exact degree-2 rational function of `ξ`,
    specializing at `(β, γ) = (1, 1/2)` to `(9 ξ² + 18 ξ + 13)/(ξ² + 2 ξ + 5)`, whose
    denominator over `ℂ` splits into the exact Gaussian-integer poles `ξ = -1 ± 2 i`! -/
theorem cayley_asymptote_universal_algebraization {K : Type*} [Field K]
    (β γ ξ : K) (h2 : (2 : K) ≠ 0) (h1p : 1 + ξ ≠ 0)
    (hD : (1 + ξ) ^ 2 + β * (1 - ξ ^ 2) + γ * (1 - ξ) ^ 2 ≠ 0)
    (hDh : ξ ^ 2 + 2 * ξ + 5 ≠ 0) (ζ : ℂ) :
    let w : K := (1 - ξ) / (1 + ξ)
    1 + 4 / (1 + β * w + γ * w ^ 2) =
      ((5 - β + γ) * ξ ^ 2 + (10 - 2 * γ) * ξ + (5 + β + γ)) /
      ((1 - β + γ) * ξ ^ 2 + (2 - 2 * γ) * ξ + (1 + β + γ)) ∧
    1 + 4 / (1 + w + (1 / 2 : K) * w ^ 2) = fCayleyHalf ξ ∧
    (ζ ^ 2 + 2 * ζ + 5 = (ζ + 1 - 2 * Complex.I) * (ζ + 1 + 2 * Complex.I)) ∧
    (fCayleyHalf (-1 : ℚ) = 1 ∧ fCayleyHalf (1 : ℚ) = 5) := by
  intro w
  have hDw : 1 + β * w + γ * w ^ 2 ≠ 0 := by
    intro h0
    apply hD
    have hmul : (1 + ξ) ^ 2 * (1 + β * w + γ * w ^ 2) =
        (1 + ξ) ^ 2 + β * (1 - ξ ^ 2) + γ * (1 - ξ) ^ 2 := by
      dsimp only [w]; field_simp [h1p]; ring
    rw [← hmul, h0, mul_zero]
  have hDw_half : 1 + w + (1 / 2 : K) * w ^ 2 ≠ 0 := by
    intro h0
    apply hDh
    have hmul : 2 * (1 + ξ) ^ 2 * (1 + w + (1 / 2 : K) * w ^ 2) = ξ ^ 2 + 2 * ξ + 5 := by
      dsimp only [w]; field_simp [h2, h1p]; ring
    rw [← hmul, h0, mul_zero]
  refine ⟨?_, ?_, ?_, ⟨by unfold fCayleyHalf; norm_num, by unfold fCayleyHalf; norm_num⟩⟩
  · have hD_eq : (1 - β + γ) * ξ ^ 2 + (2 - 2 * γ) * ξ + (1 + β + γ) =
        (1 + ξ) ^ 2 + β * (1 - ξ ^ 2) + γ * (1 - ξ) ^ 2 := by ring
    have hmul : (1 + ξ) ^ 2 * (1 + β * w + γ * w ^ 2) =
        (1 + ξ) ^ 2 + β * (1 - ξ ^ 2) + γ * (1 - ξ) ^ 2 := by
      dsimp only [w]; field_simp [h1p]; ring
    have hc : (4 / (1 + β * w + γ * w ^ 2)) * ((1 + ξ) ^ 2 * (1 + β * w + γ * w ^ 2)) =
        4 * (1 + ξ) ^ 2 := by
      calc (4 / (1 + β * w + γ * w ^ 2)) * ((1 + ξ) ^ 2 * (1 + β * w + γ * w ^ 2))
          = (1 + ξ) ^ 2 * (4 / (1 + β * w + γ * w ^ 2) * (1 + β * w + γ * w ^ 2)) := by ring
        _ = (1 + ξ) ^ 2 * 4 := by rw [div_mul_cancel₀ _ hDw]
        _ = 4 * (1 + ξ) ^ 2 := by ring
    rw [hD_eq, eq_div_iff hD, add_mul, one_mul, ← hmul, hc, hmul]; ring
  · have hmul : 2 * (1 + ξ) ^ 2 * (1 + w + (1 / 2 : K) * w ^ 2) = ξ ^ 2 + 2 * ξ + 5 := by
      dsimp only [w]; field_simp [h2, h1p]; ring
    have hc : (4 / (1 + w + (1 / 2 : K) * w ^ 2)) * (2 * (1 + ξ) ^ 2 * (1 + w + (1 / 2 : K) * w ^ 2)) =
        8 * (1 + ξ) ^ 2 := by
      calc (4 / (1 + w + (1 / 2 : K) * w ^ 2)) * (2 * (1 + ξ) ^ 2 * (1 + w + (1 / 2 : K) * w ^ 2))
          = 2 * (1 + ξ) ^ 2 * (4 / (1 + w + (1 / 2 : K) * w ^ 2) * (1 + w + (1 / 2 : K) * w ^ 2)) := by ring
        _ = 2 * (1 + ξ) ^ 2 * 4 := by rw [div_mul_cancel₀ _ hDw_half]
        _ = 8 * (1 + ξ) ^ 2 := by ring
    unfold fCayleyHalf
    rw [eq_div_iff hDh, add_mul, one_mul, ← hmul, hc, hmul]; ring
  · ring_nf; rw [Complex.I_sq]; ring

/-- **Theorem 3B (Rigorous Complex Swiss-Cheese Asymptotic-Skirt Exclusion Theorem):**
    In the compactified Cayley plane `ℂ_ξ`:
      1. Right asymptotic skirt `‖ξ - 1‖ ≤ 1/4`: `ξ² + 2 ξ + 5 ≠ 0` and
         `‖fCayleyHalf ξ - 5‖ ≤ 68/111`, so any `P` with `68/111 < ‖P ξ - 5‖` satisfies `P ξ ≠ fCayleyHalf ξ`;
      2. Left asymptotic skirt `‖ξ + 1‖ ≤ 1/2`: `ξ² + 2 ξ + 5 ≠ 0` and
         `‖fCayleyHalf ξ - 1‖ ≤ 8/15`, so any `P` with `8/15 < ‖P ξ - 1‖` satisfies `P ξ ≠ fCayleyHalf ξ`! -/
theorem cayley_swiss_cheese_asymptotic_skirt_exclusion (P : ℂ → ℂ) :
    (∀ ξ : ℂ, ‖ξ - 1‖ ≤ (1 / 4 : ℝ) →
      ξ ^ 2 + 2 * ξ + 5 ≠ 0 ∧
      ‖fCayleyHalf ξ - 5‖ ≤ (68 / 111 : ℝ) ∧
      ((68 / 111 : ℝ) < ‖P ξ - 5‖ → P ξ ≠ fCayleyHalf ξ)) ∧
    (∀ ξ : ℂ, ‖ξ + 1‖ ≤ (1 / 2 : ℝ) →
      ξ ^ 2 + 2 * ξ + 5 ≠ 0 ∧
      ‖fCayleyHalf ξ - 1‖ ≤ (8 / 15 : ℝ) ∧
      ((8 / 15 : ℝ) < ‖P ξ - 1‖ → P ξ ≠ fCayleyHalf ξ)) := by
  constructor
  · intro ξ hξ
    set h : ℂ := ξ - 1
    have hden_eq : ξ ^ 2 + 2 * ξ + 5 = 8 + (4 * h + h ^ 2) := by dsimp only [h]; ring
    have hh_sq : ‖h ^ 2‖ ≤ (1 / 16 : ℝ) := by
      rw [norm_pow]; nlinarith [norm_nonneg h]
    have hpert : ‖4 * h + h ^ 2‖ ≤ (17 / 16 : ℝ) := by
      have htri := norm_add_le (4 * h) (h ^ 2)
      rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at htri
      linarith
    have hden_lb : (111 / 16 : ℝ) ≤ ‖ξ ^ 2 + 2 * ξ + 5‖ := by
      have h8 : (8 : ℂ) = (ξ ^ 2 + 2 * ξ + 5) - (4 * h + h ^ 2) := by rw [hden_eq]; ring
      have htri : ‖(8 : ℂ)‖ ≤ ‖ξ ^ 2 + 2 * ξ + 5‖ + ‖4 * h + h ^ 2‖ := by
        rw [h8]; exact norm_sub_le _ _
      rw [show ‖(8 : ℂ)‖ = 8 by norm_num] at htri
      linarith
    have hden_ne : ξ ^ 2 + 2 * ξ + 5 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hden_lb; linarith
    have hdiff_eq : fCayleyHalf ξ - 5 = 4 * h * (h + 4) / (ξ ^ 2 + 2 * ξ + 5) := by
      unfold fCayleyHalf; dsimp only [h]; rw [eq_div_iff hden_ne, sub_mul, div_mul_cancel₀ _ hden_ne]; ring
    have hnum_ub : ‖4 * h * (h + 4)‖ ≤ (17 / 4 : ℝ) := by
      rw [norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      have h4p : ‖h + 4‖ ≤ (17 / 4 : ℝ) := by
        have htri := norm_add_le h (4 : ℂ)
        rw [show ‖(4 : ℂ)‖ = 4 by norm_num] at htri
        linarith
      nlinarith [norm_nonneg h, norm_nonneg (h + 4)]
    have hbd : ‖fCayleyHalf ξ - 5‖ ≤ (68 / 111 : ℝ) := by
      rw [hdiff_eq, norm_div, div_le_iff₀ (by linarith : (0 : ℝ) < ‖ξ ^ 2 + 2 * ξ + 5‖)]
      nlinarith
    refine ⟨hden_ne, hbd, fun hP heq => ?_⟩
    rw [heq] at hP; linarith
  · intro ξ hξ
    set h : ℂ := ξ + 1
    have hden_eq : ξ ^ 2 + 2 * ξ + 5 = 4 + h ^ 2 := by dsimp only [h]; ring
    have hh_sq : ‖h ^ 2‖ ≤ (1 / 4 : ℝ) := by
      rw [norm_pow]; nlinarith [norm_nonneg h]
    have hden_lb : (15 / 4 : ℝ) ≤ ‖ξ ^ 2 + 2 * ξ + 5‖ := by
      have h4 : (4 : ℂ) = (ξ ^ 2 + 2 * ξ + 5) - h ^ 2 := by rw [hden_eq]; ring
      have htri : ‖(4 : ℂ)‖ ≤ ‖ξ ^ 2 + 2 * ξ + 5‖ + ‖h ^ 2‖ := by
        rw [h4]; exact norm_sub_le _ _
      rw [show ‖(4 : ℂ)‖ = 4 by norm_num] at htri
      linarith
    have hden_ne : ξ ^ 2 + 2 * ξ + 5 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hden_lb; linarith
    have hdiff_eq : fCayleyHalf ξ - 1 = 8 * h ^ 2 / (ξ ^ 2 + 2 * ξ + 5) := by
      unfold fCayleyHalf; dsimp only [h]; rw [eq_div_iff hden_ne, sub_mul, div_mul_cancel₀ _ hden_ne]; ring
    have hnum_ub : ‖8 * h ^ 2‖ ≤ (2 : ℝ) := by
      rw [norm_mul, show ‖(8 : ℂ)‖ = 8 by norm_num]; linarith
    have hbd : ‖fCayleyHalf ξ - 1‖ ≤ (8 / 15 : ℝ) := by
      rw [hdiff_eq, norm_div, div_le_iff₀ (by linarith : (0 : ℝ) < ‖ξ ^ 2 + 2 * ξ + 5‖)]
      nlinarith
    refine ⟨hden_ne, hbd, fun hP heq => ?_⟩
    rw [heq] at hP; linarith

end CayleyAsymptoteAndSwissCheese

end AlgebraicReconstructionPonceletPorismAndCayleySwissCheese

#print axioms AlgebraicReconstructionPonceletPorismAndCayleySwissCheese.poncelet5_correspondence_and_universal_porism_on_E_Ponc
#print axioms AlgebraicReconstructionPonceletPorismAndCayleySwissCheese.E_Ponc_exact_integer_5torsion_and_branch_orbit
#print axioms AlgebraicReconstructionPonceletPorismAndCayleySwissCheese.cayley_asymptote_universal_algebraization
#print axioms AlgebraicReconstructionPonceletPorismAndCayleySwissCheese.cayley_swiss_cheese_asymptotic_skirt_exclusion
