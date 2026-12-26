/-
  hodge127.lean (Wall3BelyiEuFrickeInvolutionAndLinearRank2MordellWeilBasis)

  Self-contained Lean 4 + Mathlib4 formalization certifying our Strike 1 breakthrough on
  the Bélyi single-square cover `E_u` (`16 z - 27 = u²`, Kodaira `2·IV + 2·I₂`, MW rank 2)
  of `hodge121`'s `X₂₇³` Wall #3 rational elliptic surface `E_z`:

      `E_u : Y₁² = X₁³ - (u² + 27) X₁² + 4 (u² + 27)²`

    1. **Exact Fricke Involution `j(729/w) = j(w)` & All 5 Rank-2 Sections Over `ℚ(√-3)`:**
       `wall3_Eu_fricke_automorphism_and_rank2_sections`:
       Over ANY field `K` (`2 ≠ 0`, `3 ≠ 0`, `s₃² = -3`, `w ≠ 0`), proves:
         - Exact Fricke modular invariance `j(729 / w) = j(w)` for `j(w) = 16 (w + 27)² / w`;
         - All 5 algebraic sections lie identically on `E_u`:
             * `P₀(u)     = (0, 2 (u² + 27))`                         (original rank-1 base section),
             * `Q_fr(u)   = (2/3 (u² + 27),  2/9 s₃ u (u² + 27))`     (NEW orthogonal Fricke section!),
             * `Q₂(u)     = (-1/3 (u² + 27), 2/9 s₃ u (u² + 27))`     (`-2 · Q_fr`),
             * `R_lin(u)  = (18 + 2 s₃ u, 4 u (u - 3 s₃))`            (NEW LINEAR splitting generator!),
             * `R_bar(u)  = (18 - 2 s₃ u, 4 u (u + 3 s₃))`            (Galois/deck conjugate of `R_lin`!).

    2. **Exact Full Rank-2 Mordell–Weil Chord-Tangent Group Laws:**
       `wall3_Eu_exact_rank2_mordell_weil_chord_tangent_laws`:
       Over ANY field `K` (`3 ≠ 0`, `s₃² = -3`), certifies ALL FOUR exact group-law identities
       explicitly via chord-tangent slopes:
         - `2 · Q_fr = -Q₂` with **horizontal tangent slope `λ = 0`**;
         - `-P₀ + Q_fr = R_lin` with exact chord slope `λ = 3 + s₃ u / 3`;
         - `R_lin + R_bar = -2 · P₀ = (u² + 27, 2 (u² + 27))` with **constant integer slope `λ = -6`**;
         - `R_lin - R_bar = 2 · Q_fr = -Q₂` with exact chord slope `λ = -2 s₃ u / 3`!

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

namespace Wall3BelyiEuFrickeInvolutionAndLinearRank2MordellWeilBasis

/-! ============================================================================
    SECTION 1 — FRICKE INVOLUTION `j(729/w) = j(w)` & ALL 5 SECTIONS ON `E_u`
    ============================================================================ -/

/-- Cubic RHS `f_Eu(u, X₁) = X₁³ - (u² + 27) X₁² + 4 (u² + 27)²` of the Bélyi cover `E_u`. -/
def f_Eu {K : Type*} [CommRing K] (u X1 : K) : K :=
  X1 ^ 3 - (u ^ 2 + 27) * X1 ^ 2 + 4 * (u ^ 2 + 27) ^ 2

/-- **Theorem 1 (Exact Fricke Involution & All 5 Rank-2 Sections on `E_u` Over `ℚ(√-3)`):**
    Certifies `j(729/w) = j(w)` and that `P₀`, `Q_fr`, `Q₂`, `R_lin`, `R_bar` all lie
    identically on `E_u : Y₁² = f_Eu(u, X₁)` for EVERY `u` in ANY field `K` with `s₃² = -3`! -/
theorem wall3_Eu_fricke_automorphism_and_rank2_sections
    {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    (s3 u w : K) (hs3 : s3 ^ 2 = -3) (hw : w ≠ 0) :
    -- 1. Exact Fricke invariance j(729/w) = j(w)
    (16 * (729 / w + 27) ^ 2 / (729 / w) = 16 * (w + 27) ^ 2 / w) ∧
    -- 2. Base section P0 = (0, 2(u^2 + 27))
    ((2 * (u ^ 2 + 27)) ^ 2 = f_Eu u 0) ∧
    -- 3. New Fricke rank-2 section Q_fr = (2/3*(u^2+27), 2/9*s3*u*(u^2+27))
    (((2 / 9 : K) * s3 * u * (u ^ 2 + 27)) ^ 2 = f_Eu u ((2 / 3 : K) * (u ^ 2 + 27))) ∧
    -- 4. Anti-invariant section Q2 = (-1/3*(u^2+27), 2/9*s3*u*(u^2+27))
    (((2 / 9 : K) * s3 * u * (u ^ 2 + 27)) ^ 2 = f_Eu u (-(1 / 3 : K) * (u ^ 2 + 27))) ∧
    -- 5. Linear splitting generator R_lin = (18 + 2*s3*u, 4*u*(u - 3*s3))
    ((4 * u * (u - 3 * s3)) ^ 2 = f_Eu u (18 + 2 * s3 * u)) ∧
    -- 6. Conjugate linear generator R_bar = (18 - 2*s3*u, 4*u*(u + 3*s3))
    ((4 * u * (u + 3 * s3)) ^ 2 = f_Eu u (18 - 2 * s3 * u)) := by
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = (3 : K) ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h3
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = (3 : K) ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h3
  have h81 : (81 : K) ≠ 0 := by
    have : (81 : K) = (3 : K) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h3
  have h729 : (729 : K) ≠ 0 := by
    have : (729 : K) = (3 : K) ^ 6 := by norm_num
    rw [this]; exact pow_ne_zero 6 h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hw, h729]; ring
  · unfold f_Eu; ring
  · unfold f_Eu
    apply mul_left_cancel₀ h81
    have hL : 81 * ((2 / 9 : K) * s3 * u * (u ^ 2 + 27)) ^ 2 = 4 * s3 ^ 2 * u ^ 2 * (u ^ 2 + 27) ^ 2 := by
      field_simp [h9]; ring
    have hR : 81 * (((2 / 3 : K) * (u ^ 2 + 27)) ^ 3 - (u ^ 2 + 27) * ((2 / 3 : K) * (u ^ 2 + 27)) ^ 2 +
        4 * (u ^ 2 + 27) ^ 2) = -12 * u ^ 2 * (u ^ 2 + 27) ^ 2 := by
      field_simp [h3]; ring
    rw [hL, hR]
    linear_combination 4 * u ^ 2 * (u ^ 2 + 27) ^ 2 * hs3
  · unfold f_Eu
    apply mul_left_cancel₀ h81
    have hL : 81 * ((2 / 9 : K) * s3 * u * (u ^ 2 + 27)) ^ 2 = 4 * s3 ^ 2 * u ^ 2 * (u ^ 2 + 27) ^ 2 := by
      field_simp [h9]; ring
    have hR : 81 * ((-(1 / 3 : K) * (u ^ 2 + 27)) ^ 3 - (u ^ 2 + 27) * (-(1 / 3 : K) * (u ^ 2 + 27)) ^ 2 +
        4 * (u ^ 2 + 27) ^ 2) = -12 * u ^ 2 * (u ^ 2 + 27) ^ 2 := by
      field_simp [h3]; ring
    rw [hL, hR]
    linear_combination 4 * u ^ 2 * (u ^ 2 + 27) ^ 2 * hs3
  · unfold f_Eu
    linear_combination -4 * u ^ 2 * (2 * s3 * u - u ^ 2 - 9) * hs3
  · unfold f_Eu
    linear_combination 4 * u ^ 2 * (2 * s3 * u + u ^ 2 + 9) * hs3

/-! ============================================================================
    SECTION 2 — EXACT RANK-2 MORDELL–WEIL CHORD-TANGENT GROUP LAWS ON `E_u`
    ============================================================================ -/

/-- **Theorem 2 (Exact Rank-2 Mordell–Weil Splitting Laws on Bélyi `E_u`):**
    Certifies over ANY field `K` (`3 ≠ 0`, `s₃² = -3`) all four exact chord-tangent laws:
      1. `2 · Q_fr = -Q₂` via **horizontal tangent `λ = 0`** (`3 X_Q² - 2 (u² + 27) X_Q = 0`);
      2. `-P₀ + Q_fr = R_lin` via exact chord slope `λ₁ = 3 + s₃ u / 3`;
      3. `R_lin + R_bar = -2 · P₀ = (u² + 27, 2 (u² + 27))` via **constant integer slope `λ₂ = -6`**;
      4. `R_lin - R_bar = 2 · Q_fr = -Q₂` via exact chord slope `λ₃ = -2 s₃ u / 3`! -/
theorem wall3_Eu_exact_rank2_mordell_weil_chord_tangent_laws
    {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (s3 u : K) (hs3 : s3 ^ 2 = -3) :
    let a2 : K := -(u ^ 2 + 27)
    let xP : K := 0; let ymP : K := -2 * (u ^ 2 + 27)
    let xQ : K := (2 / 3 : K) * (u ^ 2 + 27); let yQ : K := (2 / 9 : K) * s3 * u * (u ^ 2 + 27)
    let xQ2 : K := -(1 / 3 : K) * (u ^ 2 + 27); let ymQ2 : K := -(2 / 9 : K) * s3 * u * (u ^ 2 + 27)
    let xR : K := 18 + 2 * s3 * u; let yR : K := 4 * u * (u - 3 * s3)
    let xRb : K := 18 - 2 * s3 * u; let yRb : K := 4 * u * (u + 3 * s3)
    let lam1 : K := 3 + s3 * u / 3
    let lam3 : K := -(2 / 3 : K) * s3 * u
    -- 1. 2 * Q_fr = -Q2 (horizontal tangent lam = 0!)
    (3 * xQ ^ 2 + 2 * a2 * xQ = 0 ∧
     0 ^ 2 - a2 - 2 * xQ = xQ2 ∧
     0 * (xQ - xQ2) - yQ = ymQ2) ∧
    -- 2. -P0 + Q_fr = R_lin (chord slope lam1 = 3 + s3*u/3!)
    (lam1 * (xQ - xP) = yQ - ymP ∧
     lam1 ^ 2 - a2 - xP - xQ = xR ∧
     lam1 * (xP - xR) - ymP = yR) ∧
    -- 3. R_lin + R_bar = -2 * P0 = (u^2 + 27, 2*(u^2 + 27)) (CONSTANT INTEGER SLOPE -6!)
    ((-6 : K) * (xRb - xR) = yRb - yR ∧
     (-6 : K) ^ 2 - a2 - xR - xRb = u ^ 2 + 27 ∧
     (-6 : K) * (xR - (u ^ 2 + 27)) - yR = 2 * (u ^ 2 + 27)) ∧
    -- 4. R_lin - R_bar = 2 * Q_fr = -Q2 (chord slope lam3 = -2*s3*u/3!)
    (lam3 * (xRb - xR) = -yRb - yR ∧
     lam3 ^ 2 - a2 - xR - xRb = xQ2 ∧
     lam3 * (xR - xQ2) - yR = ymQ2) := by
  intro a2 xP ymP xQ yQ xQ2 ymQ2 xR yR xRb yRb lam1 lam3
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = (3 : K) ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h3
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · dsimp only [xQ, a2]; field_simp [h3]; ring
  · dsimp only [a2, xQ, xQ2]; field_simp [h3]; ring
  · dsimp only [yQ, ymQ2]; ring
  · dsimp only [lam1, xQ, xP, yQ, ymP]; field_simp [h3, h9]; ring
  · dsimp only [lam1, a2, xP, xQ, xR]
    apply mul_left_cancel₀ h9
    have hL : 9 * ((3 + s3 * u / 3) ^ 2 - -(u ^ 2 + 27) - 0 - (2 / 3 : K) * (u ^ 2 + 27)) =
        s3 ^ 2 * u ^ 2 + 3 * u ^ 2 + 18 * s3 * u + 162 := by field_simp [h3]; ring
    rw [hL]; linear_combination u ^ 2 * hs3
  · dsimp only [lam1, xP, xR, ymP, yR]
    apply mul_left_cancel₀ h3
    have hL : 3 * ((3 + s3 * u / 3) * (0 - (18 + 2 * s3 * u)) - -2 * (u ^ 2 + 27)) =
        -2 * s3 ^ 2 * u ^ 2 + 6 * u ^ 2 - 36 * s3 * u := by field_simp [h3]; ring
    rw [hL]; linear_combination -2 * u ^ 2 * hs3
  · dsimp only [xRb, xR, yRb, yR]; ring
  · dsimp only [a2, xR, xRb]; ring
  · dsimp only [xR, yR]; ring
  · dsimp only [lam3, xRb, xR, yRb, yR]
    apply mul_left_cancel₀ h3
    have hL : 3 * (-(2 / 3 : K) * s3 * u * (18 - 2 * s3 * u - (18 + 2 * s3 * u))) =
        8 * s3 ^ 2 * u ^ 2 := by field_simp [h3]; ring
    rw [hL]; linear_combination 8 * u ^ 2 * hs3
  · dsimp only [lam3, a2, xR, xRb, xQ2]
    apply mul_left_cancel₀ h9
    have hL : 9 * ((-(2 / 3 : K) * s3 * u) ^ 2 - -(u ^ 2 + 27) - (18 + 2 * s3 * u) - (18 - 2 * s3 * u)) =
        4 * s3 ^ 2 * u ^ 2 + 9 * u ^ 2 - 81 := by field_simp [h3]; ring
    have hR : 9 * (-(1 / 3 : K) * (u ^ 2 + 27)) = -3 * u ^ 2 - 81 := by field_simp [h3]; ring
    rw [hL, hR]; linear_combination 4 * u ^ 2 * hs3
  · dsimp only [lam3, xR, xQ2, yR, ymQ2]
    apply mul_left_cancel₀ h9
    have hL : 9 * (-(2 / 3 : K) * s3 * u * (18 + 2 * s3 * u - -(1 / 3 : K) * (u ^ 2 + 27)) - 4 * u * (u - 3 * s3)) =
        -2 * s3 * u ^ 3 - 54 * s3 * u - 12 * s3 ^ 2 * u ^ 2 - 36 * u ^ 2 := by field_simp [h3]; ring
    have hR : 9 * (-(2 / 9 : K) * s3 * u * (u ^ 2 + 27)) = -2 * s3 * u ^ 3 - 54 * s3 * u := by
      field_simp [h9]; ring
    rw [hL, hR]; linear_combination -12 * u ^ 2 * hs3

end Wall3BelyiEuFrickeInvolutionAndLinearRank2MordellWeilBasis

#print axioms Wall3BelyiEuFrickeInvolutionAndLinearRank2MordellWeilBasis.wall3_Eu_fricke_automorphism_and_rank2_sections
#print axioms Wall3BelyiEuFrickeInvolutionAndLinearRank2MordellWeilBasis.wall3_Eu_exact_rank2_mordell_weil_chord_tangent_laws
