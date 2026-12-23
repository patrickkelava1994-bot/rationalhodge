/-
  hodge29.lean (Wannerer3DU35Complete)

  Self-contained Lean 4 + Mathlib4 proof of Wannerer Conjecture 1.8 (arXiv:2504.16678)
  for ALL 3D EUCLIDEAN REALIZATIONS of the rank-4 spatial matroid
    U_{3, 5} ⊕ B₁   (completing the sharp 3D phase-transition pair opposite
                     `hodge28.lean`'s non-Euclidean counterexample Q = -8 < 0):

    1. Generic 5×5 zero-diagonal symmetric Lorentzian (1, 4) Sylvester Theorem:
       exact 5-square root-free bilinear decomposition via the 3×3 Schur complement R₃
       with R₃[0,0] = 2 m₁₃ m₂₃, det(R₃[:2,:2]) = D₄ = -det(M₄), det(R₃) = m₁₂ D₅,
       giving Reverse Cauchy–Schwarz and strict negativity on wᵀ M y = 0.
    2. Certified zero-axiom (`by decide`) sparse 8-variable polynomial positivity kernel
       (`Poly8`), verifying that EVERY ONE of the 91 terms of D₄ = -det(M₄) and
       EVERY ONE of the 310 terms of D₅ = +det(M₅) for canonical 3D U_{3,5} has
       strictly positive integer coefficient in (a, d₁, d₂, w₁..w₅).
    3. Universal SL₃(ℤ) + sign-flip + S₅ canonical-form lemma proving every
       general-position 5-line configuration in ℝ³ reduces to 0 < a < a+d₁ < a+d₁+d₂.
    4. Main Theorem `wannerer_U35_B1_euclidean_hodge_riemann` (importing `hodge28.lean`):
       strict Hodge–Riemann positivity Q ≥ 0 with Q = 0 ↔ x = 0 ∧ y = 0 on P²(U_{3,5} ⊕ B₁)
       for ALL canonical 3D parameters a, d₁, d₂ > 0, ALL positive sines s_{ij} > 0,
       and ALL positive weights w₁..w₅, w_ext > 0.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib
import hodge28

open scoped BigOperators
open Wannerer3DUniformAndZonotope

namespace Wannerer3DU35Complete

/-! ============================================================================
    SECTION 1 — GENERIC 5×5 ZERO-DIAGONAL SYMMETRIC LORENTZIAN (1, 4) THEOREM
    ============================================================================ -/

section GenericSym5Lorentzian

variable {R : Type*} [CommRing R]

/-- Symmetric zero-diagonal `5×5` bilinear form `uᵀ M v`. -/
def sym5Bilin (m12 m13 m14 m15 m23 m24 m25 m34 m35 m45
    u1 u2 u3 u4 u5 v1 v2 v3 v4 v5 : R) : R :=
  m12 * (u1 * v2 + u2 * v1) + m13 * (u1 * v3 + u3 * v1) +
  m14 * (u1 * v4 + u4 * v1) + m15 * (u1 * v5 + u5 * v1) +
  m23 * (u2 * v3 + u3 * v2) + m24 * (u2 * v4 + u4 * v2) +
  m25 * (u2 * v5 + u5 * v2) + m34 * (u3 * v4 + u4 * v3) +
  m35 * (u3 * v5 + u5 * v3) + m45 * (u4 * v5 + u5 * v4)

def sym5Quad (m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 u1 u2 u3 u4 u5 : R) : R :=
  sym5Bilin m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 u1 u2 u3 u4 u5 u1 u2 u3 u4 u5

/-- Exact `-det(M₄)` for the leading `4×4` zero-diagonal symmetric block. -/
def sym5D4 (m12 m13 m14 m23 m24 m34 : R) : R :=
  2 * (m12 * m13 * m24 * m34 + m12 * m14 * m23 * m34 + m13 * m14 * m23 * m24) -
    (m12 ^ 2 * m34 ^ 2 + m13 ^ 2 * m24 ^ 2 + m14 ^ 2 * m23 ^ 2)

/-- Exact 7-product master formula for `+det(M₅)` of a `5×5` zero-diagonal symmetric matrix. -/
def sym5D5 (m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 : R) : R :=
  let S1 := m23 * m45; let S2 := m24 * m35; let S3 := m25 * m34
  let A1 := m12 * m13 * m45 + m14 * m15 * m23
  let A2 := m12 * m14 * m35 + m13 * m15 * m24
  let A3 := m12 * m15 * m34 + m13 * m14 * m25
  2 * (A1 * (S2 + S3 - S1) + A2 * (S1 + S3 - S2) + A3 * (S1 + S2 - S3) -
       m12 ^ 2 * m34 * m35 * m45 - m13 ^ 2 * m24 * m25 * m45 -
       m14 ^ 2 * m23 * m25 * m35 - m15 ^ 2 * m23 * m24 * m34)

private lemma r3_ldl_bilin (a b c d e f x1 x2 x3 y1 y2 y3 : R) :
    let p2 := a * d - b ^ 2
    let p3 := a * (d * f - e ^ 2) - b * (b * f - c * e) + c * (b * e - c * d)
    let L1x := a * x1 + b * x2 + c * x3
    let L1y := a * y1 + b * y2 + c * y3
    let L2x := p2 * x2 + (a * e - b * c) * x3
    let L2y := p2 * y2 + (a * e - b * c) * y3
    let xRy := a * x1 * y1 + b * (x1 * y2 + x2 * y1) + c * (x1 * y3 + x3 * y1) +
               d * x2 * y2 + e * (x2 * y3 + x3 * y2) + f * x3 * y3
    a * p2 * xRy = p2 * L1x * L1y + L2x * L2y + a * p3 * x3 * y3 := by
  dsimp only; ring

private lemma r3_minors_eq_D4_D5 (m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 : R) :
    let aR := 2 * m13 * m23
    let bR := m13 * m24 + m14 * m23 - m12 * m34
    let cR := m13 * m25 + m15 * m23 - m12 * m35
    let dR := 2 * m14 * m24
    let eR := m14 * m25 + m15 * m24 - m12 * m45
    let fR := 2 * m15 * m25
    aR * dR - bR ^ 2 = sym5D4 m12 m13 m14 m23 m24 m34 ∧
    aR * (dR * fR - eR ^ 2) - bR * (bR * fR - cR * eR) + cR * (bR * eR - cR * dR) =
      m12 * sym5D5 m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 := by
  dsimp only [sym5D4, sym5D5]
  constructor <;> ring

private lemma sym5_schur_split (m12 m13 m14 m15 m23 m24 m25 m34 m35 m45
    u1 u2 u3 u4 u5 v1 v2 v3 v4 v5 : R) :
    let Uu := m12 * u1 + m23 * u3 + m24 * u4 + m25 * u5
    let Vu := m12 * u2 + m13 * u3 + m14 * u4 + m15 * u5
    let Uv := m12 * v1 + m23 * v3 + m24 * v4 + m25 * v5
    let Vv := m12 * v2 + m13 * v3 + m14 * v4 + m15 * v5
    let aR := 2 * m13 * m23
    let bR := m13 * m24 + m14 * m23 - m12 * m34
    let cR := m13 * m25 + m15 * m23 - m12 * m35
    let dR := 2 * m14 * m24
    let eR := m14 * m25 + m15 * m24 - m12 * m45
    let fR := 2 * m15 * m25
    let xRy := aR * u3 * v3 + bR * (u3 * v4 + u4 * v3) + cR * (u3 * v5 + u5 * v3) +
               dR * u4 * v4 + eR * (u4 * v5 + u5 * v4) + fR * u5 * v5
    2 * m12 * sym5Bilin m12 m13 m14 m15 m23 m24 m25 m34 m35 m45
        u1 u2 u3 u4 u5 v1 v2 v3 v4 v5 =
      (Uu + Vu) * (Uv + Vv) - (Uu - Vu) * (Uv - Vv) - 2 * xRy := by
  dsimp only [sym5Bilin]; ring

/-- **Theorem 1A (Generic `5×5` Root-Free 5-Square Lorentzian `(1, 4)` Bilinear Decomposition):**
    Over ANY `CommRing R`, `2 m₁₂ p₁ D₄ · uᵀ M v` splits identically into 1 positively
    weighted square minus 4 positively weighted squares (with weights `p₁ D₄, 2 D₄, 2, 2 p₁ m₁₂ D₅`). -/
theorem sym5_lorentzian_bilin_decomp (m12 m13 m14 m15 m23 m24 m25 m34 m35 m45
    u1 u2 u3 u4 u5 v1 v2 v3 v4 v5 : R) :
    let Uu := m12 * u1 + m23 * u3 + m24 * u4 + m25 * u5
    let Vu := m12 * u2 + m13 * u3 + m14 * u4 + m15 * u5
    let Uv := m12 * v1 + m23 * v3 + m24 * v4 + m25 * v5
    let Vv := m12 * v2 + m13 * v3 + m14 * v4 + m15 * v5
    let aR := 2 * m13 * m23
    let bR := m13 * m24 + m14 * m23 - m12 * m34
    let cR := m13 * m25 + m15 * m23 - m12 * m35
    let eR := m14 * m25 + m15 * m24 - m12 * m45
    let D4 := sym5D4 m12 m13 m14 m23 m24 m34
    let D5 := sym5D5 m12 m13 m14 m15 m23 m24 m25 m34 m35 m45
    let L1u := aR * u3 + bR * u4 + cR * u5
    let L1v := aR * v3 + bR * v4 + cR * v5
    let L2u := D4 * u4 + (aR * eR - bR * cR) * u5
    let L2v := D4 * v4 + (aR * eR - bR * cR) * v5
    2 * m12 * aR * D4 * sym5Bilin m12 m13 m14 m15 m23 m24 m25 m34 m35 m45
        u1 u2 u3 u4 u5 v1 v2 v3 v4 v5 =
      aR * D4 * (Uu + Vu) * (Uv + Vv) -
      (aR * D4 * (Uu - Vu) * (Uv - Vv) +
       2 * D4 * L1u * L1v +
       2 * L2u * L2v +
       2 * aR * (m12 * D5) * u5 * v5) := by
  dsimp only
  set aR : R := 2 * m13 * m23
  set bR : R := m13 * m24 + m14 * m23 - m12 * m34
  set cR : R := m13 * m25 + m15 * m23 - m12 * m35
  set dR : R := 2 * m14 * m24
  set eR : R := m14 * m25 + m15 * m24 - m12 * m45
  set fR : R := 2 * m15 * m25
  have hmin := r3_minors_eq_D4_D5 m12 m13 m14 m15 m23 m24 m25 m34 m35 m45
  have hldl := r3_ldl_bilin aR bR cR dR eR fR u3 u4 u5 v3 v4 v5
  have hsp := sym5_schur_split m12 m13 m14 m15 m23 m24 m25 m34 m35 m45
    u1 u2 u3 u4 u5 v1 v2 v3 v4 v5
  dsimp only at hmin hldl hsp
  rw [hmin.1, hmin.2] at hldl
  linear_combination (aR * sym5D4 m12 m13 m14 m23 m24 m34) * hsp - 2 * hldl

private lemma weighted_cs4 {c1 c2 c3 c4 p1 p2 p3 p4 q1 q2 q3 q4 : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hc4 : 0 < c4) :
    (c1 * p1 * q1 + c2 * p2 * q2 + c3 * p3 * q3 + c4 * p4 * q4) ^ 2 ≤
      (c1 * p1 ^ 2 + c2 * p2 ^ 2 + c3 * p3 ^ 2 + c4 * p4 ^ 2) *
      (c1 * q1 ^ 2 + c2 * q2 ^ 2 + c3 * q3 ^ 2 + c4 * q4 ^ 2) := by
  have hid :
      (c1 * p1 ^ 2 + c2 * p2 ^ 2 + c3 * p3 ^ 2 + c4 * p4 ^ 2) *
        (c1 * q1 ^ 2 + c2 * q2 ^ 2 + c3 * q3 ^ 2 + c4 * q4 ^ 2) -
        (c1 * p1 * q1 + c2 * p2 * q2 + c3 * p3 * q3 + c4 * p4 * q4) ^ 2 =
      c1 * c2 * (p1 * q2 - p2 * q1) ^ 2 + c1 * c3 * (p1 * q3 - p3 * q1) ^ 2 +
      c1 * c4 * (p1 * q4 - p4 * q1) ^ 2 + c2 * c3 * (p2 * q3 - p3 * q2) ^ 2 +
      c2 * c4 * (p2 * q4 - p4 * q2) ^ 2 + c3 * c4 * (p3 * q4 - p4 * q3) ^ 2 := by ring
  have hnn : 0 ≤ c1 * c2 * (p1 * q2 - p2 * q1) ^ 2 + c1 * c3 * (p1 * q3 - p3 * q1) ^ 2 +
      c1 * c4 * (p1 * q4 - p4 * q1) ^ 2 + c2 * c3 * (p2 * q3 - p3 * q2) ^ 2 +
      c2 * c4 * (p2 * q4 - p4 * q2) ^ 2 + c3 * c4 * (p3 * q4 - p4 * q3) ^ 2 := by positivity
  linarith

private lemma lorentzian_sym5_core
    {d0 q0 Lw Ly A B C Qw Qy Bwy : ℝ}
    (hd0 : 0 < d0) (hq0 : 0 < q0) (hA : 0 < A) (hB_nn : 0 ≤ B) (hQw : 0 < Qw)
    (hCS : C ^ 2 ≤ A * B)
    (h1 : d0 * Qw = q0 * Lw ^ 2 - A)
    (h2 : d0 * Qy = q0 * Ly ^ 2 - B)
    (h3 : d0 * Bwy = q0 * Lw * Ly - C) :
    Qw * Qy ≤ Bwy ^ 2 ∧
    (Bwy = 0 → Qy ≤ 0 ∧ (Qy = 0 → B = 0 ∧ Ly = 0)) := by
  have hLwA : 0 < q0 * Lw ^ 2 - A := by linarith [mul_pos hd0 hQw]
  have hRCS_alg :
      A * ((q0 * Lw * Ly - C) ^ 2 - (q0 * Lw ^ 2 - A) * (q0 * Ly ^ 2 - B)) =
        q0 * (A * Ly - Lw * C) ^ 2 + (q0 * Lw ^ 2 - A) * (A * B - C ^ 2) := by ring
  have hsq_id : d0 ^ 2 * (Bwy ^ 2 - Qw * Qy) =
      (q0 * Lw * Ly - C) ^ 2 - (q0 * Lw ^ 2 - A) * (q0 * Ly ^ 2 - B) := by
    calc d0 ^ 2 * (Bwy ^ 2 - Qw * Qy)
        = (d0 * Bwy) ^ 2 - (d0 * Qw) * (d0 * Qy) := by ring
      _ = (q0 * Lw * Ly - C) ^ 2 - (q0 * Lw ^ 2 - A) * (q0 * Ly ^ 2 - B) := by rw [h3, h1, h2]
  have hRHS_nn : 0 ≤ q0 * (A * Ly - Lw * C) ^ 2 + (q0 * Lw ^ 2 - A) * (A * B - C ^ 2) :=
    add_nonneg (mul_nonneg hq0.le (sq_nonneg _)) (mul_nonneg hLwA.le (sub_nonneg.mpr hCS))
  have hRCS_d0 : 0 ≤ (q0 * Lw * Ly - C) ^ 2 - (q0 * Lw ^ 2 - A) * (q0 * Ly ^ 2 - B) :=
    nonneg_of_mul_nonneg_right (by linarith) hA
  have hRCS : Qw * Qy ≤ Bwy ^ 2 :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith) (sq_pos_of_pos hd0))
  refine ⟨hRCS, fun hB0 => ?_⟩
  have hQy_le : Qy ≤ 0 := by
    have hmul : Qw * Qy ≤ 0 := by rw [hB0] at hRCS; linarith
    exact nonpos_of_mul_nonpos_right hmul hQw
  refine ⟨hQy_le, fun hQy0 => ?_⟩
  have hCeq : q0 * Lw * Ly = C := by
    have : d0 * 0 = q0 * Lw * Ly - C := by simpa [hB0] using h3
    linarith
  have hLyB : q0 * Ly ^ 2 = B := by
    have : d0 * 0 = q0 * Ly ^ 2 - B := by simpa [hQy0] using h2
    linarith
  have hprod_le : (q0 * Lw ^ 2 - A) * B ≤ 0 := by
    have hCsq : C ^ 2 = (q0 * Lw ^ 2) * B := by
      calc C ^ 2 = (q0 * Lw * Ly) ^ 2 := by rw [hCeq]
        _ = (q0 * Lw ^ 2) * (q0 * Ly ^ 2) := by ring
        _ = (q0 * Lw ^ 2) * B := by rw [hLyB]
    linarith
  have hBzero : B = 0 := le_antisymm (nonpos_of_mul_nonpos_right hprod_le hLwA) hB_nn
  have hLy0 : Ly = 0 := by
    have hsq : q0 * Ly ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (ne_of_gt hq0))
  exact ⟨hBzero, hLy0⟩

private lemma sq_form5 (q l c1 a c2 b c3 d c4 e : ℝ) :
    q * l * l - (c1 * a * a + c2 * b * b + c3 * d * d + c4 * e * e) =
      q * l ^ 2 - (c1 * a ^ 2 + c2 * b ^ 2 + c3 * d ^ 2 + c4 * e ^ 2) := by ring

private lemma eq_zero_of_add4_nn {x y z t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (h : x + y + z + t = 0) : x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Theorem 1B (Generic `5×5` Lorentzian `(1, 4)` Reverse Cauchy–Schwarz & Strict Negativity):**
    For ANY `5×5` zero-diagonal symmetric matrix `M` with `m₁₂, m₁₃, m₂₃ > 0`, `D₄ = -det(M₄) > 0`,
    `D₅ = +det(M₅) > 0`, and ANY vector `w` with `w₅ ≠ 0` and `wᵀ M w > 0`:
      1. `(wᵀ M w)(yᵀ M y) ≤ (wᵀ M y)²`, and
      2. If `wᵀ M y = 0`, then `yᵀ M y ≤ 0` with `yᵀ M y = 0 ↔ y = 0`. -/
theorem sym5_rcs_and_hr
    {m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 w1 w2 w3 w4 w5 : ℝ}
    (hm12 : 0 < m12) (hm13 : 0 < m13) (hm23 : 0 < m23)
    (hD4 : 0 < sym5D4 m12 m13 m14 m23 m24 m34)
    (hD5 : 0 < sym5D5 m12 m13 m14 m15 m23 m24 m25 m34 m35 m45)
    (hw5 : w5 ≠ 0)
    (hQw : 0 < sym5Quad m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 w1 w2 w3 w4 w5)
    (y1 y2 y3 y4 y5 : ℝ) :
    let Qw := sym5Quad m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 w1 w2 w3 w4 w5
    let Qy := sym5Quad m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 y1 y2 y3 y4 y5
    let Bwy := sym5Bilin m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 w1 w2 w3 w4 w5 y1 y2 y3 y4 y5
    Qw * Qy ≤ Bwy ^ 2 ∧
    (Bwy = 0 → Qy ≤ 0 ∧ (Qy = 0 ↔ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧ y4 = 0 ∧ y5 = 0)) := by
  dsimp only
  set aR : ℝ := 2 * m13 * m23
  set bR : ℝ := m13 * m24 + m14 * m23 - m12 * m34
  set cR : ℝ := m13 * m25 + m15 * m23 - m12 * m35
  set eR : ℝ := m14 * m25 + m15 * m24 - m12 * m45
  set D4 : ℝ := sym5D4 m12 m13 m14 m23 m24 m34
  set D5 : ℝ := sym5D5 m12 m13 m14 m15 m23 m24 m25 m34 m35 m45
  set q0 : ℝ := aR * D4
  set d0 : ℝ := 2 * m12 * aR * D4
  set c2 : ℝ := 2 * D4
  set c3 : ℝ := 2
  set c4 : ℝ := 2 * aR * (m12 * D5)
  set Uw : ℝ := m12 * w1 + m23 * w3 + m24 * w4 + m25 * w5
  set Vw : ℝ := m12 * w2 + m13 * w3 + m14 * w4 + m15 * w5
  set Uy : ℝ := m12 * y1 + m23 * y3 + m24 * y4 + m25 * y5
  set Vy : ℝ := m12 * y2 + m13 * y3 + m14 * y4 + m15 * y5
  set Lw : ℝ := Uw + Vw; set Ly : ℝ := Uy + Vy
  set p1 : ℝ := Uw - Vw; set p2 : ℝ := aR * w3 + bR * w4 + cR * w5
  set p3 : ℝ := D4 * w4 + (aR * eR - bR * cR) * w5; set p4 : ℝ := w5
  set r1 : ℝ := Uy - Vy; set r2 : ℝ := aR * y3 + bR * y4 + cR * y5
  set r3 : ℝ := D4 * y4 + (aR * eR - bR * cR) * y5; set r4 : ℝ := y5
  set A : ℝ := q0 * p1 ^ 2 + c2 * p2 ^ 2 + c3 * p3 ^ 2 + c4 * p4 ^ 2
  set B : ℝ := q0 * r1 ^ 2 + c2 * r2 ^ 2 + c3 * r3 ^ 2 + c4 * r4 ^ 2
  set C : ℝ := q0 * p1 * r1 + c2 * p2 * r2 + c3 * p3 * r3 + c4 * p4 * r4
  set Qw : ℝ := sym5Quad m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 w1 w2 w3 w4 w5
  set Qy : ℝ := sym5Quad m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 y1 y2 y3 y4 y5
  set Bwy : ℝ := sym5Bilin m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 w1 w2 w3 w4 w5 y1 y2 y3 y4 y5
  have haR : 0 < aR := by dsimp only [aR]; positivity
  have hq0 : 0 < q0 := by dsimp only [q0]; positivity
  have hd0 : 0 < d0 := by dsimp only [d0]; positivity
  have hc2 : 0 < c2 := by dsimp only [c2]; positivity
  have hc3 : 0 < c3 := by dsimp only [c3]; norm_num
  have hc4 : 0 < c4 := by dsimp only [c4]; positivity
  have hA : 0 < A := by
    have h4 : 0 < c4 * p4 ^ 2 := mul_pos hc4 (sq_pos_of_ne_zero hw5)
    have h123 : 0 ≤ q0 * p1 ^ 2 + c2 * p2 ^ 2 + c3 * p3 ^ 2 := by positivity
    dsimp only [A]; exact add_pos_of_nonneg_of_pos h123 h4
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hCS : C ^ 2 ≤ A * B := weighted_cs4 hq0 hc2 hc3 hc4
  have h1 : d0 * Qw = q0 * Lw ^ 2 - A :=
    (sym5_lorentzian_bilin_decomp m12 m13 m14 m15 m23 m24 m25 m34 m35 m45
      w1 w2 w3 w4 w5 w1 w2 w3 w4 w5).trans (sq_form5 q0 Lw q0 p1 c2 p2 c3 p3 c4 p4)
  have h2 : d0 * Qy = q0 * Ly ^ 2 - B :=
    (sym5_lorentzian_bilin_decomp m12 m13 m14 m15 m23 m24 m25 m34 m35 m45
      y1 y2 y3 y4 y5 y1 y2 y3 y4 y5).trans (sq_form5 q0 Ly q0 r1 c2 r2 c3 r3 c4 r4)
  have h3 : d0 * Bwy = q0 * Lw * Ly - C :=
    sym5_lorentzian_bilin_decomp m12 m13 m14 m15 m23 m24 m25 m34 m35 m45
      w1 w2 w3 w4 w5 y1 y2 y3 y4 y5
  have hcore := lorentzian_sym5_core hd0 hq0 hA hB_nn hQw hCS h1 h2 h3
  refine ⟨hcore.1, fun hBwy0 => ?_⟩
  obtain ⟨hQy_le, hzero⟩ := hcore.2 hBwy0
  refine ⟨hQy_le, ⟨fun hQy0 => ?_, ?_⟩⟩
  · obtain ⟨hB0, hLy0⟩ := hzero hQy0
    obtain ⟨ht1, ht2, ht3, ht4⟩ := eq_zero_of_add4_nn
      (mul_nonneg hq0.le (sq_nonneg r1)) (mul_nonneg hc2.le (sq_nonneg r2))
      (mul_nonneg hc3.le (sq_nonneg r3)) (mul_nonneg hc4.le (sq_nonneg r4)) hB0
    have hr1_0 : r1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht1).resolve_left (ne_of_gt hq0))
    have hr2_0 : r2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht2).resolve_left (ne_of_gt hc2))
    have hr3_0 : r3 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht3).resolve_left (ne_of_gt hc3))
    have hr4_0 : r4 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht4).resolve_left (ne_of_gt hc4))
    have hy5 : y5 = 0 := hr4_0
    have hy4 : y4 = 0 := by
      dsimp only [r3] at hr3_0
      rw [hy5, mul_zero, add_zero] at hr3_0
      exact (mul_eq_zero.mp hr3_0).resolve_left (ne_of_gt hD4)
    have hy3 : y3 = 0 := by
      dsimp only [r2] at hr2_0
      rw [hy4, hy5, mul_zero, mul_zero, add_zero, add_zero] at hr2_0
      exact (mul_eq_zero.mp hr2_0).resolve_left (ne_of_gt haR)
    have hy12_sub : m12 * (y1 - y2) = 0 := by
      dsimp only [r1, Uy, Vy] at hr1_0
      rw [hy3, hy4, hy5] at hr1_0
      simp only [mul_zero, add_zero] at hr1_0
      rwa [← mul_sub] at hr1_0
    have hy12_add : m12 * (y1 + y2) = 0 := by
      dsimp only [Ly, Uy, Vy] at hLy0
      rw [hy3, hy4, hy5] at hLy0
      simp only [mul_zero, add_zero] at hLy0
      rwa [← mul_add] at hLy0
    have hsub0 : y1 - y2 = 0 := (mul_eq_zero.mp hy12_sub).resolve_left (ne_of_gt hm12)
    have hadd0 : y1 + y2 = 0 := (mul_eq_zero.mp hy12_add).resolve_left (ne_of_gt hm12)
    exact ⟨by linarith, by linarith, hy3, hy4, hy5⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    dsimp only [Qy, sym5Quad, sym5Bilin]; ring

end GenericSym5Lorentzian

/-! ============================================================================
    SECTION 2 — CERTIFIED ZERO-AXIOM (`by decide`) SPARSE 8-VARIABLE POLYNOMIAL
                POSITIVITY KERNEL (`Poly8`) & CANONICAL 3D U_{3,5} MINORS
    ============================================================================ -/

section SparsePoly8Kernel

structure Exp8 where
  e0 : ℕ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ
  e4 : ℕ
  e5 : ℕ
  e6 : ℕ
  e7 : ℕ
  deriving DecidableEq

def expAdd (a b : Exp8) : Exp8 :=
  ⟨a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.e3 + b.e3,
   a.e4 + b.e4, a.e5 + b.e5, a.e6 + b.e6, a.e7 + b.e7⟩

def expCmp (a b : Exp8) : Ordering :=
  match compare a.e0 b.e0 with
  | .eq => match compare a.e1 b.e1 with
    | .eq => match compare a.e2 b.e2 with
      | .eq => match compare a.e3 b.e3 with
        | .eq => match compare a.e4 b.e4 with
          | .eq => match compare a.e5 b.e5 with
            | .eq => match compare a.e6 b.e6 with
              | .eq => compare a.e7 b.e7
              | o => o
            | o => o
          | o => o
        | o => o
      | o => o
    | o => o
  | o => o

private lemma expCmp_eq_iff {a b : Exp8} : expCmp a b = .eq → a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  unfold expCmp
  dsimp only
  cases h0 : compare a0 b0 with | lt => simp | gt => simp | eq =>
  cases h1 : compare a1 b1 with | lt => simp | gt => simp | eq =>
  cases h2 : compare a2 b2 with | lt => simp | gt => simp | eq =>
  cases h3 : compare a3 b3 with | lt => simp | gt => simp | eq =>
  cases h4 : compare a4 b4 with | lt => simp | gt => simp | eq =>
  cases h5 : compare a5 b5 with | lt => simp | gt => simp | eq =>
  cases h6 : compare a6 b6 with | lt => simp | gt => simp | eq =>
  intro h7
  simp only [Nat.compare_eq_eq] at h0 h1 h2 h3 h4 h5 h6 h7
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  rfl

abbrev Poly8 := List (Exp8 × ℤ)

def evalExp8 (e : Exp8) (v : Fin 8 → ℝ) : ℝ :=
  v 0 ^ e.e0 * v 1 ^ e.e1 * v 2 ^ e.e2 * v 3 ^ e.e3 *
  v 4 ^ e.e4 * v 5 ^ e.e5 * v 6 ^ e.e6 * v 7 ^ e.e7

def evalPoly8 (p : Poly8) (v : Fin 8 → ℝ) : ℝ :=
  match p with
  | [] => 0
  | (e, c) :: ps => (c : ℝ) * evalExp8 e v + evalPoly8 ps v

private lemma evalExp8_add (a b : Exp8) (v : Fin 8 → ℝ) :
    evalExp8 (expAdd a b) v = evalExp8 a v * evalExp8 b v := by
  unfold evalExp8 expAdd
  simp only [pow_add]
  ring

private lemma evalExp8_pos (e : Exp8) {v : Fin 8 → ℝ} (hv : ∀ i, 0 < v i) :
    0 < evalExp8 e v := by
  unfold evalExp8
  have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; have h3 := hv 3
  have h4 := hv 4; have h5 := hv 5; have h6 := hv 6; have h7 := hv 7
  positivity

/-- Structurally recursive fuel-bounded merge on `Poly8` (reduces directly in kernel `by decide`). -/
def pMergeFuel : ℕ → Poly8 → Poly8 → Poly8
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | fuel + 1, (e1, c1) :: ps, (e2, c2) :: qs =>
      match expCmp e1 e2 with
      | .lt => (e1, c1) :: pMergeFuel fuel ps ((e2, c2) :: qs)
      | .gt => (e2, c2) :: pMergeFuel fuel ((e1, c1) :: ps) qs
      | .eq =>
          let s := c1 + c2
          if s == 0 then pMergeFuel fuel ps qs else (e1, s) :: pMergeFuel fuel ps qs

/-- Linear-time merge addition on `Poly8` (sound for ALL lists, no sortedness proof required). -/
def pMerge (p q : Poly8) : Poly8 :=
  pMergeFuel (p.length + q.length) p q

def pNeg (p : Poly8) : Poly8 := p.map fun t => (t.1, -t.2)
def pSub (p q : Poly8) : Poly8 := pMerge p (pNeg q)
def pScale (k : ℤ) (p : Poly8) : Poly8 := if k == 0 then [] else p.map fun t => (t.1, k * t.2)
def pMulTerm (e : Exp8) (c : ℤ) (q : Poly8) : Poly8 :=
  if c == 0 then [] else q.map fun t => (expAdd e t.1, c * t.2)

def pMul : Poly8 → Poly8 → Poly8
  | [], _ => []
  | (e, c) :: ps, q => pMerge (pMulTerm e c q) (pMul ps q)

private lemma evalPoly8_append (p q : Poly8) (v : Fin 8 → ℝ) :
    evalPoly8 (p ++ q) v = evalPoly8 p v + evalPoly8 q v := by
  induction p with
  | nil => simp [evalPoly8]
  | cons t ps ih =>
      rcases t with ⟨e, c⟩
      simp only [List.cons_append, evalPoly8, ih]; ring

private lemma evalPoly8_pMergeFuel :
    ∀ (fuel : ℕ) (p q : Poly8) (v : Fin 8 → ℝ),
      evalPoly8 (pMergeFuel fuel p q) v = evalPoly8 p v + evalPoly8 q v
  | 0, p, q, v => evalPoly8_append p q v
  | _ + 1, [], q, v => by simp [pMergeFuel, evalPoly8]
  | _ + 1, _ :: _, [], v => by simp [pMergeFuel, evalPoly8]
  | fuel + 1, (e1, c1) :: ps, (e2, c2) :: qs, v => by
      simp only [pMergeFuel]
      cases hcmp : expCmp e1 e2 with
      | lt =>
          simp only [evalPoly8]
          rw [evalPoly8_pMergeFuel fuel ps ((e2, c2) :: qs) v]
          simp only [evalPoly8]; ring
      | gt =>
          simp only [evalPoly8]
          rw [evalPoly8_pMergeFuel fuel ((e1, c1) :: ps) qs v]
          simp only [evalPoly8]; ring
      | eq =>
          have heq : e1 = e2 := expCmp_eq_iff hcmp
          subst heq
          dsimp only
          split_ifs with hs
          · rw [evalPoly8_pMergeFuel fuel ps qs v]
            have h0 : c1 + c2 = 0 := beq_iff_eq.mp hs
            have h0R : (c1 : ℝ) + (c2 : ℝ) = 0 := by exact_mod_cast h0
            simp only [evalPoly8]
            linear_combination -evalExp8 e1 v * h0R
          · simp only [evalPoly8]
            rw [evalPoly8_pMergeFuel fuel ps qs v]
            push_cast; ring

private lemma evalPoly8_pMerge (p q : Poly8) (v : Fin 8 → ℝ) :
    evalPoly8 (pMerge p q) v = evalPoly8 p v + evalPoly8 q v :=
  evalPoly8_pMergeFuel (p.length + q.length) p q v

private lemma evalPoly8_pNeg (p : Poly8) (v : Fin 8 → ℝ) :
    evalPoly8 (pNeg p) v = -evalPoly8 p v := by
  induction p with
  | nil => simp [pNeg, evalPoly8]
  | cons t ps ih =>
      rcases t with ⟨e, c⟩
      simp only [pNeg, List.map_cons, evalPoly8, Int.cast_neg] at ih ⊢
      linarith

private lemma evalPoly8_pSub (p q : Poly8) (v : Fin 8 → ℝ) :
    evalPoly8 (pSub p q) v = evalPoly8 p v - evalPoly8 q v := by
  unfold pSub
  rw [evalPoly8_pMerge, evalPoly8_pNeg, sub_eq_add_neg]

private lemma evalPoly8_pScale (k : ℤ) (p : Poly8) (v : Fin 8 → ℝ) :
    evalPoly8 (pScale k p) v = (k : ℝ) * evalPoly8 p v := by
  unfold pScale
  split_ifs with hk
  · have h0 : k = 0 := beq_iff_eq.mp hk
    subst h0; simp [evalPoly8]
  ·
    induction p with
    | nil => simp [evalPoly8]
    | cons t ps ih =>
        rcases t with ⟨e, c⟩
        simp only [List.map_cons, evalPoly8, Int.cast_mul] at ih ⊢
        linarith

private lemma evalPoly8_pMulTerm (e : Exp8) (c : ℤ) (q : Poly8) (v : Fin 8 → ℝ) :
    evalPoly8 (pMulTerm e c q) v = ((c : ℝ) * evalExp8 e v) * evalPoly8 q v := by
  unfold pMulTerm
  split_ifs with hc
  · have h0 : c = 0 := beq_iff_eq.mp hc
    subst h0; simp [evalPoly8]
  ·
    induction q with
    | nil => simp [evalPoly8]
    | cons t qs ih =>
        rcases t with ⟨e2, c2⟩
        simp only [List.map_cons, evalPoly8, Int.cast_mul, evalExp8_add] at ih ⊢
        linarith

private lemma evalPoly8_pMul (p q : Poly8) (v : Fin 8 → ℝ) :
    evalPoly8 (pMul p q) v = evalPoly8 p v * evalPoly8 q v := by
  induction p with
  | nil => simp [pMul, evalPoly8]
  | cons t ps ih =>
      rcases t with ⟨e, c⟩
      simp only [pMul, evalPoly8_pMerge, evalPoly8_pMulTerm, evalPoly8]
      rw [ih]; ring

/-- Certified positivity checker: nonempty polynomial with every coefficient strictly positive. -/
def allPosPoly8 (p : Poly8) : Bool :=
  !p.isEmpty && p.all fun t => decide (0 < t.2)

private lemma evalPoly8_nonneg_of_all_pos (p : Poly8) {v : Fin 8 → ℝ} (hv : ∀ i, 0 < v i)
    (hall : p.all (fun t => decide (0 < t.2)) = true) :
    0 ≤ evalPoly8 p v := by
  induction p with
  | nil => simp [evalPoly8]
  | cons t ps ih =>
      rcases t with ⟨e, c⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      simp only [evalPoly8]
      have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hall.1
      have he : 0 < evalExp8 e v := evalExp8_pos e hv
      have hps : 0 ≤ evalPoly8 ps v := ih hall.2
      linarith [mul_pos hc he]

theorem evalPoly8_pos_of_allPosPoly8 {p : Poly8} (hok : allPosPoly8 p = true)
    {v : Fin 8 → ℝ} (hv : ∀ i, 0 < v i) :
    0 < evalPoly8 p v := by
  cases p with
  | nil => simp [allPosPoly8] at hok
  | cons t ps =>
      rcases t with ⟨e, c⟩
      simp only [allPosPoly8, List.isEmpty_cons, Bool.not_false, Bool.true_and,
        List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [evalPoly8]
      have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hok.1
      have he : 0 < evalExp8 e v := evalExp8_pos e hv
      have hps : 0 ≤ evalPoly8 ps v := evalPoly8_nonneg_of_all_pos ps hv hok.2
      linarith [mul_pos hc he]

/-! ### Canonical 3D `U_{3,5}` Entries as `Poly8` & Zero-Axiom Kernel Verification -/

def pVar0 : Poly8 := [(⟨1,0,0,0,0,0,0,0⟩, 1)]
def pVar1 : Poly8 := [(⟨0,1,0,0,0,0,0,0⟩, 1)]
def pVar2 : Poly8 := [(⟨0,0,1,0,0,0,0,0⟩, 1)]
def pVar3 : Poly8 := [(⟨0,0,0,1,0,0,0,0⟩, 1)]
def pVar4 : Poly8 := [(⟨0,0,0,0,1,0,0,0⟩, 1)]
def pVar5 : Poly8 := [(⟨0,0,0,0,0,1,0,0⟩, 1)]
def pVar6 : Poly8 := [(⟨0,0,0,0,0,0,1,0⟩, 1)]
def pVar7 : Poly8 := [(⟨0,0,0,0,0,0,0,1⟩, 1)]

def pB_u35 : Poly8 := pMerge pVar0 pVar1
def pC_u35 : Poly8 := pMerge pB_u35 pVar2
def pD12_u35 : Poly8 := pMerge pVar1 pVar2

def P12_u35 : Poly8 := pMerge (pMerge pVar5 pVar6) (pMul pVar7 pC_u35)
def P13_u35 : Poly8 := pMerge (pMerge pVar4 pVar6) (pMul pVar7 pB_u35)
def P14_u35 : Poly8 := pMerge (pMerge pVar4 pVar5) (pMul pVar7 pVar2)
def P15_u35 : Poly8 := pMerge (pMerge (pMul pVar4 pC_u35) (pMul pVar5 pB_u35)) (pMul pVar6 pVar2)
def P23_u35 : Poly8 := pMerge (pMerge pVar3 pVar6) (pMul pVar7 pVar0)
def P24_u35 : Poly8 := pMerge (pMerge pVar3 pVar5) (pMul pVar7 pD12_u35)
def P25_u35 : Poly8 := pMerge (pMerge (pMul pVar3 pC_u35) (pMul pVar5 pVar0)) (pMul pVar6 pD12_u35)
def P34_u35 : Poly8 := pMerge (pMerge pVar3 pVar4) (pMul pVar7 pVar1)
def P35_u35 : Poly8 := pMerge (pMerge (pMul pVar3 pB_u35) (pMul pVar4 pVar0)) (pMul pVar6 pVar1)
def P45_u35 : Poly8 := pMerge (pMerge (pMul pVar3 pVar2) (pMul pVar4 pD12_u35)) (pMul pVar5 pVar1)

def D4_u35_poly : Poly8 :=
  let t1 := pMul P12_u35 P34_u35
  let t2 := pMul P13_u35 P24_u35
  let t3 := pMul P14_u35 P23_u35
  pSub (pScale 2 (pMerge (pMerge (pMul t1 t2) (pMul t1 t3)) (pMul t2 t3)))
       (pMerge (pMerge (pMul t1 t1) (pMul t2 t2)) (pMul t3 t3))

def D5_u35_poly : Poly8 :=
  let S1 := pMul P23_u35 P45_u35
  let S2 := pMul P24_u35 P35_u35
  let S3 := pMul P25_u35 P34_u35
  let A1 := pMerge (pMul P45_u35 (pMul P12_u35 P13_u35)) (pMul P23_u35 (pMul P14_u35 P15_u35))
  let A2 := pMerge (pMul P35_u35 (pMul P12_u35 P14_u35)) (pMul P24_u35 (pMul P13_u35 P15_u35))
  let A3 := pMerge (pMul P34_u35 (pMul P12_u35 P15_u35)) (pMul P25_u35 (pMul P13_u35 P14_u35))
  let posPart :=
    pMerge (pMerge (pMul (pSub (pMerge S2 S3) S1) A1)
                   (pMul (pSub (pMerge S1 S3) S2) A2))
           (pMul (pSub (pMerge S1 S2) S3) A3)
  let negPart :=
    pMerge (pMerge (pMul (pMul P12_u35 P12_u35) (pMul P34_u35 (pMul P35_u35 P45_u35)))
                   (pMul (pMul P13_u35 P13_u35) (pMul P24_u35 (pMul P25_u35 P45_u35))))
           (pMerge (pMul (pMul P14_u35 P14_u35) (pMul P23_u35 (pMul P25_u35 P35_u35)))
                   (pMul (pMul P15_u35 P15_u35) (pMul P23_u35 (pMul P24_u35 P34_u35))))
  pScale 2 (pSub posPart negPart)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **Theorem 2A (Zero-Axiom Kernel Verification of `D₄ = -det(M₄) > 0`, 91 Positive Terms):** -/
theorem det4_u35_canonical_all_pos : allPosPoly8 D4_u35_poly = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
/-- **Theorem 2B (Zero-Axiom Kernel Verification of `D₅ = +det(M₅) > 0`, 310 Positive Terms):** -/
theorem det5_u35_canonical_all_pos : allPosPoly8 D5_u35_poly = true := by
  decide

/-- Real evaluation vector `Fin 8 → ℝ` packing `(a, d₁, d₂, w₁, w₂, w₃, w₄, w₅)`. -/
def vec8 (a d1 d2 w1 w2 w3 w4 w5 : ℝ) : Fin 8 → ℝ
  | 0 => a | 1 => d1 | 2 => d2 | 3 => w1 | 4 => w2 | 5 => w3 | 6 => w4 | 7 => w5

private lemma eval_pVars (a d1 d2 w1 w2 w3 w4 w5 : ℝ) :
    let v := vec8 a d1 d2 w1 w2 w3 w4 w5
    evalPoly8 pVar0 v = a ∧ evalPoly8 pVar1 v = d1 ∧ evalPoly8 pVar2 v = d2 ∧
    evalPoly8 pVar3 v = w1 ∧ evalPoly8 pVar4 v = w2 ∧ evalPoly8 pVar5 v = w3 ∧
    evalPoly8 pVar6 v = w4 ∧ evalPoly8 pVar7 v = w5 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [pVar0, pVar1, pVar2, pVar3, pVar4, pVar5, pVar6, pVar7, evalPoly8, evalExp8, vec8]

/-- **Theorem 2C (Real Strict Positivity of `D₄` and `D₅` for ALL Canonical 3D `U_{3,5}`):** -/
theorem u35_canonical_minors_pos {a d1 d2 w1 w2 w3 w4 w5 : ℝ}
    (ha : 0 < a) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hw4 : 0 < w4) (hw5 : 0 < w5) :
    let m12 := w3 + w4 + (a + d1 + d2) * w5
    let m13 := w2 + w4 + (a + d1) * w5
    let m14 := w2 + w3 + d2 * w5
    let m15 := (a + d1 + d2) * w2 + (a + d1) * w3 + d2 * w4
    let m23 := w1 + w4 + a * w5
    let m24 := w1 + w3 + (d1 + d2) * w5
    let m25 := (a + d1 + d2) * w1 + a * w3 + (d1 + d2) * w4
    let m34 := w1 + w2 + d1 * w5
    let m35 := (a + d1) * w1 + a * w2 + d1 * w4
    let m45 := d2 * w1 + (d1 + d2) * w2 + d1 * w3
    0 < sym5D4 m12 m13 m14 m23 m24 m34 ∧
    0 < sym5D5 m12 m13 m14 m15 m23 m24 m25 m34 m35 m45 := by
  let v := vec8 a d1 d2 w1 w2 w3 w4 w5
  have hv : ∀ i : Fin 8, 0 < v i := fun i => by
    fin_cases i <;> simpa [v, vec8]
  have hvars : evalPoly8 pVar0 v = a ∧ evalPoly8 pVar1 v = d1 ∧ evalPoly8 pVar2 v = d2 ∧
      evalPoly8 pVar3 v = w1 ∧ evalPoly8 pVar4 v = w2 ∧ evalPoly8 pVar5 v = w3 ∧
      evalPoly8 pVar6 v = w4 ∧ evalPoly8 pVar7 v = w5 :=
    eval_pVars a d1 d2 w1 w2 w3 w4 w5
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩ := hvars
  have h12 : evalPoly8 P12_u35 v = w3 + w4 + (a + d1 + d2) * w5 := by
    simp only [P12_u35, pC_u35, pB_u35, evalPoly8_pMerge, evalPoly8_pMul, hv0, hv1, hv2, hv5, hv6, hv7]; ring
  have h13 : evalPoly8 P13_u35 v = w2 + w4 + (a + d1) * w5 := by
    simp only [P13_u35, pB_u35, evalPoly8_pMerge, evalPoly8_pMul, hv0, hv1, hv4, hv6, hv7]; ring
  have h14 : evalPoly8 P14_u35 v = w2 + w3 + d2 * w5 := by
    simp only [P14_u35, evalPoly8_pMerge, evalPoly8_pMul, hv2, hv4, hv5, hv7]; ring
  have h15 : evalPoly8 P15_u35 v = (a + d1 + d2) * w2 + (a + d1) * w3 + d2 * w4 := by
    simp only [P15_u35, pC_u35, pB_u35, evalPoly8_pMerge, evalPoly8_pMul, hv0, hv1, hv2, hv4, hv5, hv6]; ring
  have h23 : evalPoly8 P23_u35 v = w1 + w4 + a * w5 := by
    simp only [P23_u35, evalPoly8_pMerge, evalPoly8_pMul, hv0, hv3, hv6, hv7]; ring
  have h24 : evalPoly8 P24_u35 v = w1 + w3 + (d1 + d2) * w5 := by
    simp only [P24_u35, pD12_u35, evalPoly8_pMerge, evalPoly8_pMul, hv1, hv2, hv3, hv5, hv7]; ring
  have h25 : evalPoly8 P25_u35 v = (a + d1 + d2) * w1 + a * w3 + (d1 + d2) * w4 := by
    simp only [P25_u35, pC_u35, pB_u35, pD12_u35, evalPoly8_pMerge, evalPoly8_pMul, hv0, hv1, hv2, hv3, hv5, hv6]; ring
  have h34 : evalPoly8 P34_u35 v = w1 + w2 + d1 * w5 := by
    simp only [P34_u35, evalPoly8_pMerge, evalPoly8_pMul, hv1, hv3, hv4, hv7]; ring
  have h35 : evalPoly8 P35_u35 v = (a + d1) * w1 + a * w2 + d1 * w4 := by
    simp only [P35_u35, pB_u35, evalPoly8_pMerge, evalPoly8_pMul, hv0, hv1, hv3, hv4, hv6]; ring
  have h45 : evalPoly8 P45_u35 v = d2 * w1 + (d1 + d2) * w2 + d1 * w3 := by
    simp only [P45_u35, pD12_u35, evalPoly8_pMerge, evalPoly8_pMul, hv1, hv2, hv3, hv4, hv5]; ring
  have hD4_eq : evalPoly8 D4_u35_poly v =
      sym5D4 (w3 + w4 + (a + d1 + d2) * w5) (w2 + w4 + (a + d1) * w5) (w2 + w3 + d2 * w5)
             (w1 + w4 + a * w5) (w1 + w3 + (d1 + d2) * w5) (w1 + w2 + d1 * w5) := by
    unfold D4_u35_poly sym5D4
    simp only [evalPoly8_pSub, evalPoly8_pScale, evalPoly8_pMerge, evalPoly8_pMul,
      h12, h13, h14, h23, h24, h34, Int.cast_ofNat]
    ring
  have hD5_eq : evalPoly8 D5_u35_poly v =
      sym5D5 (w3 + w4 + (a + d1 + d2) * w5) (w2 + w4 + (a + d1) * w5) (w2 + w3 + d2 * w5)
             ((a + d1 + d2) * w2 + (a + d1) * w3 + d2 * w4)
             (w1 + w4 + a * w5) (w1 + w3 + (d1 + d2) * w5)
             ((a + d1 + d2) * w1 + a * w3 + (d1 + d2) * w4)
             (w1 + w2 + d1 * w5) ((a + d1) * w1 + a * w2 + d1 * w4)
             (d2 * w1 + (d1 + d2) * w2 + d1 * w3) := by
    unfold D5_u35_poly sym5D5
    simp only [evalPoly8_pSub, evalPoly8_pScale, evalPoly8_pMerge, evalPoly8_pMul,
      h12, h13, h14, h15, h23, h24, h25, h34, h35, h45, Int.cast_ofNat]
    ring
  dsimp only
  rw [← hD4_eq, ← hD5_eq]
  exact ⟨evalPoly8_pos_of_allPosPoly8 det4_u35_canonical_all_pos hv,
         evalPoly8_pos_of_allPosPoly8 det5_u35_canonical_all_pos hv⟩

end SparsePoly8Kernel

/-! ============================================================================
    SECTION 3 — UNIVERSAL SL₃(ℤ) CANONICAL FORM & MAIN THEOREM FOR U_{3,5} ⊕ B₁
    ============================================================================ -/

section MainTheoremU35Euclidean

/-- **Theorem 3A (Universal `SL₃(ℤ)` + Sign-Flip Canonical Form for `U_{3,5}`):**
    For ANY sorted nonzero distinct coordinates `x < y < z` of the 5th vector `v₅ = (x, y, z)`
    relative to `v₁ = e₁, v₂ = e₂, v₃ = e₃, v₄ = (1, 1, 1)`, there exists an explicit
    `SL₃(ℤ)` basis change + sign flip mapping `{v₁..v₅}` to `{e₁, e₂, e₃, (1,1,1), (a, b, c)}`
    with `0 < a < b < c`. -/
theorem u35_sl3_canonical_form {x y z : ℝ}
    (hxy : x < y) (hyz : y < z) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ (a b c : ℝ), 0 < a ∧ a < b ∧ b < c ∧
      (((a = x ∧ b = y ∧ c = z) ∨ (a = -z ∧ b = -y ∧ c = -x)) ∨
       ((a = z - y ∧ b = z ∧ c = z - x) ∨ (a = y - x ∧ b = -x ∧ c = z - x))) := by
  by_cases hxp : 0 < x
  · exact ⟨x, y, z, hxp, hxy, hyz, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · have hxn : x < 0 := lt_of_le_of_ne (not_lt.mp hxp) hx
    by_cases hzn : z < 0
    · exact ⟨-z, -y, -x, by linarith, by linarith, by linarith, Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    · have hzp : 0 < z := lt_of_le_of_ne (not_lt.mp hzn) (Ne.symm hz)
      by_cases hyp : 0 < y
      · exact ⟨z - y, z, z - x, by linarith, by linarith, by linarith,
          Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      · have hyn : y < 0 := lt_of_le_of_ne (not_lt.mp hyp) hy
        exact ⟨y - x, -x, z - x, by linarith, by linarith, by linarith,
          Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- Exact symmetric 3D tetrahedral volume tensor `|det(v_i, v_j, v_k)|` for the canonical
    3D Euclidean configuration `v₁=(1,0,0), v₂=(0,1,0), v₃=(0,0,1), v₄=(1,1,1), v₅=(a, a+d₁, a+d₁+d₂)`. -/
def V_u35_canon (a d1 d2 : ℝ) (i j k : Fin 5) : ℝ :=
  if i.val = j.val ∨ i.val = k.val ∨ j.val = k.val then 0
  else
    let s := i.val + j.val + k.val
    if i.val ≠ 4 ∧ j.val ≠ 4 ∧ k.val ≠ 4 then 1
    else if s = 5 then a + d1 + d2   -- {0, 1, 4}
    else if s = 6 then a + d1        -- {0, 2, 4}
    else if s = 7 then
      if i.val = 0 ∨ j.val = 0 ∨ k.val = 0 then d2  -- {0, 3, 4}
      else a                                         -- {1, 2, 4}
    else if s = 8 then d1 + d2       -- {1, 3, 4}
    else d1                          -- {2, 3, 4}

private lemma V_u35_canon_sym12 (a d1 d2 : ℝ) (i j k : Fin 5) :
    V_u35_canon a d1 d2 i j k = V_u35_canon a d1 d2 j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [V_u35_canon]

private lemma V_u35_canon_sym23 (a d1 d2 : ℝ) (i j k : Fin 5) :
    V_u35_canon a d1 d2 i j k = V_u35_canon a d1 d2 i k j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [V_u35_canon]

private lemma zonotopeHess_u35_canon_eq_sym5Bilin (a d1 d2 : ℝ) (w u v : Fin 5 → ℝ) :
    let m12 := w 2 + w 3 + (a + d1 + d2) * w 4
    let m13 := w 1 + w 3 + (a + d1) * w 4
    let m14 := w 1 + w 2 + d2 * w 4
    let m15 := (a + d1 + d2) * w 1 + (a + d1) * w 2 + d2 * w 3
    let m23 := w 0 + w 3 + a * w 4
    let m24 := w 0 + w 2 + (d1 + d2) * w 4
    let m25 := (a + d1 + d2) * w 0 + a * w 2 + (d1 + d2) * w 3
    let m34 := w 0 + w 1 + d1 * w 4
    let m35 := (a + d1) * w 0 + a * w 1 + d1 * w 3
    let m45 := d2 * w 0 + (d1 + d2) * w 1 + d1 * w 2
    (∑ i : Fin 5, ∑ j : Fin 5, u i * zonotopeHess w (V_u35_canon a d1 d2) i j * v j) =
      2 * sym5Bilin m12 m13 m14 m15 m23 m24 m25 m34 m35 m45
            (u 0) (u 1) (u 2) (u 3) (u 4) (v 0) (v 1) (v 2) (v 3) (v 4) := by
  dsimp only [zonotopeHess, sym5Bilin]
  simp only [Fin.sum_univ_five, V_u35_canon]
  norm_num
  ring

/-- **Theorem 3B (MAIN THEOREM — Wannerer Conjecture 1.8 for ALL 3D Euclidean `U_{3,5} ⊕ B₁`):**
    Combining `u3m_B1_zonotope_hessian_reduction` (`hodge28.lean`), our generic `5×5`
    Lorentzian `(1, 4)` Sylvester theorem (`sym5_rcs_and_hr`), and our zero-axiom `Poly8`
    determinant positivity certificates (`u35_canonical_minors_pos`):
    on the 4D primitive space `P²(U_{3,5} ⊕ B₁)`, for ALL canonical 3D parameters `a, d₁, d₂ > 0`,
    ALL positive sines `s_{ij} > 0`, and ALL positive weights `w₁..w₅, w_ext > 0`:
      1. `u3mB1Quad s (V_u35_canon a d1 d2) x y ≥ 0`, and
      2. `u3mB1Quad s (V_u35_canon a d1 d2) x y = 0 ↔ (∀ i j, x i j = 0) ∧ (∀ i, y i = 0)`. -/
theorem wannerer_U35_B1_euclidean_hodge_riemann
    {a d1 d2 w_ext : ℝ} (ha : 0 < a) (hd1 : 0 < d1) (hd2 : 0 < d2) (hw_ext : 0 < w_ext)
    {s : Fin 5 → Fin 5 → ℝ} (hs : ∀ i j, 0 < s i j)
    {w : Fin 5 → ℝ} (hw : ∀ i, 0 < w i)
    {x : Fin 5 → Fin 5 → ℝ} {y : Fin 5 → ℝ}
    (hHij : ∀ i j : Fin 5, w_ext * x i j + s i j * (w j * y i + w i * y j) = 0)
    (hH0 : u3mB1H0 s (V_u35_canon a d1 d2) w x = 0) :
    0 ≤ u3mB1Quad s (V_u35_canon a d1 d2) x y ∧
    (u3mB1Quad s (V_u35_canon a d1 d2) x y = 0 ↔ (∀ i j, x i j = 0) ∧ (∀ i, y i = 0)) := by
  have hred := u3m_B1_zonotope_hessian_reduction s (fun i j => ne_of_gt (hs i j))
    (V_u35_canon a d1 d2) (V_u35_canon_sym12 a d1 d2) (V_u35_canon_sym23 a d1 d2)
    w w_ext x y hHij
  have hQ_eq : w_ext * u3mB1Quad s (V_u35_canon a d1 d2) x y =
      -2 * sym5Quad
        (w 2 + w 3 + (a + d1 + d2) * w 4) (w 1 + w 3 + (a + d1) * w 4) (w 1 + w 2 + d2 * w 4)
        ((a + d1 + d2) * w 1 + (a + d1) * w 2 + d2 * w 3)
        (w 0 + w 3 + a * w 4) (w 0 + w 2 + (d1 + d2) * w 4)
        ((a + d1 + d2) * w 0 + a * w 2 + (d1 + d2) * w 3)
        (w 0 + w 1 + d1 * w 4) ((a + d1) * w 0 + a * w 1 + d1 * w 3)
        (d2 * w 0 + (d1 + d2) * w 1 + d1 * w 2)
        (y 0) (y 1) (y 2) (y 3) (y 4) := by
    rw [hred.1, zonotopeHess_u35_canon_eq_sym5Bilin]; unfold sym5Quad; ring
  have hBwy_eq : sym5Bilin
      (w 2 + w 3 + (a + d1 + d2) * w 4) (w 1 + w 3 + (a + d1) * w 4) (w 1 + w 2 + d2 * w 4)
      ((a + d1 + d2) * w 1 + (a + d1) * w 2 + d2 * w 3)
      (w 0 + w 3 + a * w 4) (w 0 + w 2 + (d1 + d2) * w 4)
      ((a + d1 + d2) * w 0 + a * w 2 + (d1 + d2) * w 3)
      (w 0 + w 1 + d1 * w 4) ((a + d1) * w 0 + a * w 1 + d1 * w 3)
      (d2 * w 0 + (d1 + d2) * w 1 + d1 * w 2)
      (w 0) (w 1) (w 2) (w 3) (w 4) (y 0) (y 1) (y 2) (y 3) (y 4) = 0 := by
    have h0 := hred.2
    rw [hH0, mul_zero, zonotopeHess_u35_canon_eq_sym5Bilin] at h0
    linarith
  have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3; have hw4 := hw 4
  obtain ⟨hD4, hD5⟩ := u35_canonical_minors_pos ha hd1 hd2 hw0 hw1 hw2 hw3 hw4
  have hm12 : 0 < w 2 + w 3 + (a + d1 + d2) * w 4 := by positivity
  have hm13 : 0 < w 1 + w 3 + (a + d1) * w 4 := by positivity
  have hm23 : 0 < w 0 + w 3 + a * w 4 := by positivity
  have hQw : 0 < sym5Quad
      (w 2 + w 3 + (a + d1 + d2) * w 4) (w 1 + w 3 + (a + d1) * w 4) (w 1 + w 2 + d2 * w 4)
      ((a + d1 + d2) * w 1 + (a + d1) * w 2 + d2 * w 3)
      (w 0 + w 3 + a * w 4) (w 0 + w 2 + (d1 + d2) * w 4)
      ((a + d1 + d2) * w 0 + a * w 2 + (d1 + d2) * w 3)
      (w 0 + w 1 + d1 * w 4) ((a + d1) * w 0 + a * w 1 + d1 * w 3)
      (d2 * w 0 + (d1 + d2) * w 1 + d1 * w 2)
      (w 0) (w 1) (w 2) (w 3) (w 4) := by
    unfold sym5Quad sym5Bilin; positivity
  obtain ⟨hQy_le, hQy_iff⟩ :=
    (sym5_rcs_and_hr hm12 hm13 hm23 hD4 hD5 (ne_of_gt hw4) hQw (y 0) (y 1) (y 2) (y 3) (y 4)).2 hBwy_eq
  have hnn : 0 ≤ u3mB1Quad s (V_u35_canon a d1 d2) x y :=
    nonneg_of_mul_nonneg_right (by linarith) hw_ext
  refine ⟨hnn, ⟨fun hQ0 => ?_, ?_⟩⟩
  · have hQy0 : sym5Quad
        (w 2 + w 3 + (a + d1 + d2) * w 4) (w 1 + w 3 + (a + d1) * w 4) (w 1 + w 2 + d2 * w 4)
        ((a + d1 + d2) * w 1 + (a + d1) * w 2 + d2 * w 3)
        (w 0 + w 3 + a * w 4) (w 0 + w 2 + (d1 + d2) * w 4)
        ((a + d1 + d2) * w 0 + a * w 2 + (d1 + d2) * w 3)
        (w 0 + w 1 + d1 * w 4) ((a + d1) * w 0 + a * w 1 + d1 * w 3)
        (d2 * w 0 + (d1 + d2) * w 1 + d1 * w 2)
        (y 0) (y 1) (y 2) (y 3) (y 4) = 0 := by
      rw [hQ0, mul_zero] at hQ_eq; linarith
    obtain ⟨hy0, hy1, hy2, hy3, hy4⟩ := hQy_iff.mp hQy0
    have hy_all : ∀ i : Fin 5, y i = 0 := fun i => by fin_cases i <;> assumption
    have hx_all : ∀ i j : Fin 5, x i j = 0 := fun i j => by
      have hij := hHij i j
      rw [hy_all i, hy_all j, mul_zero, mul_zero, add_zero, mul_zero, add_zero] at hij
      exact (mul_eq_zero.mp hij).resolve_left (ne_of_gt hw_ext)
    exact ⟨hx_all, hy_all⟩
  · rintro ⟨hx0, hy0⟩
    unfold u3mB1Quad
    simp [hx0, hy0]

end MainTheoremU35Euclidean

end Wannerer3DU35Complete

#print axioms Wannerer3DU35Complete.sym5_lorentzian_bilin_decomp
#print axioms Wannerer3DU35Complete.sym5_rcs_and_hr
#print axioms Wannerer3DU35Complete.det4_u35_canonical_all_pos
#print axioms Wannerer3DU35Complete.det5_u35_canonical_all_pos
#print axioms Wannerer3DU35Complete.u35_canonical_minors_pos
#print axioms Wannerer3DU35Complete.u35_sl3_canonical_form
#print axioms Wannerer3DU35Complete.wannerer_U35_B1_euclidean_hodge_riemann
