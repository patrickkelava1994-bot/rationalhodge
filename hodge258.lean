/-
  GLoVE v2.0 -- Block R battery seed certificate        (generated 2026-12-26)
  ----------------------------------------------------------------------
  Candidate:  P(X) = 1/2 + 3/7 X - 5/11 X^2 + 13/17 X^3   (template, glove_cert.lean)

  Blocks C / M / O close exactly over Q(i)  (Laurent carrier {+-1, +-2, +-3},
  winding digit c0 = 0, 3/3 conjugate pairs, 8 exact Taylor readings)
  -- see phase_to_poly_cert_kit.py / phase_to_poly_cert_report.json.

  Block R evaluates the repo's own F17 relation chain
      hodge110 -> hodge115 (Thm 1 / Thm 2) -> hodge118 (Thm 4)
  on the Riccati carrier quadratic
      P'(X) = A X^2 + B X + C,    A = 3 a3 = 39/17,   B = 2 a2 = -10/11,   C = a1 = 3/7,
  against the miracle 3-term Weierstrass normal form of the unmarked H5 family:
      Q1_mir(V, p, q) = (p - 2) V^2 + 4 (q - p + 1) V + 4 p.

  R1 (membership):   C = 4 (A + 2)  with p := A + 2, q := B/4 + p - 1 (always solvable);
                    residual  r1 = C - 4 (A + 2) = -1993/119  ≠ 0.
  R2 (equal-discriminant law, hodge115 Thm 1 / hodge118 Thm 4):
                    disc - 16 (q^2 - 2 p q + 2 q + 1) = -4 A (C - 4 (A + 2))  IDENTICALLY,
                    so R1 and R2 vanish together.
  R3 (Q(sqrt5)-RM / Kuga-Satake coupling, hodge115 Thm 2):
                    disc(P) = -2798645471/527752148 < 0, hence NOT a rational square
                    (Galois group S3, not the cyclic C3 the RM coupling demands).

  VERDICT: the template candidate sits OFF the F17 miracle locus by an exact rational
  residual; the loop's exit condition (r1 = 0 and disc(P) a rational square) is now a
  MEASURABLE exact statement.  The gauge search must snap UNDER the miracle constraint
  C = 4 (A + 2)  --  that variety-constrained snap IS phase -> polynomial.

  Kernel-verify on your side:  lake env lean glove_cert_block_r.lean
-/
import Mathlib

open Polynomial

namespace GLoVEBlockR

/-- Candidate polynomial pulled from Riccati jets + Level-1 anchor (glove_cert.lean). -/
noncomputable def P : Polynomial ℚ :=
  C (1/2) + C (3/7) * X - C (5/11) * X ^ 2 + C (13/17) * X ^ 3

/-- **R1 -- miracle 3-term normal-form residual (exact):** the Riccati carrier quadratic
    `P'(X) = A X^2 + B X + C` with `A = 3 a3 = 39/17`, `B = 2 a2 = -10/11`, `C = a1 = 3/7`
    violates the F17 miracle membership `C = 4 (A + 2)` by the exact rational residual
    `r1 = -1993/119 ≠ 0`  (fit:  `p = A + 2 = 73/17`,  `q = B/4 + p - 1 = 1147/374`). -/
theorem block_R1_miracle_normal_form_residual :
    (3 * (13 / 17) : ℚ) = 39 / 17 ∧
    (2 * (-5 / 11) : ℚ) = -10 / 11 ∧
    (39 / 17 + 2 : ℚ) = 73 / 17 ∧
    (-10 / 11 / 4 + (39 / 17 + 2) - 1 : ℚ) = 1147 / 374 ∧
    (3 / 7 - 4 * (39 / 17 + 2) : ℚ) = -1993 / 119 ∧
    (-1993 / 119 : ℚ) ≠ 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **R2 -- equal-discriminant law identity (universal):** for EVERY `A, B', C` (carrier
    quadratic with `B = 4 B'`, `p := A + 2`, `q := B' + A + 1`), the completion-of-squares
    discriminant of the miracle form satisfies
    `disc - 16 (q^2 - 2 p q + 2 q + 1) = -4 A (C - 4 (A + 2))` identically -- the R2
    residual is the R1 residual scaled, so both blocks go green together. -/
theorem block_R2_equal_discriminant_identity (A B' C : ℚ) :
    (16 * B' * B' - 4 * A * C)
      - 16 * ((B' + A + 1) * (B' + A + 1) - 2 * (A + 2) * (B' + A + 1)
              + 2 * (B' + A + 1) + 1)
      = -4 * A * (C - 4 * (A + 2)) := by
  ring

/-- **R3 -- RM / Galois coupling (exact):** the cubic discriminant of the candidate
    `disc(P) = -2798645471/527752148 < 0`, hence NOT a rational square: the Galois group
    is `S3`, not the cyclic `C3` that the Q(sqrt5)-RM / Kuga-Satake coupled locus
    (hodge115 Thm 2, hodge118 Thm 4) demands. -/
theorem block_R3_disc_P_negative_not_a_square :
    (-5 / 11 : ℚ) * (-5 / 11) * (3 / 7) * (3 / 7)
      - 4 * (13 / 17) * (3 / 7) ^ 3 - 4 * (-5 / 11) ^ 3 * (1 / 2)
      - 27 * (13 / 17) ^ 2 * (1 / 2) ^ 2
      + 18 * (13 / 17) * (-5 / 11) * (3 / 7) * (1 / 2)
      = -2798645471 / 527752148 ∧
    (-2798645471 / 527752148 : ℚ) < 0 ∧
    ∀ s : ℚ, s * s ≠ -2798645471 / 527752148 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro s
  by_contra h
  have h0 : (0 : ℚ) ≤ s * s := mul_self_nonneg s
  have hc : (-2798645471 / 527752148 : ℚ) < 0 := by norm_num
  linarith

end GLoVEBlockR

#print axioms GLoVEBlockR.block_R1_miracle_normal_form_residual
#print axioms GLoVEBlockR.block_R2_equal_discriminant_identity
#print axioms GLoVEBlockR.block_R3_disc_P_negative_not_a_square
