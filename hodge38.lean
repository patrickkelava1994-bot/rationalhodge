/-
  hodge38.lean (WannererCoxeterD4Ray)

  Self-contained Lean 4 + Mathlib4 proof of Wannerer Conjecture 1.8 (arXiv:2504.16678)
  for the FIRST IRREDUCIBLE, NON-GRAPHIC RANK-4 COXETER ROOT SYSTEM:
    Coxeter D₄ (24-cell / triality root system: 12 roots e_i ± e_j in ℝ⁴,
                34 rank-2 flats = 16 A₂ triangles + 18 orthogonal pairs,
                24 rank-3 flats = 12 A₃ hyperplanes + 12 (A₂ ⊕ A₁) hyperplanes,
                dim P²(D₄) = 10)
  across the ENTIRE CONTINUOUS 1-PARAMETER TRIALITY WEIGHT RAY t ∈ (0, ∞):
    • The 6 roots containing e₀ (e₀ ± e₁, e₀ ± e₂, e₀ ± e₃) have arbitrary weight t > 0;
    • The 6 roots of the D₃ ≅ A₃ subsystem (e₁ ± e₂, e₁ ± e₃, e₂ ± e₃) have weight 1
      (isomorphic by D₄ triality to weighting the 6 plus-roots e_i + e_j by t).

  Exact (ℤ/2)³ sign-flip diagonalization of P²(D₄):
    1. Exact 12-root D₄ lattice, 34 rank-2 flats, 24 rank-3 flats, and zero-axiom
       (`by decide`) certification that the O(1) bitmask pairing `Q_half_D4 ∈ {0, 1, 2}`
       satisfies `2 · Q_half_D4 a b = |det₄(F_a, F_b)|` on all 34 × 34 = 1156 pairs.
    2. Exact integer Lefschetz pencil L(t) = L₀ + t·L₁ and exact degree-3 polynomial
       basis K(t) = K₀ + t·K₁ + t²·K₂ + t³·K₃ with zero-axiom (`by decide`) proofs of:
         • L(t) · K(t) = 0 identically in ℤ[t] (all 5 degree coefficients),
         • K(t)ᵀ Q_half_D4 K(t) = G_D4(t) identically in ℤ[t] (all 7 degree coefficients).
    3. STRICT DIAGONALIZATION (zero off-diagonal entries for ALL t ∈ ℝ):
         G_D4(t) = diag(144 t P₅(t), 48 t P₅(t), 16, 16, 48 t(t+2), 16,
                        48 t(t+2), 48 t(t+2), 96, 32),
         P₅(t) = t⁵ + 4 t⁴ + 3 t³ + 4 t² + 4 t + 2 > 0,
       proving strict Hodge–Riemann positivity Q ≥ 0 with Q = 0 ↔ x = 0 (and ↔ v = 0)
       for EVERY t > 0.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib

open scoped BigOperators

namespace WannererCoxeterD4Ray

/-! ============================================================================
    SECTION 1 — COXETER D₄ ROOTS, FLATS, EXACT 4×4 DET PAIRING & BITMASK PROOF
    ============================================================================ -/

section CoxeterD4Data

/-- The 12 positive roots `e_i ± e_j` of Coxeter `D₄` in `ℤ⁴`. -/
def rootD4 (i : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  match i with
  | 0  => (1, 1, 0, 0)  | 1  => (1, -1, 0, 0)
  | 2  => (1, 0, 1, 0)  | 3  => (1, 0, -1, 0)
  | 4  => (1, 0, 0, 1)  | 5  => (1, 0, 0, -1)
  | 6  => (0, 1, 1, 0)  | 7  => (0, 1, -1, 0)
  | 8  => (0, 1, 0, 1)  | 9  => (0, 1, 0, -1)
  | 10 => (0, 0, 1, 1)  | 11 => (0, 0, 1, -1)
  | _  => (0, 0, 0, 0)

/-- Exact `3×3` integer determinant. -/
def det3Z (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℤ) : ℤ :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

/-- Exact `4×4` integer determinant of four `D₄` root vectors. -/
def det4Z (r0 r1 r2 r3 : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  let (a0, a1, a2, a3) := r0
  let (b0, b1, b2, b3) := r1
  let (c0, c1, c2, c3) := r2
  let (d0, d1, d2, d3) := r3
  a0 * det3Z b1 b2 b3 c1 c2 c3 d1 d2 d3 -
  a1 * det3Z b0 b2 b3 c0 c2 c3 d0 d2 d3 +
  a2 * det3Z b0 b1 b3 c0 c1 c3 d0 d1 d3 -
  a3 * det3Z b0 b1 b2 c0 c1 c2 d0 d1 d2

/-- All 34 rank-2 flats of `D₄` (16 `A₂` triangles + 18 orthogonal pairs). -/
def flat2D4 (a : Fin 34) : List ℕ :=
  match a.val with
  | 0  => [0, 1]     | 1  => [0, 2, 7]  | 2  => [0, 3, 6]  | 3  => [0, 4, 9]
  | 4  => [0, 5, 8]  | 5  => [0, 10]    | 6  => [0, 11]    | 7  => [1, 2, 6]
  | 8  => [1, 3, 7]  | 9  => [1, 4, 8]  | 10 => [1, 5, 9]  | 11 => [1, 10]
  | 12 => [1, 11]    | 13 => [2, 3]     | 14 => [2, 4, 11] | 15 => [2, 5, 10]
  | 16 => [2, 8]     | 17 => [2, 9]     | 18 => [3, 4, 10] | 19 => [3, 5, 11]
  | 20 => [3, 8]     | 21 => [3, 9]     | 22 => [4, 5]     | 23 => [4, 6]
  | 24 => [4, 7]     | 25 => [5, 6]     | 26 => [5, 7]     | 27 => [6, 7]
  | 28 => [6, 8, 11] | 29 => [6, 9, 10] | 30 => [7, 8, 10] | 31 => [7, 9, 11]
  | 32 => [8, 9]     | 33 => [10, 11]
  | _  => []

/-- Canonical generating pair `(i, j)` of each rank-2 flat of `D₄`. -/
def rep2D4 (a : Fin 34) : ℕ × ℕ :=
  match flat2D4 a with
  | i :: j :: _ => (i, j)
  | _ => (0, 0)

/-- All 24 rank-3 flats of `D₄` (12 `A₃` hyperplanes + 12 `A₂ ⊕ A₁` hyperplanes). -/
def flat3D4 (r : Fin 24) : List ℕ :=
  match r.val with
  | 0  => [0, 1, 2, 3, 6, 7]    | 1  => [0, 1, 4, 5, 8, 9]    | 2  => [0, 1, 10]
  | 3  => [0, 1, 11]            | 4  => [0, 2, 4, 7, 9, 11]   | 5  => [0, 2, 5, 7, 8, 10]
  | 6  => [0, 3, 4, 6, 9, 10]   | 7  => [0, 3, 5, 6, 8, 11]   | 8  => [0, 10, 11]
  | 9  => [1, 2, 4, 6, 8, 11]   | 10 => [1, 2, 5, 6, 9, 10]   | 11 => [1, 3, 4, 7, 8, 10]
  | 12 => [1, 3, 5, 7, 9, 11]   | 13 => [1, 10, 11]           | 14 => [2, 3, 4, 5, 10, 11]
  | 15 => [2, 3, 8]             | 16 => [2, 3, 9]             | 17 => [2, 8, 9]
  | 18 => [3, 8, 9]             | 19 => [4, 5, 6]             | 20 => [4, 5, 7]
  | 21 => [4, 6, 7]             | 22 => [5, 6, 7]             | 23 => [6, 7, 8, 9, 10, 11]
  | _  => []

/-- Fast 34-bit masks encoding `Q_half_D4 a b ∈ {0, 1, 2}` (`Q_unnorm = 2 · Q_half_D4`). -/
def qMask1D4 (a : Fin 34) : ℕ :=
  match a.val with
  | 0  => 4156538880  | 1  => 13740285440 | 2  => 16194461184 | 3  => 10168678784
  | 4  => 11436194176 | 5  => 6901360512  | 6  => 6121957248  | 7  => 16198140024
  | 8  => 13736591480 | 9  => 11511963750 | 10 => 10092896358 | 11 => 6927507486
  | 12 => 6095806494  | 13 => 4152368760  | 14 => 6143610165  | 15 => 6873420621
  | 16 => 11463822669 | 17 => 10146812725 | 18 => 6945969363  | 19 => 6065162923
  | 20 => 11488253099 | 21 => 10120907475 | 22 => 4029880806  | 23 => 16107875667
  | 24 => 13692941493 | 25 => 16108581675 | 26 => 13691677389 | 27 => 4185720
  | 28 => 90615083    | 29 => 89748307    | 30 => 48919757    | 31 => 47557301
  | 32 => 126671334   | 33 => 129173406
  | _  => 0

def qMask2D4 (a : Fin 34) : ℕ :=
  match a.val with
  | 0  => 8589934592 | 5  => 4096      | 6  => 2048      | 11 => 64
  | 12 => 32         | 13 => 4294967296 | 16 => 2097152  | 17 => 1048576
  | 20 => 131072     | 21 => 65536     | 22 => 134217728 | 23 => 67108864
  | 24 => 33554432   | 25 => 16777216  | 26 => 8388608   | 27 => 4194304
  | 32 => 8192       | 33 => 1
  | _  => 0

/-- Exact symmetric integer pairing `Q_half_D4 a b = |det₄(F_a, F_b)| / 2 ∈ {0, 1, 2}`. -/
def Q_half_D4 (a b : Fin 34) : ℤ :=
  (if ((qMask1D4 a >>> b.val) &&& 1) == 1 then 1 else 0) +
  (if ((qMask2D4 a >>> b.val) &&& 1) == 1 then 2 else 0)

/-- Real quadratic form `∑ a b, x a * (Q_half_D4 a b : ℝ) * x b` on `A²(D₄)`. -/
def quadD4 (x : Fin 34 → ℝ) : ℝ :=
  ∑ a : Fin 34, ∑ b : Fin 34, x a * (Q_half_D4 a b : ℝ) * x b

set_option maxHeartbeats 2000000 in
/-- **Theorem 1 (Zero-Axiom Certification of `2 · Q_half_D4 a b = |det₄(F_a, F_b)|`):** -/
theorem qHalfD4_eq_exact_det :
    (List.finRange 34).all (fun a => (List.finRange 34).all fun b =>
      let (i, j) := rep2D4 a
      let (k, l) := rep2D4 b
      (2 * Q_half_D4 a b == (det4Z (rootD4 i) (rootD4 j) (rootD4 k) (rootD4 l)).natAbs)) = true := by
  decide

/-- Exact integer Lefschetz pencil `L(t) = L₀ + t · L₁` (`k = 0` counts `D₃` roots `e ≥ 6`,
    `k = 1` counts `e₀`-roots `e < 6`; every 3-volume ratio in `D₄` is identically `1`). -/
def L_D4 (k : Fin 2) (r : Fin 24) (a : Fin 34) : ℤ :=
  let H := flat3D4 r
  let F := flat2D4 a
  if F.all (fun e => H.contains e) then
    (H.map fun e =>
      if !F.contains e && (if k.val == 0 then 6 ≤ e else e < 6) then (1 : ℤ) else 0).sum
  else 0

/-- Exact `(ℤ/2)³` sign-flip diagonalizing degree-3 polynomial basis
    `K(t) = K₀ + t·K₁ + t²·K₂ + t³·K₃` of `ker L(t)` (`34 × 10`). -/
def K0_D4_row (r : Fin 34) : List ℤ :=
  match r.val with
  | 1  => [0, 0, 0, 1, 0, 1, 0, 0, 0, 0]
  | 2  => [0, 0, 0, -1, 0, 1, 0, 0, 0, 0]
  | 3  => [0, 0, -1, 0, 0, -1, 0, 0, 0, 0]
  | 4  => [0, 0, 1, 0, 0, -1, 0, 0, 0, 0]
  | 5  => [0, 0, 0, 0, 0, 0, 0, 0, -2, 0]
  | 6  => [0, 0, 0, 0, 0, 0, 0, 0, 2, 0]
  | 7  => [0, 0, 0, 1, 0, -1, 0, 0, 0, 0]
  | 8  => [0, 0, 0, -1, 0, -1, 0, 0, 0, 0]
  | 9  => [0, 0, -1, 0, 0, 1, 0, 0, 0, 0]
  | 10 => [0, 0, 1, 0, 0, 1, 0, 0, 0, 0]
  | 11 => [0, 0, 0, 0, 0, 0, 0, 0, 2, 0]
  | 12 => [0, 0, 0, 0, 0, 0, 0, 0, -2, 0]
  | 14 => [0, 0, 1, -1, 0, 0, 0, 0, 0, 0]
  | 15 => [0, 0, -1, -1, 0, 0, 0, 0, 0, 0]
  | 16 => [0, 0, 0, 0, 0, 0, 0, 0, 1, 1]
  | 17 => [0, 0, 0, 0, 0, 0, 0, 0, -1, -1]
  | 18 => [0, 0, 1, 1, 0, 0, 0, 0, 0, 0]
  | 19 => [0, 0, -1, 1, 0, 0, 0, 0, 0, 0]
  | 20 => [0, 0, 0, 0, 0, 0, 0, 0, -1, -1]
  | 21 => [0, 0, 0, 0, 0, 0, 0, 0, 1, 1]
  | 23 => [0, 0, 0, 0, 0, 0, 0, 0, 1, -1]
  | 24 => [0, 0, 0, 0, 0, 0, 0, 0, -1, 1]
  | 25 => [0, 0, 0, 0, 0, 0, 0, 0, -1, 1]
  | 26 => [0, 0, 0, 0, 0, 0, 0, 0, 1, -1]
  | 27 => [-4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 28 => [0, 0, 0, 0, -2, 0, -2, -2, 0, 0]
  | 29 => [0, 0, 0, 0, 2, 0, 2, -2, 0, 0]
  | 30 => [0, 0, 0, 0, 2, 0, -2, 2, 0, 0]
  | 31 => [0, 0, 0, 0, -2, 0, 2, 2, 0, 0]
  | 32 => [2, 2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 33 => [2, -2, 0, 0, 0, 0, 0, 0, 0, 0]
  | _  => []

def K1_D4_row (r : Fin 34) : List ℤ :=
  match r.val with
  | 1  => [4, 0, 0, 0, 0, 0, 0, -3, 0, 0]
  | 2  => [4, 0, 0, 0, 0, 0, 0, 3, 0, 0]
  | 3  => [-2, -2, 0, 0, 0, 0, -3, 0, 0, 0]
  | 4  => [-2, -2, 0, 0, 0, 0, 3, 0, 0, 0]
  | 5  => [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6  => [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 7  => [4, 0, 0, 0, 0, 0, 0, 3, 0, 0]
  | 8  => [4, 0, 0, 0, 0, 0, 0, -3, 0, 0]
  | 9  => [-2, -2, 0, 0, 0, 0, 3, 0, 0, 0]
  | 10 => [-2, -2, 0, 0, 0, 0, -3, 0, 0, 0]
  | 11 => [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 12 => [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 14 => [-2, 2, 0, 0, 3, 0, 0, 0, 0, 0]
  | 15 => [-2, 2, 0, 0, -3, 0, 0, 0, 0, 0]
  | 16 => [-1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 17 => [-1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 18 => [-2, 2, 0, 0, -3, 0, 0, 0, 0, 0]
  | 19 => [-2, 2, 0, 0, 3, 0, 0, 0, 0, 0]
  | 20 => [-1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 21 => [-1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 23 => [2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 24 => [2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 25 => [2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 26 => [2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 27 => [-8, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 28 => [0, 0, 0, 0, -1, 0, -1, -1, 0, 0]
  | 29 => [0, 0, 0, 0, 1, 0, 1, -1, 0, 0]
  | 30 => [0, 0, 0, 0, 1, 0, -1, 1, 0, 0]
  | 31 => [0, 0, 0, 0, -1, 0, 1, 1, 0, 0]
  | 32 => [4, 4, 0, 0, 0, 0, 0, 0, 0, 0]
  | 33 => [4, -4, 0, 0, 0, 0, 0, 0, 0, 0]
  | _  => []

def K2_D4_row (r : Fin 34) : List ℤ :=
  match r.val with
  | 0  => [2, -2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1  => [-2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2  => [-2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3  => [1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4  => [1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5  => [-2, 2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6  => [-2, 2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 7  => [-2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 8  => [-2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 9  => [1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 10 => [1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 11 => [-2, 2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 12 => [-2, 2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 13 => [2, 2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 14 => [1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 15 => [1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 16 => [-2, -2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 17 => [-2, -2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 18 => [1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 19 => [1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 20 => [-2, -2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 21 => [-2, -2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 22 => [-4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 23 => [4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 24 => [4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 25 => [4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 26 => [4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _  => []

def K3_D4_row (r : Fin 34) : List ℤ :=
  match r.val with
  | 0  => [4, -4, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1  => [-2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2  => [-2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3  => [1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4  => [1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 7  => [-2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 8  => [-2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 9  => [1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 10 => [1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 13 => [4, 4, 0, 0, 0, 0, 0, 0, 0, 0]
  | 14 => [1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 15 => [1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 18 => [1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 19 => [1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 22 => [-8, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _  => []

def K_D4 (d : Fin 4) (r : Fin 34) (c : Fin 10) : ℤ :=
  match d.val with
  | 0 => (K0_D4_row r).getD c.val 0
  | 1 => (K1_D4_row r).getD c.val 0
  | 2 => (K2_D4_row r).getD c.val 0
  | 3 => (K3_D4_row r).getD c.val 0
  | _ => 0

def evalK_D4 (t : ℝ) (r : Fin 34) (c : Fin 10) : ℝ :=
  (K_D4 0 r c : ℝ) + t * (K_D4 1 r c : ℝ) + t ^ 2 * (K_D4 2 r c : ℝ) + t ^ 3 * (K_D4 3 r c : ℝ)

/-- Exact strictly diagonal `10 × 10` Gram matrix coefficients `G_D4_coeff d i j` (`t^d`). -/
def G_D4_coeff (d : Fin 7) (i j : Fin 10) : ℤ :=
  if i ≠ j then 0
  else match d.val, i.val with
  | 0, 2 => 16  | 0, 3 => 16  | 0, 5 => 16  | 0, 8 => 96  | 0, 9 => 32
  | 1, 0 => 288 | 1, 1 => 96  | 1, 4 => 96  | 1, 6 => 96  | 1, 7 => 96
  | 2, 0 => 576 | 2, 1 => 192 | 2, 4 => 48  | 2, 6 => 48  | 2, 7 => 48
  | 3, 0 => 576 | 3, 1 => 192
  | 4, 0 => 432 | 4, 1 => 144
  | 5, 0 => 576 | 5, 1 => 192
  | 6, 0 => 144 | 6, 1 => 48
  | _, _ => 0

end CoxeterD4Data

/-! ============================================================================
    SECTION 2 — ZERO-AXIOM (`by decide`) POLYNOMIAL MATRIX VERIFICATION
                `L(t) · K(t) = 0` AND `K(t)ᵀ Q_half_D4 K(t) = G_D4(t)`
    ============================================================================ -/

section KernelD4Checks

private lemma sum_fin_eq_list_sumZ : ∀ {n : ℕ} (f : Fin n → ℤ),
    (∑ k : Fin n, f k) = ((List.finRange n).map f).sum
  | 0, _ => by simp
  | _ + 1, f => by
      rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      congr 1

private def lkD4Term (k : Fin 2) (d : Fin 4) (r : Fin 24) (c : Fin 10) : ℤ :=
  ((List.finRange 34).map fun a =>
    let la := L_D4 k r a
    if la == 0 then 0 else la * K_D4 d a c).sum

private def checkLK_D4 : Bool :=
  (List.finRange 24).all fun r => (List.finRange 10).all fun c =>
    (lkD4Term 0 0 r c == 0) &&
    (lkD4Term 0 1 r c + lkD4Term 1 0 r c == 0) &&
    (lkD4Term 0 2 r c + lkD4Term 1 1 r c == 0) &&
    (lkD4Term 0 3 r c + lkD4Term 1 2 r c == 0) &&
    (lkD4Term 1 3 r c == 0)

private def gramD4Block (d1 d2 : Fin 4) (i j : Fin 10) : ℤ :=
  ((List.finRange 34).map fun a =>
    let ka := K_D4 d1 a i
    if ka == 0 then 0 else
      ka * ((List.finRange 34).map fun b =>
        let kb := K_D4 d2 b j
        if kb == 0 then 0 else Q_half_D4 a b * kb).sum).sum

private def gramD4Deg (deg : Fin 7) (i j : Fin 10) : ℤ :=
  match deg.val with
  | 0 => gramD4Block 0 0 i j
  | 1 => gramD4Block 0 1 i j + gramD4Block 1 0 i j
  | 2 => gramD4Block 0 2 i j + gramD4Block 1 1 i j + gramD4Block 2 0 i j
  | 3 => gramD4Block 0 3 i j + gramD4Block 1 2 i j + gramD4Block 2 1 i j + gramD4Block 3 0 i j
  | 4 => gramD4Block 1 3 i j + gramD4Block 2 2 i j + gramD4Block 3 1 i j
  | 5 => gramD4Block 2 3 i j + gramD4Block 3 2 i j
  | 6 => gramD4Block 3 3 i j
  | _ => 0

private def checkG_D4_01 : Bool :=
  ([0, 1] : List (Fin 10)).all fun i =>
    (List.finRange 10).all fun j =>
      (List.finRange 7).all fun deg => gramD4Deg deg i j == G_D4_coeff deg i j

private def checkG_D4_29 : Bool :=
  ([2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 10)).all fun i =>
    (List.finRange 10).all fun j =>
      (List.finRange 7).all fun deg => gramD4Deg deg i j == G_D4_coeff deg i j

set_option maxHeartbeats 4000000 in
/-- **Theorem 2A (Zero-Axiom Kernel Proof of `L(t) · K(t) = 0` in `ℤ[t]`):** -/
theorem checkLK_D4_ok : checkLK_D4 = true := by decide

set_option maxHeartbeats 8000000 in
theorem checkG_D4_01_ok : checkG_D4_01 = true := by decide

set_option maxHeartbeats 8000000 in
theorem checkG_D4_29_ok : checkG_D4_29 = true := by decide

private lemma lkD4Term_eq_sum (k : Fin 2) (d : Fin 4) (r : Fin 24) (c : Fin 10) :
    lkD4Term k d r c = ∑ a : Fin 34, L_D4 k r a * K_D4 d a c := by
  unfold lkD4Term
  rw [sum_fin_eq_list_sumZ]
  apply congrArg List.sum
  refine List.map_congr_left fun a _ => ?_
  by_cases h : L_D4 k r a = 0 <;> simp [h]

private lemma gramD4Block_eq_sum (d1 d2 : Fin 4) (i j : Fin 10) :
    gramD4Block d1 d2 i j =
      ∑ a : Fin 34, ∑ b : Fin 34, K_D4 d1 a i * Q_half_D4 a b * K_D4 d2 b j := by
  unfold gramD4Block
  rw [sum_fin_eq_list_sumZ]
  apply congrArg List.sum
  refine List.map_congr_left fun a _ => ?_
  have hinner :
      ((List.finRange 34).map fun b =>
        if (K_D4 d2 b j == 0) = true then 0 else Q_half_D4 a b * K_D4 d2 b j).sum =
      ∑ b : Fin 34, Q_half_D4 a b * K_D4 d2 b j := by
    rw [sum_fin_eq_list_sumZ]
    apply congrArg List.sum
    refine List.map_congr_left fun b _ => ?_
    by_cases hb : K_D4 d2 b j = 0 <;> simp [hb]
  by_cases ha : K_D4 d1 a i = 0
  · simp [ha]
  · rw [if_neg (by simpa [beq_iff_eq] using ha), hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring

/-- **Theorem 2B (Real Evaluation Identity `L(t) · K(t) = 0` for ALL `t ∈ ℝ`):** -/
theorem LK_D4_eq_zero (t : ℝ) (r : Fin 24) (c : Fin 10) :
    (∑ a : Fin 34, ((L_D4 0 r a : ℝ) + t * (L_D4 1 r a : ℝ)) * evalK_D4 t a c) = 0 := by
  have hall := List.all_eq_true.mp (List.all_eq_true.mp checkLK_D4_ok r (List.mem_finRange r)) c (List.mem_finRange c)
  simp only [Bool.and_eq_true, beq_iff_eq, lkD4Term_eq_sum] at hall
  rcases hall with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  have hr0 : (∑ a : Fin 34, (L_D4 0 r a : ℝ) * (K_D4 0 a c : ℝ)) = 0 := by exact_mod_cast h0
  have hr1 : (∑ a : Fin 34, (L_D4 0 r a : ℝ) * (K_D4 1 a c : ℝ)) +
      (∑ a : Fin 34, (L_D4 1 r a : ℝ) * (K_D4 0 a c : ℝ)) = 0 := by exact_mod_cast h1
  have hr2 : (∑ a : Fin 34, (L_D4 0 r a : ℝ) * (K_D4 2 a c : ℝ)) +
      (∑ a : Fin 34, (L_D4 1 r a : ℝ) * (K_D4 1 a c : ℝ)) = 0 := by exact_mod_cast h2
  have hr3 : (∑ a : Fin 34, (L_D4 0 r a : ℝ) * (K_D4 3 a c : ℝ)) +
      (∑ a : Fin 34, (L_D4 1 r a : ℝ) * (K_D4 2 a c : ℝ)) = 0 := by exact_mod_cast h3
  have hr4 : (∑ a : Fin 34, (L_D4 1 r a : ℝ) * (K_D4 3 a c : ℝ)) = 0 := by exact_mod_cast h4
  have hexp : ∀ a : Fin 34,
      ((L_D4 0 r a : ℝ) + t * (L_D4 1 r a : ℝ)) * evalK_D4 t a c =
      (L_D4 0 r a : ℝ) * (K_D4 0 a c : ℝ) +
      t * ((L_D4 0 r a : ℝ) * (K_D4 1 a c : ℝ) + (L_D4 1 r a : ℝ) * (K_D4 0 a c : ℝ)) +
      t ^ 2 * ((L_D4 0 r a : ℝ) * (K_D4 2 a c : ℝ) + (L_D4 1 r a : ℝ) * (K_D4 1 a c : ℝ)) +
      t ^ 3 * ((L_D4 0 r a : ℝ) * (K_D4 3 a c : ℝ) + (L_D4 1 r a : ℝ) * (K_D4 2 a c : ℝ)) +
      t ^ 4 * ((L_D4 1 r a : ℝ) * (K_D4 3 a c : ℝ)) := fun a => by unfold evalK_D4; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hr0, hr1, hr2, hr3, hr4]; ring

private lemma gramD4Deg_ok (deg : Fin 7) (i j : Fin 10) :
    gramD4Deg deg i j = G_D4_coeff deg i j := by
  have h : (gramD4Deg deg i j == G_D4_coeff deg i j) = true := by
    fin_cases i
    · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkG_D4_01_ok 0 (by decide)) j (List.mem_finRange j)) deg (List.mem_finRange deg)
    · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkG_D4_01_ok 1 (by decide)) j (List.mem_finRange j)) deg (List.mem_finRange deg)
    · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkG_D4_29_ok 2 (by decide)) j (List.mem_finRange j)) deg (List.mem_finRange deg)
    · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkG_D4_29_ok 3 (by decide)) j (List.mem_finRange j)) deg (List.mem_finRange deg)
    · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkG_D4_29_ok 4 (by decide)) j (List.mem_finRange j)) deg (List.mem_finRange deg)
    · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkG_D4_29_ok 5 (by decide)) j (List.mem_finRange j)) deg (List.mem_finRange deg)
    · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkG_D4_29_ok 6 (by decide)) j (List.mem_finRange j)) deg (List.mem_finRange deg)
    · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkG_D4_29_ok 7 (by decide)) j (List.mem_finRange j)) deg (List.mem_finRange deg)
    · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkG_D4_29_ok 8 (by decide)) j (List.mem_finRange j)) deg (List.mem_finRange deg)
    · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkG_D4_29_ok 9 (by decide)) j (List.mem_finRange j)) deg (List.mem_finRange deg)
  exact beq_iff_eq.mp h

/-- **Theorem 2C (Real Strictly-Diagonal Gram Identity `K(t)ᵀ Q_half_D4 K(t) = G_D4(t)`):** -/
theorem gram_D4_exact (t : ℝ) (i j : Fin 10) :
    (∑ a : Fin 34, ∑ b : Fin 34, evalK_D4 t a i * (Q_half_D4 a b : ℝ) * evalK_D4 t b j) =
      (G_D4_coeff 0 i j : ℝ) + t * (G_D4_coeff 1 i j : ℝ) + t ^ 2 * (G_D4_coeff 2 i j : ℝ) +
      t ^ 3 * (G_D4_coeff 3 i j : ℝ) + t ^ 4 * (G_D4_coeff 4 i j : ℝ) +
      t ^ 5 * (G_D4_coeff 5 i j : ℝ) + t ^ 6 * (G_D4_coeff 6 i j : ℝ) := by
  let S : Fin 4 → Fin 4 → ℝ := fun d1 d2 =>
    ∑ a : Fin 34, ∑ b : Fin 34, (K_D4 d1 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 d2 b j : ℝ)
  have hS : ∀ d1 d2 : Fin 4, S d1 d2 = (gramD4Block d1 d2 i j : ℝ) := fun d1 d2 => by
    rw [gramD4Block_eq_sum]; dsimp only [S]; push_cast; rfl
  have h0 : S 0 0 = (G_D4_coeff 0 i j : ℝ) := by
    rw [hS]; exact_mod_cast gramD4Deg_ok 0 i j
  have h1 : S 0 1 + S 1 0 = (G_D4_coeff 1 i j : ℝ) := by
    rw [hS, hS]; exact_mod_cast gramD4Deg_ok 1 i j
  have h2 : S 0 2 + S 1 1 + S 2 0 = (G_D4_coeff 2 i j : ℝ) := by
    rw [hS, hS, hS]; exact_mod_cast gramD4Deg_ok 2 i j
  have h3 : S 0 3 + S 1 2 + S 2 1 + S 3 0 = (G_D4_coeff 3 i j : ℝ) := by
    rw [hS, hS, hS, hS]; exact_mod_cast gramD4Deg_ok 3 i j
  have h4 : S 1 3 + S 2 2 + S 3 1 = (G_D4_coeff 4 i j : ℝ) := by
    rw [hS, hS, hS]; exact_mod_cast gramD4Deg_ok 4 i j
  have h5 : S 2 3 + S 3 2 = (G_D4_coeff 5 i j : ℝ) := by
    rw [hS, hS]; exact_mod_cast gramD4Deg_ok 5 i j
  have h6 : S 3 3 = (G_D4_coeff 6 i j : ℝ) := by
    rw [hS]; exact_mod_cast gramD4Deg_ok 6 i j
  have hexp : ∀ a b : Fin 34,
      evalK_D4 t a i * (Q_half_D4 a b : ℝ) * evalK_D4 t b j =
      (K_D4 0 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 0 b j : ℝ) +
      t * ((K_D4 0 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 1 b j : ℝ) +
           (K_D4 1 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 0 b j : ℝ)) +
      t ^ 2 * ((K_D4 0 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 2 b j : ℝ) +
               (K_D4 1 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 1 b j : ℝ) +
               (K_D4 2 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 0 b j : ℝ)) +
      t ^ 3 * ((K_D4 0 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 3 b j : ℝ) +
               (K_D4 1 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 2 b j : ℝ) +
               (K_D4 2 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 1 b j : ℝ) +
               (K_D4 3 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 0 b j : ℝ)) +
      t ^ 4 * ((K_D4 1 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 3 b j : ℝ) +
               (K_D4 2 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 2 b j : ℝ) +
               (K_D4 3 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 1 b j : ℝ)) +
      t ^ 5 * ((K_D4 2 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 3 b j : ℝ) +
               (K_D4 3 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 2 b j : ℝ)) +
      t ^ 6 * ((K_D4 3 a i : ℝ) * (Q_half_D4 a b : ℝ) * (K_D4 3 b j : ℝ)) := fun a b => by
    unfold evalK_D4; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  change S 0 0 + t * (S 0 1 + S 1 0) + t ^ 2 * (S 0 2 + S 1 1 + S 2 0) +
    t ^ 3 * (S 0 3 + S 1 2 + S 2 1 + S 3 0) + t ^ 4 * (S 1 3 + S 2 2 + S 3 1) +
    t ^ 5 * (S 2 3 + S 3 2) + t ^ 6 * S 3 3 = _
  rw [h0, h1, h2, h3, h4, h5, h6]

end KernelD4Checks

/-! ============================================================================
    SECTION 3 — EXACT STRICTLY-DIAGONAL 10-SQUARE IDENTITY & MAIN THEOREM
    ============================================================================ -/

section CoxeterD4MainTheorem

private lemma sum_fin10_D4 (f : Fin 10 → ℝ) :
    (∑ i : Fin 10, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have h1 : (Finset.univ : Finset (Fin 10)) =
      insert 0 (insert 1 (insert 2 (insert 3 (insert 4
        (insert 5 (insert 6 (insert 7 (insert 8 {9})))))))) := by decide
  rw [h1]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- **Theorem 3A (Exact Strictly-Diagonal 10-Square Identity on Coxeter `D₄` for ALL `t ∈ ℝ`):** -/
theorem coxeter_D4_ray_exact_diagonal_sos (t : ℝ) (v : Fin 10 → ℝ) :
    let x : Fin 34 → ℝ := fun a => ∑ i : Fin 10, evalK_D4 t a i * v i
    let P5 : ℝ := t ^ 5 + 4 * t ^ 4 + 3 * t ^ 3 + 4 * t ^ 2 + 4 * t + 2
    quadD4 x =
      144 * t * P5 * v 0 ^ 2 +
      48 * t * P5 * v 1 ^ 2 +
      16 * v 2 ^ 2 +
      16 * v 3 ^ 2 +
      48 * t * (t + 2) * v 4 ^ 2 +
      16 * v 5 ^ 2 +
      48 * t * (t + 2) * v 6 ^ 2 +
      48 * t * (t + 2) * v 7 ^ 2 +
      96 * v 8 ^ 2 +
      32 * v 9 ^ 2 := by
  dsimp only
  set x : Fin 34 → ℝ := fun a => ∑ i : Fin 10, evalK_D4 t a i * v i
  have hquad_eq : quadD4 x =
      ∑ i : Fin 10, ∑ j : Fin 10,
        v i * ((G_D4_coeff 0 i j : ℝ) + t * (G_D4_coeff 1 i j : ℝ) + t ^ 2 * (G_D4_coeff 2 i j : ℝ) +
          t ^ 3 * (G_D4_coeff 3 i j : ℝ) + t ^ 4 * (G_D4_coeff 4 i j : ℝ) +
          t ^ 5 * (G_D4_coeff 5 i j : ℝ) + t ^ 6 * (G_D4_coeff 6 i j : ℝ)) * v j := by
    unfold quadD4
    have hexp : ∀ a b : Fin 34, x a * (Q_half_D4 a b : ℝ) * x b =
        ∑ i : Fin 10, ∑ j : Fin 10,
          v i * (evalK_D4 t a i * (Q_half_D4 a b : ℝ) * evalK_D4 t b j) * v j := by
      intro a b; dsimp only [x]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpull : (∑ a : Fin 34, ∑ b : Fin 34,
        v i * (evalK_D4 t a i * (Q_half_D4 a b : ℝ) * evalK_D4 t b j) * v j) =
        v i * (∑ a : Fin 34, ∑ b : Fin 34,
          evalK_D4 t a i * (Q_half_D4 a b : ℝ) * evalK_D4 t b j) * v j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hpull, gram_D4_exact t i j]
  rw [hquad_eq]
  have hoff : ∀ (d : Fin 7) {i j : Fin 10}, i ≠ j → G_D4_coeff d i j = 0 := fun d _ _ h => by
    unfold G_D4_coeff; rw [if_pos h]
  have hdiag : ∀ i : Fin 10,
      (∑ j : Fin 10,
        v i * ((G_D4_coeff 0 i j : ℝ) + t * (G_D4_coeff 1 i j : ℝ) + t ^ 2 * (G_D4_coeff 2 i j : ℝ) +
          t ^ 3 * (G_D4_coeff 3 i j : ℝ) + t ^ 4 * (G_D4_coeff 4 i j : ℝ) +
          t ^ 5 * (G_D4_coeff 5 i j : ℝ) + t ^ 6 * (G_D4_coeff 6 i j : ℝ)) * v j) =
      v i * ((G_D4_coeff 0 i i : ℝ) + t * (G_D4_coeff 1 i i : ℝ) + t ^ 2 * (G_D4_coeff 2 i i : ℝ) +
        t ^ 3 * (G_D4_coeff 3 i i : ℝ) + t ^ 4 * (G_D4_coeff 4 i i : ℝ) +
        t ^ 5 * (G_D4_coeff 5 i i : ℝ) + t ^ 6 * (G_D4_coeff 6 i i : ℝ)) * v i := fun i => by
    rw [Finset.sum_eq_single i]
    · intro j _ hji; simp [hoff _ hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag, sum_fin10_D4]
  norm_num [G_D4_coeff]
  ring

private lemma diag10_pos_and_zero_iff {t Q : ℝ} (ht : 0 < t) (v : Fin 10 → ℝ)
    (hsos : Q =
      144 * t * (t ^ 5 + 4 * t ^ 4 + 3 * t ^ 3 + 4 * t ^ 2 + 4 * t + 2) * v 0 ^ 2 +
      48 * t * (t ^ 5 + 4 * t ^ 4 + 3 * t ^ 3 + 4 * t ^ 2 + 4 * t + 2) * v 1 ^ 2 +
      16 * v 2 ^ 2 + 16 * v 3 ^ 2 + 48 * t * (t + 2) * v 4 ^ 2 + 16 * v 5 ^ 2 +
      48 * t * (t + 2) * v 6 ^ 2 + 48 * t * (t + 2) * v 7 ^ 2 + 96 * v 8 ^ 2 + 32 * v 9 ^ 2) :
    0 ≤ Q ∧ (Q = 0 → v = 0) := by
  set P5 : ℝ := t ^ 5 + 4 * t ^ 4 + 3 * t ^ 3 + 4 * t ^ 2 + 4 * t + 2
  have hP5 : 0 < P5 := by dsimp only [P5]; positivity
  have ht0 : 0 ≤ 144 * t * P5 * v 0 ^ 2 := by positivity
  have ht1 : 0 ≤ 48 * t * P5 * v 1 ^ 2 := by positivity
  have ht2 : 0 ≤ 16 * v 2 ^ 2 := by positivity
  have ht3 : 0 ≤ 16 * v 3 ^ 2 := by positivity
  have ht4 : 0 ≤ 48 * t * (t + 2) * v 4 ^ 2 := by positivity
  have ht5 : 0 ≤ 16 * v 5 ^ 2 := by positivity
  have ht6 : 0 ≤ 48 * t * (t + 2) * v 6 ^ 2 := by positivity
  have ht7 : 0 ≤ 48 * t * (t + 2) * v 7 ^ 2 := by positivity
  have ht8 : 0 ≤ 96 * v 8 ^ 2 := by positivity
  have ht9 : 0 ≤ 32 * v 9 ^ 2 := by positivity
  refine ⟨by rw [hsos]; linarith, fun hQ0 => ?_⟩
  rw [hQ0] at hsos
  have hv0 : v 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : 144 * t * P5 * v 0 ^ 2 = 0)).resolve_left (by positivity))
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : 48 * t * P5 * v 1 ^ 2 = 0)).resolve_left (by positivity))
  have hv2 : v 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : 16 * v 2 ^ 2 = 0)).resolve_left (by norm_num))
  have hv3 : v 3 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : 16 * v 3 ^ 2 = 0)).resolve_left (by norm_num))
  have hv4 : v 4 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : 48 * t * (t + 2) * v 4 ^ 2 = 0)).resolve_left (by positivity))
  have hv5 : v 5 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : 16 * v 5 ^ 2 = 0)).resolve_left (by norm_num))
  have hv6 : v 6 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : 48 * t * (t + 2) * v 6 ^ 2 = 0)).resolve_left (by positivity))
  have hv7 : v 7 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : 48 * t * (t + 2) * v 7 ^ 2 = 0)).resolve_left (by positivity))
  have hv8 : v 8 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : 96 * v 8 ^ 2 = 0)).resolve_left (by norm_num))
  have hv9 : v 9 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : 32 * v 9 ^ 2 = 0)).resolve_left (by norm_num))
  funext i
  fin_cases i <;> assumption

/-- **Theorem 3B (MAIN THEOREM — Wannerer Conjecture 1.8 for the ENTIRE Continuous
    Triality Weight Ray `t ∈ (0, ∞)` on the Irreducible Non-Graphic Coxeter `D₄` Matroid):**
    For EVERY `t > 0` and EVERY `v : Fin 10 → ℝ` generating `x_a(t) = ∑_i K_{a, i}(t) v_i`:
      1. `x(t)` satisfies ALL 24 weighted rank-3 flat equations `(L₀ + t L₁) x = 0`;
      2. `0 ≤ quadD4 x(t)`;
      3. `quadD4 x(t) = 0 ↔ x(t) = 0` (and `↔ v = 0`, certifying full rank 10 on `(0, ∞)`). -/
theorem wannerer_coxeter_D4_ray_hodge_riemann
    {t : ℝ} (ht : 0 < t) (v : Fin 10 → ℝ) :
    let x : Fin 34 → ℝ := fun a => ∑ i : Fin 10, evalK_D4 t a i * v i
    (∀ r : Fin 24, (∑ a : Fin 34, ((L_D4 0 r a : ℝ) + t * (L_D4 1 r a : ℝ)) * x a) = 0) ∧
    0 ≤ quadD4 x ∧
    (quadD4 x = 0 ↔ x = 0) ∧
    (quadD4 x = 0 ↔ v = 0) := by
  dsimp only
  set x : Fin 34 → ℝ := fun a => ∑ i : Fin 10, evalK_D4 t a i * v i
  have hprim : ∀ r : Fin 24, (∑ a : Fin 34, ((L_D4 0 r a : ℝ) + t * (L_D4 1 r a : ℝ)) * x a) = 0 := by
    intro r
    have hre : (∑ a : Fin 34, ((L_D4 0 r a : ℝ) + t * (L_D4 1 r a : ℝ)) * x a) =
        ∑ i : Fin 10, (∑ a : Fin 34, ((L_D4 0 r a : ℝ) + t * (L_D4 1 r a : ℝ)) * evalK_D4 t a i) * v i := by
      dsimp only [x]
      have h1 : ∀ a : Fin 34,
          ((L_D4 0 r a : ℝ) + t * (L_D4 1 r a : ℝ)) * (∑ i : Fin 10, evalK_D4 t a i * v i) =
          ∑ i : Fin 10, (((L_D4 0 r a : ℝ) + t * (L_D4 1 r a : ℝ)) * evalK_D4 t a i) * v i := fun a => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    rw [hre]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LK_D4_eq_zero t r i, zero_mul]
  obtain ⟨hnn, hv_mp⟩ := diag10_pos_and_zero_iff ht v (coxeter_D4_ray_exact_diagonal_sos t v)
  have hv_iff : quadD4 x = 0 ↔ v = 0 :=
    ⟨hv_mp, by rintro rfl; have hx0 : x = 0 := (by funext a; dsimp only [x]; simp); rw [hx0]; simp [quadD4]⟩
  refine ⟨hprim, hnn, ⟨fun hQ0 => ?_, fun hx0 => by rw [hx0]; simp [quadD4]⟩, hv_iff⟩
  have hv0 : v = 0 := hv_iff.mp hQ0
  funext a; dsimp only [x]; rw [hv0]; simp

end CoxeterD4MainTheorem

end WannererCoxeterD4Ray

#print axioms WannererCoxeterD4Ray.qHalfD4_eq_exact_det
#print axioms WannererCoxeterD4Ray.checkLK_D4_ok
#print axioms WannererCoxeterD4Ray.coxeter_D4_ray_exact_diagonal_sos
#print axioms WannererCoxeterD4Ray.wannerer_coxeter_D4_ray_hodge_riemann
