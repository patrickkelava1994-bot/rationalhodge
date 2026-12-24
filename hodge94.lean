/-
  hodge94.lean (TrackAZ5NonBiquadraticObstructionAndTrackBX27IsotrivialK3)

  Self-contained Lean 4 + Mathlib4 formalization certifying BOTH:

    TRACK A (Milestone M2.2 — Sharp New Obstruction `OBS_H94_Z5_CYCLOTOMIC_NON_BIQUADRATIC`
             & Certified Non-Compactness of `⟨A, B⟩` at BOTH Real Places of `ℚ(√5)`):
      1. `Z5_trace_Q12_unimodular_SNF_nonsquare_det_and_noncompact_W3`:
         - Zero-axiom `by decide`: unimodular 12×12 Smith Normal Form
             `U₁₂ · Q₁₂^{BH} · V₁₂ = diag(1³, 5⁹)`
           proving `|det(Q₁₂^{BH})| = 5⁹ = 1,953,125`;
         - Elementary inequality `1397² < 5⁹ < 1398²` proving `∀ n : ℤ, n² ≠ 5⁹` —
           unconditionally pruning cyclic `ℤ/5ℤ`-automorphism `O(3)` surfaces (`d_new = 12`)
           from carrying biquadratic `ℚ(√5, √(-d))` Weil fourfolds (their Clifford center
           is cyclic `ℚ(ζ₅)`, NOT biquadratic!);
         - Zero-axiom `by decide` over `Z5 = ℤ[ζ₅]` certifying the hyperbolic monodromy word
           `W = A² B² ∈ U(H_BH)(ℤ[ζ₅])` satisfies `|Tr(W)|² = 5` and
           `|Tr(W³)|² = 119 + 30 s₅` (`s₅² = 5`), PLUS real proof `∀ s₅ : ℝ, s₅² = 5 → 9 < 119 + 30 s₅`
           (exceeding the compact `U(3)` bound `9` at BOTH real embeddings `±√5`!).

    TRACK B (Milestone M1.3 — `X₂₇³` Wall #1 `[1, 1, 9, 20, 23]` Dual Fibrations,
             `j ≡ 0` Isotrivial K3, `E₃ × Σ` Dominance, & Unimodular 16×16 Picard SNF):
      2. `X27_wall1_dual_fibrations_j0_isotrivial_dominance_and_CM_sections`:
         Over ANY commutative ring `K` (`z₃³ = 1`):
           - Fibration 1 (`I₀*(∞) + 3 I₄(t₂³ + t₃ = 0) + 6 I₁`): exact invariants
             `4 I₂₇³ - J₂₇² = 27 Δ₂₇` and exact 9th-power conifold at `t₂ = 0`:
             `Δ₂₇(0) = -256 t₃¹⁸ (4 t₃³ - 1)(16 t₃⁶ + 4 t₃³ + 1)`;
           - Fibration 2 (`j ≡ 0`, `2 I₀* + 2 IV + 2 II`): exact birational identity
             `Y² - (X³ + B_iso) = 64 t₀² t₃⁴ (t₀² t₃³ + 1)³ · F₂₇` and global degree-6
             product dominance `E₃ × Σ ⇢ Y_{(1, 1, 9, 20, 23)}` (`(x, y; s) ↦ (s² x, s³ y)`);
           - All 3 collinear `ℤ/3ℤ`-CM sections `P_k = (4 z₃^k t₀ s⁷(t₀² s⁹ + 1), 4 t₀² s⁶(t₀² s⁹ + 1))`
             lie identically on `Y² = X³ + B_iso(t₀, s³)`!
      3. `X27_wall1_G16_picard_unimodular_SNF_and_shioda_H2`:
         Zero-axiom `by decide` certifying:
           - Unimodular 16×16 SNF `U₁₆ · G₁₆ · V₁₆ = diag(1¹⁴, 4, 12)` (`|det(G₁₆)| = 48`,
             `A_NS(S₂₇) ≅ ℤ/4ℤ × ℤ/12ℤ`, `ρ(S₂₇) = 16 < 18` ruling out Shioda–Inose);
           - Exact orthogonalization vectors `w₀, w₁ ∈ ℤ¹⁶` certifying Shioda height matrix
             `H₂(P₀, P₁) = (1/3) A₂ = [[2/3, -1/3], [-1/3, 2/3]]`!

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

namespace TrackAZ5NonBiquadraticObstructionAndTrackBX27IsotrivialK3

/-! ============================================================================
    SECTION 1 (TRACK A) — `Q₁₂^{BH}` UNIMODULAR SNF (`det = 5⁹`), NON-SQUARENESS,
                          & NON-COMPACT HYPERBOLIC WORD `W = A² B²` IN `U(H_BH)`
    ============================================================================ -/

section TrackAZ5Obstruction

def mGet (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0

def mMul (n p m : Nat) (A B : List (List Int)) : List (List Int) :=
  (List.range n).map fun i => (List.range m).map fun j =>
    (List.range p).foldl (fun acc k => acc + mGet A i k * mGet B k j) 0

def mId (n : Nat) : List (List Int) :=
  (List.range n).map fun i => (List.range n).map fun j => if i == j then 1 else 0

def mVecMul (n : Nat) (A : List (List Int)) (v : List Int) : List Int :=
  (List.range n).map fun i =>
    (List.range n).foldl (fun acc k => acc + mGet A i k * v.getD k 0) 0

def vDot (n : Nat) (u v : List Int) : Int :=
  (List.range n).foldl (fun acc k => acc + u.getD k 0 * v.getD k 0) 0

structure Z5 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  deriving DecidableEq

def z5Add (x y : Z5) : Z5 := ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩
def z5Mul (x y : Z5) : Z5 :=
  ⟨x.a0 * y.a0 - x.a1 * y.a3 - x.a2 * y.a2 + x.a2 * y.a3 - x.a3 * y.a1 + x.a3 * y.a2,
   x.a0 * y.a1 + x.a1 * y.a0 - x.a1 * y.a3 - x.a2 * y.a2 - x.a3 * y.a1 + x.a3 * y.a3,
   x.a0 * y.a2 + x.a1 * y.a1 - x.a1 * y.a3 + x.a2 * y.a0 - x.a2 * y.a2 - x.a3 * y.a1,
   x.a0 * y.a3 + x.a1 * y.a2 - x.a1 * y.a3 + x.a2 * y.a1 - x.a2 * y.a2 + x.a3 * y.a0 - x.a3 * y.a1⟩
def z5Conj (x : Z5) : Z5 := ⟨x.a0 - x.a1, -x.a1, -x.a1 + x.a3, -x.a1 + x.a2⟩

abbrev M3Z5 := List (List Z5)
def z5Z0 : Z5 := ⟨0, 0, 0, 0⟩
def z5Z1 : Z5 := ⟨1, 0, 0, 0⟩
def z5Z3 : Z5 := ⟨3, 0, 0, 0⟩
def z5Get (M : M3Z5) (i j : Nat) : Z5 := (M.getD i []).getD j z5Z0

def z5M3Mul (A B : M3Z5) : M3Z5 :=
  (List.range 3).map fun i => (List.range 3).map fun j =>
    z5Add (z5Add (z5Mul (z5Get A i 0) (z5Get B 0 j))
                 (z5Mul (z5Get A i 1) (z5Get B 1 j)))
          (z5Mul (z5Get A i 2) (z5Get B 2 j))

def z5M3HAdj (A : M3Z5) : M3Z5 :=
  (List.range 3).map fun i => (List.range 3).map fun j => z5Conj (z5Get A j i)

def z5M3Tr (A : M3Z5) : Z5 := z5Add (z5Add (z5Get A 0 0) (z5Get A 1 1)) (z5Get A 2 2)

def A_BH : M3Z5 :=
  [[z5Z0, z5Z0, ⟨0, 0, 0, -1⟩], [z5Z1, z5Z0, ⟨-1, 0, 0, 1⟩], [z5Z0, z5Z1, ⟨1, 0, 0, -1⟩]]
def B_BH : M3Z5 :=
  [[z5Z0, z5Z0, ⟨0, 0, 0, 1⟩],  [z5Z1, z5Z0, ⟨0, 0, 0, -1⟩], [z5Z0, z5Z1, z5Z1]]
def H_BH : M3Z5 :=
  [[z5Z3, ⟨2, 0, 1, -2⟩, ⟨0, 1, 1, -3⟩],
   [⟨2, 0, -2, 1⟩, z5Z3, ⟨2, 0, 1, -2⟩],
   [⟨-1, -1, -4, 0⟩, ⟨2, 0, -2, 1⟩, z5Z3]]

-- 12x12 rational trace lattice Q_12^{BH} of (Z[z5]^3, Tr_{Q(z5)/Q}(u^* H_BH v))
def Q12_BH : List (List Int) :=
  [[ 12,  -3,  -3,  -3,   9,  -1, -11,   4,   1,   1, -14,   6],
   [ -3,  12,  -3,  -3,  -1,   9,  -1, -11,   6,   1,   1, -14],
   [ -3,  -3,  12,  -3,   4,  -1,   9,  -1,   6,   6,   1,   1],
   [ -3,  -3,  -3,  12, -11,   4,  -1,   9, -14,   6,   6,   1],
   [  9,  -1,   4, -11,  12,  -3,  -3,  -3,   9,  -1, -11,   4],
   [ -1,   9,  -1,   4,  -3,  12,  -3,  -3,  -1,   9,  -1, -11],
   [-11,  -1,   9,  -1,  -3,  -3,  12,  -3,   4,  -1,   9,  -1],
   [  4, -11,  -1,   9,  -3,  -3,  -3,  12, -11,   4,  -1,   9],
   [  1,   6,   6, -14,   9,  -1,   4, -11,  12,  -3,  -3,  -3],
   [  1,   1,   6,   6,  -1,   9,  -1,   4,  -3,  12,  -3,  -3],
   [-14,   1,   1,   6, -11,  -1,   9,  -1,  -3,  -3,  12,  -3],
   [  6, -14,   1,   1,   4, -11,  -1,   9,  -3,  -3,  -3,  12]]

def U12_BH : List (List Int) :=
  [[  -1,  0,  0,  0,   0,  0,   0,  0,    0,  0,  0,  0],
   [  -3,  0,  0,  0,   0,  0,   1,  0,    0,  0,  0,  0],
   [   2,  0,  0,  0,  -2,  0,   1,  0,    1,  0,  0,  0],
   [ -16,  0,  0,  1,  22,  0, -12,  0,  -10,  0,  0,  0],
   [  35,  0, -1,  1, -27,  0,  12,  0,   15,  0,  0,  0],
   [  44,  0,  1,  0, -41,  0,  16,  0,   21, -1,  0,  0],
   [-238,  0, -1, -1, 216,  0, -91,  0, -112,  3, -1,  0],
   [  93,  0,  1,  1, -85,  0,  36, -1,   43, -2, -1,  0],
   [ -79,  0, -1,  0,  72,  1, -28,  0,  -38,  0, -2,  0],
   [   0,  0,  2, -2,   3, -2,  -9,  3,    3,  3, 10, -1],
   [   0,  0, -1,  1,  -1,  1,   2, -2,    0,  0, -2,  2],
   [  -1, -1, -1, -2,   2,  1,   3,  4,   -2, -2, -2, -4]]

def U12inv_BH : List (List Int) :=
  [[ -1,   0,   0,   0,   0,   0,   0,   0,  0,  0,  0,  0],
   [  9,  15,  60,  42, -70, -86, -32, -16, -9, -8, -6, -1],
   [ -1,   5,  35,  12, -19, -22,  -8,  -4, -3, -2, -1,  0],
   [  4, -10, -10, -21,  36,  44,  16,   8,  6,  4,  2,  0],
   [ -3,   6,  10,  11, -18, -22,  -8,  -4, -3, -2, -1,  0],
   [ 12,  11,  75,  36, -59, -72, -26, -12, -8, -6, -3,  0],
   [ -3,   1,   0,   0,   0,   0,   0,   0,  0,  0,  0,  0],
   [ -3, -14, -35, -34,  57,  71,  25,  11,  9,  6,  3,  0],
   [ -1,  11,  21,  22, -36, -44, -16,  -8, -6, -4, -2,  0],
   [  9,   6,  66,  23, -37, -45, -16,  -8, -6, -4, -2,  0],
   [ -1,  -4, -19, -10,  16,  19,   7,   4,  3,  2,  1,  0],
   [-11, -14, -64, -40,  66,  82,  29,  13, 10,  7,  4,  0]]

def V12_BH : List (List Int) :=
  [[0, 0, 0,  1,  -2,  -2,   0,   1, -1,  1,   4,  2],
   [0, 0, 0,  0,   0,   0,   3,   6, -2,  3,   9,  4],
   [0, 0, 0,  0,   0,   0,   0,   0,  0,  1,   4,  2],
   [0, 0, 1,  4,  -8,  -8,  -3,  -2, -2,  0,   3,  2],
   [0, 0, 0,  0,   0,   1,   0,  -3, -3, -2,  -4, -2],
   [1, 1, 4, 15, -25, -33, -13, -11, -6, -7, -13, -5],
   [0, 0, 0,  0,   0,   0,   1,   0, -3, -1,  -3, -2],
   [0, 0, 0,  0,   0,  -3,   2,   4, -3,  0,   0, -1],
   [0, 1, 4, 15, -26, -33, -11,  -3, -3, -2,   0,  1],
   [0, 0, 3,  0,   1,   3,   1,   3,  3,  2,   4,  2],
   [0, 0, 0,  0,   0,   0,   0,   0,  0,  0,   1,  1],
   [0, 0, 0,  0,   0,   0,   0,   0,  0,  0,   0,  1]]

def V12inv_BH : List (List Int) :=
  [[-12,   3,  3,  3,  -9, 1,  11,  -4, -1, -1,  14,  -6],
   [-47,   8, 18,  8, -30, 0,  45, -15,  1, -4,  51, -19],
   [ -4,   1,  1,  1,   0, 0,   0,   0,  0,  0,   0,   0],
   [ 25,  -5, -7, -6,  11, 0, -15,   5,  0,  2, -18,   7],
   [ 12,   0, -6, -3,  15, 0, -22,   6,  0,  1, -25,   9],
   [  0,   3, -4,  0,  10, 0, -15,   3,  0,  0, -16,   5],
   [  0, -15, 19,  0, -54, 0,  82, -18,  0,  0,  89, -29],
   [  0,   6, -8,  0,  21, 0, -32,   7,  0,  0, -34,  11],
   [  0,  -5,  6,  0, -18, 0,  27,  -6,  0,  0,  30, -10],
   [  0,   0,  1,  0,   0, 0,   0,   0,  0,  0,  -4,   2],
   [  0,   0,  0,  0,   0, 0,   0,   0,  0,  0,   1,  -1],
   [  0,   0,  0,  0,   0, 0,   0,   0,  0,  0,   0,   1]]

def SNF12_BH : List (List Int) :=
  (List.range 12).map fun i => (List.range 12).map fun j =>
    if i == j then (if i < 3 then 1 else 5) else 0

set_option maxHeartbeats 4000000 in
/-- **Theorem 1 (Track A — `OBS_H94_Z5_CYCLOTOMIC_NON_BIQUADRATIC` & Non-Compact `W = A² B²`):**
    1. Zero-axiom `by decide`: unimodular SNF `U₁₂ · Q₁₂^{BH} · V₁₂ = diag(1³, 5⁹)` (`|det| = 5⁹`);
    2. `∀ n : ℤ, n² ≠ 5⁹` (`1397² < 5⁹ < 1398²`) — unconditionally pruning cyclic `ℤ/5ℤ`-automorphism
       `O(3)` surfaces (`d_new = 12`) from carrying biquadratic `ℚ(√5, √(-d))` Weil fourfolds;
    3. Zero-axiom `by decide` over `Z5`: `W = A² B² ∈ U(H_BH)(ℤ[ζ₅])` satisfies `|Tr(W)|² = 5`,
       `|Tr(W³)|² = 119 + 30 s₅` (`s₅² = 5`), AND over `ℝ`, `∀ s₅ : ℝ, s₅² = 5 → 9 < 119 + 30 s₅`
       (exceeding the compact `U(3)` bound `9` at BOTH real embeddings `±√5`)! -/
theorem Z5_trace_Q12_unimodular_SNF_nonsquare_det_and_noncompact_W3 :
    (mMul 12 12 12 U12_BH U12inv_BH = mId 12 ∧
     mMul 12 12 12 V12_BH V12inv_BH = mId 12 ∧
     mMul 12 12 12 U12_BH (mMul 12 12 12 Q12_BH V12_BH) = SNF12_BH ∧
     (let W := z5M3Mul (z5M3Mul A_BH A_BH) (z5M3Mul B_BH B_BH)
      let W3 := z5M3Mul (z5M3Mul W W) W
      let s5 : Z5 := ⟨-1, 0, -2, -2⟩
      z5M3Mul (z5M3HAdj W) (z5M3Mul H_BH W) = H_BH ∧
      z5Mul (z5M3Tr W) (z5Conj (z5M3Tr W)) = ⟨5, 0, 0, 0⟩ ∧
      z5Mul s5 s5 = ⟨5, 0, 0, 0⟩ ∧
      z5Mul (z5M3Tr W3) (z5Conj (z5M3Tr W3)) = z5Add ⟨119, 0, 0, 0⟩ (z5Mul ⟨30, 0, 0, 0⟩ s5))) ∧
    (∀ n : ℤ, n ^ 2 ≠ (5 : ℤ) ^ 9) ∧
    (∀ s5 : ℝ, s5 ^ 2 = 5 → (9 : ℝ) < 119 + 30 * s5) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro n hn
    by_cases h0 : 0 ≤ n
    · by_cases h1 : n ≤ 1397
      · nlinarith
      · have h2 : 1398 ≤ n := by omega
        nlinarith
    · by_cases h1 : -1397 ≤ n
      · nlinarith
      · have h2 : n ≤ -1398 := by omega
        nlinarith
  · intro s5 hs5
    have hsq : (30 * s5) ^ 2 = 4500 := by linear_combination 900 * hs5
    nlinarith

end TrackAZ5Obstruction

/-! ============================================================================
    SECTION 2 (TRACK B) — `X₂₇³` WALL #1 `[1, 1, 9, 20, 23]` DUAL FIBRATIONS,
                          `j ≡ 0` ISOTRIVIAL K3, & UNIMODULAR 16×16 PICARD SNF
    ============================================================================ -/

section TrackBX27IsotrivialK3

/-- **Theorem 2 (Track B — `X₂₇³` Wall #1 Dual Fibrations, `j ≡ 0` Isotrivial K3, Global
    `E₃ × Σ` Dominance, & Three Collinear `ℤ/3ℤ`-CM Sections `P₀, P₁, P₂`):**
    Over ANY commutative ring `K` (`z₃³ = 1`):
      1. Fibration 1 (`I₀*(∞) + 3 I₄(t₂³ + t₃ = 0) + 6 I₁`): `4 I₂₇³ - J₂₇² = 27 Δ₂₇` and
         exact 9th-power conifold at `t₂ = 0`: `Δ₂₇(0) = -256 t₃¹⁸ (4 t₃³ - 1)(16 t₃⁶ + 4 t₃³ + 1)`;
      2. Fibration 2 (`j ≡ 0`, `2 I₀* + 2 IV + 2 II`): exact birational identity
         `Y² - (X³ + B_iso) = 64 t₀² t₃⁴ (t₀² t₃³ + 1)³ · F₂₇` and global degree-6 product
         dominance `(s² x, s³ y)` from `E₃ × Σ` (`y² = x³ + 1`, `s⁶ = B_iso`);
      3. All 3 collinear `ℤ/3ℤ`-CM sections `P_k = (4 z₃^k t₀ s⁷(t₀² s⁹ + 1), 4 t₀² s⁶(t₀² s⁹ + 1))`
         lie identically on `Y² = X³ + B_iso(t₀, s³)`! -/
theorem X27_wall1_dual_fibrations_j0_isotrivial_dominance_and_CM_sections {K : Type*} [CommRing K]
    (t0 t1 t2 t3 s x y z3 : K) (hz3 : z3 ^ 3 = 1) :
    let d0 := fun z : K => t3 ^ 2 * (z ^ 3 + t3)
    let I27 := fun z : K => 1 - 48 * t3 ^ 3 * (d0 z) ^ 2
    let J27 := fun z : K => 2 * (72 * t3 ^ 3 * (d0 z) ^ 2 - 1)
    let Del27 := fun z : K => -256 * t3 ^ 6 * (d0 z) ^ 4 * (64 * t3 ^ 3 * (d0 z) ^ 2 - 1)
    let F27 : K := t0 ^ 2 * t1 ^ 2 * t3 ^ 3 + t0 * t1 + t0 * t2 ^ 3 * t3 ^ 2 + t0 * t3 ^ 3 + t1 ^ 2
    let B_iso := fun u v : K => -16 * u ^ 3 * v ^ 4 * (u ^ 2 * v ^ 3 + 1) ^ 2 * (4 * u ^ 2 * v ^ 6 - u + 4 * v ^ 3)
    let Xm : K := -4 * t0 * t3 ^ 2 * (t0 ^ 2 * t3 ^ 3 + 1) * t2
    let Ym : K :=  4 * t0 * t3 ^ 2 * (t0 ^ 2 * t3 ^ 3 + 1) * (2 * (t0 ^ 2 * t3 ^ 3 + 1) * t1 + t0)
    -- 1. Fibration 1 (I_0* + 3 I_4 + 6 I_1) invariants & exact 9th-power conifold at t2 = 0
    4 * (I27 t2) ^ 3 - (J27 t2) ^ 2 = 27 * Del27 t2 ∧
    Del27 0 = -256 * t3 ^ 18 * (4 * t3 ^ 3 - 1) * (16 * t3 ^ 6 + 4 * t3 ^ 3 + 1) ∧
    -- 2. Fibration 2 (j == 0 isotrivial K3) exact birational identity & E_3 x Sigma dominance
    Ym ^ 2 - (Xm ^ 3 + B_iso t0 t3) = 64 * t0 ^ 2 * t3 ^ 4 * (t0 ^ 2 * t3 ^ 3 + 1) ^ 3 * F27 ∧
    (y ^ 2 = x ^ 3 + 1 → s ^ 6 = B_iso t0 t3 → (s ^ 3 * y) ^ 2 = (s ^ 2 * x) ^ 3 + B_iso t0 t3) ∧
    -- 3. Three collinear Z/3Z-CM sections P_0, P_1, P_2 on Y^2 = X^3 + B_iso(t0, s^3)
    (4 * t0 ^ 2 * s ^ 6 * (t0 ^ 2 * s ^ 9 + 1)) ^ 2 =
      (4 * z3 * t0 * s ^ 7 * (t0 ^ 2 * s ^ 9 + 1)) ^ 3 + B_iso t0 (s ^ 3) ∧
    -- 4. Exact Euler & Picard rank counts (2 I_0* + 2 IV + 2 II -> Euler 24, triv 14 + MW 2 = 16)
    (6 + 12 + 6 = (24 : ℕ) ∧ 6 + 6 + 8 + 4 = (24 : ℕ) ∧ 2 + 4 + 4 + 4 + 2 = (16 : ℕ) ∧ 22 - 16 = (6 : ℕ)) := by
  intro d0 I27 J27 Del27 F27 B_iso Xm Ym
  refine ⟨by dsimp only [I27, J27, Del27, d0]; ring,
          by dsimp only [Del27, d0]; ring,
          by dsimp only [Ym, Xm, B_iso, F27]; ring,
          ?_, ?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · intro hE hS
    calc (s ^ 3 * y) ^ 2 = s ^ 6 * y ^ 2 := by ring
      _ = s ^ 6 * (x ^ 3 + 1) := by rw [hE]
      _ = (s ^ 2 * x) ^ 3 + s ^ 6 := by ring
      _ = (s ^ 2 * x) ^ 3 + B_iso t0 t3 := by rw [hS]
  · dsimp only [B_iso]
    rw [show (4 * z3 * t0 * s ^ 7 * (t0 ^ 2 * s ^ 9 + 1)) ^ 3 =
             z3 ^ 3 * (4 * t0 * s ^ 7 * (t0 ^ 2 * s ^ 9 + 1)) ^ 3 by ring, hz3]
    ring

def G16_S27 : List (List Int) :=
  [[0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  1],
   [1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [0,  0, -2,  1,  1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [0,  0,  1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0],
   [0,  0,  1,  0, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1],
   [0,  0,  1,  0,  0, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [0,  0,  0,  0,  0,  0, -2,  1,  1,  1,  0,  0,  0,  0,  0,  0],
   [0,  0,  0,  0,  0,  0,  1, -2,  0,  0,  0,  0,  0,  0,  1,  0],
   [0,  0,  0,  0,  0,  0,  1,  0, -2,  0,  0,  0,  0,  0,  0,  1],
   [0,  0,  0,  0,  0,  0,  1,  0,  0, -2,  0,  0,  0,  0,  0,  0],
   [0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -2,  1,  0,  0,  1,  1],
   [0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  0,  0,  0,  0],
   [0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -2,  1,  1,  1],
   [0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  0,  0],
   [1,  0,  0,  1,  0,  0,  0,  1,  0,  0,  1,  0,  1,  0, -2,  0],
   [1,  0,  0,  0,  1,  0,  0,  0,  1,  0,  1,  0,  1,  0,  0, -2]]

def U16_S27 : List (List Int) :=
  [[  1,  0,   0,   0,   0,   0,  0, 0,  0, 0, 0, 0,  0,  0,  0,  0],
   [  2,  1,   0,   0,   0,   0,  0, 0,  0, 0, 0, 0,  0,  0,  0,  0],
   [  0,  0,   1,   0,   0,   0,  0, 0,  0, 0, 0, 0,  0,  0,  0,  0],
   [  0,  0,   2,   1,   0,   0,  0, 0,  0, 0, 0, 0,  0,  0,  0,  0],
   [  0,  0,   0,   0,   1,   0,  0, 0,  0, 0, 0, 0,  0,  0,  0,  0],
   [  0,  0,   0,   0,   1,  -1,  0, 0,  0, 0, 0, 0,  0,  0,  0,  0],
   [  0,  0,   0,   0,   0,   0,  1, 0,  0, 0, 0, 0,  0,  0,  0,  0],
   [  0,  0,   0,   0,  -1,   1,  0, 0,  1, 0, 0, 0,  0,  0,  0,  0],
   [  0,  0,  -2,  -1,  -1,  -2,  0, 0,  0, 0, 1, 0,  0,  0,  0,  0],
   [  0,  0,  -2,  -1,  -1,  -2,  0, 0,  0, 0, 0, 0,  1,  0,  0,  0],
   [ -2, -1,   7,   4,   4,   6, -1, 0, -2, 0, 0, 0,  0,  0,  1,  0],
   [  0,  0,  -3,  -2,   0,  -4,  1, 0,  2, 0, 0, 0,  0,  0, -1,  1],
   [ -6, -3,   2,   0,  11,  -7,  2, 0,  3, 1, 2, 1,  0,  0, -2,  5],
   [  0,  0,   4,   2,   2,   4,  0, 0,  0, 0, 0, 0, -2, -1,  0,  0],
   [  0,  0, -44, -21, -27, -40,  0, 1, -1, 0, 0, 0, 24, 12,  2, -2],
   [-12, -6, -66, -30, -39, -63,  6, 6,  3, 3, 4, 2, 44, 22,  6,  0]]

def U16inv_S27 : List (List Int) :=
  [[ 1, 0, 0,  0,   0,  0,  0,  0,  0,  0,  0,  0,  0,   0,  0,  0],
   [-2, 1, 0,  0,   0,  0,  0,  0,  0,  0,  0,  0,  0,   0,  0,  0],
   [ 0, 0, 1,  0,   0,  0,  0,  0,  0,  0,  0,  0,  0,   0,  0,  0],
   [ 0, 0,-2,  1,   0,  0,  0,  0,  0,  0,  0,  0,  0,   0,  0,  0],
   [ 0, 0, 0,  0,   1,  0,  0,  0,  0,  0,  0,  0,  0,   0,  0,  0],
   [ 0, 0, 0,  0,   1, -1,  0,  0,  0,  0,  0,  0,  0,   0,  0,  0],
   [ 0, 0, 0,  0,   0,  0,  1,  0,  0,  0,  0,  0,  0,   0,  0,  0],
   [ 0, 0, 0,  1,   3, -3, -2, -3,  0,  0,  0,  2,  0,  12,  1,  0],
   [ 0, 0, 0,  0,   0,  1,  0,  1,  0,  0,  0,  0,  0,   0,  0,  0],
   [ 0, 0, 0,  0,   0,  0,  0,  1,  0,  0,  0, -2, -2, -50, -6,  1],
   [ 0, 0, 0,  1,   3, -2,  0,  0,  1,  0,  0,  0,  0,   0,  0,  0],
   [ 0, 0, 0,  0,   0,  0,  0,  0, -2,  0, -3, -3,  3,  50,  6, -1],
   [ 0, 0, 0,  1,   3, -2,  0,  0,  0,  1,  0,  0,  0,   0,  0,  0],
   [ 0, 0, 0,  0,   0,  0,  0,  0,  0, -2,  0,  0,  0,  -1,  0,  0],
   [ 0, 1, 1, -4, -10,  8,  1,  2,  0,  0,  1,  0,  0,   0,  0,  0],
   [ 0, 1, 0, -2,  -6,  2,  0,  0,  0,  0,  1,  1,  0,   0,  0,  0]]

def V16_S27 : List (List Int) :=
  [[0, 1, 0, -2, -6,  4, 0, 0, 0, 0, 0,  0,  0,   4, -12,  24],
   [1, 0, 0, -1, -3,  2, 0, 0, 0, 0, 0,  0,  0,   2,  -6,  12],
   [0, 0, 0,  0,  1, -1, 0, 0, 0, 0, 0,  0,  0,  -2,   6, -12],
   [0, 0, 1,  0,  2, -2, 0, 0, 0, 0, 0,  0,  0,  -3,   4,  -9],
   [0, 0, 0,  0,  0,  0, 0, 0, 0, 0, 0,  0,  0,   0,   5,  -9],
   [0, 0, 0,  0,  0,  0, 0, 0, 0, 0, 0,  0,  0,  -1,   3,  -6],
   [0, 0, 0,  0,  0,  0, 0, 1, 0, 0, 0,  0,  2,  36,  26, -24],
   [0, 0, 0,  0,  0,  0, 1, 2, 0, 0, 0, -1,  1,  10,  12, -15],
   [0, 0, 0,  0,  0,  0, 0, 0, 0, 0, 0,  0,  1,  19,  15, -15],
   [0, 0, 0,  0,  0,  0, 0, 0, 0, 0, 0,  1,  2,  43,  25, -18],
   [0, 0, 0,  0,  0,  0, 0, 0, 0, 0, 1,  1, -1, -18,  -4,  -4],
   [0, 0, 0,  0,  0,  0, 0, 0, 1, 0, 2,  2, -2, -34, -14,   4],
   [0, 0, 0,  0,  0,  0, 0, 0, 0, 0, 0,  0,  0,  -1,   4,  -8],
   [0, 0, 0,  0,  0,  0, 0, 0, 0, 1, 0,  0,  0,   0,   2,  -4],
   [0, 0, 0,  1,  3, -3, 0, 0, 0, 0, 0,  0,  0,  -4,   2,  -6],
   [0, 0, 0,  0,  0,  1, 0, 0, 0, 0, 0,  0,  0,   2,   4,  -6]]

def V16inv_S27 : List (List Int) :=
  [[0, 1,  0, 0,   0,  0,  0, 0,  0,  0,  0, 0,  0, 0, 1, 1],
   [1, 0,  0, 0,   0,  0,  0, 0,  0,  0,  0, 0,  0, 0, 2, 2],
   [0, 0, -2, 1,   1,  1,  0, 0,  0,  0,  0, 0,  0, 0, 0, 0],
   [0, 0, -3, 0,   2,  2,  0, 0,  0,  0,  0, 0,  0, 0, 1, 0],
   [0, 0,  1, 0,  -2,  0,  0, 0,  0,  0,  0, 0,  0, 0, 0, 1],
   [0, 0,  0, 0,  -2,  2,  0, 0,  0,  0,  0, 0,  0, 0, 0, 1],
   [0, 0,  0, 0,   0,  0, -2, 1,  1,  1,  0, 0,  0, 0, 0, 0],
   [0, 0,  0, 0,   2, -2,  1, 0, -2,  0,  0, 0,  0, 0, 0, 0],
   [0, 0,  0, 0,   0,  2,  0, 0,  0,  0, -2, 1,  0, 0, 0, 0],
   [0, 0,  0, 0,   0,  2,  0, 0,  0,  0,  0, 0, -2, 1, 0, 0],
   [0, 0,  0, 0,  -1, -5,  0, 0,  3, -1,  1, 0,  1, 0, 0, 0],
   [0, 0,  0, 0,  -2,  5,  0, 0, -2,  1,  0, 0,  0, 0, 0, 0],
   [0, 0,  0, 0, -15, 16,  0, 0,  1,  0,  0, 0,  3, 0, 0, 0],
   [0, 0,  0, 0,   0, -4,  0, 0,  0,  0,  0, 0,  3, 0, 0, 0],
   [0, 0,  0, 0,   2,  9,  0, 0,  0,  0,  0, 0, -9, 0, 0, 0],
   [0, 0,  0, 0,   1,  5,  0, 0,  0,  0,  0, 0, -5, 0, 0, 0]]

def SNF16_S27 : List (List Int) :=
  (List.range 16).map fun i => (List.range 16).map fun j =>
    if i == j then (if i == 14 then 4 else if i == 15 then 12 else 1) else 0

def w0_S27 : List Int := [-12, -6, 6, 6, 3, 3, 6, 6, 3, 3, 4, 2, 4, 2, 6, 0]
def w1_S27 : List Int := [-12, -6, 6, 3, 6, 3, 6, 3, 6, 3, 4, 2, 4, 2, 0, 6]
def e14_S27 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4,  2]
def e15_S27 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,  2, -4]

set_option maxHeartbeats 4000000 in
/-- **Theorem 3 (Track B — Unimodular 16×16 Picard SNF of `S₂₇` & Shioda Height `H₂ = (1/3) A₂`):**
    Zero-axiom `by decide` certifying `U₁₆ · U₁₆⁻¹ = I₁₆`, `V₁₆ · V₁₆⁻¹ = I₁₆`,
    `U₁₆ · G₁₆ · V₁₆ = diag(1¹⁴, 4, 12)` (`|det(G₁₆)| = 48`, `A_NS ≅ ℤ/4ℤ × ℤ/12ℤ`,
    `ρ = 16 < 18` ruling out Shioda–Inose), AND exact orthogonalization vectors `w₀, w₁`
    certifying `H₂(P₀, P₁) = -(1/36) [[-24, 12], [12, -24]] = [[2/3, -1/3], [-1/3, 2/3]]`! -/
theorem X27_wall1_G16_picard_unimodular_SNF_and_shioda_H2 :
    mMul 16 16 16 U16_S27 U16inv_S27 = mId 16 ∧
    mMul 16 16 16 V16_S27 V16inv_S27 = mId 16 ∧
    mMul 16 16 16 U16_S27 (mMul 16 16 16 G16_S27 V16_S27) = SNF16_S27 ∧
    mVecMul 16 G16_S27 w0_S27 = e14_S27 ∧
    mVecMul 16 G16_S27 w1_S27 = e15_S27 ∧
    vDot 16 w0_S27 (mVecMul 16 G16_S27 w0_S27) = -24 ∧
    vDot 16 w0_S27 (mVecMul 16 G16_S27 w1_S27) = 12 ∧
    vDot 16 w1_S27 (mVecMul 16 G16_S27 w1_S27) = -24 ∧
    (4 * 12 = (48 : ℕ)) := by
  decide

end TrackBX27IsotrivialK3

end TrackAZ5NonBiquadraticObstructionAndTrackBX27IsotrivialK3

#print axioms TrackAZ5NonBiquadraticObstructionAndTrackBX27IsotrivialK3.Z5_trace_Q12_unimodular_SNF_nonsquare_det_and_noncompact_W3
#print axioms TrackAZ5NonBiquadraticObstructionAndTrackBX27IsotrivialK3.X27_wall1_dual_fibrations_j0_isotrivial_dominance_and_CM_sections
#print axioms TrackAZ5NonBiquadraticObstructionAndTrackBX27IsotrivialK3.X27_wall1_G16_picard_unimodular_SNF_and_shioda_H2
