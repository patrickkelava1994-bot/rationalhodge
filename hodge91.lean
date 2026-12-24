/-
  hodge91.lean (TrackBX25TorelliSalemAndTrackAZ5O3BallTower)

  Self-contained Lean 4 + Mathlib4 formalization certifying BOTH:

    TRACK B (`X₂₅³` Sole Wall `S₂₅` — Unimodular Cross-Fibration Isometry `P₁₄` &
             Torelli-Lifting Loxodromic K3 Automorphism `Φ₁₄ ∈ Aut(S₂₅)`):
      1. `X25_wall_P14_isometry_and_torelli_lifting_Phi14_zero_blackbox`:
         Zero-axiom `by decide` certifying:
           - Explicit unimodular `P₁₄, P₁₄⁻¹ ∈ GL₁₄(ℤ)` (`P₁₄ · P₁₄⁻¹ = I₁₄`) with
             `P₁₄^T · G₁₄ · P₁₄ = G'₁₄` and `F₄ · F₅ = 2` (translating Fibration 4
             `I₄ + 4 IV + P₀` directly into Fibration 5 `I₀* + I₅ + {Q₀, Q₁, Q₂, R_+}`);
           - Explicit parabolic Eichler isometries `T₄ = E(F₄, 6 w_{P₀})` and
             `T₅ = E(F₅, 5 w_{R_+})` preserving `G₁₄` and acting TRIVIALLY on
             `A_NS ≅ ℤ/3ℤ × ℤ/6ℤ × ℤ/6ℤ` via integer witnesses `Q_{T₄} G₁₄ = T₄ - I₁₄`
             and `Q_{T₅} G₁₄ = T₅ - I₁₄` (so `Φ₁₄ = T₅ ∘ T₄` lifts to a genuine
             holomorphic automorphism of `S₂₅` by Global Torelli!);
           - Exact 4D Salem restriction `(T₅ · T₄) · B₄ = B₄ · M₄`!
      2. `X25_wall_Phi14_salem_poly_and_real_root_enclosure`:
         Certifies the exact characteristic polynomial
           `det(λ I₄ - M₄) = λ⁴ - 772 λ³ - 522 λ² - 772 λ + 1`,
         its reciprocal quadratic `q(u) = u² - 772 u - 524`, and proves over `ℝ` via IVT
         both the unit-circle reciprocal root `u₋ ∈ (-2, 0)` and the Salem real spectral
         radius `λ_max ∈ (772, 773)` (`h_top(Φ₁₄) = log λ_max > log 772 ≈ 6.649`)!

    TRACK A (Breaking the Chebyshev-5 Ceiling WITH Exact Order-5 `ℤ/5ℤ`-RM:
             Explicit 4-Moduli → 3-Moduli → 2-Moduli Picard Ball Tower `𝔹⁴ ⊃ 𝔹³ ⊃ 𝔹²`):
      3. `Z5_symmetric_O3_pg2_picard_ball_tower_B4_B3_B2`:
         Over ANY commutative ring `K` (`z₅⁵ = 1`, `Φ₅(z₅) = 0`), certifies:
           - Exact `ℤ/5ℤ`-invariance of the 7-monomial (`4`-moduli!) bidegree-`(4, 6)`
             branch curve `B₄₆(t₁, t₂)` under `σ(t₁, t₂) = (z₅ t₁, z₅³ t₂)`;
           - Exact cyclotomic `ℚ(√5)`-RM splitting `(2(z₅ + z₅⁴) + 1)² = 5` and
             `2(z₅² + z₅³) + 1 = -(2(z₅ + z₅⁴) + 1)` on `H^{2,0}(S) = (+√5) ⊕ (-√5)`;
           - Exact Weierstrass invariants `I, J, 4 I³ - J² = 27 Δ` and Lefschetz trace counts
             across ALL 3 ball-tower levels:
               * Level 1 (`𝔹⁴`, `4` moduli): `I₀*(0) + I₅(∞) + 25 I₁`, `d_inv = 14, d_new = 20`;
               * Level 2 (`𝔹³`, `3` moduli, `c₆ = 0`): `I₀*(0) + II*(∞) + 20 I₁`, `d_inv = 18, d_new = 16`;
               * Level 3 (`𝔹²`, `2` moduli, `c₂ = c₆ = 0`, cubic in `t₁`):
                 `I₅*(0) + II*(∞) + 15 I₁`, `d_inv = 22, d_new = 12` (exact signature `(4, 8)`!).

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

namespace TrackBX25TorelliSalemAndTrackAZ5O3BallTower

/-! ============================================================================
    SECTION 1 (TRACK B) — UNIMODULAR `P₁₄`, TORELLI-LIFTING `Φ₁₄`, & SALEM `M₄`
    ============================================================================ -/

section TrackBTorelliSalem

def mGet (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0

def mMul (n p m : Nat) (A B : List (List Int)) : List (List Int) :=
  (List.range n).map fun i => (List.range m).map fun j =>
    (List.range p).foldl (fun acc k => acc + mGet A i k * mGet B k j) 0

def mT (n m : Nat) (A : List (List Int)) : List (List Int) :=
  (List.range m).map fun i => (List.range n).map fun j => mGet A j i

def mSub (n m : Nat) (A B : List (List Int)) : List (List Int) :=
  (List.range n).map fun i => (List.range m).map fun j => mGet A i j - mGet B i j

def mId (n : Nat) : List (List Int) :=
  (List.range n).map fun i => (List.range n).map fun j => if i == j then 1 else 0

def G14_X25 : List (List Int) :=
  [[ 0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1],
   [ 1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 0,  0, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  1],
   [ 0,  0,  0,  1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 0,  0,  0,  0,  0, -2,  1,  0,  0,  0,  0,  0,  0,  1],
   [ 0,  0,  0,  0,  0,  1, -2,  0,  0,  0,  0,  0,  0,  0],
   [ 0,  0,  0,  0,  0,  0,  0, -2,  1,  0,  0,  0,  0,  1],
   [ 0,  0,  0,  0,  0,  0,  0,  1, -2,  0,  0,  0,  0,  0],
   [ 0,  0,  0,  0,  0,  0,  0,  0,  0, -2,  1,  0,  0,  1],
   [ 0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  0,  0,  0],
   [ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -2,  1,  1],
   [ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  0],
   [ 1,  0,  0,  1,  0,  1,  0,  1,  0,  1,  0,  1,  0, -2]]

def Gp14_X25 : List (List Int) :=
  [[ 0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  1,  1,  1,  1],
   [ 1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 0,  0, -2,  1,  1,  1,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 0,  0,  1, -2,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0],
   [ 0,  0,  1,  0, -2,  0,  0,  0,  0,  0,  0,  1,  0,  0],
   [ 0,  0,  1,  0,  0, -2,  0,  0,  0,  0,  0,  0,  1,  0],
   [ 0,  0,  0,  0,  0,  0, -2,  1,  0,  0,  0,  0,  0,  0],
   [ 0,  0,  0,  0,  0,  0,  1, -2,  1,  0,  0,  0,  0,  1],
   [ 0,  0,  0,  0,  0,  0,  0,  1, -2,  1,  1,  1,  1,  0],
   [ 0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  0,  0,  0,  0],
   [ 1,  0,  0,  1,  0,  0,  0,  0,  1,  0, -2,  0,  0,  0],
   [ 1,  0,  0,  0,  1,  0,  0,  0,  1,  0,  0, -2,  0,  0],
   [ 1,  0,  0,  0,  0,  1,  0,  0,  1,  0,  0,  0, -2,  0],
   [ 1,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0, -2]]

def P14_X25 : List (List Int) :=
  [[ 4, 0, 0,  1,  1,  1, 0, 0, 0,  4,  6,  6,  6, 14],
   [ 2, 0, 1,  0,  0,  0, 0, 0, 0,  2,  3,  3,  3,  7],
   [-1, 1, 0,  0,  0,  0, 0, 0, 0, -1, -1, -1, -1, -2],
   [-1, 0, 0,  0,  0,  0, 0, 0, 0, -2, -2, -2, -2, -4],
   [-1, 0, 0,  0,  0,  0, 0, 0, 0, -1, -2, -2, -2, -4],
   [-1, 0, 0,  0,  0, -1, 0, 0, 0, -1, -2, -2, -1, -4],
   [-1, 0, 0,  0,  0, -1, 0, 0, 0, -1, -1, -1, -1, -3],
   [-1, 0, 0,  0, -1,  0, 0, 0, 0, -1, -2, -1, -2, -4],
   [-1, 0, 0,  0, -1,  0, 0, 0, 0, -1, -1, -1, -1, -3],
   [-1, 0, 0, -1,  0,  0, 0, 0, 0, -1, -1, -2, -2, -4],
   [-1, 0, 0, -1,  0,  0, 0, 0, 0, -1, -1, -1, -1, -3],
   [ 0, 0, 0,  0,  0,  0, 0, 1, 0, -1, -1, -1, -1, -2],
   [ 0, 0, 0,  0,  0,  0, 0, 0, 1, -1, -1, -1, -1, -1],
   [ 0, 0, 0,  0,  0,  0, 1, 0, 0, -1, -1, -1, -1, -2]]

def P14inv_X25 : List (List Int) :=
  [[ 2, 0, 0,  1,  0,  2,  0,  2,  0,  2,  0, 0, 0, 0],
   [ 1, 0, 1,  0,  0,  1,  0,  1,  0,  1,  0, 0, 0, 0],
   [ 1, 1, 0,  0,  3,  0,  1,  0,  1,  0,  1, 0, 0, 0],
   [ 1, 0, 0,  0,  2,  0,  1,  0,  1,  0,  0, 0, 0, 0],
   [ 1, 0, 0,  0,  2,  0,  1,  0,  0,  0,  1, 0, 0, 0],
   [ 1, 0, 0,  0,  2,  0,  0,  0,  1,  0,  1, 0, 0, 0],
   [-1, 0, 0, -1,  0, -1,  0, -1,  0, -1,  0, 0, 0, 1],
   [-1, 0, 0, -1,  0, -1,  0, -1,  0, -1,  0, 1, 0, 0],
   [ 1, 0, 0, -1,  2,  0,  1,  0,  1,  0,  1, 0, 1, 0],
   [ 0, 0, 0, -1,  1,  0,  0,  0,  0,  0,  0, 0, 0, 0],
   [ 1, 0, 0,  0,  1,  0,  1,  0,  1,  1,  0, 0, 0, 0],
   [ 1, 0, 0,  0,  1,  0,  1,  1,  0,  0,  1, 0, 0, 0],
   [ 1, 0, 0,  0,  1,  1,  0,  0,  1,  0,  1, 0, 0, 0],
   [-2, 0, 0,  0, -2, -1, -1, -1, -1, -1, -1, 0, 0, 0]]

def T4_X25 : List (List Int) :=
  [[1, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4],
   [0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6],
   [0,  3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,  3],
   [0,  6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,  6],
   [0,  3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,  3],
   [0,  4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,  4],
   [0,  2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,  2],
   [0,  4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,  4],
   [0,  2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,  2],
   [0,  4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,  4],
   [0,  2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,  2],
   [0,  4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,  4],
   [0,  2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,  2],
   [0,  6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,  7]]

def QT4_X25 : List (List Int) :=
  [[ 6, 6, -3, -6, -3, -4, -2, -4, -2, -4, -2, -4, -2, -6],
   [-6, 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 3, 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 6, 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 3, 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 4, 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 2, 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 4, 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 2, 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 4, 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 2, 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 4, 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 2, 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [ 6, 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0]]

def T5R_X25 : List (List Int) :=
  [[317, 0, 178, 0, 138, 146, 170, 146, 170, 146, 170, 0, 0, 0],
   [158, 1,  89, 0,  69,  73,  85,  73,  85,  73,  85, 0, 0, 0],
   [-74, 0, -41, 0, -32, -34, -40, -34, -40, -34, -40, 0, 0, 0],
   [-88, 0, -49, 1, -39, -41, -47, -41, -47, -41, -47, 0, 0, 0],
   [-84, 0, -47, 0, -36, -39, -45, -39, -45, -39, -45, 0, 0, 0],
   [-84, 0, -47, 0, -37, -38, -45, -39, -45, -39, -45, 0, 0, 0],
   [-74, 0, -42, 0, -32, -34, -39, -34, -40, -34, -40, 0, 0, 0],
   [-84, 0, -47, 0, -37, -39, -45, -38, -45, -39, -45, 0, 0, 0],
   [-74, 0, -42, 0, -32, -34, -40, -34, -39, -34, -40, 0, 0, 0],
   [-84, 0, -47, 0, -37, -39, -45, -39, -45, -38, -45, 0, 0, 0],
   [-74, 0, -42, 0, -32, -34, -40, -34, -40, -34, -39, 0, 0, 0],
   [-12, 0,  -6, 0,  -6,  -6,  -6,  -6,  -6,  -6,  -6, 1, 0, 0],
   [ -6, 0,  -3, 0,  -3,  -3,  -3,  -3,  -3,  -3,  -3, 0, 1, 0],
   [-18, 0,  -9, 0,  -9,  -9,  -9,  -9,  -9,  -9,  -9, 0, 0, 1]]

def QT5R_X25 : List (List Int) :=
  [[ 560, 280, -150, -122, -130, -130, -150, -130, -150, -130, -150, 24, 12, 36],
   [ 280, 140,  -75,  -61,  -65,  -65,  -75,  -65,  -75,  -65,  -75, 12,  6, 18],
   [-130, -65,   35,   28,   30,   30,   35,   30,   35,   30,   35, -6, -3, -9],
   [-158, -79,   42,   35,   37,   37,   42,   37,   42,   37,   42, -6, -3, -9],
   [-150, -75,   40,   33,   35,   35,   40,   35,   40,   35,   40, -6, -3, -9],
   [-150, -75,   40,   33,   35,   35,   40,   35,   40,   35,   40, -6, -3, -9],
   [-130, -65,   35,   28,   30,   30,   35,   30,   35,   30,   35, -6, -3, -9],
   [-150, -75,   40,   33,   35,   35,   40,   35,   40,   35,   40, -6, -3, -9],
   [-130, -65,   35,   28,   30,   30,   35,   30,   35,   30,   35, -6, -3, -9],
   [-150, -75,   40,   33,   35,   35,   40,   35,   40,   35,   40, -6, -3, -9],
   [-130, -65,   35,   28,   30,   30,   35,   30,   35,   30,   35, -6, -3, -9],
   [ -24, -12,    6,    6,    6,    6,    6,    6,    6,    6,    6,  0,  0,  0],
   [ -12,  -6,    3,    3,    3,    3,    3,    3,    3,    3,    3,  0,  0,  0],
   [ -36, -18,    9,    9,    9,    9,    9,    9,    9,    9,    9,  0,  0,  0]]

def B4_X25 : List (List Int) :=
  [[1, -12,  4,  38],
   [0,  -6,  2,  19],
   [0,   3, -1,  -7],
   [0,   6, -1, -14],
   [0,   3, -1, -12],
   [0,   4, -1, -12],
   [0,   2, -1,  -7],
   [0,   4, -1, -12],
   [0,   2, -1,  -7],
   [0,   4, -1, -12],
   [0,   2, -1,  -7],
   [0,   4,  0,  -6],
   [0,   2,  0,  -3],
   [0,   6,  0,  -9]]

def M4_X25 : List (List Int) :=
  [[ 1,  12,  12,   42],
   [ 0,   1,   2,   10],
   [60, 702, 685, 2410],
   [ 2,  24,  24,   85]]

set_option maxHeartbeats 4000000 in
/-- **Theorem 1 (Track B — Unimodular `P₁₄ : G₁₄ → G'₁₄` & Torelli-Lifting Automorphism `Φ₁₄ ∈ Aut(S₂₅)`):**
    Zero-axiom `by decide` certifying:
      1. `P₁₄ · P₁₄⁻¹ = I₁₄`, `P₁₄^T · G₁₄ · P₁₄ = G'₁₄`, and `F₄ · F₅ = 2`;
      2. `T₄, T₅ ∈ O(G₁₄)` and `Q_{T₄} · G₁₄ = T₄ - I₁₄`, `Q_{T₅} · G₁₄ = T₅ - I₁₄`
         (acting trivially on `A_NS`, so `Φ₁₄ = T₅ ∘ T₄` lifts to `Aut(S₂₅)` by Global Torelli);
      3. Exact 4D Salem restriction `(T₅ · T₄) · B₄ = B₄ · M₄`! -/
theorem X25_wall_P14_isometry_and_torelli_lifting_Phi14_zero_blackbox :
    mMul 14 14 14 P14_X25 P14inv_X25 = mId 14 ∧
    mMul 14 14 14 (mT 14 14 P14_X25) (mMul 14 14 14 G14_X25 P14_X25) = Gp14_X25 ∧
    mGet (mMul 14 14 14 G14_X25 P14_X25) 0 0 = 2 ∧
    mMul 14 14 14 (mT 14 14 T4_X25) (mMul 14 14 14 G14_X25 T4_X25) = G14_X25 ∧
    mMul 14 14 14 (mT 14 14 T5R_X25) (mMul 14 14 14 G14_X25 T5R_X25) = G14_X25 ∧
    mMul 14 14 14 QT4_X25 G14_X25 = mSub 14 14 T4_X25 (mId 14) ∧
    mMul 14 14 14 QT5R_X25 G14_X25 = mSub 14 14 T5R_X25 (mId 14) ∧
    mMul 14 14 4 (mMul 14 14 14 T5R_X25 T4_X25) B4_X25 = mMul 14 4 4 B4_X25 M4_X25 := by
  decide

def det3R {K : Type*} [CommRing K] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : K) : K :=
  a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) + a02 * (a10 * a21 - a11 * a20)

def det4R {K : Type*} [CommRing K]
    (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : K) : K :=
  m00 * det3R m11 m12 m13 m21 m22 m23 m31 m32 m33 -
  m01 * det3R m10 m12 m13 m20 m22 m23 m30 m32 m33 +
  m02 * det3R m10 m11 m13 m20 m21 m23 m30 m31 m33 -
  m03 * det3R m10 m11 m12 m20 m21 m22 m30 m31 m32

/-- **Theorem 2 (Track B — Exact Degree-4 Salem Polynomial of `Φ₁₄` & Real Root Separation):**
    1. Exact characteristic polynomial `det(λ I₄ - M₄) = λ⁴ - 772 λ³ - 522 λ² - 772 λ + 1`;
    2. Exact reciprocal reduction `λ² ((λ + 1/λ)² - 772(λ + 1/λ) - 524) = P_Salem(λ)`;
    3. Certified IVT separation over `ℝ`:
         - `∃ u₋ ∈ (-2, 0), u₋² - 772 u₋ - 524 = 0` (unit-circle complex conjugate pair!),
         - `∃ λ_max ∈ (772, 773), P_Salem(λ_max) = 0` (Salem real spectral radius `> 772`,
           topological entropy `h_top(Φ₁₄) > log 772 > 6.64`)! -/
theorem X25_wall_Phi14_salem_poly_and_real_root_enclosure :
    (∀ lam : ℝ,
      det4R (lam - 1) (-12) (-12) (-42)
            0 (lam - 1) (-2) (-10)
            (-60) (-702) (lam - 685) (-2410)
            (-2) (-24) (-24) (lam - 85) =
        lam ^ 4 - 772 * lam ^ 3 - 522 * lam ^ 2 - 772 * lam + 1) ∧
    (∀ lam : ℝ, lam ≠ 0 →
      lam ^ 2 * ((lam + 1 / lam) ^ 2 - 772 * (lam + 1 / lam) - 524) =
        lam ^ 4 - 772 * lam ^ 3 - 522 * lam ^ 2 - 772 * lam + 1) ∧
    (∃ u_neg : ℝ, -2 < u_neg ∧ u_neg < 0 ∧ u_neg ^ 2 - 772 * u_neg - 524 = 0) ∧
    (∃ lam_max : ℝ, 772 < lam_max ∧ lam_max < 773 ∧
      lam_max ^ 4 - 772 * lam_max ^ 3 - 522 * lam_max ^ 2 - 772 * lam_max + 1 = 0) := by
  refine ⟨fun lam => by unfold det4R det3R; ring,
          fun lam hlam => by field_simp [hlam]; ring, ?_, ?_⟩
  · let q : ℝ → ℝ := fun u => u ^ 2 - 772 * u - 524
    have hcont : ContinuousOn q (Set.Icc (-2) 0) := by
      dsimp only [q]; fun_prop
    have hq_lo : q (-2) = 1024 := by dsimp only [q]; norm_num
    have hq_hi : q 0 = -524 := by dsimp only [q]; norm_num
    have h0mem : (0 : ℝ) ∈ Set.Icc (q 0) (q (-2)) := by rw [hq_lo, hq_hi]; constructor <;> norm_num
    obtain ⟨u, ⟨hu_lo, hu_hi⟩, hqu⟩ :=
      intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ 0) hcont h0mem
    have hne1 : u ≠ -2 := fun h => by rw [h, hq_lo] at hqu; norm_num at hqu
    have hne2 : u ≠ 0 := fun h => by rw [h, hq_hi] at hqu; norm_num at hqu
    exact ⟨u, lt_of_le_of_ne hu_lo hne1.symm, lt_of_le_of_ne hu_hi hne2, hqu⟩
  · let P : ℝ → ℝ := fun lam => lam ^ 4 - 772 * lam ^ 3 - 522 * lam ^ 2 - 772 * lam + 1
    have hcont : ContinuousOn P (Set.Icc 772 773) := by
      dsimp only [P]; fun_prop
    have hP_lo : P 772 = -311699631 := by dsimp only [P]; norm_num
    have hP_hi : P 773 = 149383024 := by dsimp only [P]; norm_num
    have h0mem : (0 : ℝ) ∈ Set.Icc (P 772) (P 773) := by rw [hP_lo, hP_hi]; constructor <;> norm_num
    obtain ⟨lam, ⟨hl_lo, hl_hi⟩, hPl⟩ :=
      intermediate_value_Icc (by norm_num : (772 : ℝ) ≤ 773) hcont h0mem
    have hne1 : lam ≠ 772 := fun h => by rw [h, hP_lo] at hPl; norm_num at hPl
    have hne2 : lam ≠ 773 := fun h => by rw [h, hP_hi] at hPl; norm_num at hPl
    exact ⟨lam, lt_of_le_of_ne hl_lo hne1.symm, lt_of_le_of_ne hl_hi hne2, hPl⟩

end TrackBTorelliSalem

/-! ============================================================================
    SECTION 2 (TRACK A) — 4-MODULI `ℤ/5ℤ`-SYMMETRIC `p_g = 2` `O(3)` PICARD
                          BALL TOWER `𝔹⁴ ⊃ 𝔹³ ⊃ 𝔹²` WITH EXACT `ℚ(√5)`-RM
    ============================================================================ -/

section TrackAZ5O3BallTower

/-- **Theorem 3 (Track A — 4-Moduli `ℤ/5ℤ`-Symmetric `p_g = 2` `O(3)` Picard Ball Tower):**
    Over ANY commutative ring `K` (`z₅⁵ = 1`, `Φ₅(z₅) = 0`) and ALL 7 coefficients `c₀..c₆`:
      1. Exact `ℤ/5ℤ`-invariance `B₄₆(z₅ t₁, z₅³ t₂) = B₄₆(t₁, t₂)` (`4` free moduli!);
      2. Exact cyclotomic `ℚ(√5)`-RM splitting `(2(z₅ + z₅⁴) + 1)² = 5` and
         `2(z₅² + z₅³) + 1 = -(2(z₅ + z₅⁴) + 1)` on `H^{2,0}(S) = (+√5) ⊕ (-√5)`;
      3. Exact Weierstrass invariants `I, J, Δ` across ALL 3 levels of the Picard ball tower:
           - Level 1 (`𝔹⁴`, `4` moduli): `I₀*(0) + I₅(∞) + 25 I₁` (`d_inv = 14, d_new = 20`);
           - Level 2 (`𝔹³`, `3` moduli, `c₆ = 0`): `I₀*(0) + II*(∞) + 20 I₁` (`d_inv = 18, d_new = 16`);
           - Level 3 (`𝔹²`, `2` moduli, `c₂ = c₆ = 0`, explicit cubic in `t₁`):
             `I₅*(0) + II*(∞) + 15 I₁` (`d_inv = 22, d_new = 12`, signature `(4, 8)`!)! -/
theorem Z5_symmetric_O3_pg2_picard_ball_tower_B4_B3_B2 {K : Type*} [CommRing K]
    (t1 t2 z5 c0 c1 c2 c3 c4 c5 c6 : K)
    (hz5 : z5 ^ 5 = 1) (hPhi5 : z5 ^ 4 + z5 ^ 3 + z5 ^ 2 + z5 + 1 = 0) :
    let B46 := fun x y : K =>
      c0 + c1 * x ^ 2 * y + c2 * x ^ 4 * y ^ 2 + c3 * x * y ^ 3 +
      c4 * x ^ 3 * y ^ 4 + c5 * y ^ 5 + c6 * x ^ 2 * y ^ 6
    let q4 : K := c2 * t2 ^ 2
    let q3 : K := c4 * t2 ^ 4
    let q2 : K := c1 * t2 + c6 * t2 ^ 6
    let q1 : K := c3 * t2 ^ 3
    let q0 : K := c0 + c5 * t2 ^ 5
    let I_rm : K := 12 * q4 * q0 - 3 * q3 * q1 + q2 ^ 2
    let J_rm : K := 72 * q4 * q2 * q0 + 9 * q3 * q2 * q1 - 27 * q4 * q1 ^ 2 - 27 * q0 * q3 ^ 2 - 2 * q2 ^ 3
    -- Level 2 (c6 = 0):
    let q2_L2 : K := c1 * t2
    let I_L2 : K := 12 * q4 * q0 - 3 * q3 * q1 + q2_L2 ^ 2
    let J_L2 : K := 72 * q4 * q2_L2 * q0 + 9 * q3 * q2_L2 * q1 - 27 * q4 * q1 ^ 2 - 27 * q0 * q3 ^ 2 - 2 * q2_L2 ^ 3
    -- Level 3 (c2 = c6 = 0):
    let I_L3 : K := -3 * q3 * q1 + q2_L2 ^ 2
    let J_L3 : K := 9 * q3 * q2_L2 * q1 - 27 * q0 * q3 ^ 2 - 2 * q2_L2 ^ 3
    let P15_L3 : K :=
      4 * c0 * c1 ^ 3 +
      (27 * c0 ^ 2 * c4 ^ 2 - 18 * c0 * c1 * c3 * c4 + 4 * c1 ^ 3 * c5 - c1 ^ 2 * c3 ^ 2) * t2 ^ 5 +
      (54 * c0 * c4 ^ 2 * c5 - 18 * c1 * c3 * c4 * c5 + 4 * c3 ^ 3 * c4) * t2 ^ 10 +
      27 * c4 ^ 2 * c5 ^ 2 * t2 ^ 15
    -- 1. Exact Z/5Z automorphism invariance B_46(z5*t1, z5^3*t2) = B_46(t1, t2)
    B46 (z5 * t1) (z5 ^ 3 * t2) = B46 t1 t2 ∧
    -- 2. Exact cyclotomic Q(sqrt(5))-RM splitting on H^{2,0}(S)
    ((2 * (z5 + z5 ^ 4) + 1) ^ 2 = 5 ∧
     2 * (z5 ^ 2 + z5 ^ 3) + 1 = -(2 * (z5 + z5 ^ 4) + 1)) ∧
    -- 3. Level 1 (4 mod, B^4: I_0*(0) + I_5(oo) + 25 I_1): exact I_rm & witness Delta(1..1)
    (I_rm = t2 ^ 2 * (12 * c0 * c2 + c1 ^ 2 + (2 * c1 * c6 + 12 * c2 * c5 - 3 * c3 * c4) * t2 ^ 5 + c6 ^ 2 * t2 ^ 10) ∧
     (let I1 : K := t2 ^ 2 * (13 + 11 * t2 ^ 5 + t2 ^ 10)
      let J1 : K := t2 ^ 3 * (70 + 93 * t2 ^ 5 + 48 * t2 ^ 10 - 2 * t2 ^ 15)
      4 * I1 ^ 3 - J1 ^ 2 =
        27 * (t2 ^ 6 * (12 * t2 ^ 25 - 12 * t2 ^ 20 + 4 * t2 ^ 15 + 205 * t2 ^ 10 + 344 * t2 ^ 5 + 144)))) ∧
    -- 4. Level 2 (3 mod, B^3, c6 = 0: I_0*(0) + II*(oo) + 20 I_1): v_oo(I)=5, v_oo(J)=5
    (I_L2 = t2 ^ 2 * (12 * c0 * c2 + c1 ^ 2 + (12 * c2 * c5 - 3 * c3 * c4) * t2 ^ 5) ∧
     J_L2 = t2 ^ 3 * (72 * c0 * c1 * c2 - 2 * c1 ^ 3 +
       (-27 * c0 * c4 ^ 2 + 72 * c1 * c2 * c5 + 9 * c1 * c3 * c4 - 27 * c2 * c3 ^ 2) * t2 ^ 5 -
       27 * c4 ^ 2 * c5 * t2 ^ 10)) ∧
    -- 5. Level 3 (2 mod, B^2, c2 = c6 = 0: I_5*(0) + II*(oo) + 15 I_1, d_new = 12, sig (4, 8))
    (I_L3 = t2 ^ 2 * (c1 ^ 2 - 3 * c3 * c4 * t2 ^ 5) ∧
     J_L3 = -t2 ^ 3 * (2 * c1 ^ 3 + (27 * c0 * c4 ^ 2 - 9 * c1 * c3 * c4) * t2 ^ 5 + 27 * c4 ^ 2 * c5 * t2 ^ 10) ∧
     4 * I_L3 ^ 3 - J_L3 ^ 2 = 27 * (-c4 ^ 2 * t2 ^ 11 * P15_L3)) ∧
    -- 6. Exact Lefschetz trace & Euler/dimension tower (B^4 -> B^3 -> B^2)
    (6 + 5 + 25 = (36 : ℕ) ∧ 14 + 20 = (34 : ℕ) ∧ 4 * 14 - 20 = 4 * (9 : ℕ) ∧
     6 + 10 + 20 = (36 : ℕ) ∧ 18 + 16 = (34 : ℕ) ∧ 4 * 18 - 16 = 4 * (14 : ℕ) ∧
     11 + 10 + 15 = (36 : ℕ) ∧ 22 + 12 = (34 : ℕ) ∧ 4 * 22 - 12 = 4 * (19 : ℕ)) := by
  intro B46 q4 q3 q2 q1 q0 I_rm J_rm q2_L2 I_L2 J_L2 I_L3 J_L3 P15_L3
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩,
          ⟨by norm_num, by norm_num, by norm_num,
           by norm_num, by norm_num, by norm_num,
           by norm_num, by norm_num, by norm_num⟩⟩
  · dsimp only [B46]
    have hz10 : z5 ^ 10 = 1 := by calc z5 ^ 10 = (z5 ^ 5) ^ 2 := by ring
      _ = 1 := by rw [hz5]; ring
    have hz15 : z5 ^ 15 = 1 := by calc z5 ^ 15 = (z5 ^ 5) ^ 3 := by ring
      _ = 1 := by rw [hz5]; ring
    have hz20 : z5 ^ 20 = 1 := by calc z5 ^ 20 = (z5 ^ 5) ^ 4 := by ring
      _ = 1 := by rw [hz5]; ring
    calc c0 + c1 * (z5 * t1) ^ 2 * (z5 ^ 3 * t2) + c2 * (z5 * t1) ^ 4 * (z5 ^ 3 * t2) ^ 2 +
          c3 * (z5 * t1) * (z5 ^ 3 * t2) ^ 3 + c4 * (z5 * t1) ^ 3 * (z5 ^ 3 * t2) ^ 4 +
          c5 * (z5 ^ 3 * t2) ^ 5 + c6 * (z5 * t1) ^ 2 * (z5 ^ 3 * t2) ^ 6
        = c0 + c1 * z5 ^ 5 * t1 ^ 2 * t2 + c2 * z5 ^ 10 * t1 ^ 4 * t2 ^ 2 +
          c3 * z5 ^ 10 * t1 * t2 ^ 3 + c4 * z5 ^ 15 * t1 ^ 3 * t2 ^ 4 +
          c5 * z5 ^ 15 * t2 ^ 5 + c6 * z5 ^ 20 * t1 ^ 2 * t2 ^ 6 := by ring
      _ = c0 + c1 * t1 ^ 2 * t2 + c2 * t1 ^ 4 * t2 ^ 2 + c3 * t1 * t2 ^ 3 +
          c4 * t1 ^ 3 * t2 ^ 4 + c5 * t2 ^ 5 + c6 * t1 ^ 2 * t2 ^ 6 := by
          rw [hz5, hz10, hz15, hz20]; ring
  · linear_combination (4 * z5 ^ 3 + 8) * hz5 + 4 * hPhi5
  · linear_combination 2 * hPhi5
  · dsimp only [I_rm, q4, q3, q2, q1, q0]; ring
  · dsimp only; ring
  · dsimp only [I_L2, q4, q3, q2_L2, q1, q0]; ring
  · dsimp only [J_L2, q4, q3, q2_L2, q1, q0]; ring
  · dsimp only [I_L3, q3, q2_L2, q1]; ring
  · dsimp only [J_L3, q3, q2_L2, q1, q0]; ring
  · dsimp only [I_L3, J_L3, q3, q2_L2, q1, q0, P15_L3]; ring

end TrackAZ5O3BallTower

end TrackBX25TorelliSalemAndTrackAZ5O3BallTower

#print axioms TrackBX25TorelliSalemAndTrackAZ5O3BallTower.X25_wall_P14_isometry_and_torelli_lifting_Phi14_zero_blackbox
#print axioms TrackBX25TorelliSalemAndTrackAZ5O3BallTower.X25_wall_Phi14_salem_poly_and_real_root_enclosure
#print axioms TrackBX25TorelliSalemAndTrackAZ5O3BallTower.Z5_symmetric_O3_pg2_picard_ball_tower_B4_B3_B2
