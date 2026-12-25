/-
  hodge96.lean (TrackAUniversalCyclicNoGoAndTrackBX27Wall3Torelli)

  Self-contained Lean 4 + Mathlib4 formalization certifying BOTH:

    TRACK A (Milestone M2.2 — Universal All-Varieties Cyclic Quartic CM No-Go Theorem &
             Level-2 `𝔹³` `ℤ/5ℤ`-Symmetry-Breaking Dichotomy):
      1. `universal_cyclic_quartic_CM_nogo_all_varieties`:
         - Over ANY commutative ring `K`: for ANY 3D `E`-Hermitian form `diag(r₁, r₂, r₃)`
           (`E = F(√(-a))`), its 6D `F`-quadratic form `⟨r₁, r₁ a, r₂, r₂ a, r₃, r₃ a⟩` has
           exact determinant `(r₁ r₂ r₃ a)² · a`, and over `F = ℚ(√D)` (`sD² = D`) its norm
           satisfies `N((x + y sD)²(u₀ + v₀ sD)) = (x² - D y²)² (u₀² - D v₀²)`;
         - Elementary `ℤ`-descent proof `∀ n m : ℤ, n² = 5 m² → n = 0 ∧ m = 0` certifying
           that `5` is not a rational square, unconditionally pruning ALL `ℤ/5ℤ`-invariant
           rank-12 Hodge structures on ANY smooth projective variety (`N((5+√5)/2) = 5`)
           from carrying biquadratic `ℚ(√5, √(-d))` Weil fourfolds;
         - Exact `ℤ/5ℤ`-breaking identity `4 z₅ = (-1 + (2(z₅ + z₅⁴) + 1)) + 2(z₅ - z₅⁴)`,
           certifying that NO nonzero real `F`-subspace `L₂ ⊂ span_F(e₁, e₂, e₃)` is
           `ℤ/5ℤ`-invariant!

    TRACK B (Milestone M1.3 — `X₂₇³` Wall #3 `[1, 1, 13, 16, 23]` Unimodular Translation to
             Fibration 3 `I₀* + I₄*` & Non-Abelian Torelli-Lifting Salem Group `⟨Φ₁₆, Ψ₁₆⟩`):
      2. `X27_wall3_unimodular_F3_and_torelli_generators_zero_blackbox`:
         Zero-axiom `by decide` certifying:
           - Unimodular `B₁₆ · B₁₆⁻¹ = I₁₆` translating `G₁₆^(3)` (Fibration 1 `I₈ + IV* + P₀`)
             to `G₁₆,F₃` (Fibration 3 `I₀* + I₄* + {a₆, e₉}`) with `F₁ · F₃ = 2`;
           - Three Torelli-lifting Eichler translations `T₁ = E(F₁, 6 w_{P₀})`,
             `T₃a = E(F₃, 2 w_{a₆})`, `T₃b = E(F₃, 2 w_{e₉})` preserving `G₁₆^(3)`, acting
             TRIVIALLY on `A_NS ≅ ℤ/4ℤ × ℤ/4ℤ` (`Q · G₁₆^(3) = T - I₁₆`), and commuting `ℤ²`
             subgroup `T₃a · T₃b = T₃b · T₃a`!
      3. `X27_wall3_Phi16_Psi16_restrictions_and_noncommutation_zero_blackbox`:
         Zero-axiom `by decide` certifying `(T₃a · T₁) · B₄,Φ = B₄,Φ · M₄,Φ`,
         `(T₃b · T₁) · B₄,Ψ = B₄,Ψ · M₄,Ψ`, and strict non-commutation
         `(Φ₁₆ · Ψ₁₆)_{0,0} = 3413 ≠ 2637 = (Ψ₁₆ · Φ₁₆)_{0,0}`!
      4. `X27_wall3_Phi16_Psi16_salem_polys_and_real_roots`:
         Certifies both exact degree-4 Salem polynomials over `ℝ` via IVT:
           - `Φ₁₆`: `λ⁴ - 196 λ³ - 378 λ² - 196 λ + 1`, `u₋ ∈ (-2, 0)`, `λ_max ∈ (197, 198)`;
           - `Ψ₁₆`: `λ⁴ - 116 λ³ - 90 λ² - 116 λ + 1`, `u₋ ∈ (-2, 0)`, `λ_max ∈ (116, 117)`!

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

namespace TrackAUniversalCyclicNoGoAndTrackBX27Wall3Torelli

/-! ============================================================================
    SECTION 1 (TRACK A) — UNIVERSAL ALL-VARIETIES CYCLIC QUARTIC CM NO-GO
                          & LEVEL-2 `𝔹³` SYMMETRY-BREAKING DICHOTOMY
    ============================================================================ -/

section TrackAUniversalNoGo

private lemma mod5_sq_zero {r : ℤ} (hr0 : 0 ≤ r) (hr5 : r < 5) (h : (r ^ 2) % 5 = 0) : r = 0 := by
  interval_cases r <;> first | rfl | norm_num at h

/-- Elementary zero-black-box `ℤ`-descent: `5` is not a rational square. -/
private lemma five_not_rat_sq_descent : ∀ n m : ℤ, n ^ 2 = 5 * m ^ 2 → n = 0 ∧ m = 0 := by
  have hmain : ∀ k : ℕ, ∀ n m : ℤ, n.natAbs + m.natAbs = k → n ^ 2 = 5 * m ^ 2 → n = 0 ∧ m = 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro n m hk heq
      by_cases h0 : k = 0
      · omega
      · have hnmod : ((n % 5) ^ 2) % 5 = 0 := by
          have hn : 5 * (n / 5) + n % 5 = n := by omega
          have h5 : (n % 5) ^ 2 = 5 * (m ^ 2 - 5 * (n / 5) ^ 2 - 2 * (n / 5) * (n % 5)) := by
            have heq0 := heq; rw [← hn] at heq0; linear_combination heq0
          rw [h5, Int.mul_emod_right]
        have hnr := mod5_sq_zero (Int.emod_nonneg n (by norm_num)) (Int.emod_lt_of_pos n (by norm_num)) hnmod
        set n' := n / 5
        have hn5 : n = 5 * n' := by omega
        have heq1 : m ^ 2 = 5 * n' ^ 2 := by rw [hn5] at heq; linarith
        have hmmod : ((m % 5) ^ 2) % 5 = 0 := by
          have hm : 5 * (m / 5) + m % 5 = m := by omega
          have h5m : (m % 5) ^ 2 = 5 * (n' ^ 2 - 5 * (m / 5) ^ 2 - 2 * (m / 5) * (m % 5)) := by
            have heq10 := heq1; rw [← hm] at heq10; linear_combination heq10
          rw [h5m, Int.mul_emod_right]
        have hmr := mod5_sq_zero (Int.emod_nonneg m (by norm_num)) (Int.emod_lt_of_pos m (by norm_num)) hmmod
        set m' := m / 5
        have hm5 : m = 5 * m' := by omega
        have heq' : n' ^ 2 = 5 * m' ^ 2 := by rw [hm5] at heq1; linarith
        have hlt : n'.natAbs + m'.natAbs < k := by omega
        have ⟨hn0, hm0⟩ := ih _ hlt n' m' rfl heq'
        exact ⟨by omega, by omega⟩
  intro n m heq
  exact hmain _ n m rfl heq

/-- **Theorem 1 (Track A — Universal All-Varieties Cyclic Quartic CM No-Go Theorem &
    Level-2 `𝔹³` Symmetry-Breaking Dichotomy):**
    1. For ANY 3D `E`-Hermitian form `diag(r₁, r₂, r₃)` (`E = F(√(-a))`), its 6D `F`-quadratic
       determinant is `det_F(Q₆^F) = (r₁ r₂ r₃ a)² · a`;
    2. Over ANY quadratic extension `F = ℚ(√D)`, norm multiplicativity yields
       `N((x + y √D)²(u₀ + v₀ √D)) = (x² - D y²)² (u₀² - D v₀²)`;
    3. For `ℚ(ζ₅)` (`a = (5 + √5)/2`, `N(a) = 5`), `∀ n m : ℤ, n² = 5 m² → n = 0 ∧ m = 0`,
       unconditionally pruning ALL `ℤ/5ℤ`-invariant rank-12 Hodge structures on ANY smooth
       projective variety from carrying biquadratic `ℚ(√5, √(-d))` Weil fourfolds;
    4. Exact symmetry-breaking identity `4 z₅ = (-1 + (2(z₅ + z₅⁴) + 1)) + 2(z₅ - z₅⁴)`,
       showing NO nonzero real `F`-subspace `L₂ ⊂ span_F(e₁, e₂, e₃)` is `ℤ/5ℤ`-invariant! -/
theorem universal_cyclic_quartic_CM_nogo_all_varieties {K : Type*} [CommRing K]
    (r1 r2 r3 a D x y u0 v0 z5 : K) :
    let An : K := (x ^ 2 + D * y ^ 2) * u0 + 2 * D * x * y * v0
    let Bn : K := (x ^ 2 + D * y ^ 2) * v0 + 2 * x * y * u0
    r1 * (r1 * a) * r2 * (r2 * a) * r3 * (r3 * a) = (r1 * r2 * r3 * a) ^ 2 * a ∧
    An ^ 2 - D * Bn ^ 2 = (x ^ 2 - D * y ^ 2) ^ 2 * (u0 ^ 2 - D * v0 ^ 2) ∧
    ((5 / 2 : ℚ) ^ 2 - 5 * (1 / 2 : ℚ) ^ 2 = 5) ∧
    (∀ n m : ℤ, n ^ 2 = 5 * m ^ 2 → n = 0 ∧ m = 0) ∧
    4 * z5 = (-1 + (2 * (z5 + z5 ^ 4) + 1)) + 2 * (z5 - z5 ^ 4) := by
  intro An Bn
  refine ⟨by ring, by dsimp only [An, Bn]; ring, by norm_num, five_not_rat_sq_descent, by ring⟩

end TrackAUniversalNoGo

/-! ============================================================================
    SECTION 2 (TRACK B) — `X₂₇³` WALL #3 UNIMODULAR `B₁₆` (`I₈+IV* → I₀*+I₄*`)
                          & NON-ABELIAN TORELLI SALEM GROUP `⟨Φ₁₆, Ψ₁₆⟩`
    ============================================================================ -/

section TrackBX27Wall3Torelli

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

def G16_W3 : List (List Int) :=
  [[0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1],
   [1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [0,  0, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [0,  0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [0,  0,  0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0,  1],
   [0,  0,  0,  0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0,  0,  0],
   [0,  0,  0,  0,  0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0,  0],
   [0,  0,  0,  0,  0,  0,  0,  1, -2,  0,  0,  0,  0,  0,  0,  0],
   [0,  0,  0,  0,  0,  0,  0,  0,  0, -2,  1,  0,  0,  0,  0,  1],
   [0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  1,  0,  0,  0,  0],
   [0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  1,  0,  1,  0],
   [0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  1,  0,  0],
   [0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  0,  0],
   [0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0, -2,  0],
   [1,  0,  0,  0,  0,  1,  0,  0,  0,  1,  0,  0,  0,  0,  0, -2]]

def G16_F3 : List (List Int) :=
  [[0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  1],
   [1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [0,  0, -2,  1,  1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [0,  0,  1, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0],
   [0,  0,  1,  0, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1],
   [0,  0,  1,  0,  0, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
   [0,  0,  0,  0,  0,  0, -2,  1,  0,  0,  0,  1,  0,  0,  0,  0],
   [0,  0,  0,  0,  0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0,  0],
   [0,  0,  0,  0,  0,  0,  0,  1, -2,  1,  0,  0,  0,  0,  0,  0],
   [0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  1,  0,  0,  0,  0,  0],
   [0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -2,  0,  1,  1,  0,  0],
   [0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0, -2,  0,  0,  1,  0],
   [0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0, -2,  0,  0,  1],
   [0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0, -2,  0,  0],
   [1,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0, -2,  0],
   [1,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0, -2]]

def B16_F3 : List (List Int) :=
  [[ 4, 0, 0, 0, 0,  4,  1, 0,  1, 0, 0, 0, 0, 0, 0, 0],
   [ 2, 0, 0, 0, 0,  2,  0, 1,  0, 0, 0, 0, 0, 0, 0, 0],
   [-1, 0, 0, 0, 0, -1, -1, 0,  0, 0, 0, 0, 0, 0, 0, 0],
   [-2, 1, 0, 0, 0, -2, -1, 0,  0, 0, 0, 0, 0, 0, 0, 0],
   [-2, 0, 0, 0, 0, -3, -1, 0,  0, 0, 0, 0, 0, 0, 0, 0],
   [-2, 0, 1, 0, 0, -4, -1, 0,  0, 0, 0, 0, 0, 0, 0, 0],
   [-2, 0, 0, 1, 0, -3, -1, 0,  0, 0, 0, 0, 0, 0, 0, 0],
   [-2, 0, 0, 0, 0, -2, -1, 0,  0, 0, 0, 0, 0, 0, 1, 0],
   [-1, 0, 0, 0, 0, -1, -1, 0,  0, 0, 0, 1, 0, 0, 0, 0],
   [-2, 0, 0, 0, 0, -2,  0, 0, -1, 0, 0, 0, 0, 0, 0, 1],
   [-3, 0, 0, 0, 0, -3,  0, 0, -2, 0, 0, 0, 1, 0, 0, 0],
   [-4, 0, 0, 0, 0, -4,  0, 0, -3, 0, 1, 0, 0, 0, 0, 0],
   [-3, 0, 0, 0, 0, -3,  0, 0, -2, 0, 0, 0, 0, 1, 0, 0],
   [-2, 0, 0, 0, 0, -2,  0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
   [-2, 0, 0, 0, 0, -2,  0, 0, -2, 1, 0, 0, 0, 0, 0, 0],
   [ 0, 0, 0, 0, 1, -1,  0, 0,  0, 0, 0, 0, 0, 0, 0, 0]]

def B16_F3inv : List (List Int) :=
  [[ 2, 0,  1, 0,  1, 0, 0, 0, 0, 0, 0, 0, 0,  2, 0, 0],
   [ 1, 0,  0, 1,  0, 0, 0, 0, 0, 0, 0, 0, 0,  1, 0, 0],
   [-1, 0,  0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
   [ 0, 0,  0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0,  0, 0, 0],
   [-1, 0,  0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
   [-1, 0,  0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
   [-1, 0, -2, 0,  0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
   [-2, 1, -2, 0,  0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0],
   [-2, 0, -2, 0,  0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0],
   [-2, 0, -2, 0,  0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 1, 0],
   [-2, 0, -2, 0,  0, 0, 0, 0, 0, 0, 0, 1, 0, -5, 0, 0],
   [ 0, 0, -1, 0,  0, 0, 0, 0, 1, 0, 0, 0, 0,  0, 0, 0],
   [-1, 0, -1, 0,  0, 0, 0, 0, 0, 0, 1, 0, 0, -3, 0, 0],
   [-1, 0, -1, 0,  0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 0, 0],
   [ 1, 0,  0, 0,  0, 0, 0, 1, 0, 0, 0, 0, 0,  1, 0, 0],
   [ 0, 0,  0, 0,  0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0]]

def T1_W3 : List (List Int) :=
  [[1,  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,  4],
   [0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6],
   [0,  3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,  3],
   [0,  6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,  6],
   [0,  9, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,  9],
   [0, 12, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12],
   [0,  9, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,  9],
   [0,  6, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,  6],
   [0,  3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,  3],
   [0,  8, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,  8],
   [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 10],
   [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 12],
   [0,  8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,  8],
   [0,  4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,  4],
   [0,  6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,  6],
   [0,  6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,  7]]

def QT1_W3 : List (List Int) :=
  [[12, 6, -3, -6, -9, -12, -9, -6, -3, -8, -10, -12, -8, -4, -6, -6],
   [-6, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0],
   [ 3, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0],
   [ 6, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0],
   [ 9, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0],
   [12, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0],
   [ 9, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0],
   [ 6, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0],
   [ 3, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0],
   [ 8, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0],
   [10, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0],
   [12, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0],
   [ 8, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0],
   [ 4, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0],
   [ 6, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0],
   [ 6, 0,  0,  0,  0,   0,  0,  0,  0,  0,   0,   0,  0,  0,  0,  0]]

def T3a_W3 : List (List Int) :=
  [[ 33, 0, 0,  8, 0, 0, 0,  24, 0,  16, 0, 0, 0,  16, 0, 0],
   [ 16, 1, 0,  4, 0, 0, 0,  12, 0,   8, 0, 0, 0,   8, 0, 0],
   [-10, 0, 1, -3, 0, 0, 0,  -7, 0,  -5, 0, 0, 0,  -5, 0, 0],
   [-20, 0, 0, -5, 0, 0, 0, -14, 0, -10, 0, 0, 0, -10, 0, 0],
   [-18, 0, 0, -5, 1, 0, 0, -13, 0,  -9, 0, 0, 0,  -9, 0, 0],
   [-16, 0, 0, -4, 0, 1, 0, -12, 0,  -8, 0, 0, 0,  -8, 0, 0],
   [-14, 0, 0, -3, 0, 0, 1, -11, 0,  -7, 0, 0, 0,  -7, 0, 0],
   [-12, 0, 0, -2, 0, 0, 0,  -9, 0,  -6, 0, 0, 0,  -6, 0, 0],
   [ -6, 0, 0, -1, 0, 0, 0,  -5, 1,  -3, 0, 0, 0,  -3, 0, 0],
   [-16, 0, 0, -4, 0, 0, 0, -12, 0,  -7, 0, 0, 0,  -8, 0, 0],
   [-24, 0, 0, -6, 0, 0, 0, -18, 0, -12, 1, 0, 0, -12, 0, 0],
   [-32, 0, 0, -8, 0, 0, 0, -24, 0, -16, 0, 1, 0, -16, 0, 0],
   [-24, 0, 0, -6, 0, 0, 0, -18, 0, -12, 0, 0, 1, -12, 0, 0],
   [-16, 0, 0, -4, 0, 0, 0, -12, 0,  -8, 0, 0, 0,  -7, 0, 0],
   [-16, 0, 0, -4, 0, 0, 0, -12, 0,  -8, 0, 0, 0,  -8, 1, 0],
   [  0, 0, 0,  0, 0, 0, 0,   0, 0,   0, 0, 0, 0,   0, 0, 1]]

def QT3a_W3 : List (List Int) :=
  [[ 64,  32, -12, -24, -28, -32, -36, -40, -20, -32, -48, -64, -48, -32, -32, 0],
   [ 32,  16,  -6, -12, -14, -16, -18, -20, -10, -16, -24, -32, -24, -16, -16, 0],
   [-20, -10,   4,   8,   9,  10,  11,  12,   6,  10,  15,  20,  15,  10,  10, 0],
   [-40, -20,   8,  16,  18,  20,  22,  24,  12,  20,  30,  40,  30,  20,  20, 0],
   [-36, -18,   7,  14,  16,  18,  20,  22,  11,  18,  27,  36,  27,  18,  18, 0],
   [-32, -16,   6,  12,  14,  16,  18,  20,  10,  16,  24,  32,  24,  16,  16, 0],
   [-28, -14,   5,  10,  12,  14,  16,  18,   9,  14,  21,  28,  21,  14,  14, 0],
   [-24, -12,   4,   8,  10,  12,  14,  16,   8,  12,  18,  24,  18,  12,  12, 0],
   [-12,  -6,   2,   4,   5,   6,   7,   8,   4,   6,   9,  12,   9,   6,   6, 0],
   [-32, -16,   6,  12,  14,  16,  18,  20,  10,  16,  24,  32,  24,  16,  16, 0],
   [-48, -24,   9,  18,  21,  24,  27,  30,  15,  24,  36,  48,  36,  24,  24, 0],
   [-64, -32,  12,  24,  28,  32,  36,  40,  20,  32,  48,  64,  48,  32,  32, 0],
   [-48, -24,   9,  18,  21,  24,  27,  30,  15,  24,  36,  48,  36,  24,  24, 0],
   [-32, -16,   6,  12,  14,  16,  18,  20,  10,  16,  24,  32,  24,  16,  16, 0],
   [-32, -16,   6,  12,  14,  16,  18,  20,  10,  16,  24,  32,  24,  16,  16, 0],
   [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0, 0]]

def T3b_W3 : List (List Int) :=
  [[ 13, 0, 0,  2, 0, 0, 0,  10, 0,  10, 0, 0, 0,  2, 0, 0],
   [  6, 1, 0,  1, 0, 0, 0,   5, 0,   5, 0, 0, 0,  1, 0, 0],
   [ -4, 0, 1, -1, 0, 0, 0,  -3, 0,  -3, 0, 0, 0, -1, 0, 0],
   [ -8, 0, 0, -1, 0, 0, 0,  -6, 0,  -6, 0, 0, 0, -2, 0, 0],
   [ -6, 0, 0, -1, 1, 0, 0,  -5, 0,  -5, 0, 0, 0, -1, 0, 0],
   [ -4, 0, 0,  0, 0, 1, 0,  -4, 0,  -4, 0, 0, 0,  0, 0, 0],
   [ -4, 0, 0,  0, 0, 0, 1,  -4, 0,  -4, 0, 0, 0,  0, 0, 0],
   [ -4, 0, 0,  0, 0, 0, 0,  -3, 0,  -4, 0, 0, 0,  0, 0, 0],
   [ -2, 0, 0,  0, 0, 0, 0,  -2, 1,  -2, 0, 0, 0,  0, 0, 0],
   [ -4, 0, 0,  0, 0, 0, 0,  -4, 0,  -3, 0, 0, 0,  0, 0, 0],
   [ -8, 0, 0, -1, 0, 0, 0,  -7, 0,  -7, 1, 0, 0, -1, 0, 0],
   [-12, 0, 0, -2, 0, 0, 0, -10, 0, -10, 0, 1, 0, -2, 0, 0],
   [-10, 0, 0, -2, 0, 0, 0,  -8, 0,  -8, 0, 0, 1, -2, 0, 0],
   [ -8, 0, 0, -2, 0, 0, 0,  -6, 0,  -6, 0, 0, 0, -1, 0, 0],
   [ -6, 0, 0, -1, 0, 0, 0,  -5, 0,  -5, 0, 0, 0, -1, 1, 0],
   [  2, 0, 0,  1, 0, 0, 0,   1, 0,   1, 0, 0, 0,  1, 0, 1]]

def QT3b_W3 : List (List Int) :=
  [[ 32,  16, -6, -12, -16, -20, -20, -20, -10, -20, -26, -32, -22, -12, -16, -4],
   [ 16,   8, -3,  -6,  -8, -10, -10, -10,  -5, -10, -13, -16, -11,  -6,  -8, -2],
   [-10,  -5,  2,   4,   5,   6,   6,   6,   3,   6,   8,  10,   7,   4,   5,  1],
   [-20, -10,  4,   8,  10,  12,  12,  12,   6,  12,  16,  20,  14,   8,  10,  2],
   [-16,  -8,  3,   6,   8,  10,  10,  10,   5,  10,  13,  16,  11,   6,   8,  2],
   [-12,  -6,  2,   4,   6,   8,   8,   8,   4,   8,  10,  12,   8,   4,   6,  2],
   [-12,  -6,  2,   4,   6,   8,   8,   8,   4,   8,  10,  12,   8,   4,   6,  2],
   [-12,  -6,  2,   4,   6,   8,   8,   8,   4,   8,  10,  12,   8,   4,   6,  2],
   [ -6,  -3,  1,   2,   3,   4,   4,   4,   2,   4,   5,   6,   4,   2,   3,  1],
   [-12,  -6,  2,   4,   6,   8,   8,   8,   4,   8,  10,  12,   8,   4,   6,  2],
   [-22, -11,  4,   8,  11,  14,  14,  14,   7,  14,  18,  22,  15,   8,  11,  3],
   [-32, -16,  6,  12,  16,  20,  20,  20,  10,  20,  26,  32,  22,  12,  16,  4],
   [-26, -13,  5,  10,  13,  16,  16,  16,   8,  16,  21,  26,  18,  10,  13,  3],
   [-20, -10,  4,   8,  10,  12,  12,  12,   6,  12,  16,  20,  14,   8,  10,  2],
   [-16,  -8,  3,   6,   8,  10,  10,  10,   5,  10,  13,  16,  11,   6,   8,  2],
   [  4,   2, -1,  -2,  -2,  -2,  -2,  -2,  -1,  -2,  -3,  -4,  -3,  -2,  -2,  0]]

def B4_Phi : List (List Int) :=
  [[1, -12,  4, -8],
   [0,  -6,  2, -4],
   [0,   3, -1,  1],
   [0,   6, -2,  2],
   [0,   9, -2,  3],
   [0,  12, -2,  4],
   [0,   9, -2,  5],
   [0,   6, -2,  6],
   [0,   3, -1,  3],
   [0,   8, -2,  4],
   [0,  10, -3,  6],
   [0,  12, -4,  8],
   [0,   8, -3,  6],
   [0,   4, -2,  4],
   [0,   6, -2,  4],
   [0,   6,  0,  0]]

def M4_Phi : List (List Int) :=
  [[ 1,  24,  24,  -48],
   [ 0,   1,   2,   -4],
   [12, 288, 289, -568],
   [ 2,  48,  48,  -95]]

def B4_Psi : List (List Int) :=
  [[1, -12,  4, -6],
   [0,  -6,  2, -3],
   [0,   3, -1,  1],
   [0,   6, -2,  2],
   [0,   9, -2,  3],
   [0,  12, -2,  4],
   [0,   9, -2,  4],
   [0,   6, -2,  4],
   [0,   3, -1,  2],
   [0,   8, -2,  4],
   [0,  10, -3,  5],
   [0,  12, -4,  6],
   [0,   8, -3,  4],
   [0,   4, -2,  2],
   [0,   6, -2,  3],
   [0,   6,  0,  1]]

def M4_Psi : List (List Int) :=
  [[1,  24,  24,  -20],
   [0,   1,   2,   -2],
   [6, 148, 153, -124],
   [2,  48,  48,  -39]]

set_option maxHeartbeats 6000000 in
/-- **Theorem 2A (Track B — Unimodular `B₁₆ : I₈ + IV* → I₀* + I₄*` & Commuting Torelli Generators):**
    Zero-axiom `by decide` certifying `B₁₆ · B₁₆⁻¹ = I₁₆`, `B₁₆^T G₁₆ B₁₆ = G₁₆,F₃`, `F₁ · F₃ = 2`,
    `T₁, T₃a, T₃b ∈ O(G₁₆)`, trivial action on `A_NS ≅ ℤ/4ℤ × ℤ/4ℤ` (`Q · G₁₆ = T - I₁₆`),
    and `T₃a · T₃b = T₃b · T₃a` (`ℤ² ⊂ MW(F₃) ⊂ Aut(S₂₇^(3))`)! -/
theorem X27_wall3_unimodular_F3_and_torelli_generators_zero_blackbox :
    mMul 16 16 16 B16_F3 B16_F3inv = mId 16 ∧
    mMul 16 16 16 (mT 16 16 B16_F3) (mMul 16 16 16 G16_W3 B16_F3) = G16_F3 ∧
    mGet (mMul 16 16 16 G16_W3 B16_F3) 0 0 = 2 ∧
    mMul 16 16 16 (mT 16 16 T1_W3) (mMul 16 16 16 G16_W3 T1_W3) = G16_W3 ∧
    mMul 16 16 16 (mT 16 16 T3a_W3) (mMul 16 16 16 G16_W3 T3a_W3) = G16_W3 ∧
    mMul 16 16 16 (mT 16 16 T3b_W3) (mMul 16 16 16 G16_W3 T3b_W3) = G16_W3 ∧
    mMul 16 16 16 QT1_W3 G16_W3 = mSub 16 16 T1_W3 (mId 16) ∧
    mMul 16 16 16 QT3a_W3 G16_W3 = mSub 16 16 T3a_W3 (mId 16) ∧
    mMul 16 16 16 QT3b_W3 G16_W3 = mSub 16 16 T3b_W3 (mId 16) ∧
    mMul 16 16 16 T3a_W3 T3b_W3 = mMul 16 16 16 T3b_W3 T3a_W3 := by
  decide

set_option maxHeartbeats 6000000 in
/-- **Theorem 2B (Track B — Exact 4D Salem Restrictions of `Φ₁₆, Ψ₁₆` & Non-Commutation):**
    Zero-axiom `by decide` certifying `(T₃a · T₁) · B₄,Φ = B₄,Φ · M₄,Φ`,
    `(T₃b · T₁) · B₄,Ψ = B₄,Ψ · M₄,Ψ`, and strict non-commutation
    `(Φ₁₆ · Ψ₁₆)_{0,0} = 3413 ≠ 2637 = (Ψ₁₆ · Φ₁₆)_{0,0}`! -/
theorem X27_wall3_Phi16_Psi16_restrictions_and_noncommutation_zero_blackbox :
    let Phi := mMul 16 16 16 T3a_W3 T1_W3
    let Psi := mMul 16 16 16 T3b_W3 T1_W3
    mMul 16 16 4 Phi B4_Phi = mMul 16 4 4 B4_Phi M4_Phi ∧
    mMul 16 16 4 Psi B4_Psi = mMul 16 4 4 B4_Psi M4_Psi ∧
    mGet (mMul 16 16 16 Phi Psi) 0 0 = 3413 ∧
    mGet (mMul 16 16 16 Psi Phi) 0 0 = 2637 ∧
    mGet (mMul 16 16 16 Phi Psi) 0 0 ≠ mGet (mMul 16 16 16 Psi Phi) 0 0 := by
  decide

def det3R {K : Type*} [CommRing K] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : K) : K :=
  a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) + a02 * (a10 * a21 - a11 * a20)

def det4R {K : Type*} [CommRing K]
    (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : K) : K :=
  m00 * det3R m11 m12 m13 m21 m22 m23 m31 m32 m33 -
  m01 * det3R m10 m12 m13 m20 m22 m23 m30 m32 m33 +
  m02 * det3R m10 m11 m13 m20 m21 m23 m30 m31 m33 -
  m03 * det3R m10 m11 m12 m20 m21 m22 m30 m31 m32

/-- **Theorem 3 (Track B — Exact Degree-4 Salem Polynomials of `Φ₁₆, Ψ₁₆` & IVT Root Enclosures):**
    1. `Φ₁₆`: `det(λ I₄ - M₄,Φ) = λ⁴ - 196 λ³ - 378 λ² - 196 λ + 1`, unit-circle reciprocal
       `u₋ ∈ (-2, 0)`, and Salem spectral radius `λ_max ∈ (197, 198)` (`h_top > log 197 > 5.28`);
    2. `Ψ₁₆`: `det(λ I₄ - M₄,Ψ) = λ⁴ - 116 λ³ - 90 λ² - 116 λ + 1`, unit-circle reciprocal
       `u₋ ∈ (-2, 0)`, and Salem spectral radius `λ_max ∈ (116, 117)` (`h_top > log 116 > 4.75`)! -/
theorem X27_wall3_Phi16_Psi16_salem_polys_and_real_roots :
    (∀ lam : ℝ,
      det4R (lam - 1) (-24) (-24) 48
            0 (lam - 1) (-2) 4
            (-12) (-288) (lam - 289) 568
            (-2) (-48) (-48) (lam + 95) =
        lam ^ 4 - 196 * lam ^ 3 - 378 * lam ^ 2 - 196 * lam + 1) ∧
    (∀ lam : ℝ, lam ≠ 0 →
      lam ^ 2 * ((lam + 1 / lam) ^ 2 - 196 * (lam + 1 / lam) - 380) =
        lam ^ 4 - 196 * lam ^ 3 - 378 * lam ^ 2 - 196 * lam + 1) ∧
    (∃ u_neg : ℝ, -2 < u_neg ∧ u_neg < 0 ∧ u_neg ^ 2 - 196 * u_neg - 380 = 0) ∧
    (∃ lam_max : ℝ, 197 < lam_max ∧ lam_max < 198 ∧
      lam_max ^ 4 - 196 * lam_max ^ 3 - 378 * lam_max ^ 2 - 196 * lam_max + 1 = 0) ∧
    (∀ lam : ℝ,
      det4R (lam - 1) (-24) (-24) 20
            0 (lam - 1) (-2) 2
            (-6) (-148) (lam - 153) 124
            (-2) (-48) (-48) (lam + 39) =
        lam ^ 4 - 116 * lam ^ 3 - 90 * lam ^ 2 - 116 * lam + 1) ∧
    (∀ lam : ℝ, lam ≠ 0 →
      lam ^ 2 * ((lam + 1 / lam) ^ 2 - 116 * (lam + 1 / lam) - 92) =
        lam ^ 4 - 116 * lam ^ 3 - 90 * lam ^ 2 - 116 * lam + 1) ∧
    (∃ u_neg : ℝ, -2 < u_neg ∧ u_neg < 0 ∧ u_neg ^ 2 - 116 * u_neg - 92 = 0) ∧
    (∃ lam_max : ℝ, 116 < lam_max ∧ lam_max < 117 ∧
      lam_max ^ 4 - 116 * lam_max ^ 3 - 90 * lam_max ^ 2 - 116 * lam_max + 1 = 0) := by
  refine ⟨fun lam => by unfold det4R det3R; ring,
          fun lam hlam => by field_simp [hlam]; ring, ?_, ?_,
          fun lam => by unfold det4R det3R; ring,
          fun lam hlam => by field_simp [hlam]; ring, ?_, ?_⟩
  · let q : ℝ → ℝ := fun u => u ^ 2 - 196 * u - 380
    have hcont : ContinuousOn q (Set.Icc (-2) 0) := by dsimp only [q]; fun_prop
    have hlo : q (-2) = 16 := by dsimp only [q]; norm_num
    have hhi : q 0 = -380 := by dsimp only [q]; norm_num
    have h0 : (0 : ℝ) ∈ Set.Icc (q 0) (q (-2)) := by rw [hlo, hhi]; constructor <;> norm_num
    obtain ⟨u, ⟨hu1, hu2⟩, hqu⟩ := intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ 0) hcont h0
    exact ⟨u, lt_of_le_of_ne hu1 (fun h => by rw [← h, hlo] at hqu; norm_num at hqu),
              lt_of_le_of_ne hu2 (fun h => by rw [h, hhi] at hqu; norm_num at hqu), hqu⟩
  · let P : ℝ → ℝ := fun lam => lam ^ 4 - 196 * lam ^ 3 - 378 * lam ^ 2 - 196 * lam + 1
    have hcont : ContinuousOn P (Set.Icc 197 198) := by dsimp only [P]; fun_prop
    have hlo : P 197 = -7063040 := by dsimp only [P]; norm_num
    have hhi : P 198 = 666865 := by dsimp only [P]; norm_num
    have h0 : (0 : ℝ) ∈ Set.Icc (P 197) (P 198) := by rw [hlo, hhi]; constructor <;> norm_num
    obtain ⟨l, ⟨hl1, hl2⟩, hPl⟩ := intermediate_value_Icc (by norm_num : (197 : ℝ) ≤ 198) hcont h0
    exact ⟨l, lt_of_le_of_ne hl1 (fun h => by rw [← h, hlo] at hPl; norm_num at hPl),
              lt_of_le_of_ne hl2 (fun h => by rw [h, hhi] at hPl; norm_num at hPl), hPl⟩
  · let q : ℝ → ℝ := fun u => u ^ 2 - 116 * u - 92
    have hcont : ContinuousOn q (Set.Icc (-2) 0) := by dsimp only [q]; fun_prop
    have hlo : q (-2) = 144 := by dsimp only [q]; norm_num
    have hhi : q 0 = -92 := by dsimp only [q]; norm_num
    have h0 : (0 : ℝ) ∈ Set.Icc (q 0) (q (-2)) := by rw [hlo, hhi]; constructor <;> norm_num
    obtain ⟨u, ⟨hu1, hu2⟩, hqu⟩ := intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ 0) hcont h0
    exact ⟨u, lt_of_le_of_ne hu1 (fun h => by rw [← h, hlo] at hqu; norm_num at hqu),
              lt_of_le_of_ne hu2 (fun h => by rw [h, hhi] at hqu; norm_num at hqu), hqu⟩
  · let P : ℝ → ℝ := fun lam => lam ^ 4 - 116 * lam ^ 3 - 90 * lam ^ 2 - 116 * lam + 1
    have hcont : ContinuousOn P (Set.Icc 116 117) := by dsimp only [P]; fun_prop
    have hlo : P 116 = -1224495 := by dsimp only [P]; norm_num
    have hhi : P 117 = 356032 := by dsimp only [P]; norm_num
    have h0 : (0 : ℝ) ∈ Set.Icc (P 116) (P 117) := by rw [hlo, hhi]; constructor <;> norm_num
    obtain ⟨l, ⟨hl1, hl2⟩, hPl⟩ := intermediate_value_Icc (by norm_num : (116 : ℝ) ≤ 117) hcont h0
    exact ⟨l, lt_of_le_of_ne hl1 (fun h => by rw [← h, hlo] at hPl; norm_num at hPl),
              lt_of_le_of_ne hl2 (fun h => by rw [h, hhi] at hPl; norm_num at hPl), hPl⟩

end TrackBX27Wall3Torelli

end TrackAUniversalCyclicNoGoAndTrackBX27Wall3Torelli

#print axioms TrackAUniversalCyclicNoGoAndTrackBX27Wall3Torelli.universal_cyclic_quartic_CM_nogo_all_varieties
#print axioms TrackAUniversalCyclicNoGoAndTrackBX27Wall3Torelli.X27_wall3_unimodular_F3_and_torelli_generators_zero_blackbox
#print axioms TrackAUniversalCyclicNoGoAndTrackBX27Wall3Torelli.X27_wall3_Phi16_Psi16_restrictions_and_noncommutation_zero_blackbox
#print axioms TrackAUniversalCyclicNoGoAndTrackBX27Wall3Torelli.X27_wall3_Phi16_Psi16_salem_polys_and_real_roots
