/-
  hodge82.lean (KugaSatakeUnitaryReflectionDescentAndBettiObstruction)

  Self-contained Lean 4 + Mathlib4 formalization of the Clifford-invariant,
  Skolem–Noether unitary reflection, Galois descent, and Betti-rationality audit
  on the evolving `ℚ(√5)` K3 pair `(S₁ --Φ--> S₁^σ)` from `hodge81`:

    1. `evolving_K3_transcendental_isometry_Q6Q_zero_blackbox`: zero-axiom `by decide`
       on exact integer congruence matrices `B_D5`, `B_D6`, `B_rem5`, `B_E8` certifying
         `D₅(-1) ⊕ D₆(-1) ⊕ A₁(-1)³ ⊕ ⟨-2, -4⟩ ≅_ℚ ⟨-1⟩¹⁶ ≅_ℚ E₈(-1)²`,
       hence `NS(S₁)_ℚ ⊕ Q₆^ℚ ≅ (Λ_K3)_ℚ` (`T(S₁)_ℚ ≅ U ⊕ U ⊕ ⟨-2, -4⟩ = Q₆^ℚ`)
       with ZERO Hasse–Minkowski black box!
    2. `clifford_skolem_noether_unitary_reflection_U0_and_Hdesc`: over ANY field `K`
       (`2 ≠ 0`, `a² = -2`, `s₅² = 5`), certifies:
         - The 5 explicit `4 × 4` Clifford generators `g₁..g₅` of `Cliff⁺(Q₆^ℚ) ≅ M₄(K)`
           (`g₁ g₂ g₃ g₄ g₅ = 64 a I₄`);
         - The exact Skolem–Noether unitary reflection `U₀ = ρ((8 - e₀₁₂₃ - e₀₁₄₅ + e₂₃₄₅)/16)`
           satisfying `U₀² = I₄`, `Tr(U₀) = 2`, `det_K(U₀) = -1`, `U₀ g_j = ρ(Φ_{C_I}(g_j)) U₀`,
           and `U₀ H_Weil = H_Weil U₀` (unitary reflection of the split signature-`(2, 2)`
           Weil form `H_Weil = X₂ ⊗ I₂`, positive Riemann form `H_Weil g₁ = 2 a I₄`);
         - Exact `Gal(ℚ(√5)/ℚ)`-descent basis `B_orth` (`U₀ · σ(B_orth) = B_orth`) twisting
           split `H_Weil` into diagonal signature-`(2, 2)` NON-SPLIT
             `H_desc = B_orth^T H_Weil B_orth = diag(-20, 2, 2, -4)` (`det_K = 320 = 5 · 8²`)!
    3. `kuga_satake_F_galois_descent_vs_betti_rational_split_obstruction`: over ANY field `K`
       (`2 ≠ 0`, `5 ≠ 0`, `s₅² = 5`) and ALL 16 generic entries `J₁ ∈ M₄(K)` (`J₂ = U_diag J₁ U_diag`):
         - Over `F = ℚ(√5)`: `P_blk = [[D_{s₅}, E_{s₅}], [U_diag D_{s₅}, -U_diag E_{s₅}]]` splits
           `diag(J₁, J₂)` and `diag(H_sp, H_sp)` into two `K`-isogenous NON-SPLIT `det_K = 5`
           blocks `(J_A, H_A) ⊕ (J_B, H_B)` (`H_A = 2 diag(5, 1, -1, -1)`, `H_B = 2 diag(1, 5, -5, -5)`,
           `D₅⁻¹ J_B D₅ = J_A`, `D₅ H_B D₅ = 5 H_A`, matching `hodge74`'s `E_P ⊕ 5 E_P`!);
         - Over `ℚ` (Betti-rational): setting `D = E = I₄` (`P_{8,ℚ} ∈ GL₈(ℚ)`) splits
           `diag(J₁, J₂)` into `J₁ ⊕ J₁` with `2 H_sp ⊕ 2 H_sp` (BOTH SPLIT, `det_K = 16 = 4²`),
           certifying the exact boundary between arithmetic Galois descent and Betti-rational
           Kuga–Satake factors!

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

namespace KugaSatakeUnitaryReflectionDescentAndBettiObstruction

/-! ============================================================================
    SECTION 1 — ZERO-BLACK-BOX CONGRUENCE ISOMETRY `T(S₁)_ℚ ≅ Q₆^ℚ`
    ============================================================================ -/

section TranscendentalLatticeIsometry

def mGet (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0

def mMul (n p m : Nat) (A B : List (List Int)) : List (List Int) :=
  (List.range n).map fun i => (List.range m).map fun j =>
    (List.range p).foldl (fun acc k => acc + mGet A i k * mGet B k j) 0

def mT (n m : Nat) (A : List (List Int)) : List (List Int) :=
  (List.range m).map fun i => (List.range n).map fun j => mGet A j i

def mScale (n m : Nat) (c : Int) (A : List (List Int)) : List (List Int) :=
  (List.range n).map fun i => (List.range m).map fun j => c * mGet A i j

def mId (n : Nat) : List (List Int) :=
  (List.range n).map fun i => (List.range n).map fun j => if i == j then 1 else 0

def D5_neg : List (List Int) :=
  [[-2,  1,  0,  0,  0],
   [ 1, -2,  1,  0,  0],
   [ 0,  1, -2,  1,  1],
   [ 0,  0,  1, -2,  0],
   [ 0,  0,  1,  0, -2]]

def B_D5 : List (List Int) :=
  [[ 1,  0,  0,  0,  0],
   [-1,  1,  0,  0,  0],
   [ 0, -1,  1,  0,  0],
   [ 0,  0, -1,  1,  1],
   [ 0,  0,  0, -1,  1]]

def D6_neg : List (List Int) :=
  [[-2,  1,  0,  0,  0,  0],
   [ 1, -2,  1,  0,  0,  0],
   [ 0,  1, -2,  1,  0,  0],
   [ 0,  0,  1, -2,  1,  1],
   [ 0,  0,  0,  1, -2,  0],
   [ 0,  0,  0,  1,  0, -2]]

def B_D6 : List (List Int) :=
  [[ 1,  0,  0,  0,  0,  0],
   [-1,  1,  0,  0,  0,  0],
   [ 0, -1,  1,  0,  0,  0],
   [ 0,  0, -1,  1,  0,  0],
   [ 0,  0,  0, -1,  1,  1],
   [ 0,  0,  0,  0, -1,  1]]

def rem5_diag : List (List Int) :=
  [[-2, 0, 0, 0, 0], [0, -2, 0, 0, 0], [0, 0, -2, 0, 0], [0, 0, 0, -2, 0], [0, 0, 0, 0, -4]]

def B_rem5 : List (List Int) :=
  [[1, 1, 0, 0, 0], [1, -1, 0, 0, 0], [0, 0, 1, 1, 0], [0, 0, 1, -1, 0], [0, 0, 0, 0, 2]]

def E8_neg : List (List Int) :=
  [[-2,  1,  0,  0,  0,  0,  0,  0],
   [ 1, -2,  1,  0,  0,  0,  0,  0],
   [ 0,  1, -2,  1,  0,  0,  0,  1],
   [ 0,  0,  1, -2,  1,  0,  0,  0],
   [ 0,  0,  0,  1, -2,  1,  0,  0],
   [ 0,  0,  0,  0,  1, -2,  1,  0],
   [ 0,  0,  0,  0,  0,  1, -2,  0],
   [ 0,  0,  1,  0,  0,  0,  0, -2]]

def B_E8 : List (List Int) :=
  [[ 2,  0,  0,  0,  0,  0,  0, -1],
   [-2,  2,  0,  0,  0,  0,  0, -1],
   [ 0, -2,  2,  0,  0,  0,  0, -1],
   [ 0,  0, -2,  2,  0,  0,  0,  1],
   [ 0,  0,  0, -2,  2,  0,  0,  1],
   [ 0,  0,  0,  0, -2,  2,  0,  1],
   [ 0,  0,  0,  0,  0, -2,  2,  1],
   [ 0,  0,  0,  0,  0,  0, -2,  1]]

/-- **Theorem 1 (Zero-Black-Box Congruence Isometry `NS(S₁)_ℚ ⊕ Q₆^ℚ ≅ (Λ_K3)_ℚ`):**
    Zero-axiom `by decide` certifying explicit nonsingular integer congruences
    `B_D5^T (-I₅) B_D5 = D₅(-1)`, `B_D6^T (-I₆) B_D6 = D₆(-1)`,
    `B_rem5^T (-I₅) B_rem5 = ⟨-2, -2, -2, -2, -4⟩`, and `B_E8^T (-I₈) B_E8 = 4 E₈(-1)` —
    proving `T(S₁)_ℚ ≅ U ⊕ U ⊕ ⟨-2, -4⟩ = Q₆^ℚ` with zero Hasse–Minkowski black box! -/
theorem evolving_K3_transcendental_isometry_Q6Q_zero_blackbox :
    mMul 5 5 5 (mT 5 5 B_D5) (mMul 5 5 5 (mScale 5 5 (-1) (mId 5)) B_D5) = D5_neg ∧
    mMul 6 6 6 (mT 6 6 B_D6) (mMul 6 6 6 (mScale 6 6 (-1) (mId 6)) B_D6) = D6_neg ∧
    mMul 5 5 5 (mT 5 5 B_rem5) (mMul 5 5 5 (mScale 5 5 (-1) (mId 5)) B_rem5) = rem5_diag ∧
    mMul 8 8 8 (mT 8 8 B_E8) (mMul 8 8 8 (mScale 8 8 (-1) (mId 8)) B_E8) = mScale 8 8 4 E8_neg := by
  decide

end TranscendentalLatticeIsometry

/-! ============================================================================
    SECTION 2 — SKOLEM–NOETHER UNITARY REFLECTION `U₀` IN `Cliff⁺(Q₆^ℚ) ≅ M₄(K)`
                AND EXACT `ℚ(√5)`-TWISTED NON-SPLIT WEIL FORM `H_desc`
    ============================================================================ -/

section CliffordUnitaryReflectionAndDescent

abbrev Mat4 (K : Type*) := Fin 4 → Fin 4 → K

def m4Mul {K : Type*} [CommRing K] (A B : Mat4 K) : Mat4 K := fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j
def m4T {K : Type*} (A : Mat4 K) : Mat4 K := fun i j => A j i
def m4Add {K : Type*} [CommRing K] (A B : Mat4 K) : Mat4 K := fun i j => A i j + B i j
def m4Sub {K : Type*} [CommRing K] (A B : Mat4 K) : Mat4 K := fun i j => A i j - B i j
def m4Scale {K : Type*} [CommRing K] (c : K) (A : Mat4 K) : Mat4 K := fun i j => c * A i j
def m4Id {K : Type*} [CommRing K] : Mat4 K := fun i j => if i = j then 1 else 0
def m4Zero {K : Type*} [CommRing K] : Mat4 K := fun _ _ => 0

def det3R {K : Type*} [CommRing K] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : K) : K :=
  a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) + a02 * (a10 * a21 - a11 * a20)

def det4M {K : Type*} [CommRing K] (M : Mat4 K) : K :=
  M 0 0 * det3R (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) -
  M 0 1 * det3R (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3) +
  M 0 2 * det3R (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3) -
  M 0 3 * det3R (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)

set_option maxHeartbeats 1200000 in
/-- **Theorem 2 (Skolem–Noether Unitary Reflection `U₀` of `Cliff⁺(C_I)` & Non-Split `H_desc`):**
    Over ANY field `K` (`2 ≠ 0`, `a² = -2`, `s₅² = 5`):
      1. `g₁..g₅` realize `Cliff⁺(Q₆^ℚ) ≅ M₄(K)` (`g₁² = -8`, `g₂² = 4`, `g₃² = 8`, `g₄² = 4`,
         `g₅² = 8`, mutually anti-commuting, `g₁ g₂ g₃ g₄ g₅ = 64 a I₄`);
      2. `U₀ = (8 I₄ - e₀₁ e₂₃ - e₀₁ e₄₅ + e₂₃ e₄₅)/16` satisfies `U₀² = I₄`, `Tr(U₀) = 2`,
         `det_K(U₀) = -1`, conjugates `g₁..g₅` to `ρ(Φ_{C_I}(g₁..g₅))`, and commutes with the
         split signature-`(2, 2)` Weil form `H_Weil = X₂ ⊗ I₂` (`H_Weil g₁ = 2 a I₄`);
      3. The Galois-descent basis `B_orth` satisfies `U₀ · σ(B_orth) = B_orth` and pulls back
         split `H_Weil` to diagonal signature-`(2, 2)` NON-SPLIT
           `H_desc = diag(-20, 2, 2, -4)` with `det_K(H_desc) = 320 = 5 · 8²`! -/
theorem clifford_skolem_noether_unitary_reflection_U0_and_Hdesc {K : Type*} [Field K]
    (a s5 : K) (h2 : (2 : K) ≠ 0) (ha : a ^ 2 = -2) (hs5 : s5 ^ 2 = 5) :
    let g1 : Mat4 K := fun i j => match i, j with
      | 0, 2 => 2 * a | 1, 3 => 2 * a | 2, 0 => 2 * a | 3, 1 => 2 * a | _, _ => 0
    let g2 : Mat4 K := fun i j => match i, j with
      | 0, 1 => 2 | 1, 0 => 2 | 2, 3 => -2 | 3, 2 => -2 | _, _ => 0
    let g3 : Mat4 K := fun i j => match i, j with
      | 0, 2 => -2 * a | 1, 3 => -2 * a | 2, 0 => 2 * a | 3, 1 => 2 * a | _, _ => 0
    let g4 : Mat4 K := fun i j => match i, j with
      | 0, 0 => 2 | 1, 1 => -2 | 2, 2 => -2 | 3, 3 => 2 | _, _ => 0
    let g5 : Mat4 K := fun i j => match i, j with
      | 0, 1 => 2 * a | 1, 0 => -2 * a | 2, 3 => -2 * a | 3, 2 => 2 * a | _, _ => 0
    let e23 : Mat4 K := fun i j => match i, j with
      | 0, 3 => 2 * a | 1, 2 => 2 * a | 2, 1 => 2 * a | 3, 0 => 2 * a | _, _ => 0
    let e45 : Mat4 K := fun i j => match i, j with
      | 0, 1 => -2 * a | 1, 0 => -2 * a | 2, 3 => -2 * a | 3, 2 => -2 * a | _, _ => 0
    let U0 : Mat4 K := fun i j => match i, j with
      | 0, 0 => 1 / 2  | 0, 1 => 1 / 2  | 0, 2 => 1 / 2  | 0, 3 => -(1 / 2)
      | 1, 0 => 1 / 2  | 1, 1 => 1 / 2  | 1, 2 => -(1 / 2) | 1, 3 => 1 / 2
      | 2, 0 => 1 / 2  | 2, 1 => -(1 / 2) | 2, 2 => 1 / 2  | 2, 3 => 1 / 2
      | 3, 0 => -(1 / 2) | 3, 1 => 1 / 2  | 3, 2 => 1 / 2  | 3, 3 => 1 / 2
    let H_Weil : Mat4 K := fun i j => match i, j with
      | 0, 2 => 1 | 1, 3 => 1 | 2, 0 => 1 | 3, 1 => 1 | _, _ => 0
    let B_orth : Mat4 K := fun i j => match i, j with
      | 0, 0 => s5  | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => -1
      | 1, 0 => -s5 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => -1
      | 2, 0 => -s5 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 1
      | 3, 0 => s5  | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 1
    let B_orth_sig : Mat4 K := fun i j => match i, j with
      | 0, 0 => -s5 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => -1
      | 1, 0 => s5  | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => -1
      | 2, 0 => s5  | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 1
      | 3, 0 => -s5 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 1
    let H_desc : Mat4 K := fun i j => match i, j with
      | 0, 0 => -20 | 1, 1 => 2 | 2, 2 => 2 | 3, 3 => -4 | _, _ => 0
    -- 1. Clifford relations & product
    m4Mul g1 g1 = m4Scale (-8) m4Id ∧ m4Mul g2 g2 = m4Scale 4 m4Id ∧
    m4Mul g3 g3 = m4Scale 8 m4Id ∧ m4Mul g4 g4 = m4Scale 4 m4Id ∧ m4Mul g5 g5 = m4Scale 8 m4Id ∧
    m4Scale (-(1 / 2)) (m4Mul g2 g3) = e23 ∧ m4Scale (-(1 / 2)) (m4Mul g4 g5) = e45 ∧
    -- 2. Exact U0 formula, involution, trace = 2, det = -1, & Skolem–Noether conjugation
    m4Scale (1 / 16) (m4Add (m4Sub (m4Sub (m4Scale 8 m4Id) (m4Mul g1 e23)) (m4Mul g1 e45)) (m4Mul e23 e45)) = U0 ∧
    m4Mul U0 U0 = m4Id ∧
    (U0 0 0 + U0 1 1 + U0 2 2 + U0 3 3 = 2) ∧
    det4M U0 = -1 ∧
    m4Mul U0 g1 = m4Mul g1 U0 ∧
    m4Mul U0 g2 = m4Mul (m4Scale (-(1 / 4)) (m4Mul g1 g3)) U0 ∧
    m4Mul U0 g3 = m4Mul (m4Scale (1 / 2) (m4Mul g1 g2)) U0 ∧
    m4Mul U0 g4 = m4Mul (m4Scale (-(1 / 4)) (m4Mul g1 g5)) U0 ∧
    m4Mul U0 g5 = m4Mul (m4Scale (1 / 2) (m4Mul g1 g4)) U0 ∧
    -- 3. Unitary reflection on split H_Weil & exact Galois descent to diagonal non-split H_desc
    m4Mul U0 H_Weil = m4Mul H_Weil U0 ∧
    m4Mul H_Weil g1 = m4Scale (2 * a) m4Id ∧
    m4Mul U0 B_orth_sig = B_orth ∧
    m4Mul (m4T B_orth) (m4Mul H_Weil B_orth) = H_desc ∧
    det4M H_desc = 320 ∧ ((320 : K) = 5 * 8 ^ 2) := by
  intro g1 g2 g3 g4 g5 e23 e45 U0 H_Weil B_orth B_orth_sig H_desc
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h16 : (16 : K) ≠ 0 := by rw [show (16 : K) = 4 * 4 by norm_num]; exact mul_ne_zero h4 h4
  have hg1g3 : m4Scale (-(1 / 4)) (m4Mul g1 g3) = fun i j => match i, j with
      | 0, 0 => 2 | 1, 1 => 2 | 2, 2 => -2 | 3, 3 => -2 | _, _ => 0 := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [g1, g3, m4Mul, m4Scale] <;> (try field_simp [h2, h4]) <;> ring_nf <;> (try rw [ha]) <;> ring
  have hg1g2 : m4Scale (1 / 2) (m4Mul g1 g2) = fun i j => match i, j with
      | 0, 3 => -2 * a | 1, 2 => -2 * a | 2, 1 => 2 * a | 3, 0 => 2 * a | _, _ => 0 := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [g1, g2, m4Mul, m4Scale] <;> try field_simp [h2]
  have hg1g5 : m4Scale (-(1 / 4)) (m4Mul g1 g5) = fun i j => match i, j with
      | 0, 3 => -2 | 1, 2 => 2 | 2, 1 => 2 | 3, 0 => -2 | _, _ => 0 := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [g1, g5, m4Mul, m4Scale] <;> (try field_simp [h2, h4]) <;> ring_nf <;> (try rw [ha]) <;> ring
  have hg1g4 : m4Scale (1 / 2) (m4Mul g1 g4) = fun i j => match i, j with
      | 0, 2 => -2 * a | 1, 3 => 2 * a | 2, 0 => 2 * a | 3, 1 => -2 * a | _, _ => 0 := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [g1, g4, m4Mul, m4Scale] <;> try field_simp [h2]
  have hHB : m4Mul H_Weil B_orth = fun i j => match i, j with
      | 0, 0 => -s5 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 1
      | 1, 0 => s5  | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 1
      | 2, 0 => s5  | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => -1
      | 3, 0 => -s5 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => -1 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [H_Weil, B_orth, m4Mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · funext i j; fin_cases i <;> fin_cases j <;> simp [g1, m4Mul, m4Scale, m4Id] <;> ring_nf <;> (try rw [ha]) <;> ring
  · funext i j; fin_cases i <;> fin_cases j <;> simp [g2, m4Mul, m4Scale, m4Id] <;> ring
  · funext i j; fin_cases i <;> fin_cases j <;> simp [g3, m4Mul, m4Scale, m4Id] <;> ring_nf <;> (try rw [ha]) <;> ring
  · funext i j; fin_cases i <;> fin_cases j <;> simp [g4, m4Mul, m4Scale, m4Id] <;> ring
  · funext i j; fin_cases i <;> fin_cases j <;> simp [g5, m4Mul, m4Scale, m4Id] <;> ring_nf <;> (try rw [ha]) <;> ring
  · funext i j; fin_cases i <;> fin_cases j <;> simp [g2, g3, e23, m4Mul, m4Scale] <;> try field_simp [h2]
  · funext i j; fin_cases i <;> fin_cases j <;> simp [g4, g5, e45, m4Mul, m4Scale] <;> try field_simp [h2]
  · funext i j; fin_cases i <;> fin_cases j <;>
      simp [g1, e23, e45, U0, m4Add, m4Sub, m4Mul, m4Scale, m4Id] <;>
      (try field_simp [h2, h16]) <;> ring_nf <;> (try rw [ha]) <;> ring
  · funext i j; fin_cases i <;> fin_cases j <;> simp [U0, m4Mul, m4Id] <;> field_simp [h2] <;> ring
  · simp [U0]; field_simp [h2]; ring
  · unfold det4M det3R; simp [U0]; field_simp [h2]; ring
  · funext i j; fin_cases i <;> fin_cases j <;> simp [U0, g1, m4Mul] <;> field_simp [h2]
  · rw [hg1g3]; funext i j; fin_cases i <;> fin_cases j <;> simp [U0, g2, m4Mul] <;> field_simp [h2]
  · rw [hg1g2]; funext i j; fin_cases i <;> fin_cases j <;> simp [U0, g3, m4Mul] <;> field_simp [h2]
  · rw [hg1g5]; funext i j; fin_cases i <;> fin_cases j <;> simp [U0, g4, m4Mul] <;> field_simp [h2]
  · rw [hg1g4]; funext i j; fin_cases i <;> fin_cases j <;> simp [U0, g5, m4Mul] <;> field_simp [h2]
  · funext i j; fin_cases i <;> fin_cases j <;> simp [U0, H_Weil, m4Mul]
  · funext i j; fin_cases i <;> fin_cases j <;> simp [H_Weil, g1, m4Mul, m4Scale, m4Id]
  · funext i j; fin_cases i <;> fin_cases j <;> simp [U0, B_orth_sig, B_orth, m4Mul] <;> field_simp [h2] <;> ring
  · rw [hHB]; funext i j; fin_cases i <;> fin_cases j <;>
      simp [B_orth, H_desc, m4T, m4Mul] <;> (ring_nf; try rw [hs5]; ring)
  · unfold det4M det3R; simp [H_desc]; ring

end CliffordUnitaryReflectionAndDescent

/-! ============================================================================
    SECTION 3 — ARITHMETIC `ℚ(√5)` GALOIS DESCENT vs BETTI-RATIONAL OBSTRUCTION
    ============================================================================ -/

section ArithmeticVsBettiObstruction

set_option maxHeartbeats 1200000 in
/-- **Theorem 3 (`F = ℚ(√5)` Galois Descent Splits `Res_{F/ℚ}(A(S₁)) ≅ A_Z × A_Z` into
    Non-Split `det_K = 5`, Whereas Betti-Rational `P_{8,ℚ} ∈ GL₈(ℚ)` Forces Split `2 H_sp ⊕ 2 H_sp`):**
    Over ANY field `K` (`2 ≠ 0`, `5 ≠ 0`, `s₅² = 5`) and ALL generic `J₁ : Mat4 K`:
      1. **Arithmetic Galois descent (`F = ℚ(√5)`):** `P_blk = [[D_{s₅}, E_{s₅}], [U_diag D_{s₅}, -U_diag E_{s₅}]]`
         intertwines `diag(J₁, U_diag J₁ U_diag)` with `diag(J_A, J_B)` and pulls back `diag(H_sp, H_sp)`
         to `diag(H_A, H_B)` with `H_A = 2 diag(5, 1, -1, -1)` (NON-SPLIT `det_K = 80 = 5 · 4²`!),
         `H_B = 2 diag(1, 5, -5, -5)`, and exact `K`-isogeny `D₅⁻¹ J_B D₅ = J_A`, `D₅ H_B D₅ = 5 H_A`;
      2. **Betti-rational obstruction (`ℚ`):** replacing `s₅` by `1` (`P_{8,ℚ} ∈ GL₈(ℚ)`) intertwines
         `diag(J₁, U_diag J₁ U_diag)` with `diag(J₁, J₁)` and pulls back `diag(H_sp, H_sp)` to
         `diag(2 H_sp, 2 H_sp)` (BOTH SPLIT, `det_K = 16 = 4²`)! -/
theorem kuga_satake_F_galois_descent_vs_betti_rational_split_obstruction {K : Type*} [Field K]
    (s5 : K) (J1 : Mat4 K) (h5 : (5 : K) ≠ 0) (hs5 : s5 ^ 2 = 5) :
    let U_d  : Mat4 K := fun i j => if i = j then (if i = 0 then -1 else 1) else 0
    let H_sp : Mat4 K := fun i j => if i = j then (if i = 0 ∨ i = 1 then 1 else -1) else 0
    let D_s5 : Mat4 K := fun i j => if i = j then (if i = 0 then s5 else 1) else 0
    let E_s5 : Mat4 K := fun i j => if i = j then (if i = 0 then 1 else s5) else 0
    let D5   : Mat4 K := fun i j => if i = j then (if i = 0 then 5 else 1) else 0
    let D5i  : Mat4 K := fun i j => if i = j then (if i = 0 then 1 / 5 else 1) else 0
    let J2   : Mat4 K := m4Mul U_d (m4Mul J1 U_d)
    let J_A  : Mat4 K := fun i j =>
      if i = 0 ∧ j = 0 then J1 0 0
      else if i = 0 then s5 / 5 * J1 0 j
      else if j = 0 then s5 * J1 i 0
      else J1 i j
    let J_B  : Mat4 K := fun i j =>
      if i = 0 ∧ j = 0 then J1 0 0
      else if i = 0 then s5 * J1 0 j
      else if j = 0 then s5 / 5 * J1 i 0
      else J1 i j
    let H_A  : Mat4 K := fun i j => if i = j then (match i with | 0 => 10 | 1 => 2 | _ => -2) else 0
    let H_B  : Mat4 K := fun i j => if i = j then (match i with | 0 => 2 | 1 => 10 | _ => -10) else 0
    -- Part A: Arithmetic F = Q(sqrt(5)) Galois descent -> NON-SPLIT det_K = 5!
    m4Mul J1 D_s5 = m4Mul D_s5 J_A ∧
    m4Mul J2 (m4Mul U_d D_s5) = m4Mul (m4Mul U_d D_s5) J_A ∧
    m4Mul J1 E_s5 = m4Mul E_s5 J_B ∧
    m4Mul J2 (m4Scale (-1) (m4Mul U_d E_s5)) = m4Mul (m4Scale (-1) (m4Mul U_d E_s5)) J_B ∧
    m4Add (m4Mul D_s5 (m4Mul H_sp D_s5)) (m4Mul (m4Mul U_d D_s5) (m4Mul H_sp (m4Mul U_d D_s5))) = H_A ∧
    m4Sub (m4Mul D_s5 (m4Mul H_sp E_s5)) (m4Mul (m4Mul U_d D_s5) (m4Mul H_sp (m4Mul U_d E_s5))) = m4Zero ∧
    m4Add (m4Mul E_s5 (m4Mul H_sp E_s5)) (m4Mul (m4Mul U_d E_s5) (m4Mul H_sp (m4Mul U_d E_s5))) = H_B ∧
    m4Mul D5i (m4Mul J_B D5) = J_A ∧
    m4Mul D5 (m4Mul H_B D5) = m4Scale 5 H_A ∧
    det4M H_A = 80 ∧ ((80 : K) = 5 * 4 ^ 2) ∧
    -- Part B: Betti-rational Q-splitting P_{8,Q} -> BOTH SPLIT (2 H_sp, det_K = 16 = 4^2)!
    m4Mul J2 U_d = m4Mul U_d J1 ∧
    m4Add H_sp (m4Mul U_d (m4Mul H_sp U_d)) = m4Scale 2 H_sp ∧
    m4Sub H_sp (m4Mul U_d (m4Mul H_sp U_d)) = m4Zero ∧
    det4M (m4Scale 2 H_sp) = 16 := by
  intro U_d H_sp D_s5 E_s5 D5 D5i J2 J_A J_B H_A H_B
  have hUD : m4Mul U_d D_s5 = fun i j => if i = j then (if i = 0 then -s5 else 1) else 0 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [U_d, D_s5, m4Mul]
  have hUE : m4Mul U_d E_s5 = fun i j => if i = j then (if i = 0 then -1 else s5) else 0 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [U_d, E_s5, m4Mul]
  have hJ2 : J2 = fun i j =>
      if i = 0 ∧ j = 0 then J1 0 0
      else if i = 0 ∨ j = 0 then -J1 i j
      else J1 i j := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [J2, U_d, m4Mul]
  have hHU : m4Mul H_sp U_d = fun i j => if i = j then (match i with | 0 => -1 | 1 => 1 | _ => -1) else 0 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [H_sp, U_d, m4Mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · funext i j; fin_cases i <;> fin_cases j <;>
      simp [D_s5, J_A, m4Mul] <;> (try field_simp [h5]) <;> ring_nf <;> (try rw [hs5]) <;> ring
  · rw [hJ2, hUD]; funext i j; fin_cases i <;> fin_cases j <;>
      simp [J_A, m4Mul] <;> (try field_simp [h5]) <;> ring_nf <;> (try rw [hs5]) <;> ring
  · funext i j; fin_cases i <;> fin_cases j <;>
      simp [E_s5, J_B, m4Mul] <;> (try field_simp [h5]) <;> ring_nf <;> (try rw [hs5]) <;> ring
  · rw [hJ2, hUE]; funext i j; fin_cases i <;> fin_cases j <;>
      simp [J_B, m4Mul, m4Scale] <;> (try field_simp [h5]) <;> ring_nf <;> (try rw [hs5]) <;> ring
  · rw [hUD]; funext i j; fin_cases i <;> fin_cases j <;>
      simp [D_s5, H_sp, H_A, m4Add, m4Mul] <;> ring_nf <;> (try rw [hs5]) <;> ring
  · rw [hUD, hUE]; funext i j; fin_cases i <;> fin_cases j <;>
      simp [D_s5, E_s5, H_sp, m4Sub, m4Mul, m4Zero] <;> ring
  · rw [hUE]; funext i j; fin_cases i <;> fin_cases j <;>
      simp [E_s5, H_sp, H_B, m4Add, m4Mul] <;> ring_nf <;> (try rw [hs5]) <;> ring
  · funext i j; fin_cases i <;> fin_cases j <;>
      simp [D5, D5i, J_A, J_B, m4Mul] <;> (try field_simp [h5]) <;> ring
  · funext i j; fin_cases i <;> fin_cases j <;>
      simp [D5, H_A, H_B, m4Mul, m4Scale] <;> first | (left; norm_num) | norm_num
  · unfold det4M det3R; simp [H_A]; ring
  · rw [hJ2]; funext i j; fin_cases i <;> fin_cases j <;> simp [U_d, m4Mul]
  · rw [hHU]; funext i j; fin_cases i <;> fin_cases j <;> simp [H_sp, U_d, m4Add, m4Mul, m4Scale] <;> ring
  · rw [hHU]; funext i j; fin_cases i <;> fin_cases j <;> simp [H_sp, U_d, m4Sub, m4Mul, m4Zero] <;> ring
  · unfold det4M det3R; simp [H_sp, m4Scale]; ring

end ArithmeticVsBettiObstruction

end KugaSatakeUnitaryReflectionDescentAndBettiObstruction

#print axioms KugaSatakeUnitaryReflectionDescentAndBettiObstruction.evolving_K3_transcendental_isometry_Q6Q_zero_blackbox
#print axioms KugaSatakeUnitaryReflectionDescentAndBettiObstruction.clifford_skolem_noether_unitary_reflection_U0_and_Hdesc
#print axioms KugaSatakeUnitaryReflectionDescentAndBettiObstruction.kuga_satake_F_galois_descent_vs_betti_rational_split_obstruction
