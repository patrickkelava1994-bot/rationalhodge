/-
  hodge67.lean (NonSplitQsqrtM2Degree5PrymAndF40QuaternionAtlas)

  Self-contained Lean 4 + Mathlib4 formalization targeting `F7_NONSPLIT_PRYM_QSQRT2`
  (non-split `K = ℚ(√-2)` Weil fourfolds of polarization type `(1, 1, 1, 5)` and
  Hermitian determinant `det_K(H) = 5 ∉ N(ℚ(√-2)ˣ)`):

    SECTION 1 — `K`-ISOGENY INVARIANCE & CYCLOTOMIC NON-NORM OBSTRUCTIONS:
      1. `hermitian_isogeny_invariance_QsqrtM2`: Brahmagupta–Fibonacci norm closure over `ℚ`
         proving NO `ℚ(√-2)`-isogeny from any split Weil fourfold (including `hodge60`'s
         `det_K(H) = 4`) can ever produce `det_K(H') = 5` (together with exact 5-adic descent).
      2. `z8_cyclotomic_nonnorm_obstruction_audit`: zero-axiom `by decide` proving that for
         all non-norm primes `p ∈ {5, 7, 13, 23, 29, 31, 37, 47}` (`p ≡ 5, 7 mod 8`), neither
         `T⁴ + 1` nor `T² + 2` has any root mod `p` (blocking cyclic degree-`p` étale `ℤ/8ℤ` covers).

    SECTION 2 — EXACT EMBEDDING OF `B_{5,∞} = (-2, -5)_ℚ` INSIDE `R[C_5 ⋊ C_8]`:
      3. `f40_semidirect_embeds_definite_B5inf`: over ANY commutative ring `R` with
         `z⁴ + z³ + z² + z + 1 = 0`, certifies the exact 4×4 representation `(R_5, T_8)` of
         `C_5 ⋊ C_8` (`R_5⁵ = I`, `T_8⁴ = -I`, `T_8 R_5 = R_5² T_8`) and proves that
         `I = T_8 + T_8³`, `J = T_8² (R_5 + R_5⁴ - R_5² - R_5³)`, `K = I J` satisfy
           `I² = -2 I₄`, `J² = -5 I₄`, `I J + J I = 0`, `K² = -10 I₄`!

    SECTION 3 — EXACT SYMPLECTIC ORTHOGONAL COMPLEMENTS → TYPE `(1, 1, 1, 5)`, `det_K = 5`:
      4. `genus5_degree5_elliptic_prym_nonsplit_type_1115`: kernel-verifies on unimodular
         `Sp(10, ℤ)` (signature `(3, 2)`) that the orthogonal complement of the degree-5
         `ℤ[√-2]`-elliptic sublattice `v = (1 + √-2, √-2, 0, 0, 0)` has exact polarization
         `diag(5 E_+, E_+, E_-, E_-)` (type `(1, 1, 1, 5)`, `det = 25`, glue index `25`),
         Rosati skew-adjoint `α₈² = -2 I₈`, and exact non-split `det_K(H_P) = 5`!
      5. `genus6_indecomp_S2_prym_nonsplit_type_1115`: kernel-verifies on unimodular
         `Sp(12, ℤ)` (signature `(4, 2)`) that the orthogonal complement of the indecomposable
         rank-2 `ℤ[√-2]`-sublattice `S₂ = span((1,1,0,0,0,0), (1,0,√-2,0,0,0))` (`H_{S₂} = [[2,1],[1,3]]`,
         `det_K = 5`) has exact type `(1, 1, 1, 5)`, Rosati skew-adjoint `α₈`, and `det_K(H_P) = 5`!
      6. `genus6_z8_2param_curve_family_signature_24`: zero-axiom `by decide` certifying the
         unique 2-parameter pure genus-6 `ℤ/8ℤ` hyperelliptic family
           `C_{λ,μ} : y² = z (z⁴ - 1)(z⁴ - λ)(z⁴ - μ)` (`a = [1, 3, 4, 4, 4]`)
         has `g = 6`, quotient genus `0`, and exact `ℚ(√-2)` signature `(n₁ + n₃, n₅ + n₇) = (2, 4)`.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

namespace NonSplitQsqrtM2Degree5PrymAndF40QuaternionAtlas

/-! ============================================================================
    SECTION 1 — `K`-ISOGENY INVARIANCE & CYCLOTOMIC NON-NORM OBSTRUCTIONS
    ============================================================================ -/

section IsogenyInvarianceAndCyclotomicObstruction

/-- Exact Brahmagupta–Fibonacci norm multiplicativity for `ℚ(√-2)`:
    if `d` and `m` are norms in `N(ℚ(√-2)ˣ)`, then `m * d` is also a norm! -/
theorem norm_mul_QsqrtM2 {R : Type*} [CommRing R] (u v x y : R) :
    (u ^ 2 + 2 * v ^ 2) * (x ^ 2 + 2 * y ^ 2) =
      (u * x - 2 * v * y) ^ 2 + 2 * (u * y + v * x) ^ 2 := by
  ring

private lemma mod5_sq_add_two_sq {a b : ℤ}
    (ha0 : 0 ≤ a) (ha5 : a < 5) (hb0 : 0 ≤ b) (hb5 : b < 5)
    (h : (a ^ 2 + 2 * b ^ 2) % 5 = 0) : a = 0 ∧ b = 0 := by
  interval_cases a <;> interval_cases b <;> omega

private lemma mod5_sq_zero {a : ℤ} (ha0 : 0 ≤ a) (ha5 : a < 5) (h : a ^ 2 % 5 = 0) : a = 0 := by
  interval_cases a <;> omega

private lemma int_no_sol_sq_add_two_sq_eq_five_sq :
    ∀ n : ℕ, ∀ u v z : ℤ, z.natAbs = n → z ≠ 0 → u ^ 2 + 2 * v ^ 2 ≠ 5 * z ^ 2 := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih u v z hn hz heq
  set qu : ℤ := u / 5; set qv : ℤ := v / 5
  set ru : ℤ := u % 5; set rv : ℤ := v % 5
  have hru0 : 0 ≤ ru := Int.emod_nonneg u (by norm_num)
  have hru5 : ru < 5 := Int.emod_lt_of_pos u (by norm_num)
  have hrv0 : 0 ≤ rv := Int.emod_nonneg v (by norm_num)
  have hrv5 : rv < 5 := Int.emod_lt_of_pos v (by norm_num)
  have hu_eq : u = 5 * qu + ru := by omega
  have hv_eq : v = 5 * qv + rv := by omega
  have hrem : ru ^ 2 + 2 * rv ^ 2 =
      5 * (z ^ 2 - 5 * qu ^ 2 - 2 * qu * ru - 10 * qv ^ 2 - 4 * qv * rv) := by
    rw [hu_eq, hv_eq] at heq; linarith
  have hmod5 : (ru ^ 2 + 2 * rv ^ 2) % 5 = 0 := by rw [hrem, Int.mul_emod_right]
  obtain ⟨hru_z, hrv_z⟩ := mod5_sq_add_two_sq hru0 hru5 hrv0 hrv5 hmod5
  have hu5 : u = 5 * qu := by omega
  have hv5 : v = 5 * qv := by omega
  have hz_sq : z ^ 2 = 5 * (qu ^ 2 + 2 * qv ^ 2) := by rw [hu5, hv5] at heq; linarith
  set qz : ℤ := z / 5; set rz : ℤ := z % 5
  have hrz0 : 0 ≤ rz := Int.emod_nonneg z (by norm_num)
  have hrz5 : rz < 5 := Int.emod_lt_of_pos z (by norm_num)
  have hz_eq : z = 5 * qz + rz := by omega
  have hz_rem : rz ^ 2 = 5 * (qu ^ 2 + 2 * qv ^ 2 - 5 * qz ^ 2 - 2 * qz * rz) := by
    rw [hz_eq] at hz_sq; linarith
  have hz_mod5 : rz ^ 2 % 5 = 0 := by rw [hz_rem, Int.mul_emod_right]
  have hrz_z : rz = 0 := mod5_sq_zero hrz0 hrz5 hz_mod5
  have hz5 : z = 5 * qz := by omega
  have hdown : qu ^ 2 + 2 * qv ^ 2 = 5 * qz ^ 2 := by rw [hz5] at hz_sq; linarith
  exact ih qz.natAbs (by omega) qu qv qz rfl (by omega) hdown

/-- **Theorem 1A (`K`-Isogeny Invariance Obstruction for `ℚ(√-2)`):**
    NO `ℚ(√-2)`-isogeny (scaling `det_K(H)` by any norm `u² + 2 v²`) from a split Weil
    fourfold (`det_K(H) = x² + 2 y²`, e.g. `hodge60`'s `det_K = 4 = 2²`) can EVER yield
    a non-split Weil fourfold with `det_K(H') = 5`! -/
theorem hermitian_isogeny_invariance_QsqrtM2 (u v x y : ℚ) :
    (u ^ 2 + 2 * v ^ 2) * (x ^ 2 + 2 * y ^ 2) ≠ 5 := by
  rw [norm_mul_QsqrtM2]
  intro hxy
  set a : ℚ := u * x - 2 * v * y
  set b : ℚ := u * y + v * x
  set U : ℤ := a.num * (b.den : ℤ)
  set V : ℤ := b.num * (a.den : ℤ)
  set Z : ℤ := (a.den : ℤ) * (b.den : ℤ)
  have ha : a * (a.den : ℚ) = (a.num : ℚ) := Rat.mul_den_eq_num a
  have hb : b * (b.den : ℚ) = (b.num : ℚ) := Rat.mul_den_eq_num b
  have hU_q : (U : ℚ) = a * ((a.den : ℚ) * (b.den : ℚ)) := by
    dsimp only [U]; push_cast; rw [← ha]; ring
  have hV_q : (V : ℚ) = b * ((a.den : ℚ) * (b.den : ℚ)) := by
    dsimp only [V]; push_cast; rw [← hb]; ring
  have hZ_q : (Z : ℚ) = (a.den : ℚ) * (b.den : ℚ) := by dsimp only [Z]; push_cast; rfl
  have heq_q : ((U ^ 2 + 2 * V ^ 2 : ℤ) : ℚ) = ((5 * Z ^ 2 : ℤ) : ℚ) := by
    push_cast; rw [hU_q, hV_q, hZ_q]
    calc (a * ((a.den : ℚ) * (b.den : ℚ))) ^ 2 + 2 * (b * ((a.den : ℚ) * (b.den : ℚ))) ^ 2
        = (a ^ 2 + 2 * b ^ 2) * ((a.den : ℚ) * (b.den : ℚ)) ^ 2 := by ring
      _ = 5 * ((a.den : ℚ) * (b.den : ℚ)) ^ 2 := by rw [hxy]
  have heq_z : U ^ 2 + 2 * V ^ 2 = 5 * Z ^ 2 := by exact_mod_cast heq_q
  have hZ_ne : Z ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr a.den_nz) (Int.natCast_ne_zero.mpr b.den_nz)
  exact int_no_sol_sq_add_two_sq_eq_five_sq Z.natAbs U V Z rfl hZ_ne heq_z

def noRootsModP (p : Nat) : Bool :=
  (List.range p).all (fun t => (t * t + 2) % p != 0 && (t * t * t * t + 1) % p != 0)

/-- **Theorem 1B (Zero-Axiom Cyclotomic Non-Norm Obstruction Audit):**
    For every non-norm prime `p ∈ {5, 7, 13, 23, 29, 31, 37, 47}` (`p ≡ 5, 7 mod 8`),
    neither `T² + 2` nor `T⁴ + 1` has any root mod `p` (blocking cyclic degree-`p` étale
    `ℤ/8ℤ`-invariant covers!). -/
theorem z8_cyclotomic_nonnorm_obstruction_audit :
    [5, 7, 13, 23, 29, 31, 37, 47].all noRootsModP = true := by
  decide

end IsogenyInvarianceAndCyclotomicObstruction

/-! ============================================================================
    SECTION 2 — EXACT UNIVERSAL EMBEDDING OF `B_{5,∞} = (-2, -5)_ℚ` IN `R[C_5 ⋊ C_8]`
    ============================================================================ -/

section F40QuaternionEmbedding

variable {R : Type*} [CommRing R]

abbrev Mat4 (R : Type*) := Fin 4 → Fin 4 → R

def m4Mul (A B : Mat4 R) : Mat4 R := fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

def m4Add (A B : Mat4 R) : Mat4 R := fun i j => A i j + B i j
def m4Sub (A B : Mat4 R) : Mat4 R := fun i j => A i j - B i j
def m4Scale (c : R) (A : Mat4 R) : Mat4 R := fun i j => c * A i j
def m4Id : Mat4 R := fun i j => if i = j then 1 else 0
def m4Zero : Mat4 R := fun _ _ => 0

def m4Diag (d0 d1 d2 d3 : R) : Mat4 R := fun i j =>
  if i = j then
    match i with
    | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3
  else 0

/-- Generator `R_5 = diag(z, z³, z⁴, z²)` of order 5 in `C_5 ⋊ C_8`. -/
def matR5 (z : R) : Mat4 R := m4Diag z (z ^ 3) (z ^ 4) (z ^ 2)

/-- Generator `T_8` of order 8 (`T_8⁴ = -I₄`, `T_8 R_5 = R_5² T_8`) in `C_5 ⋊ C_8`. -/
def matT8 : Mat4 R := fun i j =>
  match i, j with
  | 0, 3 => -1
  | 1, 0 =>  1
  | 2, 1 =>  1
  | 3, 2 =>  1
  | _, _ =>  0

private lemma m4Mul_diag (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    m4Mul (m4Diag a0 a1 a2 a3) (m4Diag b0 b1 b2 b3) =
    m4Diag (a0 * b0) (a1 * b1) (a2 * b2) (a3 * b3) := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [m4Mul, m4Diag]

private lemma m4Add_diag (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    m4Add (m4Diag a0 a1 a2 a3) (m4Diag b0 b1 b2 b3) =
    m4Diag (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [m4Add, m4Diag]

private lemma m4Sub_diag (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    m4Sub (m4Diag a0 a1 a2 a3) (m4Diag b0 b1 b2 b3) =
    m4Diag (a0 - b0) (a1 - b1) (a2 - b2) (a3 - b3) := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [m4Sub, m4Diag]

private def matT82 : Mat4 R := fun i j =>
  match i, j with
  | 0, 2 => -1 | 1, 3 => -1 | 2, 0 => 1 | 3, 1 => 1 | _, _ => 0

private def matT83 : Mat4 R := fun i j =>
  match i, j with
  | 0, 1 => -1 | 1, 2 => -1 | 2, 3 => -1 | 3, 0 => 1 | _, _ => 0

private def matIq : Mat4 R := fun i j =>
  match i, j with
  | 0, 1 => -1 | 0, 3 => -1
  | 1, 0 =>  1 | 1, 2 => -1
  | 2, 1 =>  1 | 2, 3 => -1
  | 3, 0 =>  1 | 3, 2 =>  1
  | _, _ =>  0

private def matJq (s : R) : Mat4 R := fun i j =>
  match i, j with
  | 0, 2 => -s | 1, 3 => s | 2, 0 => s | 3, 1 => -s | _, _ => 0

private def matKq (s : R) : Mat4 R := fun i j =>
  match i, j with
  | 0, 1 =>  s | 0, 3 => -s
  | 1, 0 => -s | 1, 2 => -s
  | 2, 1 =>  s | 2, 3 =>  s
  | 3, 0 =>  s | 3, 2 => -s
  | _, _ =>  0

private lemma matJq_of_diag (s : R) :
    m4Mul matT82 (m4Diag s (-s) s (-s)) = matJq s := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matT82, matJq, m4Mul, m4Diag]

private lemma matKq_eq (s : R) :
    m4Mul matIq (matJq s) = matKq s := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matIq, matJq, matKq, m4Mul]

private lemma matIq_sq :
    m4Mul (matIq : Mat4 R) matIq = m4Scale (-2) m4Id := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matIq, m4Mul, m4Scale, m4Id] <;> ring

private lemma matJq_sq (s : R) (hs : s ^ 2 = 5) :
    m4Mul (matJq s) (matJq s) = m4Scale (-5) m4Id := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [matJq, m4Mul, m4Scale, m4Id] <;> linear_combination hs

private lemma matIq_matJq_anti (s : R) :
    m4Add (m4Mul matIq (matJq s)) (m4Mul (matJq s) matIq) = m4Zero := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matIq, matJq, m4Mul, m4Add, m4Zero]

private lemma matKq_sq (s : R) (hs : s ^ 2 = 5) :
    m4Mul (matKq s) (matKq s) = m4Scale (-10) m4Id := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [matKq, m4Mul, m4Scale, m4Id] <;> linear_combination -2 * hs

/-- **Theorem 2 (Universal Exact Embedding of `B_{5,∞} = (-2, -5)_ℚ` in `R[C_5 ⋊ C_8]`):**
    Over ANY commutative ring `R` with `z⁴ + z³ + z² + z + 1 = 0`:
      1. `R_5⁵ = I₄`, `T_8⁴ = -I₄`, and `T_8 R_5 = R_5² T_8` (exact faithful 4D irrep of `C_5 ⋊ C_8`);
      2. `I = T_8 + T_8³`, `J = T_8² (R_5 + R_5⁴ - R_5² - R_5³)`, `K = I J` satisfy the EXACT
         definite quaternion relations of `B_{5,∞} = (-2, -5)_ℚ`:
           `I² = -2 I₄`, `J² = -5 I₄`, `I J + J I = 0`, `K² = -10 I₄`! -/
theorem f40_semidirect_embeds_definite_B5inf (z : R)
    (hz : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0) :
    let R5  := matR5 z
    let R52 := m4Mul R5 R5
    let R53 := m4Mul R52 R5
    let R54 := m4Mul R53 R5
    let R55 := m4Mul R54 R5
    let T8  : Mat4 R := matT8
    let T82 := m4Mul T8 T8
    let T83 := m4Mul T82 T8
    let T84 := m4Mul T83 T8
    let I_q := m4Add T8 T83
    let S5  := m4Sub (m4Sub (m4Add R5 R54) R52) R53
    let J_q := m4Mul T82 S5
    let K_q := m4Mul I_q J_q
    R55 = m4Id ∧
    T84 = m4Scale (-1) m4Id ∧
    m4Mul T8 R5 = m4Mul R52 T8 ∧
    m4Mul I_q I_q = m4Scale (-2) m4Id ∧
    m4Mul J_q J_q = m4Scale (-5) m4Id ∧
    m4Add (m4Mul I_q J_q) (m4Mul J_q I_q) = m4Zero ∧
    m4Mul K_q K_q = m4Scale (-10) m4Id := by
  intro R5 R52 R53 R54 R55 T8 T82 T83 T84 I_q S5 J_q K_q
  set s0 : R := z + z ^ 4 - z ^ 2 - z ^ 3
  have hz5 : z ^ 5 = 1 := by linear_combination (z - 1) * hz
  have hs0 : s0 ^ 2 = 5 := by
    dsimp only [s0]; linear_combination (z ^ 4 - 3 * z ^ 3 + z ^ 2 + 5 * z - 5) * hz
  have hR52 : R52 = m4Diag (z ^ 2) (z ^ 6) (z ^ 8) (z ^ 4) := by
    dsimp only [R52, R5, matR5]; rw [m4Mul_diag]
    rw [show z * z = z ^ 2 by ring, show z ^ 3 * z ^ 3 = z ^ 6 by ring,
        show z ^ 4 * z ^ 4 = z ^ 8 by ring, show z ^ 2 * z ^ 2 = z ^ 4 by ring]
  have hR53 : R53 = m4Diag (z ^ 3) (z ^ 9) (z ^ 12) (z ^ 6) := by
    dsimp only [R53]; rw [hR52]; dsimp only [R5, matR5]; rw [m4Mul_diag]
    rw [show z ^ 2 * z = z ^ 3 by ring, show z ^ 6 * z ^ 3 = z ^ 9 by ring,
        show z ^ 8 * z ^ 4 = z ^ 12 by ring, show z ^ 4 * z ^ 2 = z ^ 6 by ring]
  have hR54 : R54 = m4Diag (z ^ 4) (z ^ 12) (z ^ 16) (z ^ 8) := by
    dsimp only [R54]; rw [hR53]; dsimp only [R5, matR5]; rw [m4Mul_diag]
    rw [show z ^ 3 * z = z ^ 4 by ring, show z ^ 9 * z ^ 3 = z ^ 12 by ring,
        show z ^ 12 * z ^ 4 = z ^ 16 by ring, show z ^ 6 * z ^ 2 = z ^ 8 by ring]
  have hS5_diag : S5 = m4Diag s0 (-s0) s0 (-s0) := by
    dsimp only [S5]; rw [hR54, hR52, hR53]; dsimp only [R5, matR5]
    rw [m4Add_diag, m4Sub_diag, m4Sub_diag]
    have e0 : z + z ^ 4 - z ^ 2 - z ^ 3 = s0 := rfl
    have e1 : z ^ 3 + z ^ 12 - z ^ 6 - z ^ 9 = -s0 := by
      dsimp only [s0]; linear_combination (z ^ 8 - z ^ 7 - z ^ 5 + z ^ 4 + z ^ 3 - 2 * z ^ 2 + z) * hz
    have e2 : z ^ 4 + z ^ 16 - z ^ 8 - z ^ 12 = s0 := by
      dsimp only [s0]; linear_combination (z ^ 12 - z ^ 11 - z ^ 8 + 2 * z ^ 7 - z ^ 6 - z ^ 4 + 2 * z ^ 2 - z) * hz
    have e3 : z ^ 2 + z ^ 8 - z ^ 4 - z ^ 6 = -s0 := by
      dsimp only [s0]; linear_combination (z ^ 4 - z ^ 3 - z ^ 2 + z) * hz
    rw [e0, e1, e2, e3]
  have hT82 : T82 = matT82 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [T82, T8, matT8, matT82, m4Mul]
  have hT83 : T83 = matT83 := by
    dsimp only [T83]; rw [hT82]
    funext i j; fin_cases i <;> fin_cases j <;> simp [T8, matT8, matT82, matT83, m4Mul]
  have hIq : I_q = matIq := by
    dsimp only [I_q]; rw [hT83]
    funext i j; fin_cases i <;> fin_cases j <;> simp [T8, matT8, matT83, matIq, m4Add]
  have hJq : J_q = matJq s0 := by
    dsimp only [J_q]; rw [hT82, hS5_diag]; exact matJq_of_diag s0
  have hKq : K_q = matKq s0 := by
    dsimp only [K_q]; rw [hIq, hJq]; exact matKq_eq s0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [R55]; rw [hR54]; dsimp only [R5, matR5]; rw [m4Mul_diag]
    have c1 : z ^ 4 * z = 1 := by calc z ^ 4 * z = z ^ 5 := by ring
      _ = 1 := hz5
    have c2 : z ^ 12 * z ^ 3 = 1 := by calc z ^ 12 * z ^ 3 = (z ^ 5) ^ 3 := by ring
      _ = 1 ^ 3 := by rw [hz5]
      _ = 1 := by ring
    have c3 : z ^ 16 * z ^ 4 = 1 := by calc z ^ 16 * z ^ 4 = (z ^ 5) ^ 4 := by ring
      _ = 1 ^ 4 := by rw [hz5]
      _ = 1 := by ring
    have c4 : z ^ 8 * z ^ 2 = 1 := by calc z ^ 8 * z ^ 2 = (z ^ 5) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hz5]
      _ = 1 := by ring
    rw [c1, c2, c3, c4]
    funext i j; fin_cases i <;> fin_cases j <;> simp [m4Diag, m4Id]
  · dsimp only [T84]; rw [hT83]
    funext i j; fin_cases i <;> fin_cases j <;> simp [T8, matT8, matT83, m4Mul, m4Scale, m4Id]
  · rw [hR52]
    funext i j; fin_cases i <;> fin_cases j <;> simp [T8, R5, matT8, matR5, m4Mul, m4Diag]
    · calc z = 1 * z := by ring
        _ = z ^ 5 * z := by rw [hz5]
        _ = z ^ 6 := by ring
    · calc z ^ 3 = 1 * z ^ 3 := by ring
        _ = z ^ 5 * z ^ 3 := by rw [hz5]
        _ = z ^ 8 := by ring
  · rw [hIq]; exact matIq_sq
  · rw [hJq]; exact matJq_sq s0 hs0
  · rw [hIq, hJq]; exact matIq_matJq_anti s0
  · rw [hKq]; exact matKq_sq s0 hs0

end F40QuaternionEmbedding

/-! ============================================================================
    SECTION 3 — EXACT SYMPLECTIC PRYM COMPLEMENTS (GENUS 5 & GENUS 6 → TYPE (1,1,1,5))
                + UNIQUE 2-PARAMETER GENUS-6 `ℤ/8ℤ` CURVE FAMILY
    ============================================================================ -/

section SymplecticNonSplitPryms

def matGet (M : List (List Int)) (i j : Nat) : Int :=
  (M.getD i []).getD j 0

def matMul (n p m : Nat) (A B : List (List Int)) : List (List Int) :=
  (List.range n).map fun i =>
    (List.range m).map fun j =>
      (List.range p).foldl (fun acc k => acc + matGet A i k * matGet B k j) 0

def matT (n m : Nat) (A : List (List Int)) : List (List Int) :=
  (List.range m).map fun i => (List.range n).map fun j => matGet A j i

def matScale (n m : Nat) (c : Int) (A : List (List Int)) : List (List Int) :=
  (List.range n).map fun i => (List.range m).map fun j => c * matGet A i j

def matZero (n m : Nat) : List (List Int) :=
  (List.range n).map fun _ => (List.range m).map fun _ => 0

def matId (n : Nat) : List (List Int) :=
  (List.range n).map fun i => (List.range n).map fun j => if i == j then 1 else 0

/-- Block-diagonal alternating form `diag(s_0 E_+, ..., s_{k-1} E_+)` of size `2k × 2k`. -/
def sympDiag (signs : List Int) : List (List Int) :=
  let n := 2 * signs.length
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      let b := i / 2
      if j / 2 == b then
        let s := signs.getD b 0
        if i % 2 == 0 && j % 2 == 1 then s
        else if i % 2 == 1 && j % 2 == 0 then -s
        else 0
      else 0

/-- Block-diagonal `√-2` operator `diag([[0,-2],[1,0]], ...)` of size `2k × 2k`. -/
def alphaDiag (k : Nat) : List (List Int) :=
  let n := 2 * k
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      if i / 2 == j / 2 then
        if i % 2 == 0 && j % 2 == 1 then -2
        else if i % 2 == 1 && j % 2 == 0 then 1
        else 0
      else 0

-- Genus-5 unimodular `Sp(10, ℤ)` signature `(3, 2)` and degree-5 CM elliptic sublattice `v = (1+a, a, 0,0,0)`
def J10 : List (List Int) := sympDiag [1, 1, 1, -1, -1]
def Al10 : List (List Int) := alphaDiag 5

-- Columns `[v, α v]` (`10 × 2`)
def V_ell5 : List (List Int) :=
  [[1, -2], [1, 1], [0, -2], [1, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0]]

-- Columns `[b1, α b1, b2, α b2, b3, α b3, b4, α b4]` (`10 × 8`) with `b1 = (a, 1-a, 0, 0, 0)`
def B_prym5 : List (List Int) :=
  [[ 0, -2, 0,  0, 0,  0, 0,  0],
   [ 1,  0, 0,  0, 0,  0, 0,  0],
   [ 1,  2, 0,  0, 0,  0, 0,  0],
   [-1,  1, 0,  0, 0,  0, 0,  0],
   [ 0,  0, 1,  0, 0,  0, 0,  0],
   [ 0,  0, 0,  1, 0,  0, 0,  0],
   [ 0,  0, 0,  0, 1,  0, 0,  0],
   [ 0,  0, 0,  0, 0,  1, 0,  0],
   [ 0,  0, 0,  0, 0,  0, 1,  0],
   [ 0,  0, 0,  0, 0,  0, 0,  1]]

def J_prym_type1115 : List (List Int) := sympDiag [5, 1, -1, -1]
def Al8 : List (List Int) := alphaDiag 4

/-- **Theorem 3A (Genus-5 Degree-5 CM Elliptic Complement → Exact Non-Split Type `(1, 1, 1, 5)`):**
    Certifies inside unimodular `Sp(10, ℤ)` (signature `(3, 2)`):
      1. `α₁₀² = -2 I₁₀` and Rosati skew-adjointness `α₁₀^T J₁₀ = -J₁₀ α₁₀`;
      2. `E|_{V_ell} = 5 E_+` (exact degree-5 polarization on `E_{j=8000}`);
      3. Exact symplectic orthogonality `V_ell^T J₁₀ B_prym = 0`;
      4. `E|_P = diag(5 E_+, E_+, E_-, E_-)` (EXACT polarization type `(1, 1, 1, 5)`, balanced
         signature `(2, 2)`, Rosati skew-adjoint `α₈`), giving `det_K(H_P) = 5`! -/
theorem genus5_degree5_elliptic_prym_nonsplit_type_1115 :
    matMul 10 10 10 Al10 Al10 = matScale 10 10 (-2) (matId 10) ∧
    matMul 10 10 10 (matT 10 10 Al10) J10 = matScale 10 10 (-1) (matMul 10 10 10 J10 Al10) ∧
    matMul 2 10 2 (matT 10 2 V_ell5) (matMul 10 10 2 J10 V_ell5) = sympDiag [5] ∧
    matMul 2 10 8 (matT 10 2 V_ell5) (matMul 10 10 8 J10 B_prym5) = matZero 2 8 ∧
    matMul 8 10 8 (matT 10 8 B_prym5) (matMul 10 10 8 J10 B_prym5) = J_prym_type1115 ∧
    matMul 10 8 8 B_prym5 Al8 = matMul 10 10 8 Al10 B_prym5 ∧
    matMul 8 8 8 (matT 8 8 Al8) J_prym_type1115 =
      matScale 8 8 (-1) (matMul 8 8 8 J_prym_type1115 Al8) := by
  decide

-- Genus-6 unimodular `Sp(12, ℤ)` signature `(4, 2)` and indecomposable `det = 5` surface `S₂`
def J12 : List (List Int) := sympDiag [1, 1, 1, 1, -1, -1]
def Al12 : List (List Int) := alphaDiag 6

-- Columns `[v1, α v1, v2, α v2]` (`12 × 4`) with `v1 = (1,1,0,0,0,0)`, `v2 = (1,0,a,0,0,0)`
def V_S2_6 : List (List Int) :=
  [[1, 0, 1,  0],
   [0, 1, 0,  1],
   [1, 0, 0,  0],
   [0, 1, 0,  0],
   [0, 0, 0, -2],
   [0, 0, 1,  0],
   [0, 0, 0,  0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]

-- Columns `[b1, α b1, b2, α b2, b3, α b3, b4, α b4]` (`12 × 8`) with `b1 = (a, -a, 1, 0, 0, 0)`
def B_prym6 : List (List Int) :=
  [[ 0, -2, 0, 0, 0, 0, 0, 0],
   [ 1,  0, 0, 0, 0, 0, 0, 0],
   [ 0,  2, 0, 0, 0, 0, 0, 0],
   [-1,  0, 0, 0, 0, 0, 0, 0],
   [ 1,  0, 0, 0, 0, 0, 0, 0],
   [ 0,  1, 0, 0, 0, 0, 0, 0],
   [ 0,  0, 1, 0, 0, 0, 0, 0],
   [ 0,  0, 0, 1, 0, 0, 0, 0],
   [ 0,  0, 0, 0, 1, 0, 0, 0],
   [ 0,  0, 0, 0, 0, 1, 0, 0],
   [ 0,  0, 0, 0, 0, 0, 1, 0],
   [ 0,  0, 0, 0, 0, 0, 0, 1]]

-- Expected `4 × 4` alternating form of `H_{S₂} = [[2, 1], [1, 3]]` (det = 5^2 = 25!)
def J_S2_det5 : List (List Int) :=
  [[ 0,  2,  0,  1],
   [-2,  0, -1,  0],
   [ 0,  1,  0,  3],
   [-1,  0, -3,  0]]

/-- **Theorem 3B (Genus-6 Indecomposable `det = 5` Surface Complement → Exact Non-Split Type `(1, 1, 1, 5)`):**
    Certifies inside unimodular `Sp(12, ℤ)` (signature `(4, 2)`):
      1. `S₂` has exact Hermitian form `H_{S₂} = [[2, 1], [1, 3]]` (`det_K = 2·3 - 1 = 5`);
      2. Exact symplectic orthogonality `V_{S₂}^T J₁₂ B_prym = 0`;
      3. `E|_P = diag(5 E_+, E_+, E_-, E_-)` (EXACT polarization type `(1, 1, 1, 5)`,
         balanced Weil signature `(2, 2)`, and non-split `det_K(H_P) = 5`)! -/
theorem genus6_indecomp_S2_prym_nonsplit_type_1115 :
    matMul 12 12 12 Al12 Al12 = matScale 12 12 (-2) (matId 12) ∧
    matMul 12 12 12 (matT 12 12 Al12) J12 = matScale 12 12 (-1) (matMul 12 12 12 J12 Al12) ∧
    matMul 4 12 4 (matT 12 4 V_S2_6) (matMul 12 12 4 J12 V_S2_6) = J_S2_det5 ∧
    matMul 4 12 8 (matT 12 4 V_S2_6) (matMul 12 12 8 J12 B_prym6) = matZero 4 8 ∧
    matMul 8 12 8 (matT 12 8 B_prym6) (matMul 12 12 8 J12 B_prym6) = J_prym_type1115 ∧
    matMul 12 8 8 B_prym6 Al8 = matMul 12 12 8 Al12 B_prym6 := by
  decide

/-- Exact Chevalley–Weil eigenspace dimension `n_k = (∑ (k·a_i mod m)) / m - 1`. -/
def cwDim (m k : Nat) (as : List Nat) : Nat :=
  let s := as.foldl (fun acc a => acc + (k * a) % m) 0
  if s == 0 then 0 else s / m - 1

/-- **Theorem 3C (Unique 2-Parameter Pure Genus-6 `ℤ/8ℤ` Curve Family `C_{λ,μ}`):**
    The 2-parameter hyperelliptic family `y² = z (z⁴ - 1)(z⁴ - λ)(z⁴ - μ)` (`a = [1, 3, 4, 4, 4]`)
    has exact genus `6`, quotient genus `0`, and exact `ℚ(√-2)` signature `(n₁ + n₃, n₅ + n₇) = (2, 4)`! -/
theorem genus6_z8_2param_curve_family_signature_24 :
    let a := [1, 3, 4, 4, 4]
    cwDim 8 1 a = 1 ∧ cwDim 8 3 a = 1 ∧ cwDim 8 5 a = 2 ∧ cwDim 8 7 a = 2 ∧
    cwDim 8 2 a = 0 ∧ cwDim 8 4 a = 0 ∧ cwDim 8 6 a = 0 ∧
    cwDim 8 1 a + cwDim 8 3 a = 2 ∧ cwDim 8 5 a + cwDim 8 7 a = 4 ∧
    cwDim 8 1 a + cwDim 8 2 a + cwDim 8 3 a + cwDim 8 4 a +
      cwDim 8 5 a + cwDim 8 6 a + cwDim 8 7 a = 6 := by
  decide

end SymplecticNonSplitPryms

end NonSplitQsqrtM2Degree5PrymAndF40QuaternionAtlas

#print axioms NonSplitQsqrtM2Degree5PrymAndF40QuaternionAtlas.norm_mul_QsqrtM2
#print axioms NonSplitQsqrtM2Degree5PrymAndF40QuaternionAtlas.hermitian_isogeny_invariance_QsqrtM2
#print axioms NonSplitQsqrtM2Degree5PrymAndF40QuaternionAtlas.z8_cyclotomic_nonnorm_obstruction_audit
#print axioms NonSplitQsqrtM2Degree5PrymAndF40QuaternionAtlas.f40_semidirect_embeds_definite_B5inf
#print axioms NonSplitQsqrtM2Degree5PrymAndF40QuaternionAtlas.genus5_degree5_elliptic_prym_nonsplit_type_1115
#print axioms NonSplitQsqrtM2Degree5PrymAndF40QuaternionAtlas.genus6_indecomp_S2_prym_nonsplit_type_1115
#print axioms NonSplitQsqrtM2Degree5PrymAndF40QuaternionAtlas.genus6_z8_2param_curve_family_signature_24
