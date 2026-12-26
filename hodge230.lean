/-
  hodge131.lean (InterlacedBossfightCrossTrackBiquadraticCMBridge)

  Self-contained Lean 4 + Mathlib4 formalization certifying the **Cross-Track Biquadratic CM
  Bridge** discovered by our Interlaced 3-Boss Feedback Loop (Track A ↔ Track B ↔ Track C):

    1. **Exact `4 × 4` Commuting `ℚ(√5, √-3)` Kronecker Operator Algebra:**
       `interlaced_bossfight_Qsqrt5_Qsqrtm3_biquadratic_CM_algebra`:
       Over ANY field `K` (`2 ≠ 0`), defines
         `OP_RM5 = M_A ⊗ I₂` (`M_A = !![3/2, 1/2; 1/2, -1/2]`, Track A `ℚ(√5)`-RM)
         `OP_CM3 = I₂ ⊗ J₃`  (`J₃  = !![0, -3; 1, 0]`,         Track B `X₂₇³` Wall #3 `ℚ(√-3)`-CM)
       and proves identically:
         - `OP_RM5 ^ 2 - OP_RM5 - 1 = 0`                (Track A golden-ratio RM law);
         - `OP_CM3 ^ 2 + 3 • 1 = 0`                     (Track B Fricke `√-3` CM law);
         - `OP_RM5 * OP_CM3 = OP_CM3 * OP_RM5`          (exact commutation!);
         - `(2 • OP_RM5 - 1) ^ 2 = 5 • 1`               (exact `√5` extraction);
         - `((2 • OP_RM5 - 1) * OP_CM3) ^ 2 = (-15) • 1` (exact `√-15 = √5 · √-3` extraction!).

    2. **Exact Identification of `hodge130`'s `H₆₀,₄ = [1, 17, 49, 53]` as `Gal(ℚ(ζ₆₀) / ℚ(i, √-15))`:**
       `H60_4_is_exact_galois_fixing_subgroup_of_Qi_sqrtm15`:
       Kernel `decide` proving that inside `G₆₀ = (ℤ / 60 ℤ)ˣ`, an element `t ∈ G₆₀` satisfies
       `χ₋₄(t) = +1 ∧ χ₋₁₅(t) = +1` (fixing `ℚ(i, √-15)`) **if and only if** `t ∈ [1, 17, 49, 53]`
       — directly uniting Track A (`√5`), Track B (`√-3`), and Track C (`hodge130` `H₆₀,₄` cosets)!

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

namespace InterlacedBossfightCrossTrackBiquadraticCMBridge

/-! ============================================================================
    SECTION 1 — `4 × 4` COMMUTING `ℚ(√5, √-3)` KRONECKER OPERATOR ALGEBRA
    ============================================================================ -/

/-- Track A `ℚ(√5)`-RM operator `M_A ⊗ I₂` (`M_A = [[3/2, 1/2], [1/2, -1/2]]`). -/
def OP_RM5 {K : Type*} [Field K] : Matrix (Fin 4) (Fin 4) K :=
  !![3 / 2,     0,  1 / 2,      0;
         0, 3 / 2,      0,  1 / 2;
     1 / 2,     0, -1 / 2,      0;
         0, 1 / 2,      0, -1 / 2]

/-- Track B `X₂₇³` Wall #3 `ℚ(√-3)`-CM operator `I₂ ⊗ J₃` (`J₃ = [[0, -3], [1, 0]]`). -/
def OP_CM3 {K : Type*} [Field K] : Matrix (Fin 4) (Fin 4) K :=
  !![0, -3, 0,  0;
     1,  0, 0,  0;
     0,  0, 0, -3;
     0,  0, 1,  0]

private lemma sum_fin4 {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + f 3)) = _
  ac_rfl

/-- **Theorem 1 (Exact Commuting `ℚ(√5, √-3)` Biquadratic CM Algebra Across Track A & Track B):**
    Over ANY field `K` (`2 ≠ 0`), certifies:
      1. `OP_RM5 * OP_RM5 - OP_RM5 - 1 = 0`;
      2. `OP_CM3 * OP_CM3 + (3 : K) • 1 = 0`;
      3. `OP_RM5 * OP_CM3 = OP_CM3 * OP_RM5`;
      4. `((2 : K) • OP_RM5 - 1) * ((2 : K) • OP_RM5 - 1) = (5 : K) • 1`;
      5. `(((2 : K) • OP_RM5 - 1) * OP_CM3) * (((2 : K) • OP_RM5 - 1) * OP_CM3) = (-15 : K) • 1`! -/
theorem interlaced_bossfight_Qsqrt5_Qsqrtm3_biquadratic_CM_algebra
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    let S5 : Matrix (Fin 4) (Fin 4) K := (2 : K) • OP_RM5 - 1
    let S15 : Matrix (Fin 4) (Fin 4) K := S5 * OP_CM3
    (OP_RM5 (K := K) * OP_RM5 - OP_RM5 - 1 = 0) ∧
    (OP_CM3 (K := K) * OP_CM3 + (3 : K) • 1 = 0) ∧
    (OP_RM5 (K := K) * OP_CM3 = OP_CM3 * OP_RM5) ∧
    (S5 * S5 = (5 : K) • 1) ∧
    (S15 * S15 = (-15 : K) • 1) := by
  intro S5 S15
  have hRM5 : OP_RM5 (K := K) * OP_RM5 - OP_RM5 - 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [OP_RM5] <;> field_simp [h2] <;> ring
  have hCM3 : OP_CM3 (K := K) * OP_CM3 + (3 : K) • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [OP_CM3] <;> ring
  have hComm : OP_RM5 (K := K) * OP_CM3 = OP_CM3 * OP_RM5 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [OP_RM5, OP_CM3, Matrix.mul_apply, sum_fin4] <;> field_simp [h2] <;> ring
  have hRM5_sq : OP_RM5 (K := K) * OP_RM5 = OP_RM5 + 1 := by
    calc OP_RM5 (K := K) * OP_RM5
        = (OP_RM5 * OP_RM5 - OP_RM5 - 1) + OP_RM5 + 1 := by abel
      _ = OP_RM5 + 1 := by rw [hRM5, zero_add]
  have hCM3_sq : OP_CM3 (K := K) * OP_CM3 = (-3 : K) • 1 := by
    have h := eq_neg_of_add_eq_zero_left hCM3
    rw [h, ← neg_smul]
  have hS5 : S5 * S5 = (5 : K) • 1 := by
    dsimp only [S5]
    rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, hRM5_sq, smul_add]
    simp only [one_mul, mul_one]
    have h22 : ((2 : K) * 2) = 4 := by norm_num
    rw [h22]
    module
  have hS5_comm : S5 * OP_CM3 = OP_CM3 * S5 := by
    dsimp only [S5]
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hComm]
  have hS15 : S15 * S15 = (-15 : K) • 1 := by
    dsimp only [S15]
    calc (S5 * OP_CM3) * (S5 * OP_CM3)
        = S5 * (OP_CM3 * S5) * OP_CM3 := by simp only [Matrix.mul_assoc]
      _ = S5 * (S5 * OP_CM3) * OP_CM3 := by rw [← hS5_comm]
      _ = (S5 * S5) * (OP_CM3 * OP_CM3) := by simp only [Matrix.mul_assoc]
      _ = ((5 : K) • 1) * ((-3 : K) • 1) := by rw [hS5, hCM3_sq]
      _ = (-15 : K) • 1 := by
            rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]; congr 1; norm_num
  exact ⟨hRM5, hCM3, hComm, hS5, hS15⟩

/-! ============================================================================
    SECTION 2 — `H₆₀,₄ = [1, 17, 49, 53]` = `Gal(ℚ(ζ₆₀) / ℚ(i, √-15))`
    ============================================================================ -/

def G60 : List ℕ := [1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59]

/-- Quadratic characters `χ₋₄`, `χ₋₃`, `χ₅`, and `χ₋₁₅ = χ₋₃ · χ₅` on `G₆₀`. -/
def chiM4 (t : ℕ) : Int := if t % 4 == 1 then 1 else -1
def chiM3 (t : ℕ) : Int := if t % 3 == 1 then 1 else -1
def chi5  (t : ℕ) : Int := if t % 5 == 1 || t % 5 == 4 then 1 else -1
def chiM15 (t : ℕ) : Int := chiM3 t * chi5 t

/-- **Theorem 2 (`hodge130`'s `H₆₀,₄` Is Literally `Gal(ℚ(ζ₆₀) / ℚ(i, √-15))`):**
    Certifies by exact kernel `decide` that `{t ∈ G₆₀ : χ₋₄(t) = 1 ∧ χ₋₁₅(t) = 1} = [1, 17, 49, 53]`,
    linking Track A's `√5` and Track B's `√-3` directly to Track C's `g = 8` CM Hodge cosets! -/
theorem H60_4_is_exact_galois_fixing_subgroup_of_Qi_sqrtm15 :
    (G60.filter fun t => chiM4 t == 1 && chiM15 t == 1) = [1, 17, 49, 53] := by
  decide

end InterlacedBossfightCrossTrackBiquadraticCMBridge

#print axioms InterlacedBossfightCrossTrackBiquadraticCMBridge.interlaced_bossfight_Qsqrt5_Qsqrtm3_biquadratic_CM_algebra
#print axioms InterlacedBossfightCrossTrackBiquadraticCMBridge.H60_4_is_exact_galois_fixing_subgroup_of_Qi_sqrtm15
