/-! ## Section 7: Gauss–Manin Mixed-Type Wronskian Rank Certificates (`surv = 0`) -/

section GaussManinMixedRank

variable {K : Type*} [Field K]

/-- Type 1 (`(1,1,1,1,1)`) 5×5 diagonal Wronskian `diag(1, 6, 36, 216, 1296)`. -/
def wronskianT1 : Matrix (Fin 5) (Fin 5) K :=
  Matrix.diagonal fun i => (6 : K) ^ i.val

/-- Type 2 (`(0,1,2,1,0)`) cleared-denominator reduced 3×3 Wronskian block (after row 0 = `[1,0,0,0]`). -/
def wronskianT2_red (ψ : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 6
    | 0, _ => 0
    | 1, 2 => 36
    | 1, _ => 0
    | _, 0 => -96 * ψ ^ 4
    | _, 1 => -6 * ψ
    | _, _ => -324 * ψ ^ 5

/-- Type 3 (`(0,1,2,1,0)`) cleared-denominator reduced 3×3 Wronskian block (after row 0 = `[1,0,0,0]`). -/
def wronskianT3_red (ψ : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 6
    | 0, _ => 0
    | 1, 0 => 0
    | 1, 1 => 6 * ψ
    | 1, _ => 36 * ψ ^ 2
    | _, 0 => -42 * ψ ^ 4
    | _, 1 => -6 * (6 * ψ ^ 6 + 1)
    | _, _ => -108 * ψ * (2 * ψ ^ 6 + 1)

/-- Types 4 & 9 (`(0,1,1,1,0)`) 3×3 Wronskian. -/
def wronskianT4_T9 : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => 6
    | 2, 2 => 36
    | _, _ => 0

/-- Type 5 (`(0,1,1,1,0)`) 3×3 Wronskian. -/
def wronskianT5 (ψ : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => 6 * ψ
    | 2, 1 => 6
    | 2, 2 => 36 * ψ
    | _, _ => 0

/-- Type 6 (`(0,1,1,1,0)`) 3×3 Wronskian. -/
def wronskianT6 (ψ : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => 6
    | 2, 2 => 36 * ψ
    | _, _ => 0

/-- Type 7 (`(0,1,1,1,0)`) 3×3 Wronskian (pure 2nd-order obstruction: `det = 216 ψ³`). -/
def wronskianT7 (ψ : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => 6 * ψ
    | 2, 1 => 6
    | 2, 2 => 36 * ψ ^ 2
    | _, _ => 0

/-- Type 12 (`(0,1,1,0,0)`) 2×2 Wronskian. -/
def wronskianT12 : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => 6
    | _, _ => 0

/-- Type 13 (`(0,0,1,1,0)`) cleared-denominator 2×2 Wronskian (row 1 cleared by `3(ψ⁶ - 1)`). -/
def wronskianT13 (ψ : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 0
    | 0, _ => 1
    | _, 0 => -8 * ψ ^ 4
    | _, _ => -27 * ψ ^ 5

/--
**All 10 Mixed-Type Wronskian Full-Rank Theorem.**
Over a field of characteristic different from 2 and 3, each of the listed
reduced blocks has nonzero determinant whenever `ψ ≠ 0`.
-/
theorem gauss_manin_all_10_mixed_wronskians_ne_zero
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {ψ : K} (hψ : ψ ≠ 0) :
    Matrix.det (wronskianT1 (K := K)) ≠ 0 ∧
    Matrix.det (wronskianT2_red ψ) ≠ 0 ∧
    Matrix.det (wronskianT3_red ψ) ≠ 0 ∧
    Matrix.det (wronskianT4_T9 (K := K)) ≠ 0 ∧
    Matrix.det (wronskianT5 ψ) ≠ 0 ∧
    Matrix.det (wronskianT6 ψ) ≠ 0 ∧
    Matrix.det (wronskianT7 ψ) ≠ 0 ∧
    Matrix.det (wronskianT12 (K := K)) ≠ 0 ∧
    Matrix.det (wronskianT13 ψ) ≠ 0 := by
  have h6 : (6 : K) ≠ 0 := by
    have hmul : (6 : K) = 2 * 3 := by norm_num
    rw [hmul]
    exact mul_ne_zero h2 h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : Matrix.det (wronskianT1 (K := K)) = (6 : K) ^ 10 := by
      unfold wronskianT1
      rw [Matrix.det_diagonal]
      simp [Fin.prod_univ_succ] <;> ring
    rw [hd]
    exact pow_ne_zero 10 h6
  · have hd : Matrix.det (wronskianT2_red ψ) = (6 : K) ^ 4 * ψ := by
      rw [Matrix.det_fin_three]
      simp only [wronskianT2_red, Matrix.of_apply]
      ring
    rw [hd]
    exact mul_ne_zero (pow_ne_zero 4 h6) hψ
  · have hd : Matrix.det (wronskianT3_red ψ) = -(2 * (6 : K) ^ 4 * ψ ^ 2) := by
      rw [Matrix.det_fin_three]
      simp only [wronskianT3_red, Matrix.of_apply]
      ring
    rw [hd]
    exact neg_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 4 h6)) (pow_ne_zero 2 hψ))
  · have hd : Matrix.det (wronskianT4_T9 (K := K)) = (6 : K) ^ 3 := by
      rw [Matrix.det_fin_three]
      simp only [wronskianT4_T9, Matrix.of_apply]
      ring
    rw [hd]
    exact pow_ne_zero 3 h6
  · have hd : Matrix.det (wronskianT5 ψ) = (6 : K) ^ 3 * ψ ^ 2 := by
      rw [Matrix.det_fin_three]
      simp only [wronskianT5, Matrix.of_apply]
      ring
    rw [hd]
    exact mul_ne_zero (pow_ne_zero 3 h6) (pow_ne_zero 2 hψ)
  · have hd : Matrix.det (wronskianT6 ψ) = (6 : K) ^ 3 * ψ := by
      rw [Matrix.det_fin_three]
      simp only [wronskianT6, Matrix.of_apply]
      ring
    rw [hd]
    exact mul_ne_zero (pow_ne_zero 3 h6) hψ
  · have hd : Matrix.det (wronskianT7 ψ) = (6 : K) ^ 3 * ψ ^ 3 := by
      rw [Matrix.det_fin_three]
      simp only [wronskianT7, Matrix.of_apply]
      ring
    rw [hd]
    exact mul_ne_zero (pow_ne_zero 3 h6) (pow_ne_zero 3 hψ)
  · have hd : Matrix.det (wronskianT12 (K := K)) = 6 := by
      rw [Matrix.det_fin_two]
      simp only [wronskianT12, Matrix.of_apply]
      ring
    rw [hd]
    exact h6
  · have hd : Matrix.det (wronskianT13 ψ) = (2 : K) ^ 3 * ψ ^ 4 := by
      rw [Matrix.det_fin_two]
      simp only [wronskianT13, Matrix.of_apply]
      ring
    rw [hd]
    exact mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 4 hψ)

end GaussManinMixedRank
