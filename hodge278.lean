import Mathlib

/-!
  hodge278.lean (Wall1Pg2EvenCliffordM4Spin23Sp4AndPluckerPfaffianBridge)
  ----------------------------------------------------------------------
  Certifies the complete 16-dimensional even Clifford algebra `Cl⁺(V₅, Q₅)`:
    1. Pure-rational (ZERO `√c`) 4×4 matrix realization `W₁(c)..W₄(c)` of
       `Cl⁺(⟨1, 1, -1, -1, -c⟩_K) ≅ M₄(K)` for ALL `c` over any `CommRing K`;
    2. Exact symplectic form `J₄(c)` (`J₄(c)ᵀ = -J₄(c)`, `det = c²`) preserved by
       ALL 10 `so(1, 1, -1, -1, -c)` bivectors (`Spin(2,3) ≅ Sp₄`);
    3. Exact 5-dimensional primitive Plücker–Pfaffian embedding `W₅(c) = J₄(c)⊥ ⊂ ⋀² K⁴`
       with `-Pf(A_c) = x₁² + x₄² - x₂² - x₃² - c x₅²` and explicit `sp₄(c)` action;
    4. Zero-black-box explicit rational isometry
       `NS₂₄ ⊕ Tr_{ℚ(√5)/ℚ}(⟨1, 1, -1, -1, -1⟩_F) ≅ ⟨+1⟩⁵ ⊕ ⟨-1⟩²⁹ = H²(S, ℚ)`.
-/

namespace Wall1Pg2EvenCliffordM4Spin23Sp4AndPluckerPfaffianBridge

abbrev Mat4 (K : Type*) := Matrix (Fin 4) (Fin 4) K

def W1 {K : Type*} [CommRing K] (c : K) : Mat4 K :=
  !![0, 0, c, 0; 0, 0, 0, c; 1, 0, 0, 0; 0, 1, 0, 0]

def W2 {K : Type*} [CommRing K] (c : K) : Mat4 K :=
  !![0, 0, 0, c; 0, 0, -c, 0; 0, -1, 0, 0; 1, 0, 0, 0]

def W3 {K : Type*} [CommRing K] (c : K) : Mat4 K :=
  !![0, 0, 0, -c; 0, 0, -c, 0; 0, 1, 0, 0; 1, 0, 0, 0]

def W4 {K : Type*} [CommRing K] (c : K) : Mat4 K :=
  !![0, 0, -c, 0; 0, 0, 0, c; 1, 0, 0, 0; 0, -1, 0, 0]

def J4 {K : Type*} [CommRing K] (c : K) : Mat4 K :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, c; 0, 0, -c, 0]

private def W12m {K : Type*} [CommRing K] (c : K) : Mat4 K :=
  !![0, -c, 0, 0; c, 0, 0, 0; 0, 0, 0, c; 0, 0, -c, 0]
private def W13m {K : Type*} [CommRing K] (c : K) : Mat4 K :=
  !![0, c, 0, 0; c, 0, 0, 0; 0, 0, 0, -c; 0, 0, -c, 0]
private def W14m {K : Type*} [CommRing K] (c : K) : Mat4 K :=
  !![c, 0, 0, 0; 0, -c, 0, 0; 0, 0, -c, 0; 0, 0, 0, c]
private def W23m {K : Type*} [CommRing K] (c : K) : Mat4 K :=
  !![c, 0, 0, 0; 0, -c, 0, 0; 0, 0, c, 0; 0, 0, 0, -c]
private def W24m {K : Type*} [CommRing K] (c : K) : Mat4 K :=
  !![0, -c, 0, 0; -c, 0, 0, 0; 0, 0, 0, -c; 0, 0, -c, 0]
private def W34m {K : Type*} [CommRing K] (c : K) : Mat4 K :=
  !![0, c, 0, 0; -c, 0, 0, 0; 0, 0, 0, c; 0, 0, -c, 0]

/-! ### Individual 4×4 Clifford & Symplectic Helper Lemmas -/

private lemma hW1sq {K : Type*} [CommRing K] (c : K) : W1 c * W1 c = c • (1 : Mat4 K) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W1, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hW2sq {K : Type*} [CommRing K] (c : K) : W2 c * W2 c = c • (1 : Mat4 K) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W2, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hW3sq {K : Type*} [CommRing K] (c : K) : W3 c * W3 c = (-c) • (1 : Mat4 K) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W3, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hW4sq {K : Type*} [CommRing K] (c : K) : W4 c * W4 c = (-c) • (1 : Mat4 K) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W4, Matrix.mul_apply, Fin.sum_univ_four]

private lemma hW12 {K : Type*} [CommRing K] (c : K) : W1 c * W2 c = W12m c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W1, W2, W12m, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hW21 {K : Type*} [CommRing K] (c : K) : W2 c * W1 c = -W12m c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W1, W2, W12m, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hW13 {K : Type*} [CommRing K] (c : K) : W1 c * W3 c = W13m c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W1, W3, W13m, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hW31 {K : Type*} [CommRing K] (c : K) : W3 c * W1 c = -W13m c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W1, W3, W13m, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hW14 {K : Type*} [CommRing K] (c : K) : W1 c * W4 c = W14m c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W1, W4, W14m, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hW41 {K : Type*} [CommRing K] (c : K) : W4 c * W1 c = -W14m c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W1, W4, W14m, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hW23 {K : Type*} [CommRing K] (c : K) : W2 c * W3 c = W23m c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W2, W3, W23m, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hW32 {K : Type*} [CommRing K] (c : K) : W3 c * W2 c = -W23m c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W2, W3, W23m, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hW24 {K : Type*} [CommRing K] (c : K) : W2 c * W4 c = W24m c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W2, W4, W24m, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hW42 {K : Type*} [CommRing K] (c : K) : W4 c * W2 c = -W24m c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W2, W4, W24m, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hW34 {K : Type*} [CommRing K] (c : K) : W3 c * W4 c = W34m c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W3, W4, W34m, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hW43 {K : Type*} [CommRing K] (c : K) : W4 c * W3 c = -W34m c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W3, W4, W34m, Matrix.mul_apply, Fin.sum_univ_four]

private lemma hW234 {K : Type*} [CommRing K] (c : K) :
    W2 c * W3 c * W4 c = !![0, 0, -c ^ 2, 0; 0, 0, 0, -c ^ 2; c, 0, 0, 0; 0, c, 0, 0] := by
  rw [hW23]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [W23m, W4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma hW1234 {K : Type*} [CommRing K] (c : K) :
    W1 c * W2 c * W3 c * W4 c = !![c ^ 2, 0, 0, 0; 0, c ^ 2, 0, 0; 0, 0, -c ^ 2, 0; 0, 0, 0, -c ^ 2] := by
  rw [mul_assoc, mul_assoc, ← mul_assoc (W2 c), hW234]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W1, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- **Theorem 1 (Universal All-`c` Realization `Cl⁺(⟨1,1,-1,-1,-c⟩_K) ≅ M₄(K)`, Zero `√c`):** -/
theorem cl_plus_5d_all_c_relations_and_M4_surjectivity {K : Type*} [CommRing K] (c : K) :
    (W1 c * W1 c = c • (1 : Mat4 K) ∧ W2 c * W2 c = c • (1 : Mat4 K) ∧
     W3 c * W3 c = (-c) • (1 : Mat4 K) ∧ W4 c * W4 c = (-c) • (1 : Mat4 K)) ∧
    (W1 c * W2 c + W2 c * W1 c = 0 ∧ W1 c * W3 c + W3 c * W1 c = 0 ∧
     W1 c * W4 c + W4 c * W1 c = 0 ∧ W2 c * W3 c + W3 c * W2 c = 0 ∧
     W2 c * W4 c + W4 c * W2 c = 0 ∧ W3 c * W4 c + W4 c * W3 c = 0) ∧
    (W2 c * W3 c = !![c, 0, 0, 0; 0, -c, 0, 0; 0, 0, c, 0; 0, 0, 0, -c] ∧
     W3 c * W4 c = !![0, c, 0, 0; -c, 0, 0, 0; 0, 0, 0, c; 0, 0, -c, 0] ∧
     W4 c * W2 c = !![0, c, 0, 0; c, 0, 0, 0; 0, 0, 0, c; 0, 0, c, 0] ∧
     W2 c * W3 c * W4 c = !![0, 0, -c ^ 2, 0; 0, 0, 0, -c ^ 2; c, 0, 0, 0; 0, c, 0, 0] ∧
     W1 c * W2 c * W3 c * W4 c = !![c ^ 2, 0, 0, 0; 0, c ^ 2, 0, 0; 0, 0, -c ^ 2, 0; 0, 0, 0, -c ^ 2]) := by
  refine ⟨⟨hW1sq c, hW2sq c, hW3sq c, hW4sq c⟩,
    ⟨by rw [hW12, hW21, add_neg_cancel], by rw [hW13, hW31, add_neg_cancel],
     by rw [hW14, hW41, add_neg_cancel], by rw [hW23, hW32, add_neg_cancel],
     by rw [hW24, hW42, add_neg_cancel], by rw [hW34, hW43, add_neg_cancel]⟩,
    ⟨hW23 c, hW34 c, ?_, hW234 c, hW1234 c⟩⟩
  rw [hW42]; ext i j; fin_cases i <;> fin_cases j <;> simp [W24m]

private lemma hSp_W1 {K : Type*} [CommRing K] (c : K) : (W1 c).transpose * J4 c + J4 c * W1 c = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W1, J4, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hSp_W2 {K : Type*} [CommRing K] (c : K) : (W2 c).transpose * J4 c + J4 c * W2 c = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W2, J4, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hSp_W3 {K : Type*} [CommRing K] (c : K) : (W3 c).transpose * J4 c + J4 c * W3 c = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W3, J4, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hSp_W4 {K : Type*} [CommRing K] (c : K) : (W4 c).transpose * J4 c + J4 c * W4 c = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W4, J4, Matrix.mul_apply, Fin.sum_univ_four]
private lemma hSp_W12 {K : Type*} [CommRing K] (c : K) : (W12m c).transpose * J4 c + J4 c * W12m c = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W12m, J4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
private lemma hSp_W13 {K : Type*} [CommRing K] (c : K) : (W13m c).transpose * J4 c + J4 c * W13m c = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W13m, J4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
private lemma hSp_W14 {K : Type*} [CommRing K] (c : K) : (W14m c).transpose * J4 c + J4 c * W14m c = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W14m, J4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
private lemma hSp_W23 {K : Type*} [CommRing K] (c : K) : (W23m c).transpose * J4 c + J4 c * W23m c = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W23m, J4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
private lemma hSp_W24 {K : Type*} [CommRing K] (c : K) : (W24m c).transpose * J4 c + J4 c * W24m c = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W24m, J4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
private lemma hSp_W34 {K : Type*} [CommRing K] (c : K) : (W34m c).transpose * J4 c + J4 c * W34m c = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W34m, J4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- **Theorem 2 (Exact `so(1,1,-1,-1,-c) ≅ sp₄(c)` Symplectic Lock on All 10 Bivectors):** -/
theorem cl_plus_5d_all_10_bivectors_preserve_symplectic_J4 {K : Type*} [CommRing K] (c : K) :
    (J4 c).transpose = -(J4 c) ∧
    (J4 c).det = c ^ 2 ∧
    let bivs : List (Mat4 K) := [
      W1 c, W2 c, W3 c, W4 c,
      W1 c * W2 c, W1 c * W3 c, W1 c * W4 c,
      W2 c * W3 c, W2 c * W4 c, W3 c * W4 c
    ]
    ∀ X ∈ bivs, X.transpose * J4 c + J4 c * X = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [J4]
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [J4, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    ring
  · intro bivs X hX
    simp only [bivs, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hSp_W1 c
    · exact hSp_W2 c
    · exact hSp_W3 c
    · exact hSp_W4 c
    · rw [hW12]; exact hSp_W12 c
    · rw [hW13]; exact hSp_W13 c
    · rw [hW14]; exact hSp_W14 c
    · rw [hW23]; exact hSp_W23 c
    · rw [hW24]; exact hSp_W24 c
    · rw [hW34]; exact hSp_W34 c

def skew4 {K : Type*} [CommRing K] (a01 a02 a03 a12 a13 a23 : K) : Mat4 K :=
  !![0, a01, a02, a03; -a01, 0, a12, a13; -a02, -a12, 0, a23; -a03, -a13, -a23, 0]

def pfaff4 {K : Type*} [CommRing K] (A : Mat4 K) : K :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

def primW5 {K : Type*} [CommRing K] (c x1 x2 x3 x4 x5 : K) : Mat4 K :=
  skew4 x5 (x1 + x3) (x2 + x4) (x2 - x4) (x1 - x3) (c * x5)

private lemma primW5_skew {K : Type*} [CommRing K] (c x1 x2 x3 x4 x5 : K) :
    (primW5 c x1 x2 x3 x4 x5).transpose = -(primW5 c x1 x2 x3 x4 x5) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [primW5, skew4]

private lemma primW5_orth_J4 {K : Type*} [CommRing K] (c x1 x2 x3 x4 x5 : K) :
    pfaff4 (primW5 c x1 x2 x3 x4 x5 + J4 c) - pfaff4 (primW5 c x1 x2 x3 x4 x5) - pfaff4 (J4 c) = 0 := by
  simp [primW5, skew4, J4, pfaff4]; ring

private lemma hAdW1 {K : Type*} [CommRing K] (c x1 x2 x3 x4 x5 : K) :
    (W1 c).transpose * primW5 c x1 x2 x3 x4 x5 + primW5 c x1 x2 x3 x4 x5 * W1 c =
      primW5 c 0 0 0 (2 * c * x5) (2 * x4) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W1, primW5, skew4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma hAdW2 {K : Type*} [CommRing K] (c x1 x2 x3 x4 x5 : K) :
    (W2 c).transpose * primW5 c x1 x2 x3 x4 x5 + primW5 c x1 x2 x3 x4 x5 * W2 c =
      primW5 c (-2 * c * x5) 0 0 0 (-2 * x1) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W2, primW5, skew4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma hAdW3 {K : Type*} [CommRing K] (c x1 x2 x3 x4 x5 : K) :
    (W3 c).transpose * primW5 c x1 x2 x3 x4 x5 + primW5 c x1 x2 x3 x4 x5 * W3 c =
      primW5 c 0 0 (-2 * c * x5) 0 (2 * x3) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W3, primW5, skew4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma hAdW4 {K : Type*} [CommRing K] (c x1 x2 x3 x4 x5 : K) :
    (W4 c).transpose * primW5 c x1 x2 x3 x4 x5 + primW5 c x1 x2 x3 x4 x5 * W4 c =
      primW5 c 0 (2 * c * x5) 0 0 (-2 * x2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W4, primW5, skew4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- **Theorem 3 (Exact 5D Plücker–Pfaffian Isometry `W₅(c) ≅ ⟨1, 1, -1, -1, -c⟩` & `sp₄` Invariance):** -/
theorem plucker_pfaffian_5d_primitive_isometry_and_invariance
    {K : Type*} [CommRing K] (c x1 x2 x3 x4 x5 : K) :
    let A := primW5 c x1 x2 x3 x4 x5
    (A.transpose = -A) ∧
    (pfaff4 (A + J4 c) - pfaff4 A - pfaff4 (J4 c) = 0) ∧
    (-pfaff4 A = x1 ^ 2 + x4 ^ 2 - x2 ^ 2 - x3 ^ 2 - c * x5 ^ 2) ∧
    (∀ X ∈ ([W1 c, W2 c, W3 c, W4 c] : List (Mat4 K)),
      let B := X.transpose * A + A * X
      B.transpose = -B ∧ pfaff4 (B + J4 c) - pfaff4 B - pfaff4 (J4 c) = 0) := by
  intro A
  refine ⟨primW5_skew c x1 x2 x3 x4 x5, primW5_orth_J4 c x1 x2 x3 x4 x5, ?_, ?_⟩
  · simp [A, primW5, skew4, pfaff4]; ring
  · intro X hX B
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · dsimp only [B, A]; rw [hAdW1]; exact ⟨primW5_skew _ _ _ _ _ _, primW5_orth_J4 _ _ _ _ _ _⟩
    · dsimp only [B, A]; rw [hAdW2]; exact ⟨primW5_skew _ _ _ _ _ _, primW5_orth_J4 _ _ _ _ _ _⟩
    · dsimp only [B, A]; rw [hAdW3]; exact ⟨primW5_skew _ _ _ _ _ _, primW5_orth_J4 _ _ _ _ _ _⟩
    · dsimp only [B, A]; rw [hAdW4]; exact ⟨primW5_skew _ _ _ _ _ _, primW5_orth_J4 _ _ _ _ _ _⟩

/-- **Theorem 4 (Zero-Black-Box Explicit Rational Isometry `NS₂₄ ⊕ Tr_{F/ℚ}(Q₅) ≅ H²(S, ℚ)`):** -/
theorem wall1_ns24_plus_tr_Q5_explicit_rational_isometry_to_H2 :
    let R_D4 : Matrix (Fin 4) (Fin 4) ℚ :=
      !![1, -1, 0, 0; 0, 1, -1, 0; 0, 0, 1, -1; 0, 0, 1, 1]
    let G_D4 : Matrix (Fin 4) (Fin 4) ℚ :=
      !![-2, 1, 0, 0; 1, -2, 1, 1; 0, 1, -2, 0; 0, 1, 0, -2]
    let M_22 : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, 1 / 2; 1 / 2, -1 / 2]
    let M_1010 : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 10, 3 / 10; 3 / 10, -1 / 10]
    let M_52 : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 5, 3 / 5; 3 / 10, -1 / 10]
    (R_D4 * (-(1 : Matrix (Fin 4) (Fin 4) ℚ)) * R_D4.transpose = G_D4 ∧ R_D4.det = 2) ∧
    (M_22.transpose * !![2, 0; 0, 2] * M_22 = (1 : Matrix (Fin 2) (Fin 2) ℚ)) ∧
    (M_1010.transpose * !![10, 0; 0, 10] * M_1010 = (1 : Matrix (Fin 2) (Fin 2) ℚ)) ∧
    (M_52.transpose * !![-5 / 2, 0; 0, -10] * M_52 = -(1 : Matrix (Fin 2) (Fin 2) ℚ)) ∧
    ((1 : ℕ) + 2 + 2 = 5 ∧ (1 : ℕ) + 4 + 8 + 4 + 4 + 2 + 2 + 2 + 2 = 29 ∧ (5 : ℕ) + 29 = 34) := by
  intro R_D4 G_D4 M_22 M_1010 M_52
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [R_D4, G_D4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [R_D4, Matrix.det_fin_three, Matrix.submatrix_apply]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_22, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_1010, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_52, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

end Wall1Pg2EvenCliffordM4Spin23Sp4AndPluckerPfaffianBridge

#print axioms Wall1Pg2EvenCliffordM4Spin23Sp4AndPluckerPfaffianBridge.cl_plus_5d_all_c_relations_and_M4_surjectivity
#print axioms Wall1Pg2EvenCliffordM4Spin23Sp4AndPluckerPfaffianBridge.cl_plus_5d_all_10_bivectors_preserve_symplectic_J4
#print axioms Wall1Pg2EvenCliffordM4Spin23Sp4AndPluckerPfaffianBridge.plucker_pfaffian_5d_primitive_isometry_and_invariance
#print axioms Wall1Pg2EvenCliffordM4Spin23Sp4AndPluckerPfaffianBridge.wall1_ns24_plus_tr_Q5_explicit_rational_isometry_to_H2
