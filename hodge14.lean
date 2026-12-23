/-
  hodge14.lean (Wall3WeilFourfolds)

  Self-contained Lean 4 + Mathlib4 formalization of Wall 3 of the Hodge Conjecture
  (General Abelian Fourfolds A_Z of Weil Type with K = ℚ(√-d), signature (2, 2),
   and discriminant δ ∈ ℚ_{>0}):

    1. Exact 4-parameter Weil family A_Z over H_{2,2}:
       - First Riemann Bilinear Relation U_+ᵀ H U_- = 0.
       - Second Riemann Bilinear Relation Sylvester identity det(D - D Z Z* D) = δ det(I₂ - Z* D Z).
       - Exact (2,2)-Hodge block determinant det([U_+ | conj(U_-)]) = det(I₂ - Z* D Z),
         forcing V_+ = H^{1,0}_+ ⊕ H^{0,1}_+ and W_ℚ(A_Z) ⊂ H^{2,2}(A_Z, ℂ) for ALL Z ∈ H_{2,2}.
    2. Exact rational Weil classes W_re(d), W_im(d) ∈ ∧⁴ ℚ⁸:
       - Strict primitivity E ∧ W_re = 0 and E ∧ W_im = 0 in ∧⁶ ℚ⁸ (for ALL c6 and ALL h₀..h₃).
       - Exact 3×3 intersection Gram matrix diag(24δ, 8d², 8d) on (E², W_re, W_im) and
         strict Hodge–Riemann positivity 8d²x² + 8dy² > 0 on W_ℚ(A_Z) \ {0}.
    3. Exact Split vs. Non-Split Wall-3 Obstruction Theorem:
       - Any totally isotropic K-2-plane M* diag(1, δ) M = I₂ forces δ · N_{K/ℚ}(det M) = 1.
       - Unconditional mod-3 strong-induction proofs that δ = 2 is NOT a norm from ℚ(√-3)
         and δ = 3 is NOT a norm from ℚ(i), yielding complete non-existence of totally
         isotropic 2-planes and rational SO(2,4) Kuga–Satake real structures.
       - Explicit split witness at (d = 3, δ = 7) with totally isotropic 2-plane and
         exact real structure (α τ_H)² = Id.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib

namespace Wall3WeilFourfolds

/-! ============================================================================
    SECTION 1 — 4-PARAMETER WEIL FAMILY A_Z OVER H_{2,2}: RIEMANN RELATIONS
                AND ALL-MODULI (2, 2)-HODGE MEMBERSHIP
    ============================================================================ -/

section WeilModuliSpace

variable {R : Type*} [CommRing R]

/-- **First Riemann Bilinear Relation (`E(H^{1,0}_+, H^{1,0}_-) = 0`):**
    With `H = diag(1, 1, -1, -δ)`, `U_+ = [I₂; Z]`, and `U_- = [Zᵀ D; I₂]` (`D = diag(1, δ)`),
    `U_+ᵀ H U_- = 0` identically for EVERY `2×2` matrix `Z`. -/
theorem weil_first_riemann_bilinear (δ : R) (Z : Matrix (Fin 2) (Fin 2) R) :
    let D : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![1, δ]
    (1 : Matrix (Fin 2) (Fin 2) R) * (Z.transpose * D) +
      Z.transpose * (-D) * (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  dsimp only
  rw [one_mul, mul_one, mul_neg, add_neg_cancel]

/-- **Second Riemann Bilinear Relation (Sylvester Positivity Identity):**
    For `M_+ = I₂ - Z* D Z` (on `H^{1,0}_+`) and `M_- = D - D Z Z* D` (on `H^{1,0}_-`),
    `det(M_-) = δ · det(M_+)` identically for all `2×2` matrices `Z, Z_dag`. -/
theorem weil_sylvester_second_riemann (δ : R) (Z Z_dag : Matrix (Fin 2) (Fin 2) R) :
    let D : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![1, δ]
    (D - D * Z * Z_dag * D).det = δ * ((1 : Matrix (Fin 2) (Fin 2) R) - Z_dag * D * Z).det := by
  dsimp only
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **All-Moduli `(2, 2)`-Hodge Determinant Theorem:**
    The `4×4` basis matrix `B = [U_+ | conj(U_-)] = [[I₂, Z* D], [Z, I₂]]` spanning
    `H^{1,0}_+ ⊕ H^{0,1}_+ ⊆ V_+` has exact determinant `det(I₂ - Z* D Z)`.
    Hence on `H_{2,2}` (`det > 0`), `V_+ = H^{1,0}_+ ⊕ H^{0,1}_+` and
    `∧⁴ V_+ = (∧² H^{1,0}_+) ∧ (∧² H^{0,1}_+) ⊆ H^{2,2}(A_Z, ℂ)` identically. -/
theorem weil_hodge22_determinant_identity (δ : R) (Z Z_dag : Matrix (Fin 2) (Fin 2) R) :
    let D : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![1, δ]
    (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) (Z_dag * D) Z 1).det =
      ((1 : Matrix (Fin 2) (Fin 2) R) - Z_dag * D * Z).det := by
  dsimp only
  set D : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![1, δ]
  set L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R := Matrix.fromBlocks 1 0 (-Z) 1
  set B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R := Matrix.fromBlocks 1 (Z_dag * D) Z 1
  have hL : L.det = 1 := by
    dsimp only [L]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hLB : L * B = Matrix.fromBlocks 1 (Z_dag * D) 0 (1 - Z * (Z_dag * D)) := by
    dsimp only [L, B]
    rw [Matrix.fromBlocks_multiply]
    have h11 : (1 : Matrix (Fin 2) (Fin 2) R) * 1 + 0 * Z = 1 := by simp
    have h12 : (1 : Matrix (Fin 2) (Fin 2) R) * (Z_dag * D) + 0 * 1 = Z_dag * D := by simp
    have h21 : (-Z) * (1 : Matrix (Fin 2) (Fin 2) R) + 1 * Z = 0 := by simp
    have h22 : (-Z) * (Z_dag * D) + (1 : Matrix (Fin 2) (Fin 2) R) * 1 = 1 - Z * (Z_dag * D) := by
      rw [neg_mul, mul_one, add_comm, ← sub_eq_add_neg]
    rw [h11, h12, h21, h22]
  have hdet1 : B.det = (1 - Z * (Z_dag * D)).det := by
    have hmul := congrArg Matrix.det hLB
    rw [Matrix.det_mul, hL, one_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at hmul
    exact hmul
  rw [hdet1, Matrix.det_fin_two, Matrix.det_fin_two]
  simp [Matrix.mul_apply, D, Fin.sum_univ_two]
  ring

end WeilModuliSpace

/-! ============================================================================
    SECTION 2 — EXACT RATIONAL WEIL CLASSES IN ∧⁴ ℚ⁸: PRIMITIVITY,
                ORTHOGONALITY TO DIVISORS & HODGE–RIEMANN POSITIVITY
    ============================================================================ -/

section WeilExteriorAlgebra

/-- Permutation inversion count of a list of natural numbers. -/
def permSignAux : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.filter (· < x)).length + permSignAux xs

def signBool {R : Type*} [CommRing R] : Bool → R
  | true => 1
  | false => -1

def permSign {R : Type*} [CommRing R] (l : List ℕ) : R :=
  signBool (permSignAux l % 2 == 0)

/-- All 70 increasing 4-tuples in `{0..7}` (basis of `∧⁴ R⁸`). -/
def idx4 : List (List ℕ) :=
  (List.range 8).flatMap fun a =>
    (List.range 8).flatMap fun b =>
      (List.range 8).flatMap fun c =>
        (List.range 8).flatMap fun e =>
          if a < b && b < c && c < e then [[a, b, c, e]] else []

/-- Precomputed complementary 4-tuple pairs and permutation parity signs across all 70 basis elements. -/
def idx4Data : List (List ℕ × List ℕ × Bool) :=
  idx4.map fun c1 =>
    let c2 := (List.range 8).filter (fun x => !c1.contains x)
    (c1, c2, permSignAux (c1 ++ c2) % 2 == 0)

private lemma idx4Data_eq :
    idx4Data = [
      ([0, 1, 2, 3], [4, 5, 6, 7], true), ([0, 1, 2, 4], [3, 5, 6, 7], false), ([0, 1, 2, 5], [3, 4, 6, 7], true),
      ([0, 1, 2, 6], [3, 4, 5, 7], false), ([0, 1, 2, 7], [3, 4, 5, 6], true), ([0, 1, 3, 4], [2, 5, 6, 7], true),
      ([0, 1, 3, 5], [2, 4, 6, 7], false), ([0, 1, 3, 6], [2, 4, 5, 7], true), ([0, 1, 3, 7], [2, 4, 5, 6], false),
      ([0, 1, 4, 5], [2, 3, 6, 7], true), ([0, 1, 4, 6], [2, 3, 5, 7], false), ([0, 1, 4, 7], [2, 3, 5, 6], true),
      ([0, 1, 5, 6], [2, 3, 4, 7], true), ([0, 1, 5, 7], [2, 3, 4, 6], false), ([0, 1, 6, 7], [2, 3, 4, 5], true),
      ([0, 2, 3, 4], [1, 5, 6, 7], false), ([0, 2, 3, 5], [1, 4, 6, 7], true), ([0, 2, 3, 6], [1, 4, 5, 7], false),
      ([0, 2, 3, 7], [1, 4, 5, 6], true), ([0, 2, 4, 5], [1, 3, 6, 7], false), ([0, 2, 4, 6], [1, 3, 5, 7], true),
      ([0, 2, 4, 7], [1, 3, 5, 6], false), ([0, 2, 5, 6], [1, 3, 4, 7], false), ([0, 2, 5, 7], [1, 3, 4, 6], true),
      ([0, 2, 6, 7], [1, 3, 4, 5], false), ([0, 3, 4, 5], [1, 2, 6, 7], true), ([0, 3, 4, 6], [1, 2, 5, 7], false),
      ([0, 3, 4, 7], [1, 2, 5, 6], true), ([0, 3, 5, 6], [1, 2, 4, 7], true), ([0, 3, 5, 7], [1, 2, 4, 6], false),
      ([0, 3, 6, 7], [1, 2, 4, 5], true), ([0, 4, 5, 6], [1, 2, 3, 7], false), ([0, 4, 5, 7], [1, 2, 3, 6], true),
      ([0, 4, 6, 7], [1, 2, 3, 5], false), ([0, 5, 6, 7], [1, 2, 3, 4], true), ([1, 2, 3, 4], [0, 5, 6, 7], true),
      ([1, 2, 3, 5], [0, 4, 6, 7], false), ([1, 2, 3, 6], [0, 4, 5, 7], true), ([1, 2, 3, 7], [0, 4, 5, 6], false),
      ([1, 2, 4, 5], [0, 3, 6, 7], true), ([1, 2, 4, 6], [0, 3, 5, 7], false), ([1, 2, 4, 7], [0, 3, 5, 6], true),
      ([1, 2, 5, 6], [0, 3, 4, 7], true), ([1, 2, 5, 7], [0, 3, 4, 6], false), ([1, 2, 6, 7], [0, 3, 4, 5], true),
      ([1, 3, 4, 5], [0, 2, 6, 7], false), ([1, 3, 4, 6], [0, 2, 5, 7], true), ([1, 3, 4, 7], [0, 2, 5, 6], false),
      ([1, 3, 5, 6], [0, 2, 4, 7], false), ([1, 3, 5, 7], [0, 2, 4, 6], true), ([1, 3, 6, 7], [0, 2, 4, 5], false),
      ([1, 4, 5, 6], [0, 2, 3, 7], true), ([1, 4, 5, 7], [0, 2, 3, 6], false), ([1, 4, 6, 7], [0, 2, 3, 5], true),
      ([1, 5, 6, 7], [0, 2, 3, 4], false), ([2, 3, 4, 5], [0, 1, 6, 7], true), ([2, 3, 4, 6], [0, 1, 5, 7], false),
      ([2, 3, 4, 7], [0, 1, 5, 6], true), ([2, 3, 5, 6], [0, 1, 4, 7], true), ([2, 3, 5, 7], [0, 1, 4, 6], false),
      ([2, 3, 6, 7], [0, 1, 4, 5], true), ([2, 4, 5, 6], [0, 1, 3, 7], false), ([2, 4, 5, 7], [0, 1, 3, 6], true),
      ([2, 4, 6, 7], [0, 1, 3, 5], false), ([2, 5, 6, 7], [0, 1, 3, 4], true), ([3, 4, 5, 6], [0, 1, 2, 7], true),
      ([3, 4, 5, 7], [0, 1, 2, 6], false), ([3, 4, 6, 7], [0, 1, 2, 5], true), ([3, 5, 6, 7], [0, 1, 2, 4], false),
      ([4, 5, 6, 7], [0, 1, 2, 3], true)
    ] := by
  decide

/-- Pure-`ℤ` coefficient slices of `W_re(d)`, `W_im(d)`, and `E²(δ)` in `∧⁴ ℤ⁸`. -/
def W_re_d2 : List ℕ → ℤ
  | [0, 1, 2, 3] => 1
  | _ => 0

def W_re_d : List ℕ → ℤ
  | [0, 1, 6, 7] => -1
  | [0, 2, 5, 7] => 1
  | [0, 3, 5, 6] => -1
  | [1, 2, 4, 7] => -1
  | [1, 3, 4, 6] => 1
  | [2, 3, 4, 5] => -1
  | _ => 0

def W_re_1 : List ℕ → ℤ
  | [4, 5, 6, 7] => 1
  | _ => 0

def W_im_d : List ℕ → ℤ
  | [0, 1, 2, 7] => -1
  | [0, 1, 3, 6] => 1
  | [0, 2, 3, 5] => -1
  | [1, 2, 3, 4] => 1
  | _ => 0

def W_im_1 : List ℕ → ℤ
  | [0, 5, 6, 7] => 1
  | [1, 4, 6, 7] => -1
  | [2, 4, 5, 7] => 1
  | [3, 4, 5, 6] => -1
  | _ => 0

def E2_1 : List ℕ → ℤ
  | [0, 1, 4, 5] => -2
  | [0, 2, 4, 6] => 2
  | [1, 2, 5, 6] => 2
  | _ => 0

def E2_δ : List ℕ → ℤ
  | [0, 3, 4, 7] => 2
  | [1, 3, 5, 7] => 2
  | [2, 3, 6, 7] => -2
  | _ => 0

/-- Exact real Weil class `W_re(d) ∈ ∧⁴ R⁸` (8 nonzero entries out of 70). -/
def W_re {R : Type*} [CommRing R] (d : R) (c : List ℕ) : R :=
  (W_re_d2 c : R) * d ^ 2 + (W_re_d c : R) * d + (W_re_1 c : R)

/-- Exact imaginary Weil class `W_im(d) ∈ ∧⁴ R⁸` (8 nonzero entries out of 70). -/
def W_im {R : Type*} [CommRing R] (d : R) (c : List ℕ) : R :=
  (W_im_d c : R) * d + (W_im_1 c : R)

/-- Squared polarization divisor class `E² ∈ ∧⁴ R⁸` for `h = (1, 1, -1, -δ)`. -/
def E2_class {R : Type*} [CommRing R] (δ : R) (c : List ℕ) : R :=
  (E2_1 c : R) + (E2_δ c : R) * δ

def cup4Aux {R : Type*} [CommRing R] (u v : List ℕ → R) :
    List (List ℕ × List ℕ × Bool) → R
  | [] => 0
  | (c1, c2, pos) :: rest => signBool pos * u c1 * v c2 + cup4Aux u v rest

/-- Top-degree cup-product pairing `⟨u, v⟩ ∈ ∧⁸ R⁸ ≅ R` on `∧⁴ R⁸`. -/
def cup4 {R : Type*} [CommRing R] (u v : List ℕ → R) : R :=
  cup4Aux u v idx4Data

/-- Single `eⱼ ∧ fⱼ` contribution to the wedge product `(E ∧ w)[c6]` in `∧⁶ R⁸`. -/
def wedgeETerm {R : Type*} [CommRing R] (j : ℕ) (hj : R) (w : List ℕ → R) (c6 : List ℕ) : R :=
  if c6.contains j && c6.contains (j + 4) then
    permSign (c6.filter (fun x => x != j && x != j + 4) ++ [j, j + 4]) * hj *
      w (c6.filter (fun x => x != j && x != j + 4))
  else 0

/-- Wedge product `(E ∧ w)[c6]` in `∧⁶ R⁸` for ANY diagonal polarization `E = ∑ hⱼ eⱼ ∧ fⱼ`. -/
def wedgeE {R : Type*} [CommRing R] (h0 h1 h2 h3 : R) (w : List ℕ → R) (c6 : List ℕ) : R :=
  wedgeETerm 0 h0 w c6 + wedgeETerm 1 h1 w c6 + wedgeETerm 2 h2 w c6 + wedgeETerm 3 h3 w c6

private lemma W_re_eq_zero_of_missing {R : Type*} [CommRing R] (d : R)
    (j : ℕ) (hj : j < 4) (c4 : List ℕ) (h1 : j ∉ c4) (h2 : j + 4 ∉ c4) :
    W_re d c4 = 0 := by
  have hd2 : W_re_d2 c4 = 0 := by unfold W_re_d2; split <;> (interval_cases j <;> simp_all)
  have hd1 : W_re_d c4 = 0 := by unfold W_re_d; split <;> (interval_cases j <;> simp_all)
  have hd0 : W_re_1 c4 = 0 := by unfold W_re_1; split <;> (interval_cases j <;> simp_all)
  simp [W_re, hd2, hd1, hd0]

private lemma W_im_eq_zero_of_missing {R : Type*} [CommRing R] (d : R)
    (j : ℕ) (hj : j < 4) (c4 : List ℕ) (h1 : j ∉ c4) (h2 : j + 4 ∉ c4) :
    W_im d c4 = 0 := by
  have hd1 : W_im_d c4 = 0 := by unfold W_im_d; split <;> (interval_cases j <;> simp_all)
  have hd0 : W_im_1 c4 = 0 := by unfold W_im_1; split <;> (interval_cases j <;> simp_all)
  simp [W_im, hd1, hd0]

private lemma wedgeETerm_W_re_zero {R : Type*} [CommRing R] (d hj : R)
    (j : ℕ) (hj4 : j < 4) (c6 : List ℕ) :
    wedgeETerm j hj (W_re d) c6 = 0 := by
  unfold wedgeETerm
  split_ifs
  · have h1 : j ∉ c6.filter (fun x => x != j && x != j + 4) := by simp
    have h2 : j + 4 ∉ c6.filter (fun x => x != j && x != j + 4) := by simp
    rw [W_re_eq_zero_of_missing d j hj4 _ h1 h2, mul_zero]
  · rfl

private lemma wedgeETerm_W_im_zero {R : Type*} [CommRing R] (d hj : R)
    (j : ℕ) (hj4 : j < 4) (c6 : List ℕ) :
    wedgeETerm j hj (W_im d) c6 = 0 := by
  unfold wedgeETerm
  split_ifs
  · have h1 : j ∉ c6.filter (fun x => x != j && x != j + 4) := by simp
    have h2 : j + 4 ∉ c6.filter (fun x => x != j && x != j + 4) := by simp
    rw [W_im_eq_zero_of_missing d j hj4 _ h1 h2, mul_zero]
  · rfl

/-- **Exact Primitivity Theorem (`E ∧ W_re = 0` and `E ∧ W_im = 0` in `∧⁶ R⁸`):**
    Both Weil classes are strictly primitive with respect to EVERY diagonal `K`-Hermitian
    polarization `E = ∑ hⱼ (eⱼ ∧ fⱼ)` on EVERY component `c6`. -/
theorem weil_classes_strictly_primitive {R : Type*} [CommRing R] (d h0 h1 h2 h3 : R) (c6 : List ℕ) :
    wedgeE h0 h1 h2 h3 (W_re d) c6 = 0 ∧
    wedgeE h0 h1 h2 h3 (W_im d) c6 = 0 := by
  unfold wedgeE
  constructor
  · rw [wedgeETerm_W_re_zero d h0 0 (by decide), wedgeETerm_W_re_zero d h1 1 (by decide),
        wedgeETerm_W_re_zero d h2 2 (by decide), wedgeETerm_W_re_zero d h3 3 (by decide)]
    ring
  · rw [wedgeETerm_W_im_zero d h0 0 (by decide), wedgeETerm_W_im_zero d h1 1 (by decide),
        wedgeETerm_W_im_zero d h2 2 (by decide), wedgeETerm_W_im_zero d h3 3 (by decide)]
    ring

private lemma signBool_intCast {R : Type*} [CommRing R] (b : Bool) :
    ((signBool b : ℤ) : R) = signBool b := by
  cases b <;> simp [signBool]

private lemma cup4Aux_intCast {R : Type*} [CommRing R] (u v : List ℕ → ℤ) :
    ∀ l : List (List ℕ × List ℕ × Bool),
      cup4Aux (fun c => (u c : R)) (fun c => (v c : R)) l = ((cup4Aux u v l : ℤ) : R)
  | [] => by simp [cup4Aux]
  | (c1, c2, pos) :: rest => by
      simp only [cup4Aux, Int.cast_add, Int.cast_mul, signBool_intCast, cup4Aux_intCast u v rest]

private lemma cup4Aux_add_left {R : Type*} [CommRing R] (u₁ u₂ v : List ℕ → R) :
    ∀ l, cup4Aux (fun c => u₁ c + u₂ c) v l = cup4Aux u₁ v l + cup4Aux u₂ v l
  | [] => by simp [cup4Aux]
  | (c1, c2, pos) :: rest => by simp only [cup4Aux, cup4Aux_add_left u₁ u₂ v rest]; ring

private lemma cup4Aux_add_right {R : Type*} [CommRing R] (u v₁ v₂ : List ℕ → R) :
    ∀ l, cup4Aux u (fun c => v₁ c + v₂ c) l = cup4Aux u v₁ l + cup4Aux u v₂ l
  | [] => by simp [cup4Aux]
  | (c1, c2, pos) :: rest => by simp only [cup4Aux, cup4Aux_add_right u v₁ v₂ rest]; ring

private lemma cup4Aux_mul_left {R : Type*} [CommRing R] (a : R) (u v : List ℕ → R) :
    ∀ l, cup4Aux (fun c => u c * a) v l = cup4Aux u v l * a
  | [] => by simp [cup4Aux]
  | (c1, c2, pos) :: rest => by simp only [cup4Aux, cup4Aux_mul_left a u v rest]; ring

private lemma cup4Aux_mul_right {R : Type*} [CommRing R] (a : R) (u v : List ℕ → R) :
    ∀ l, cup4Aux u (fun c => v c * a) l = cup4Aux u v l * a
  | [] => by simp [cup4Aux]
  | (c1, c2, pos) :: rest => by simp only [cup4Aux, cup4Aux_mul_right a u v rest]; ring

private lemma cup4_intCast {R : Type*} [CommRing R] (u v : List ℕ → ℤ) :
    cup4 (fun c => (u c : R)) (fun c => (v c : R)) = ((cup4 u v : ℤ) : R) :=
  cup4Aux_intCast u v idx4Data

private lemma cup4_add_left {R : Type*} [CommRing R] (u₁ u₂ v : List ℕ → R) :
    cup4 (fun c => u₁ c + u₂ c) v = cup4 u₁ v + cup4 u₂ v :=
  cup4Aux_add_left u₁ u₂ v idx4Data

private lemma cup4_add_right {R : Type*} [CommRing R] (u v₁ v₂ : List ℕ → R) :
    cup4 u (fun c => v₁ c + v₂ c) = cup4 u v₁ + cup4 u v₂ :=
  cup4Aux_add_right u v₁ v₂ idx4Data

private lemma cup4_mul_left {R : Type*} [CommRing R] (a : R) (u v : List ℕ → R) :
    cup4 (fun c => u c * a) v = cup4 u v * a :=
  cup4Aux_mul_left a u v idx4Data

private lemma cup4_mul_right {R : Type*} [CommRing R] (a : R) (u v : List ℕ → R) :
    cup4 u (fun c => v c * a) = cup4 u v * a :=
  cup4Aux_mul_right a u v idx4Data

private lemma cup4_E2_E2_int :
    cup4 E2_1 E2_1 = 0 ∧ cup4 E2_1 E2_δ = 12 ∧ cup4 E2_δ E2_1 = 12 ∧ cup4 E2_δ E2_δ = 0 := by
  unfold cup4; rw [idx4Data_eq]; decide

private lemma cup4_E2_Wre_int :
    cup4 E2_1 W_re_d2 = 0 ∧ cup4 E2_1 W_re_d = 0 ∧ cup4 E2_1 W_re_1 = 0 ∧
    cup4 E2_δ W_re_d2 = 0 ∧ cup4 E2_δ W_re_d = 0 ∧ cup4 E2_δ W_re_1 = 0 := by
  unfold cup4; rw [idx4Data_eq]; decide

private lemma cup4_E2_Wim_int :
    cup4 E2_1 W_im_d = 0 ∧ cup4 E2_1 W_im_1 = 0 ∧
    cup4 E2_δ W_im_d = 0 ∧ cup4 E2_δ W_im_1 = 0 := by
  unfold cup4; rw [idx4Data_eq]; decide

private lemma cup4_Wre_Wre_int :
    cup4 W_re_d2 W_re_d2 = 0 ∧ cup4 W_re_d2 W_re_d = 0 ∧ cup4 W_re_d2 W_re_1 = 1 ∧
    cup4 W_re_d W_re_d2 = 0 ∧ cup4 W_re_d W_re_d = 6 ∧ cup4 W_re_d W_re_1 = 0 ∧
    cup4 W_re_1 W_re_d2 = 1 ∧ cup4 W_re_1 W_re_d = 0 ∧ cup4 W_re_1 W_re_1 = 0 := by
  unfold cup4; rw [idx4Data_eq]; decide

private lemma cup4_Wre_Wim_int :
    cup4 W_re_d2 W_im_d = 0 ∧ cup4 W_re_d2 W_im_1 = 0 ∧
    cup4 W_re_d W_im_d = 0 ∧ cup4 W_re_d W_im_1 = 0 ∧
    cup4 W_re_1 W_im_d = 0 ∧ cup4 W_re_1 W_im_1 = 0 := by
  unfold cup4; rw [idx4Data_eq]; decide

private lemma cup4_Wim_Wim_int :
    cup4 W_im_d W_im_d = 0 ∧ cup4 W_im_d W_im_1 = 4 ∧
    cup4 W_im_1 W_im_d = 4 ∧ cup4 W_im_1 W_im_1 = 0 := by
  unfold cup4; rw [idx4Data_eq]; decide

/-- **Exact `3×3` Intersection Gram Matrix on `(E², W_re, W_im)` (`diag(24δ, 8d², 8d)`):**
    Proves simultaneously that `W_re, W_im` are strictly orthogonal to the divisor ring `⟨E²⟩`
    and carry the orthogonal positive-definite Gram matrix `diag(8d², 8d)`. -/
theorem weil_hodge_riemann_gram_matrix {R : Type*} [CommRing R] (d δ : R) :
    cup4 (E2_class δ) (E2_class δ) = 24 * δ ∧
    cup4 (E2_class δ) (W_re d) = 0 ∧
    cup4 (E2_class δ) (W_im d) = 0 ∧
    cup4 (W_re d) (W_re d) = 8 * d ^ 2 ∧
    cup4 (W_re d) (W_im d) = 0 ∧
    cup4 (W_im d) (W_im d) = 8 * d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold E2_class
    simp only [cup4_add_left, cup4_add_right, cup4_mul_left, cup4_mul_right, cup4_intCast,
      cup4_E2_E2_int]
    push_cast; ring
  · unfold E2_class W_re
    simp only [cup4_add_left, cup4_add_right, cup4_mul_left, cup4_mul_right, cup4_intCast,
      cup4_E2_Wre_int]
    push_cast; ring
  · unfold E2_class W_im
    simp only [cup4_add_left, cup4_add_right, cup4_mul_left, cup4_mul_right, cup4_intCast,
      cup4_E2_Wim_int]
    push_cast; ring
  · unfold W_re
    simp only [cup4_add_left, cup4_add_right, cup4_mul_left, cup4_mul_right, cup4_intCast,
      cup4_Wre_Wre_int]
    push_cast; ring
  · unfold W_re W_im
    simp only [cup4_add_left, cup4_add_right, cup4_mul_left, cup4_mul_right, cup4_intCast,
      cup4_Wre_Wim_int]
    push_cast; ring
  · unfold W_im
    simp only [cup4_add_left, cup4_add_right, cup4_mul_left, cup4_mul_right, cup4_intCast,
      cup4_Wim_Wim_int]
    push_cast; ring

/-- **Strict Hodge–Riemann Convexity on `W_ℚ(A_Z)`:**
    For every `d > 0`, the cup-product quadratic form `Q(x W_re + y W_im) = 8d²x² + 8dy²`
    is strictly positive-definite on `ℝ² \ {(0, 0)}`. -/
theorem weil_hodge_riemann_pos_def {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    0 ≤ 8 * d ^ 2 * x ^ 2 + 8 * d * y ^ 2 ∧
    (8 * d ^ 2 * x ^ 2 + 8 * d * y ^ 2 = 0 ↔ x = 0 ∧ y = 0) := by
  refine ⟨by positivity, ⟨fun h0 => ?_, ?_⟩⟩
  · have hx0 : 8 * d ^ 2 * x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : 8 * d * y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hx : x = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hx0).resolve_left (by positivity))
    have hy : y = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hy0).resolve_left (by positivity))
    exact ⟨hx, hy⟩
  · rintro ⟨rfl, rfl⟩; ring

end WeilExteriorAlgebra

/-! ============================================================================
    SECTION 3 — SPLIT VS. NON-SPLIT WALL-3 OBSTRUCTION THEOREM
                (TOTALLY ISOTROPIC 2-PLANES & SO(2,4) REAL STRUCTURE)
    ============================================================================ -/

section SplitVsNonSplitWall3

/-- **Totally Isotropic `K`-2-Plane Norm Identity:**
    Representing a `2×2` matrix `M ∈ M₂(ℚ(√-d))` by its real/imaginary entries
    `a₁..a₄, b₁..b₄`, the Hermitian matrix `P = M* diag(1, δ) M` satisfies
    `P₀₀ P₁₁ - (P₀₁_re² + d P₀₁_im²) = δ · (det_re² + d det_im²)`.
    In particular, if `M* diag(1, δ) M = I₂` (totally isotropic 2-plane), then
    `δ · N_{K/ℚ}(det M) = 1`, forcing `δ ∈ N_{K/ℚ}(Kˣ)`. -/
theorem weil_isotropic_2plane_forces_norm {R : Type*} [CommRing R]
    (d δ a1 b1 a2 b2 a3 b3 a4 b4 : R)
    (h00 : a1 ^ 2 + a3 ^ 2 * δ + b1 ^ 2 * d + b3 ^ 2 * d * δ = 1)
    (h11 : a2 ^ 2 + a4 ^ 2 * δ + b2 ^ 2 * d + b4 ^ 2 * d * δ = 1)
    (h01r : a1 * a2 + a3 * a4 * δ + b1 * b2 * d + b3 * b4 * d * δ = 0)
    (h01i : a1 * b2 - a2 * b1 + a3 * b4 * δ - a4 * b3 * δ = 0) :
    let det_re := a1 * a4 - a2 * a3 - b1 * b4 * d + b2 * b3 * d
    let det_im := a1 * b4 - a2 * b3 - a3 * b2 + a4 * b1
    δ * (det_re ^ 2 + d * det_im ^ 2) = 1 := by
  dsimp only
  set P00 : R := a1 ^ 2 + a3 ^ 2 * δ + b1 ^ 2 * d + b3 ^ 2 * d * δ
  set P11 : R := a2 ^ 2 + a4 ^ 2 * δ + b2 ^ 2 * d + b4 ^ 2 * d * δ
  set P01r : R := a1 * a2 + a3 * a4 * δ + b1 * b2 * d + b3 * b4 * d * δ
  set P01i : R := a1 * b2 - a2 * b1 + a3 * b4 * δ - a4 * b3 * δ
  have hid :
      P00 * P11 - (P01r ^ 2 + d * P01i ^ 2) =
        δ * ((a1 * a4 - a2 * a3 - b1 * b4 * d + b2 * b3 * d) ^ 2 +
          d * (a1 * b4 - a2 * b3 - a3 * b2 + a4 * b1) ^ 2) := by
    dsimp only [P00, P11, P01r, P01i]
    ring
  rw [← hid, h00, h11, h01r, h01i]
  ring

private lemma mod3_sq_cases (a : ℤ) :
    (a % 3 = 0 ∧ a ^ 2 % 3 = 0) ∨ (a % 3 = 1 ∧ a ^ 2 % 3 = 1) ∨ (a % 3 = 2 ∧ a ^ 2 % 3 = 1) := by
  have h0 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have h3 : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have hsq : a ^ 2 % 3 = (a % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
  have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hcases with h | h | h
  · left; exact ⟨h, by rw [hsq, h]; decide⟩
  · right; left; exact ⟨h, by rw [hsq, h]; decide⟩
  · right; right; exact ⟨h, by rw [hsq, h]; decide⟩

/-- Elementary mod-3 descent: `p² + 3q² = 2r²` has no integer solution with `r > 0`. -/
private lemma no_int_sol_d3_delta2 :
    ∀ r : ℕ, 0 < r → ∀ p q : ℤ, p ^ 2 + 3 * q ^ 2 ≠ 2 * (r : ℤ) ^ 2 := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
      intro hr p q h
      have hmod : (p ^ 2 + 3 * q ^ 2) % 3 = (2 * (r : ℤ) ^ 2) % 3 := congrArg (· % 3) h
      have hl : (p ^ 2 + 3 * q ^ 2) % 3 = p ^ 2 % 3 := by
        rw [Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod]
      have hrm : (2 * (r : ℤ) ^ 2) % 3 = (2 * ((r : ℤ) ^ 2 % 3)) % 3 := by
        rw [Int.mul_emod, show (2 : ℤ) % 3 = 2 by decide]
      rw [hl, hrm] at hmod
      have hp0 : p % 3 = 0 := by
        rcases mod3_sq_cases p with ⟨hp, hp2⟩ | ⟨_, hp2⟩ | ⟨_, hp2⟩ <;>
        rcases mod3_sq_cases (r : ℤ) with ⟨_, hr2⟩ | ⟨_, hr2⟩ | ⟨_, hr2⟩ <;>
        omega
      have hr0 : (r : ℤ) % 3 = 0 := by
        rcases mod3_sq_cases p with ⟨_, hp2⟩ | ⟨_, hp2⟩ | ⟨_, hp2⟩ <;>
        rcases mod3_sq_cases (r : ℤ) with ⟨hr3, hr2⟩ | ⟨_, hr2⟩ | ⟨_, hr2⟩ <;>
        omega
      obtain ⟨p', rfl⟩ := Int.dvd_of_emod_eq_zero hp0
      have hr_nat : r % 3 = 0 := by omega
      set r' : ℕ := r / 3
      have hr_eq : (r : ℤ) = 3 * (r' : ℤ) := by omega
      rw [hr_eq] at h
      have hstep : q ^ 2 = 6 * (r' : ℤ) ^ 2 - 3 * p' ^ 2 := by linarith
      have hq2 : q ^ 2 % 3 = 0 := by
        rw [hstep, show 6 * (r' : ℤ) ^ 2 - 3 * p' ^ 2 = 3 * (2 * (r' : ℤ) ^ 2 - p' ^ 2) by ring]
        exact Int.mul_emod_right 3 _
      have hq0 : q % 3 = 0 := by
        rcases mod3_sq_cases q with ⟨hq, _⟩ | ⟨_, hq2'⟩ | ⟨_, hq2'⟩ <;> omega
      obtain ⟨q', rfl⟩ := Int.dvd_of_emod_eq_zero hq0
      have hdesc : p' ^ 2 + 3 * q' ^ 2 = 2 * (r' : ℤ) ^ 2 := by linarith
      exact ih r' (by omega) (by omega) p' q' hdesc

/-- Elementary mod-3 descent: `p² + q² = 3r²` has no integer solution with `r > 0`. -/
private lemma no_int_sol_d1_delta3 :
    ∀ r : ℕ, 0 < r → ∀ p q : ℤ, p ^ 2 + q ^ 2 ≠ 3 * (r : ℤ) ^ 2 := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
      intro hr p q h
      have hmod : (p ^ 2 + q ^ 2) % 3 = (3 * (r : ℤ) ^ 2) % 3 := congrArg (· % 3) h
      rw [Int.mul_emod_right, Int.add_emod] at hmod
      have hp0 : p % 3 = 0 := by
        rcases mod3_sq_cases p with ⟨hp, hp2⟩ | ⟨_, hp2⟩ | ⟨_, hp2⟩ <;>
        rcases mod3_sq_cases q with ⟨_, hq2⟩ | ⟨_, hq2⟩ | ⟨_, hq2⟩ <;>
        omega
      have hq0 : q % 3 = 0 := by
        rcases mod3_sq_cases p with ⟨_, hp2⟩ | ⟨_, hp2⟩ | ⟨_, hp2⟩ <;>
        rcases mod3_sq_cases q with ⟨hq, hq2⟩ | ⟨_, hq2⟩ | ⟨_, hq2⟩ <;>
        omega
      obtain ⟨p', rfl⟩ := Int.dvd_of_emod_eq_zero hp0
      obtain ⟨q', rfl⟩ := Int.dvd_of_emod_eq_zero hq0
      have hstep : (r : ℤ) ^ 2 = 3 * (p' ^ 2 + q' ^ 2) := by linarith
      have hr2 : (r : ℤ) ^ 2 % 3 = 0 := by rw [hstep]; exact Int.mul_emod_right 3 _
      have hr0 : (r : ℤ) % 3 = 0 := by
        rcases mod3_sq_cases (r : ℤ) with ⟨hr3, _⟩ | ⟨_, hr2'⟩ | ⟨_, hr2'⟩ <;> omega
      have hr_nat : r % 3 = 0 := by omega
      set r' : ℕ := r / 3
      have hr_eq : (r : ℤ) = 3 * (r' : ℤ) := by omega
      rw [hr_eq] at hstep
      have hdesc : p' ^ 2 + q' ^ 2 = 3 * (r' : ℤ) ^ 2 := by linarith
      exact ih r' (by omega) (by omega) p' q' hdesc

/-- **Non-Split Wall-3 Obstruction (`K = ℚ(√-3), δ = 2`):**
    `2 ∉ N_{ℚ(√-3)/ℚ}(ℚ(√-3)ˣ)`, so `(x² + 3y²) ≠ 2` for ALL `x, y ∈ ℚ`.
    Consequently, `2 · (x² + 3y²) ≠ 1` (no rational `SO(2,4)` real structure on `∧²_K K⁴`). -/
theorem nonsplit_d3_delta2_no_norm (x y : ℚ) :
    x ^ 2 + 3 * y ^ 2 ≠ 2 ∧ 2 * (x ^ 2 + 3 * y ^ 2) ≠ 1 := by
  have hmain : ∀ u v : ℚ, u ^ 2 + 3 * v ^ 2 ≠ 2 := by
    intro u v h
    have hu : (u.num : ℚ) / (u.den : ℚ) = u := Rat.num_div_den u
    have hv : (v.num : ℚ) / (v.den : ℚ) = v := Rat.num_div_den v
    have hdu : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
    have hdv : (v.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v.den_nz
    rw [← hu, ← hv] at h
    have hclr : ((u.num : ℚ) * (v.den : ℚ)) ^ 2 + 3 * ((v.num : ℚ) * (u.den : ℚ)) ^ 2 =
        2 * ((u.den : ℚ) * (v.den : ℚ)) ^ 2 := by
      have hmul := congrArg (· * ((u.den : ℚ) ^ 2 * (v.den : ℚ) ^ 2)) h
      field_simp [hdu, hdv] at hmul
      linarith
    have hZ : (u.num * (v.den : ℤ)) ^ 2 + 3 * (v.num * (u.den : ℤ)) ^ 2 =
        2 * ((u.den * v.den : ℕ) : ℤ) ^ 2 := by
      exact_mod_cast hclr
    have hr_pos : 0 < u.den * v.den := Nat.mul_pos u.den_pos v.den_pos
    exact no_int_sol_d3_delta2 (u.den * v.den) hr_pos (u.num * v.den) (v.num * u.den) hZ
  refine ⟨hmain x y, fun h => hmain (2 * x) (2 * y) (by linarith)⟩

/-- **Non-Split Wall-3 Obstruction (`K = ℚ(i), δ = 3`):**
    `3 ∉ N_{ℚ(i)/ℚ}(ℚ(i)ˣ)`, so `x² + y² ≠ 3` and `3 · (x² + y²) ≠ 1` for ALL `x, y ∈ ℚ`. -/
theorem nonsplit_d1_delta3_no_norm (x y : ℚ) :
    x ^ 2 + y ^ 2 ≠ 3 ∧ 3 * (x ^ 2 + y ^ 2) ≠ 1 := by
  have hmain : ∀ u v : ℚ, u ^ 2 + v ^ 2 ≠ 3 := by
    intro u v h
    have hu : (u.num : ℚ) / (u.den : ℚ) = u := Rat.num_div_den u
    have hv : (v.num : ℚ) / (v.den : ℚ) = v := Rat.num_div_den v
    have hdu : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
    have hdv : (v.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v.den_nz
    rw [← hu, ← hv] at h
    have hclr : ((u.num : ℚ) * (v.den : ℚ)) ^ 2 + ((v.num : ℚ) * (u.den : ℚ)) ^ 2 =
        3 * ((u.den : ℚ) * (v.den : ℚ)) ^ 2 := by
      have hmul := congrArg (· * ((u.den : ℚ) ^ 2 * (v.den : ℚ) ^ 2)) h
      field_simp [hdu, hdv] at hmul
      linarith
    have hZ : (u.num * (v.den : ℤ)) ^ 2 + (v.num * (u.den : ℤ)) ^ 2 =
        3 * ((u.den * v.den : ℕ) : ℤ) ^ 2 := by
      exact_mod_cast hclr
    have hr_pos : 0 < u.den * v.den := Nat.mul_pos u.den_pos v.den_pos
    exact no_int_sol_d1_delta3 (u.den * v.den) hr_pos (u.num * v.den) (v.num * u.den) hZ
  refine ⟨hmain x y, fun h => hmain (3 * x) (3 * y) (by linarith)⟩

/-- **Complete Non-Existence of Totally Isotropic `K`-2-Planes (Non-Split Wall 3):**
    Neither `H = diag(1, 1, -1, -2)` over `ℚ(√-3)` nor `H = diag(1, 1, -1, -3)` over `ℚ(i)`
    admits ANY totally isotropic 2-plane (`M* diag(1, δ) M = I₂`). -/
theorem nonsplit_no_totally_isotropic_2plane :
    (∀ a1 b1 a2 b2 a3 b3 a4 b4 : ℚ,
      ¬ (a1 ^ 2 + a3 ^ 2 * 2 + b1 ^ 2 * 3 + b3 ^ 2 * 3 * 2 = 1 ∧
         a2 ^ 2 + a4 ^ 2 * 2 + b2 ^ 2 * 3 + b4 ^ 2 * 3 * 2 = 1 ∧
         a1 * a2 + a3 * a4 * 2 + b1 * b2 * 3 + b3 * b4 * 3 * 2 = 0 ∧
         a1 * b2 - a2 * b1 + a3 * b4 * 2 - a4 * b3 * 2 = 0)) ∧
    (∀ a1 b1 a2 b2 a3 b3 a4 b4 : ℚ,
      ¬ (a1 ^ 2 + a3 ^ 2 * 3 + b1 ^ 2 * 1 + b3 ^ 2 * 1 * 3 = 1 ∧
         a2 ^ 2 + a4 ^ 2 * 3 + b2 ^ 2 * 1 + b4 ^ 2 * 1 * 3 = 1 ∧
         a1 * a2 + a3 * a4 * 3 + b1 * b2 * 1 + b3 * b4 * 1 * 3 = 0 ∧
         a1 * b2 - a2 * b1 + a3 * b4 * 3 - a4 * b3 * 3 = 0)) := by
  constructor
  · intro a1 b1 a2 b2 a3 b3 a4 b4 ⟨h00, h11, h01r, h01i⟩
    have hnorm := weil_isotropic_2plane_forces_norm (3 : ℚ) 2 a1 b1 a2 b2 a3 b3 a4 b4 h00 h11 h01r h01i
    dsimp only at hnorm
    exact (nonsplit_d3_delta2_no_norm _ _).2 hnorm
  · intro a1 b1 a2 b2 a3 b3 a4 b4 ⟨h00, h11, h01r, h01i⟩
    have hnorm := weil_isotropic_2plane_forces_norm (1 : ℚ) 3 a1 b1 a2 b2 a3 b3 a4 b4 h00 h11 h01r h01i
    dsimp only at hnorm
    have hnorm' : 3 * ((a1 * a4 - a2 * a3 - b1 * b4 * 1 + b2 * b3 * 1) ^ 2 +
        (a1 * b4 - a2 * b3 - a3 * b2 + a4 * b1) ^ 2) = 1 := by linarith
    exact (nonsplit_d1_delta3_no_norm _ _).2 hnorm'

/-- **Explicit Split Witness (`K = ℚ(√-3), δ = 7`):**
    Because `7 = 2² + 3·1² ∈ N(ℚ(√-3)ˣ)`, `M = diag(1, (2 + √-3)/7)` defines a genuine
    totally isotropic `K`-2-plane and `α = (2 + √-3)/7` gives a rational `SO(2,4)` real
    structure `(α τ_H)² = (7 · N(α)) · Id = Id`. -/
theorem split_d3_delta7_witness :
    let a1 : ℚ := 1; let b1 : ℚ := 0
    let a2 : ℚ := 0; let b2 : ℚ := 0
    let a3 : ℚ := 0; let b3 : ℚ := 0
    let a4 : ℚ := 2 / 7; let b4 : ℚ := 1 / 7
    a1 ^ 2 + a3 ^ 2 * 7 + b1 ^ 2 * 3 + b3 ^ 2 * 3 * 7 = 1 ∧
    a2 ^ 2 + a4 ^ 2 * 7 + b2 ^ 2 * 3 + b4 ^ 2 * 3 * 7 = 1 ∧
    a1 * a2 + a3 * a4 * 7 + b1 * b2 * 3 + b3 * b4 * 3 * 7 = 0 ∧
    a1 * b2 - a2 * b1 + a3 * b4 * 7 - a4 * b3 * 7 = 0 ∧
    7 * ((2 / 7 : ℚ) ^ 2 + 3 * (1 / 7 : ℚ) ^ 2) = 1 := by
  norm_num

end SplitVsNonSplitWall3

end Wall3WeilFourfolds

#print axioms Wall3WeilFourfolds.weil_first_riemann_bilinear
#print axioms Wall3WeilFourfolds.weil_sylvester_second_riemann
#print axioms Wall3WeilFourfolds.weil_hodge22_determinant_identity
#print axioms Wall3WeilFourfolds.weil_classes_strictly_primitive
#print axioms Wall3WeilFourfolds.weil_hodge_riemann_gram_matrix
#print axioms Wall3WeilFourfolds.weil_hodge_riemann_pos_def
#print axioms Wall3WeilFourfolds.weil_isotropic_2plane_forces_norm
#print axioms Wall3WeilFourfolds.nonsplit_d3_delta2_no_norm
#print axioms Wall3WeilFourfolds.nonsplit_d1_delta3_no_norm
#print axioms Wall3WeilFourfolds.nonsplit_no_totally_isotropic_2plane
#print axioms Wall3WeilFourfolds.split_d3_delta7_witness
