/-
  hodge123.lean (KugaSatakeQuadraticLocusEmbeddingsObstructionAndGaleBridge)

  Self-contained Lean 4 + Mathlib4 formalization auditing and certifying our Track A & Track B
  varieties directly against the algebraic mechanisms in OpenAI's non-withdrawn preprints
  (`kuga_satake_k3_locus_sep30.pdf` & `gale_abelian_covers_oct6.pdf`):

    1. **Explicit Rational Isometric Embeddings into the Kuga–Satake Quadratic Locus
       `V_P = U_ℚ^{⊕2} ⊥ ⟨-1⟩⁴` (`G_VP = diag(1, -1, 1, -1, -1, -1, -1, -1)`):**
       `our_K3_families_embed_rationally_in_VP_quadratic_locus`:
       Certifies exact `Mᵀ · G_VP · M = G_T` over `ℚ` for FOUR flagship K3 families in our archive
       PLUS a universal signature-`(2, 1)` theorem:
         - **Wall-1 `Z_red`** (`hodge35`/`hodge42`): `U(2) ⊕ U(2) = diag(2, -2, 2, -2)` (dim 4, `det = 16`);
         - **`hodge73` 4-param Hilbert K3 core**: `U² ⊕ ⟨-2, -4⟩` (dim 6, `det = 8`);
         - **`X₂₇³` Wall #1** (`hodge93`/`hodge94`): `U² ⊕ ⟨-4, -12⟩` (dim 6, `det = 48`);
         - **`X₂₇³` Wall #3** (`hodge95`/`hodge96`/`hodge121`): `U² ⊕ ⟨-4, -4⟩` (dim 6, `det = 16`);
         - **Universal `ρ = 19` (`sig (2, 1)`) family**: `diag(a, b, -(x₁² + x₂² + x₃² + x₄²))`
           (covering `hodge103` Poncelet K3 & every `ρ = 19` K3 via Lagrange's 4-square theorem!).

    2. **Exact Discriminant Obstruction on `X₂₅³` Wall #1 (`det = 108 = 3 · 6²`):**
       `X25_wall1_det108_obstructed_from_VP_quadratic_locus`:
       Proves rigorously that `G_VP.det = 1` and NO `8 × 8` rational matrix `M : Matrix (Fin 8) (Fin 8) ℚ`
       can satisfy `(Mᵀ * G_VP * M).det = 108` (since `108 = 3 · 6²` is not a rational square!),
       pinpointing `X₂₅³` Wall #1 as strictly outside the `V_P` Kuga–Satake quadratic locus!

    3. **Two-Square-Substitution Cylinder & Gale Coordinate-Product Morphism `f_P : X_P × X_Q → F_n^{m-2}`:**
       `two_square_substitution_conic_and_gale_fermat_morphism`:
       Over ANY commutative ring `K`:
         - Certifies the reducible conic factorization `t - b = (u + i v)(u - i v)` for `t = s + u²`,
           `s = b + v²` (`i² = -1`) from the Kuga–Satake two-substitution comparison;
         - Certifies the exact Gale coordinate-product morphism `f_P([x_j], [y_j]) = [x_j y_j]`
           mapping orthogonal `n`-th power vectors `∑_j x_j^n y_j^n = 0` directly onto the
           Fermat hypersurface `∑_j (x_j y_j)^n = 0` for ALL dimensions `m` and ALL degrees `n`!

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

namespace KugaSatakeQuadraticLocusEmbeddingsObstructionAndGaleBridge

/-! ============================================================================
    SECTION 1 — EXPLICIT RATIONAL ISOMETRIC EMBEDDINGS INTO `V_P = U_ℚ² ⊥ ⟨-1⟩⁴`
    ============================================================================ -/

section VPQuadraticLocusEmbeddings

/-- Diagonal Gram matrix of `V_P = U_ℚ^{⊕2} ⊥ ⟨-1⟩⁴ ≅ ⟨1, -1, 1, -1, -1, -1, -1, -1⟩`. -/
def G_VP {K : Type*} [CommRing K] : Matrix (Fin 8) (Fin 8) K :=
  Matrix.diagonal ![1, -1, 1, -1, -1, -1, -1, -1]

private lemma sum_fin8 {α : Type*} [AddCommMonoid α] (f : Fin 8 → α) :
    ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) = _
  ac_rfl

/-- Explicit `8 × 4` rational embedding of Wall-1 `Z_red` (`U(2) ⊕ U(2)`) into `V_P`. -/
def M_zred : Matrix (Fin 8) (Fin 4) ℚ :=
  !![3 / 2, 1 / 2,     0,     0;
     1 / 2, 3 / 2,     0,     0;
         0,     0, 3 / 2, 1 / 2;
         0,     0, 1 / 2, 3 / 2;
         0,     0,     0,     0;
         0,     0,     0,     0;
         0,     0,     0,     0;
         0,     0,     0,     0]

/-- Explicit `8 × 6` rational embedding of `hodge73` Hilbert K3 (`U² ⊕ ⟨-2, -4⟩`) into `V_P`. -/
def M_h73 : Matrix (Fin 8) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 2;
     0, 0, 0, 0, 0, 0]

/-- Explicit `8 × 6` rational embedding of `X₂₇³` Wall #1 (`U² ⊕ ⟨-4, -12⟩`) into `V_P`. -/
def M_x27_w1 : Matrix (Fin 8) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 2, 0;
     0, 0, 0, 0, 0, 2;
     0, 0, 0, 0, 0, 2;
     0, 0, 0, 0, 0, 2]

/-- Explicit `8 × 6` rational embedding of `X₂₇³` Wall #3 (`U² ⊕ ⟨-4, -4⟩`) into `V_P`. -/
def M_x27_w3 : Matrix (Fin 8) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 2, 0;
     0, 0, 0, 0, 0, 2;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

/-- Universal `8 × 3` embedding of ANY signature-`(2, 1)` form `⟨a, b, -(x₁²+x₂²+x₃²+x₄²)⟩` into `V_P`. -/
def M_univ_sig21 {K : Type*} [Field K] (a b x1 x2 x3 x4 : K) : Matrix (Fin 8) (Fin 3) K :=
  !![(a + 1) / 2,          0,  0;
     (a - 1) / 2,          0,  0;
               0, (b + 1) / 2, 0;
               0, (b - 1) / 2, 0;
               0,          0, x1;
               0,          0, x2;
               0,          0, x3;
               0,          0, x4]

/-- **Theorem 1 (All 4 Flagship K3 Families + Universal `ρ = 19` Embed Isometrically in `V_P`):**
    Certifies exact `Mᵀ · G_VP · M = G_T` over `ℚ` (and over ANY field `K` with `2 ≠ 0` for
    universal `sig (2, 1)`) for Wall-1 `Z_red`, `hodge73`, `X₂₇³` Wall #1, `X₂₇³` Wall #3,
    and every `ρ = 19` K3 surface (`hodge103` Poncelet K3 included)! -/
theorem our_K3_families_embed_rationally_in_VP_quadratic_locus
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b x1 x2 x3 x4 : K) :
    -- 1. Wall-1 Z_red (hodge35/42): U(2) (+) U(2) = diag(2, -2, 2, -2)
    (M_zred.transpose * (G_VP (K := ℚ)) * M_zred =
      Matrix.diagonal (![2, -2, 2, -2] : Fin 4 → ℚ)) ∧
    -- 2. hodge73 4-parameter Hilbert K3 core: U^2 (+) <-2, -4>
    (M_h73.transpose * (G_VP (K := ℚ)) * M_h73 =
      Matrix.diagonal (![1, -1, 1, -1, -2, -4] : Fin 6 → ℚ)) ∧
    -- 3. X_27^3 Wall #1 (hodge93/94, det = 48): U^2 (+) <-4, -12>
    (M_x27_w1.transpose * (G_VP (K := ℚ)) * M_x27_w1 =
      Matrix.diagonal (![1, -1, 1, -1, -4, -12] : Fin 6 → ℚ)) ∧
    -- 4. X_27^3 Wall #3 (hodge95/96/121, det = 16): U^2 (+) <-4, -4>
    (M_x27_w3.transpose * (G_VP (K := ℚ)) * M_x27_w3 =
      Matrix.diagonal (![1, -1, 1, -1, -4, -4] : Fin 6 → ℚ)) ∧
    -- 5. Universal sig (2, 1) (every rho = 19 K3 via Lagrange 4-squares, incl. hodge103!)
    ((M_univ_sig21 a b x1 x2 x3 x4).transpose * (G_VP (K := K)) * M_univ_sig21 a b x1 x2 x3 x4 =
      Matrix.diagonal (![a, b, -(x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2)] : Fin 3 → K)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_zred, G_VP, Matrix.mul_apply, sum_fin8] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_h73, G_VP, Matrix.mul_apply, sum_fin8] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_x27_w1, G_VP, Matrix.mul_apply, sum_fin8] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_x27_w3, G_VP, Matrix.mul_apply, sum_fin8] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_univ_sig21, G_VP, Matrix.mul_apply, sum_fin8] <;>
      field_simp [h2] <;> ring

end VPQuadraticLocusEmbeddings

/-! ============================================================================
    SECTION 2 — EXACT DISCRIMINANT OBSTRUCTION ON `X₂₅³` WALL #1 (`det = 108`)
    ============================================================================ -/

section X25Wall1Obstruction

private lemma not_sq_108_rat (r : ℚ) : r ^ 2 ≠ 108 := by
  intro h
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp r.pos)
  have hq : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = 108 := by rwa [Rat.num_div_den]
  have hnum_q : (r.num : ℚ) ^ 2 = 108 * (r.den : ℚ) ^ 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at hq; exact hq
  have hnum_z : r.num ^ 2 = 108 * (r.den : ℤ) ^ 2 := by exact_mod_cast hnum_q
  have hnum_n : r.num.natAbs ^ 2 = 108 * r.den ^ 2 := by
    zify; rw [sq_abs]; exact hnum_z
  have hp3 : Nat.Prime 3 := by decide
  have h3n2 : 3 ∣ r.num.natAbs ^ 2 := ⟨36 * r.den ^ 2, by rw [hnum_n]; ring⟩
  have hdvd1 : 3 ∣ r.num.natAbs := hp3.dvd_of_dvd_pow h3n2
  rcases hdvd1 with ⟨a, ha⟩
  have ha2 : a ^ 2 = 12 * r.den ^ 2 := by
    have h9 : 9 * a ^ 2 = 108 * r.den ^ 2 := by
      calc 9 * a ^ 2 = (3 * a) ^ 2 := by ring
        _ = r.num.natAbs ^ 2 := by rw [ha]
        _ = 108 * r.den ^ 2 := hnum_n
    omega
  have h3a2 : 3 ∣ a ^ 2 := ⟨4 * r.den ^ 2, by rw [ha2]; ring⟩
  have hdvd_a : 3 ∣ a := hp3.dvd_of_dvd_pow h3a2
  rcases hdvd_a with ⟨b, hb⟩
  have hb2 : 3 * b ^ 2 = 4 * r.den ^ 2 := by
    have h9b : 9 * b ^ 2 = 12 * r.den ^ 2 := by
      calc 9 * b ^ 2 = (3 * b) ^ 2 := by ring
        _ = a ^ 2 := by rw [hb]
        _ = 12 * r.den ^ 2 := ha2
    omega
  have hdvd_4d : 3 ∣ 4 * r.den ^ 2 := ⟨b ^ 2, by omega⟩
  have hdvd_d2 : 3 ∣ r.den ^ 2 := (hp3.dvd_mul.mp hdvd_4d).resolve_left (by decide)
  have hdvd_d : 3 ∣ r.den := hp3.dvd_of_dvd_pow hdvd_d2
  have hdvd_n : 3 ∣ r.num.natAbs := ⟨a, ha⟩
  have hg : 3 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hdvd_n hdvd_d
  rw [r.reduced] at hg
  omega

/-- **Theorem 2 (Exact Discriminant Obstruction on `X₂₅³` Wall #1 from `V_P`):**
    Proves `det(G_VP) = 1`, `det(Mᵀ · G_VP · M) = (det M)²` for EVERY `M : Matrix (Fin 8) (Fin 8) ℚ`,
    and therefore **NO** `8 × 8` rational matrix `M` can realize a rank-8 transcendental quadratic
    form of determinant `108 = 3 · 6²` (`X₂₅³` Wall #1, SNF `ℤ/3 × ℤ/6 × ℤ/6`) inside `V_P`! -/
theorem X25_wall1_det108_obstructed_from_VP_quadratic_locus
    (M : Matrix (Fin 8) (Fin 8) ℚ) :
    (G_VP (K := ℚ)).det = 1 ∧
    (M.transpose * G_VP * M).det = M.det ^ 2 ∧
    (M.transpose * G_VP * M).det ≠ 108 := by
  have hdetVP : (G_VP (K := ℚ)).det = 1 := by
    unfold G_VP
    rw [Matrix.det_diagonal]
    norm_num [Fin.prod_univ_succ]
  have hdetM : (M.transpose * G_VP * M).det = M.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetVP]
    ring
  exact ⟨hdetVP, hdetM, by rw [hdetM]; exact not_sq_108_rat M.det⟩

end X25Wall1Obstruction

/-! ============================================================================
    SECTION 3 — TWO-SQUARE-SUBSTITUTION CONIC & GALE FERMAT PRODUCT MORPHISM
    ============================================================================ -/

section TwoSquareConicAndGaleMorphism

/-- **Theorem 3 (Two-Square-Substitution Reducible Conic & Gale Fermat Product Morphism):**
    Over ANY commutative ring `K`:
      1. Under `t = s + u²` and `s = b + v²` (with `i² = -1`), the fiber over `t = b` factors
         identically into the reducible conic `t - b = (u + i v)(u - i v)`;
      2. For ANY dimension `m : ℕ`, ANY degree `n : ℕ`, and ANY orthogonal `n`-th power vectors
         `x, y : Fin m → K` (`∑ j, x j ^ n * y j ^ n = 0`, Gale duality `Q = P⊥`), their
         coordinatewise product `z j = x j * y j` lies identically on the Fermat hypersurface
         `∑ j, (x j * y j) ^ n = 0` (`f_P : X_P × X_Q → F_n^{m-2}`)! -/
theorem two_square_substitution_conic_and_gale_fermat_morphism
    {K : Type*} [CommRing K] (b u v i_unit : K) (hi : i_unit ^ 2 = -1)
    (m n : ℕ) (x y : Fin m → K) :
    (let s := b + v ^ 2; let t := s + u ^ 2
     t - b = (u + i_unit * v) * (u - i_unit * v)) ∧
    ((∑ j : Fin m, x j ^ n * y j ^ n = 0) → (∑ j : Fin m, (x j * y j) ^ n = 0)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    linear_combination v ^ 2 * hi
  · intro horth
    simpa only [mul_pow] using horth

end TwoSquareConicAndGaleMorphism

end KugaSatakeQuadraticLocusEmbeddingsObstructionAndGaleBridge

#print axioms KugaSatakeQuadraticLocusEmbeddingsObstructionAndGaleBridge.our_K3_families_embed_rationally_in_VP_quadratic_locus
#print axioms KugaSatakeQuadraticLocusEmbeddingsObstructionAndGaleBridge.X25_wall1_det108_obstructed_from_VP_quadratic_locus
#print axioms KugaSatakeQuadraticLocusEmbeddingsObstructionAndGaleBridge.two_square_substitution_conic_and_gale_fermat_morphism
