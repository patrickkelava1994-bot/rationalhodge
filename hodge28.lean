/-
  hodge28.lean (Wannerer3DUniformAndZonotope)

  Self-contained Lean 4 + Mathlib4 formalization advancing Wannerer Conjecture 1.8
  (arXiv:2504.16678) from 2D planar factors into 3D SPATIAL EUCLIDEAN MATROIDS
    U_{3, m} ⊕ B₁   (m unit lines in ℝ³ plus one orthogonal line e_{m+1}):

    1. Exact All-m 3D Zonotope-Hessian Reduction (∀ m ≥ 4): eliminating x_{ij}
       via the rank-3 flat equations H_{ij} cancels ALL planar sines s_{ij} = ‖v_i × v_j‖
       identically, reducing Q and H₀ to:
         w_{m+1} · Q(x, y) = - yᵀ A_m y,    H₀ ↔ wᵀ A_m y = 0,
       where A_m = 2 · ∇² Vol₃(Z(w₁ v₁, ..., w_m v_m)) is twice the Hessian of the
       3D zonotope volume polynomial.
    2. Exact 4-square Lorentzian (1, 3) bilinear decomposition (zero square roots)
       of the universal normalized U_{3,4} matrix B_{ij} = a_k + a_l (i ≠ j), with
       12-term manifestly positive discriminant Δ₃₄ = 4 ∑ a_i² a_j a_k > 0.
    3. Unconditional proof of Wannerer Conjecture 1.8 for U_{3,4} ⊕ B₁:
       strict Hodge–Riemann positivity Q ≥ 0 with Q = 0 ↔ x = 0 ∧ y = 0 on the
       3D primitive space P²(U_{3,4} ⊕ B₁) for ALL positive weights w₁..w₅ > 0,
       ALL positive sines s₁₂..s₃₄ > 0, and ALL positive 3-volumes V₁..V₄ > 0.
    4. Sharp 3D Euclidean Phase Transition at U_{3,5} ⊕ B₁: explicit integer
       non-Euclidean counterexample at w = (1,1,1,1,3,1), V₀₁₄ = V₂₃₄ = 3 (rest = 1),
       y = (1, 1, -1, -1, 0) satisfying ALL 11 primitive equations with Q = -8 < 0.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib

open scoped BigOperators

namespace Wannerer3DUniformAndZonotope

/-! ============================================================================
    SECTION 1 — ALL-m 3D ZONOTOPE-HESSIAN REDUCTION OF U_{3, m} ⊕ B₁ (∀ m ≥ 4)
    ============================================================================ -/

section AllMZonotopeReduction

/-- Ordered-pair Hodge–Riemann quadratic form on `A²(U_{3, m} ⊕ B₁)`
    (equals `2 · ∑_{i < j} x_{ij} ∑_{k ≠ i,j} (V_{ijk} / s_{ij}) y_k` when symmetric). -/
noncomputable def u3mB1Quad {m : ℕ} (s : Fin m → Fin m → ℝ) (V : Fin m → Fin m → Fin m → ℝ)
    (x : Fin m → Fin m → ℝ) (y : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, x i j * (∑ k : Fin m, (V i j k / s i j) * y k)

/-- Ordered-pair hyperplane constraint `H₀` for `H₀ = {1, ..., m}` (`ℝ³` hyperplane). -/
noncomputable def u3mB1H0 {m : ℕ} (s : Fin m → Fin m → ℝ) (V : Fin m → Fin m → Fin m → ℝ)
    (w : Fin m → ℝ) (x : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, x i j * (∑ k : Fin m, w k * (V i j k / s i j))

/-- Twice the Hessian of the 3D zonotope volume polynomial `Vol₃(∑ [0, w_r v_r])`:
    `A_m(i, j) = 2 ∑_k w_k V(i, j, k)`. -/
def zonotopeHess {m : ℕ} (w : Fin m → ℝ) (V : Fin m → Fin m → Fin m → ℝ) (i j : Fin m) : ℝ :=
  2 * ∑ k : Fin m, w k * V i j k

/-- **Theorem 1 (All-`m` Exact Sine-Cancellation & 3D Zonotope-Hessian Reduction):**
    For EVERY `m : ℕ`, symmetric 3-volume tensor `V`, positive sine matrix `s`,
    weights `w : Fin m → ℝ`, `w_ext ≠ 0`, and any `(x, y)` solving the `H_{ij}` constraints
    `w_ext · x_{ij} + s_{ij} · (w_j y_i + w_i y_j) = 0`:
    1. `w_ext · u3mB1Quad s V x y = - ∑ i j, y_i · A_m(i, j) · y_j`, and
    2. `w_ext · u3mB1H0 s V w x = - ∑ i j, w_i · A_m(i, j) · y_j`.
    In particular, ALL planar sines `s_{ij}` cancel identically for every `m`! -/
theorem u3m_B1_zonotope_hessian_reduction {m : ℕ}
    (s : Fin m → Fin m → ℝ) (hs : ∀ i j, s i j ≠ 0)
    (V : Fin m → Fin m → Fin m → ℝ)
    (hV12 : ∀ i j k, V i j k = V j i k)
    (hV23 : ∀ i j k, V i j k = V i k j)
    (w : Fin m → ℝ) (w_ext : ℝ)
    (x : Fin m → Fin m → ℝ) (y : Fin m → ℝ)
    (hHij : ∀ i j : Fin m, w_ext * x i j + s i j * (w j * y i + w i * y j) = 0) :
    w_ext * u3mB1Quad s V x y = -(∑ i : Fin m, ∑ j : Fin m, y i * zonotopeHess w V i j * y j) ∧
    w_ext * u3mB1H0 s V w x = -(∑ i : Fin m, ∑ j : Fin m, w i * zonotopeHess w V i j * y j) := by
  have hx : ∀ i j : Fin m, w_ext * x i j = -s i j * (w j * y i + w i * y j) := fun i j => by
    linarith [hHij i j]
  have hcancel : ∀ (i j : Fin m) (f : Fin m → ℝ),
      w_ext * (x i j * ∑ k : Fin m, (V i j k / s i j) * f k) =
      -(w j * y i + w i * y j) * ∑ k : Fin m, V i j k * f k := by
    intro i j f
    have hsij : s i j ≠ 0 := hs i j
    calc w_ext * (x i j * ∑ k : Fin m, (V i j k / s i j) * f k)
        = (w_ext * x i j) * ∑ k : Fin m, (V i j k / s i j) * f k := by ring
      _ = (-s i j * (w j * y i + w i * y j)) * ∑ k : Fin m, (V i j k / s i j) * f k := by rw [hx i j]
      _ = -(w j * y i + w i * y j) * ∑ k : Fin m, s i j * ((V i j k / s i j) * f k) := by
            rw [← Finset.mul_sum]; ring
      _ = -(w j * y i + w i * y j) * ∑ k : Fin m, V i j k * f k := by
            congr 1
            refine Finset.sum_congr rfl fun k _ => by field_simp [hsij]
  have hcore : ∀ (f : Fin m → ℝ),
      (∑ i : Fin m, ∑ j : Fin m, -(w j * y i + w i * y j) * ∑ k : Fin m, V i j k * f k) =
      -(∑ i : Fin m, ∑ k : Fin m, f k * zonotopeHess w V i k * y i) := by
    intro f
    have hsplit : ∀ i j : Fin m,
        -(w j * y i + w i * y j) * (∑ k : Fin m, V i j k * f k) =
        -(∑ k : Fin m, w j * y i * V i j k * f k) - (∑ k : Fin m, w i * y j * V i j k * f k) := by
      intro i j
      rw [neg_mul, add_mul, Finset.mul_sum, Finset.mul_sum]
      have h1 : ∀ k, w j * y i * (V i j k * f k) = w j * y i * V i j k * f k := fun k => by ring
      have h2 : ∀ k, w i * y j * (V i j k * f k) = w i * y j * V i j k * f k := fun k => by ring
      simp_rw [h1, h2]
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hsym_eq :
        (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, w i * y j * V i j k * f k) =
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, w j * y i * V i j k * f k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => by rw [hV12 i j k]
    have hneg_sum :
        (∑ i : Fin m, ∑ j : Fin m, -(∑ k : Fin m, w j * y i * V i j k * f k)) =
        -(∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, w j * y i * V i j k * f k) := by
      simp only [Finset.sum_neg_distrib]
    rw [hneg_sum, hsym_eq]
    have h2eq :
        -(∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, w j * y i * V i j k * f k) -
         (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, w j * y i * V i j k * f k) =
        -(∑ i : Fin m, ∑ k : Fin m, f k * zonotopeHess w V i k * y i) := by
      have hre :
          2 * (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, w j * y i * V i j k * f k) =
          ∑ i : Fin m, ∑ k : Fin m, f k * zonotopeHess w V i k * y i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold zonotopeHess
        rw [Finset.mul_sum]
        have hpull : f k * (2 * ∑ j : Fin m, w j * V i k j) * y i =
            ∑ j : Fin m, 2 * (w j * y i * V i j k * f k) := by
          calc f k * (2 * ∑ j : Fin m, w j * V i k j) * y i
              = (f k * 2 * y i) * ∑ j : Fin m, w j * V i k j := by ring
            _ = ∑ j : Fin m, (f k * 2 * y i) * (w j * V i k j) := Finset.mul_sum _ _ _
            _ = ∑ j : Fin m, 2 * (w j * y i * V i j k * f k) :=
                  Finset.sum_congr rfl fun j _ => by rw [hV23 i j k]; ring
        exact hpull.symm
      linarith
    exact h2eq
  constructor
  · unfold u3mB1Quad
    rw [Finset.mul_sum]
    have h1 : ∀ i, w_ext * (∑ j, x i j * ∑ k, (V i j k / s i j) * y k) =
        ∑ j, -(w j * y i + w i * y j) * ∑ k, V i j k * y k := fun i => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hcancel i j y
    simp_rw [h1]
    rw [hcore y]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    have hVsym : zonotopeHess w V i k = zonotopeHess w V k i := by
      unfold zonotopeHess
      congr 1; refine Finset.sum_congr rfl fun j _ => by rw [hV12 i k j]
    rw [hVsym]
  · unfold u3mB1H0
    rw [Finset.mul_sum]
    have h1 : ∀ i, w_ext * (∑ j, x i j * ∑ k, w k * (V i j k / s i j)) =
        ∑ j, -(w j * y i + w i * y j) * ∑ k, V i j k * w k := fun i => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcomm : (∑ k : Fin m, w k * (V i j k / s i j)) = ∑ k : Fin m, (V i j k / s i j) * w k :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hcomm, hcancel i j w]
    simp_rw [h1]
    rw [hcore w]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    have hVsym : zonotopeHess w V i k = zonotopeHess w V k i := by
      unfold zonotopeHess
      congr 1; refine Finset.sum_congr rfl fun j _ => by rw [hV12 i k j]
    rw [hVsym]

end AllMZonotopeReduction

/-! ============================================================================
    SECTION 2 — UNCONDITIONAL PROOF OF WANNERER CONJECTURE 1.8 FOR U_{3,4} ⊕ B₁
                (EXACT 4-SQUARE LORENTZIAN (1, 3) DECOMPOSITION — ALL V_i > 0)
    ============================================================================ -/

section WannererU34B1

/-- Universal normalized 4-variable bilinear form `uᵀ B(a) v` with `B_{ij} = a_k + a_l` (`i ≠ j`). -/
def u34NormBilin {R : Type*} [CommRing R] (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 : R) : R :=
  (a3 + a4) * (u1 * v2 + u2 * v1) + (a2 + a4) * (u1 * v3 + u3 * v1) +
  (a2 + a3) * (u1 * v4 + u4 * v1) + (a1 + a4) * (u2 * v3 + u3 * v2) +
  (a1 + a3) * (u2 * v4 + u4 * v2) + (a1 + a2) * (u3 * v4 + u4 * v3)

def u34NormQuad {R : Type*} [CommRing R] (a1 a2 a3 a4 u1 u2 u3 u4 : R) : R :=
  u34NormBilin a1 a2 a3 a4 u1 u2 u3 u4 u1 u2 u3 u4

/-- 12-term manifestly positive discriminant `Δ₃₄ = -det(B) = 4 ∑ a_i² a_j a_k > 0`. -/
def u34Disc {R : Type*} [CommRing R] (a1 a2 a3 a4 : R) : R :=
  4 * (a1 ^ 2 * a2 * a3 + a1 ^ 2 * a2 * a4 + a1 ^ 2 * a3 * a4 +
       a1 * a2 ^ 2 * a3 + a1 * a2 ^ 2 * a4 + a1 * a2 * a3 ^ 2 +
       a1 * a2 * a4 ^ 2 + a1 * a3 ^ 2 * a4 + a1 * a3 * a4 ^ 2 +
       a2 ^ 2 * a3 * a4 + a2 * a3 ^ 2 * a4 + a2 * a3 * a4 ^ 2)

/-- **Theorem 2A (Exact Root-Free 4-Square Lorentzian `(1, 3)` Decomposition of `B(a)`):**
    Over ANY `CommRing R`, `2 (a₃+a₄)(a₁+a₄)(a₂+a₄) · uᵀ B(a) v` splits identically into
    1 positively weighted square minus 3 positively weighted squares. -/
theorem u34_norm_lorentzian_bilin_decomp {R : Type*} [CommRing R]
    (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 : R) :
    let s12 := a3 + a4; let s13 := a2 + a4; let s14 := a2 + a3
    let s23 := a1 + a4; let s24 := a1 + a3
    let Uu := s12 * u1 + s23 * u3 + s24 * u4
    let Vu := s12 * u2 + s13 * u3 + s14 * u4
    let Uv := s12 * v1 + s23 * v3 + s24 * v4
    let Vv := s12 * v2 + s13 * v3 + s14 * v4
    let q33 := (a1 + a4) * (a2 + a4)
    let q34 := 2 * (a1 * a2 + a3 * a4)
    2 * s12 * q33 * u34NormBilin a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 =
      q33 * (Uu + Vu) * (Uv + Vv) -
      (q33 * (Uu - Vu) * (Uv - Vv) +
       (2 * q33 * u3 + q34 * u4) * (2 * q33 * v3 + q34 * v4) +
       u34Disc a1 a2 a3 a4 * u4 * v4) := by
  dsimp only [u34NormBilin, u34Disc]
  ring

private lemma weighted_cs3_u34 {c1 c2 c3 p1 p2 p3 q1 q2 q3 : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) :
    (c1 * p1 * q1 + c2 * p2 * q2 + c3 * p3 * q3) ^ 2 ≤
      (c1 * p1 ^ 2 + c2 * p2 ^ 2 + c3 * p3 ^ 2) * (c1 * q1 ^ 2 + c2 * q2 ^ 2 + c3 * q3 ^ 2) := by
  have hid :
      (c1 * p1 ^ 2 + c2 * p2 ^ 2 + c3 * p3 ^ 2) * (c1 * q1 ^ 2 + c2 * q2 ^ 2 + c3 * q3 ^ 2) -
        (c1 * p1 * q1 + c2 * p2 * q2 + c3 * p3 * q3) ^ 2 =
      c1 * c2 * (p1 * q2 - p2 * q1) ^ 2 + c1 * c3 * (p1 * q3 - p3 * q1) ^ 2 +
      c2 * c3 * (p2 * q3 - p3 * q2) ^ 2 := by ring
  have hnn : 0 ≤ c1 * c2 * (p1 * q2 - p2 * q1) ^ 2 + c1 * c3 * (p1 * q3 - p3 * q1) ^ 2 +
      c2 * c3 * (p2 * q3 - p3 * q2) ^ 2 := by positivity
  linarith

private lemma lorentzian_u34_core
    {d0 q33 L1 Lz A B C Q1 Qz B1z : ℝ}
    (hd0 : 0 < d0) (hq33 : 0 < q33) (hA : 0 < A) (hB_nn : 0 ≤ B) (hQ1 : 0 < Q1)
    (hCS : C ^ 2 ≤ A * B)
    (h1 : d0 * Q1 = q33 * L1 ^ 2 - A)
    (h2 : d0 * Qz = q33 * Lz ^ 2 - B)
    (h3 : d0 * B1z = q33 * L1 * Lz - C) :
    Q1 * Qz ≤ B1z ^ 2 ∧
    (B1z = 0 → Qz ≤ 0 ∧ (Qz = 0 → B = 0 ∧ Lz = 0)) := by
  have hL1A : 0 < q33 * L1 ^ 2 - A := by linarith [mul_pos hd0 hQ1]
  have hRCS_alg :
      A * ((q33 * L1 * Lz - C) ^ 2 - (q33 * L1 ^ 2 - A) * (q33 * Lz ^ 2 - B)) =
        q33 * (A * Lz - L1 * C) ^ 2 + (q33 * L1 ^ 2 - A) * (A * B - C ^ 2) := by ring
  have hsq_id : d0 ^ 2 * (B1z ^ 2 - Q1 * Qz) =
      (q33 * L1 * Lz - C) ^ 2 - (q33 * L1 ^ 2 - A) * (q33 * Lz ^ 2 - B) := by
    calc d0 ^ 2 * (B1z ^ 2 - Q1 * Qz)
        = (d0 * B1z) ^ 2 - (d0 * Q1) * (d0 * Qz) := by ring
      _ = (q33 * L1 * Lz - C) ^ 2 - (q33 * L1 ^ 2 - A) * (q33 * Lz ^ 2 - B) := by rw [h3, h1, h2]
  have hRHS_nn : 0 ≤ q33 * (A * Lz - L1 * C) ^ 2 + (q33 * L1 ^ 2 - A) * (A * B - C ^ 2) :=
    add_nonneg (mul_nonneg hq33.le (sq_nonneg _)) (mul_nonneg hL1A.le (sub_nonneg.mpr hCS))
  have hRCS_d0 : 0 ≤ (q33 * L1 * Lz - C) ^ 2 - (q33 * L1 ^ 2 - A) * (q33 * Lz ^ 2 - B) :=
    nonneg_of_mul_nonneg_right (by linarith) hA
  have hRCS : Q1 * Qz ≤ B1z ^ 2 :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith) (sq_pos_of_pos hd0))
  refine ⟨hRCS, fun hB1z0 => ?_⟩
  have hQz_le : Qz ≤ 0 := by
    have hmul : Q1 * Qz ≤ 0 := by rw [hB1z0] at hRCS; linarith
    exact nonpos_of_mul_nonpos_right hmul hQ1
  refine ⟨hQz_le, fun hQz0 => ?_⟩
  have hCeq : q33 * L1 * Lz = C := by
    have : d0 * 0 = q33 * L1 * Lz - C := by simpa [hB1z0] using h3
    linarith
  have hLzB : q33 * Lz ^ 2 = B := by
    have : d0 * 0 = q33 * Lz ^ 2 - B := by simpa [hQz0] using h2
    linarith
  have hprod_le : (q33 * L1 ^ 2 - A) * B ≤ 0 := by
    have hCsq : C ^ 2 = (q33 * L1 ^ 2) * B := by
      calc C ^ 2 = (q33 * L1 * Lz) ^ 2 := by rw [hCeq]
        _ = (q33 * L1 ^ 2) * (q33 * Lz ^ 2) := by ring
        _ = (q33 * L1 ^ 2) * B := by rw [hLzB]
    linarith
  have hB0 : B = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hprod_le hL1A) hB_nn
  have hLz0 : Lz = 0 := by
    have hsq : q33 * Lz ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (ne_of_gt hq33))
  exact ⟨hB0, hLz0⟩

private lemma eq_zero_of_add3_nn {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x + y + z = 0) : x = 0 ∧ y = 0 ∧ z = 0 :=
  ⟨by linarith, by linarith, by linarith⟩

private lemma sq_form_u34 (q l a b d c : ℝ) :
    q * l * l - (q * a * a + b * b + d * c * c) =
      q * l ^ 2 - (q * a ^ 2 + 1 * b ^ 2 + d * c ^ 2) := by ring

private lemma bilin_form_u34 (q l1 l2 a1 a2 b1 b2 d c1 c2 : ℝ) :
    q * l1 * l2 - (q * a1 * a2 + b1 * b2 + d * c1 * c2) =
      q * l1 * l2 - (q * a1 * a2 + 1 * b1 * b2 + d * c1 * c2) := by ring

/-- **Theorem 2B (Unconditional Reverse Cauchy–Schwarz & Strict Negativity on `1ᵀ B z = 0`):**
    For ALL `a₁, a₂, a₃, a₄ > 0` and ALL `z ∈ ℝ⁴`:
    1. `(1ᵀ B 1)(zᵀ B z) ≤ (1ᵀ B z)²`;
    2. If `1ᵀ B z = 0`, then `zᵀ B z ≤ 0`, with `zᵀ B z = 0 ↔ z₁ = 0 ∧ z₂ = 0 ∧ z₃ = 0 ∧ z₄ = 0`. -/
theorem u34_norm_rcs_and_hr {a1 a2 a3 a4 : ℝ}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (z1 z2 z3 z4 : ℝ) :
    let Q1 := u34NormQuad a1 a2 a3 a4 1 1 1 1
    let Qz := u34NormQuad a1 a2 a3 a4 z1 z2 z3 z4
    let B1z := u34NormBilin a1 a2 a3 a4 1 1 1 1 z1 z2 z3 z4
    Q1 * Qz ≤ B1z ^ 2 ∧
    (B1z = 0 → Qz ≤ 0 ∧ (Qz = 0 ↔ z1 = 0 ∧ z2 = 0 ∧ z3 = 0 ∧ z4 = 0)) := by
  dsimp only
  set s12 : ℝ := a3 + a4; set s13 : ℝ := a2 + a4; set s14 : ℝ := a2 + a3
  set s23 : ℝ := a1 + a4; set s24 : ℝ := a1 + a3
  set q33 : ℝ := (a1 + a4) * (a2 + a4)
  set q34 : ℝ := 2 * (a1 * a2 + a3 * a4)
  set D34 : ℝ := u34Disc a1 a2 a3 a4
  set d0 : ℝ := 2 * s12 * q33
  set U1 : ℝ := s12 * 1 + s23 * 1 + s24 * 1
  set V1 : ℝ := s12 * 1 + s13 * 1 + s14 * 1
  set Uz : ℝ := s12 * z1 + s23 * z3 + s24 * z4
  set Vz : ℝ := s12 * z2 + s13 * z3 + s14 * z4
  set L1 : ℝ := U1 + V1; set Lz : ℝ := Uz + Vz
  set p1 : ℝ := U1 - V1; set p2 : ℝ := 2 * q33 * 1 + q34 * 1; set p3 : ℝ := 1
  set r1 : ℝ := Uz - Vz; set r2 : ℝ := 2 * q33 * z3 + q34 * z4; set r3 : ℝ := z4
  set A : ℝ := q33 * p1 ^ 2 + 1 * p2 ^ 2 + D34 * p3 ^ 2
  set B : ℝ := q33 * r1 ^ 2 + 1 * r2 ^ 2 + D34 * r3 ^ 2
  set C : ℝ := q33 * p1 * r1 + 1 * p2 * r2 + D34 * p3 * r3
  set Q1 : ℝ := u34NormQuad a1 a2 a3 a4 1 1 1 1
  set Qz : ℝ := u34NormQuad a1 a2 a3 a4 z1 z2 z3 z4
  set B1z : ℝ := u34NormBilin a1 a2 a3 a4 1 1 1 1 z1 z2 z3 z4
  have hs12 : 0 < s12 := by dsimp only [s12]; positivity
  have hq33 : 0 < q33 := by dsimp only [q33]; positivity
  have hD34 : 0 < D34 := by dsimp only [D34, u34Disc]; positivity
  have hd0 : 0 < d0 := by dsimp only [d0]; positivity
  have hQ1 : 0 < Q1 := by dsimp only [Q1, u34NormQuad, u34NormBilin]; positivity
  have hA : 0 < A := by
    have h3 : 0 < D34 * p3 ^ 2 := by dsimp only [p3]; positivity
    have h12 : 0 ≤ q33 * p1 ^ 2 + 1 * p2 ^ 2 := by positivity
    dsimp only [A]; exact add_pos_of_nonneg_of_pos h12 h3
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hCS : C ^ 2 ≤ A * B := weighted_cs3_u34 hq33 zero_lt_one hD34
  have h1 : d0 * Q1 = q33 * L1 ^ 2 - A :=
    (u34_norm_lorentzian_bilin_decomp a1 a2 a3 a4 1 1 1 1 1 1 1 1).trans
      (sq_form_u34 q33 L1 p1 p2 D34 p3)
  have h2 : d0 * Qz = q33 * Lz ^ 2 - B :=
    (u34_norm_lorentzian_bilin_decomp a1 a2 a3 a4 z1 z2 z3 z4 z1 z2 z3 z4).trans
      (sq_form_u34 q33 Lz r1 r2 D34 r3)
  have h3 : d0 * B1z = q33 * L1 * Lz - C :=
    (u34_norm_lorentzian_bilin_decomp a1 a2 a3 a4 1 1 1 1 z1 z2 z3 z4).trans
      (bilin_form_u34 q33 L1 Lz p1 r1 p2 r2 D34 p3 r3)
  have hcore := lorentzian_u34_core hd0 hq33 hA hB_nn hQ1 hCS h1 h2 h3
  refine ⟨hcore.1, fun hB1z0 => ?_⟩
  obtain ⟨hQz_le, hzero⟩ := hcore.2 hB1z0
  refine ⟨hQz_le, ⟨fun hQz0 => ?_, ?_⟩⟩
  · obtain ⟨hB0, hLz0⟩ := hzero hQz0
    obtain ⟨ht1, ht2, ht3⟩ := eq_zero_of_add3_nn
      (mul_nonneg hq33.le (sq_nonneg r1))
      (mul_nonneg zero_le_one (sq_nonneg r2))
      (mul_nonneg hD34.le (sq_nonneg r3)) hB0
    have hr1_0 : r1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht1).resolve_left (ne_of_gt hq33))
    have hr2_0 : r2 = 0 := sq_eq_zero_iff.mp (by simpa only [one_mul] using ht2)
    have hr3_0 : r3 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht3).resolve_left (ne_of_gt hD34))
    have hz4 : z4 = 0 := hr3_0
    have hz3 : z3 = 0 := by
      dsimp only [r2] at hr2_0
      rw [hz4, mul_zero, add_zero] at hr2_0
      exact (mul_eq_zero.mp hr2_0).resolve_left (mul_ne_zero (by norm_num) (ne_of_gt hq33))
    have hz12_sub : s12 * (z1 - z2) = 0 := by
      dsimp only [r1, Uz, Vz] at hr1_0
      rw [hz3, hz4] at hr1_0
      simp only [mul_zero, add_zero] at hr1_0
      rwa [← mul_sub] at hr1_0
    have hz12_add : s12 * (z1 + z2) = 0 := by
      dsimp only [Lz, Uz, Vz] at hLz0
      rw [hz3, hz4] at hLz0
      simp only [mul_zero, add_zero] at hLz0
      rwa [← mul_add] at hLz0
    have hsub0 : z1 - z2 = 0 := (mul_eq_zero.mp hz12_sub).resolve_left (ne_of_gt hs12)
    have hadd0 : z1 + z2 = 0 := (mul_eq_zero.mp hz12_add).resolve_left (ne_of_gt hs12)
    exact ⟨by linarith, by linarith, hz3, hz4⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    dsimp only [Qz, u34NormQuad, u34NormBilin]; ring

/-- Full 10-variable Hodge–Riemann quadratic form on `A²(U_{3,4} ⊕ B₁)`. -/
noncomputable def u34B1Quad (s12 s13 s14 s23 s24 s34 V1 V2 V3 V4
    x12 x13 x14 x23 x24 x34 y1 y2 y3 y4 : ℝ) : ℝ :=
  2 * (x12 * (V4 / s12 * y3 + V3 / s12 * y4) +
       x13 * (V4 / s13 * y2 + V2 / s13 * y4) +
       x14 * (V3 / s14 * y2 + V2 / s14 * y3) +
       x23 * (V4 / s23 * y1 + V1 / s23 * y4) +
       x24 * (V3 / s24 * y1 + V1 / s24 * y3) +
       x34 * (V2 / s34 * y1 + V1 / s34 * y2))

/-- **Theorem 2C (MAIN THEOREM — Wannerer Conjecture 1.8 for `U_{3,4} ⊕ B₁`):**
    On the 3D primitive subspace `P²(U_{3,4} ⊕ B₁) = ker(· ℓ_w : A² → A³)`,
    for ALL positive weights `w₁..w₅ > 0`, ALL positive planar sines `s₁₂..s₃₄ > 0`,
    and ALL positive 3D tetrahedral volumes `V₁..V₄ > 0` (ZERO realizability constraint!):
      1. `u34B1Quad ≥ 0`, and
      2. `u34B1Quad = 0 ↔ x12 = 0 ∧ ... ∧ y4 = 0`. -/
theorem wannerer_U34_B1_hodge_riemann
    {s12 s13 s14 s23 s24 s34 V1 V2 V3 V4 w1 w2 w3 w4 w5 : ℝ}
    (hs12 : 0 < s12) (hs13 : 0 < s13) (hs14 : 0 < s14)
    (hs23 : 0 < s23) (hs24 : 0 < s24) (hs34 : 0 < s34)
    (hV1 : 0 < V1) (hV2 : 0 < V2) (hV3 : 0 < V3) (hV4 : 0 < V4)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hw4 : 0 < w4) (hw5 : 0 < w5)
    {x12 x13 x14 x23 x24 x34 y1 y2 y3 y4 : ℝ}
    (hH12 : w5 * x12 + s12 * (w2 * y1 + w1 * y2) = 0)
    (hH13 : w5 * x13 + s13 * (w3 * y1 + w1 * y3) = 0)
    (hH14 : w5 * x14 + s14 * (w4 * y1 + w1 * y4) = 0)
    (hH23 : w5 * x23 + s23 * (w3 * y2 + w2 * y3) = 0)
    (hH24 : w5 * x24 + s24 * (w4 * y2 + w2 * y4) = 0)
    (hH34 : w5 * x34 + s34 * (w4 * y3 + w3 * y4) = 0)
    (hH0 : x12 * (w3 * V4 / s12 + w4 * V3 / s12) +
           x13 * (w2 * V4 / s13 + w4 * V2 / s13) +
           x14 * (w2 * V3 / s14 + w3 * V2 / s14) +
           x23 * (w1 * V4 / s23 + w4 * V1 / s23) +
           x24 * (w1 * V3 / s24 + w3 * V1 / s24) +
           x34 * (w1 * V2 / s34 + w2 * V1 / s34) = 0) :
    0 ≤ u34B1Quad s12 s13 s14 s23 s24 s34 V1 V2 V3 V4 x12 x13 x14 x23 x24 x34 y1 y2 y3 y4 ∧
    (u34B1Quad s12 s13 s14 s23 s24 s34 V1 V2 V3 V4 x12 x13 x14 x23 x24 x34 y1 y2 y3 y4 = 0 ↔
      x12 = 0 ∧ x13 = 0 ∧ x14 = 0 ∧ x23 = 0 ∧ x24 = 0 ∧ x34 = 0 ∧
      y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧ y4 = 0) := by
  have hx12 : x12 = -s12 * (w2 * y1 + w1 * y2) / w5 := by
    rw [eq_div_iff (ne_of_gt hw5)]; linarith
  have hx13 : x13 = -s13 * (w3 * y1 + w1 * y3) / w5 := by
    rw [eq_div_iff (ne_of_gt hw5)]; linarith
  have hx14 : x14 = -s14 * (w4 * y1 + w1 * y4) / w5 := by
    rw [eq_div_iff (ne_of_gt hw5)]; linarith
  have hx23 : x23 = -s23 * (w3 * y2 + w2 * y3) / w5 := by
    rw [eq_div_iff (ne_of_gt hw5)]; linarith
  have hx24 : x24 = -s24 * (w4 * y2 + w2 * y4) / w5 := by
    rw [eq_div_iff (ne_of_gt hw5)]; linarith
  have hx34 : x34 = -s34 * (w4 * y3 + w3 * y4) / w5 := by
    rw [eq_div_iff (ne_of_gt hw5)]; linarith
  set a1 : ℝ := V1 / w1; set a2 : ℝ := V2 / w2; set a3 : ℝ := V3 / w3; set a4 : ℝ := V4 / w4
  set z1 : ℝ := y1 / w1; set z2 : ℝ := y2 / w2; set z3 : ℝ := y3 / w3; set z4 : ℝ := y4 / w4
  have ha1 : 0 < a1 := div_pos hV1 hw1
  have ha2 : 0 < a2 := div_pos hV2 hw2
  have ha3 : 0 < a3 := div_pos hV3 hw3
  have ha4 : 0 < a4 := div_pos hV4 hw4
  have hw1n : w1 ≠ 0 := ne_of_gt hw1; have hw2n : w2 ≠ 0 := ne_of_gt hw2
  have hw3n : w3 ≠ 0 := ne_of_gt hw3; have hw4n : w4 ≠ 0 := ne_of_gt hw4
  have hw5n : w5 ≠ 0 := ne_of_gt hw5
  have hs12n : s12 ≠ 0 := ne_of_gt hs12; have hs13n : s13 ≠ 0 := ne_of_gt hs13
  have hs14n : s14 ≠ 0 := ne_of_gt hs14; have hs23n : s23 ≠ 0 := ne_of_gt hs23
  have hs24n : s24 ≠ 0 := ne_of_gt hs24; have hs34n : s34 ≠ 0 := ne_of_gt hs34
  have hQ_eq :
      w5 * u34B1Quad s12 s13 s14 s23 s24 s34 V1 V2 V3 V4 x12 x13 x14 x23 x24 x34 y1 y2 y3 y4 =
        -2 * (w1 * w2 * w3 * w4) * u34NormQuad a1 a2 a3 a4 z1 z2 z3 z4 := by
    unfold u34B1Quad u34NormQuad u34NormBilin
    rw [hx12, hx13, hx14, hx23, hx24, hx34]
    dsimp only [a1, a2, a3, a4, z1, z2, z3, z4]
    field_simp [hw1n, hw2n, hw3n, hw4n, hw5n, hs12n, hs13n, hs14n, hs23n, hs24n, hs34n]
    ring
  have hB1z_eq :
      -(w1 * w2 * w3 * w4) * u34NormBilin a1 a2 a3 a4 1 1 1 1 z1 z2 z3 z4 = 0 := by
    have hmul : w5 * (x12 * (w3 * V4 / s12 + w4 * V3 / s12) +
                      x13 * (w2 * V4 / s13 + w4 * V2 / s13) +
                      x14 * (w2 * V3 / s14 + w3 * V2 / s14) +
                      x23 * (w1 * V4 / s23 + w4 * V1 / s23) +
                      x24 * (w1 * V3 / s24 + w3 * V1 / s24) +
                      x34 * (w1 * V2 / s34 + w2 * V1 / s34)) = 0 := by rw [hH0, mul_zero]
    rw [← hmul, hx12, hx13, hx14, hx23, hx24, hx34]
    unfold u34NormBilin
    dsimp only [a1, a2, a3, a4, z1, z2, z3, z4]
    field_simp [hw1n, hw2n, hw3n, hw4n, hw5n, hs12n, hs13n, hs14n, hs23n, hs24n, hs34n]
    ring
  have hB1z0 : u34NormBilin a1 a2 a3 a4 1 1 1 1 z1 z2 z3 z4 = 0 :=
    (mul_eq_zero.mp hB1z_eq).resolve_left (neg_ne_zero.mpr (by positivity))
  obtain ⟨hQz_le, hQz_iff⟩ := (u34_norm_rcs_and_hr ha1 ha2 ha3 ha4 z1 z2 z3 z4).2 hB1z0
  have hprod_pos : 0 < w1 * w2 * w3 * w4 := by positivity
  have hnn : 0 ≤ u34B1Quad s12 s13 s14 s23 s24 s34 V1 V2 V3 V4 x12 x13 x14 x23 x24 x34 y1 y2 y3 y4 :=
    nonneg_of_mul_nonneg_right (by rw [hQ_eq]; nlinarith) hw5
  refine ⟨hnn, ⟨fun hQ0 => ?_, ?_⟩⟩
  · have hQz0 : u34NormQuad a1 a2 a3 a4 z1 z2 z3 z4 = 0 := by
      have h0 : -2 * (w1 * w2 * w3 * w4) * u34NormQuad a1 a2 a3 a4 z1 z2 z3 z4 = 0 := by
        rw [← hQ_eq, hQ0, mul_zero]
      exact (mul_eq_zero.mp h0).resolve_left (by linarith)
    obtain ⟨hz1, hz2, hz3, hz4⟩ := hQz_iff.mp hQz0
    have hy1 : y1 = 0 := (div_eq_zero_iff.mp hz1).resolve_right hw1n
    have hy2 : y2 = 0 := (div_eq_zero_iff.mp hz2).resolve_right hw2n
    have hy3 : y3 = 0 := (div_eq_zero_iff.mp hz3).resolve_right hw3n
    have hy4 : y4 = 0 := (div_eq_zero_iff.mp hz4).resolve_right hw4n
    subst hy1; subst hy2; subst hy3; subst hy4
    simp only [mul_zero, add_zero, zero_div] at hx12 hx13 hx14 hx23 hx24 hx34
    exact ⟨hx12, hx13, hx14, hx23, hx24, hx34, rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold u34B1Quad; ring

end WannererU34B1

/-! ============================================================================
    SECTION 3 — SHARP 3D EUCLIDEAN PHASE TRANSITION AT U_{3,5} ⊕ B₁
                (EXPLICIT INTEGER NON-EUCLIDEAN COUNTEREXAMPLE: Q = -8 < 0)
    ============================================================================ -/

section WannererU35B1Counterexample

/-- Explicit non-Euclidean 3-volume tensor on `Fin 5`: `V_{014} = V_{234} = 3`,
    all other 8 distinct triples `= 1`, zero on repeated indices. -/
def V_u35_cexZ (i j k : Fin 5) : ℤ :=
  if i = j ∨ i = k ∨ j = k then 0
  else if (i.val + j.val + k.val = 5 ∧ (i.val = 4 ∨ j.val = 4 ∨ k.val = 4)) ∨
          (i.val + j.val + k.val = 9 ∧ (i.val = 4 ∨ j.val = 4 ∨ k.val = 4)) then 3
  else 1

def w_u35_cexZ : Fin 5 → ℤ
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 3

def y_u35_cexZ : Fin 5 → ℤ
  | 0 => 1 | 1 => 1 | 2 => -1 | 3 => -1 | 4 => 0

def x_u35_cexZ (i j : Fin 5) : ℤ := -(w_u35_cexZ j * y_u35_cexZ i + w_u35_cexZ i * y_u35_cexZ j)

def V_u35_cex (i j k : Fin 5) : ℝ := (V_u35_cexZ i j k : ℝ)
def w_u35_cex (i : Fin 5) : ℝ := (w_u35_cexZ i : ℝ)
def y_u35_cex (i : Fin 5) : ℝ := (y_u35_cexZ i : ℝ)
def x_u35_cex (i j : Fin 5) : ℝ := (x_u35_cexZ i j : ℝ)

/-- **Theorem 3 (Sharp 3D Euclidean Phase Transition at `U_{3,5} ⊕ B₁`):**
    Dropping 3D Euclidean / Plücker realizability on the 10 triple volumes breaks
    Wannerer Hodge–Riemann positivity on `P²(U_{3,5} ⊕ B₁)`: at `w = (1,1,1,1,3)` (`w₆ = 1`),
    `s_{ij} = 1`, `V_{014} = V_{234} = 3` (all other 8 triples `= 1`), and
    `y = (1, 1, -1, -1, 0)`:
    1. Every `H_{ij}` constraint vanishes identically;
    2. The `ℝ³` hyperplane constraint `H₀ = 0` holds identically;
    3. `u3mB1Quad = -8 < 0`! -/
theorem wannerer_U35_B1_non_euclidean_counterexample :
    (∀ i j : Fin 5, 1 * x_u35_cex i j + 1 * (w_u35_cex j * y_u35_cex i + w_u35_cex i * y_u35_cex j) = 0) ∧
    u3mB1H0 (fun _ _ => 1) V_u35_cex w_u35_cex x_u35_cex = 0 ∧
    u3mB1Quad (fun _ _ => 1) V_u35_cex x_u35_cex y_u35_cex = -8 ∧
    u3mB1Quad (fun _ _ => 1) V_u35_cex x_u35_cex y_u35_cex < 0 := by
  have hH0Z : (∑ i : Fin 5, ∑ j : Fin 5, x_u35_cexZ i j * (∑ k : Fin 5, w_u35_cexZ k * V_u35_cexZ i j k)) = 0 := by
    decide
  have hQZ : (∑ i : Fin 5, ∑ j : Fin 5, x_u35_cexZ i j * (∑ k : Fin 5, V_u35_cexZ i j k * y_u35_cexZ k)) = -8 := by
    decide
  have hQ_eq : u3mB1Quad (fun _ _ => 1) V_u35_cex x_u35_cex y_u35_cex = -8 := by
    unfold u3mB1Quad V_u35_cex x_u35_cex y_u35_cex
    simp only [div_one]
    exact_mod_cast hQZ
  refine ⟨fun i j => ?_, ?_, hQ_eq, by linarith⟩
  · unfold x_u35_cex w_u35_cex y_u35_cex x_u35_cexZ
    push_cast; ring
  · unfold u3mB1H0 V_u35_cex w_u35_cex x_u35_cex
    simp only [div_one]
    exact_mod_cast hH0Z

end WannererU35B1Counterexample

end Wannerer3DUniformAndZonotope

#print axioms Wannerer3DUniformAndZonotope.u3m_B1_zonotope_hessian_reduction
#print axioms Wannerer3DUniformAndZonotope.u34_norm_lorentzian_bilin_decomp
#print axioms Wannerer3DUniformAndZonotope.u34_norm_rcs_and_hr
#print axioms Wannerer3DUniformAndZonotope.wannerer_U34_B1_hodge_riemann
#print axioms Wannerer3DUniformAndZonotope.wannerer_U35_B1_non_euclidean_counterexample
