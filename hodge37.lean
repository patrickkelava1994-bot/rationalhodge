/-
  hodge36.lean (WannererIrreducibleMk33)

  Self-contained Lean 4 + Mathlib4 proof of Wannerer Conjecture 1.8 (arXiv:2504.16678)
  for the INFINITE SPATIAL-TRIPLE IRREDUCIBLE (CONNECTED, ZERO-COLOOP, NON-DIRECT-SUM)
  RANK-4 EUCLIDEAN MATROID FAMILY:
    M(k; 3, 3)   (ALL k ≥ 2: two 3-planes H₁, H₂ ⊂ ℝ⁴ intersecting in a 2-plane P
                  with k lines p₁..p_k ∈ P, THREE oblique non-coplanar lines
                  u₀, u₁, u₂ ∈ H₁ \ P with 3D volume V_U > 0, and THREE oblique
                  non-coplanar lines z₀, z₁, z₂ ∈ H₂ \ P with 3D volume V_Z > 0;
                  6k + 16 rank-2 flats, 9k + 20 rank-3 flats, dim P²(M(k; 3, 3)) = k),
  directly importing `planar_S_orthogonal_neg_def` and `bilinForm_S_pos_all` from
  `hodge30.lean` (via `hodge16.lean`):

    1. Exact universal collapse of all 9k + 18 non-hyperplane primitive equations
       (`PUZ`, `UUZ`, `UZZ`) over any field of `char ≠ 2` (`Mk33_nonH_unique_param`).
    2. Exact 3D-to-2D determinant identity (`spatial_triple_det_identities`):
         det₂(v₀, v₁) = -h₂ det₃,  det₂(v₀, v₂) = -h₁ det₃,  det₂(v₁, v₂) = -h₀ det₃,
       yielding the exact 3D-volume cancellation `S_UU = 8 Vol₃_U / A_U` and
       `S_ZZ = 8 Vol₃_Z / A_Z`.
    3. Exact master planar reduction on the (k + 6)-vector arrangement
       {p₁..p_k, v₀, v₁, v₂, w₀, w₁, w₂} ⊂ P ≅ ℝ²:
         (H₁/A_U - H₂/A_Z) / 2 = W_extᵀ S_{k+6}(θ) Y_ext = 0,
         Q(x) = 2 A_U A_Z · (-Y_extᵀ S_{k+6} Y_ext + (3/4) c² W_extᵀ S_{k+6} W_ext
                             + (3/4) c² (S_UU + S_ZZ)).
    4. Main Theorem (`wannerer_Mk33_irreducible_hodge_riemann`): strict Hodge–Riemann
       positivity Q ≥ 0 with Q = 0 ↔ ALL 6k + 16 flat coordinates vanish identically.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib
import hodge16
import hodge30

open scoped BigOperators
open WannererAllM
open WannererIrreducibleMk22

namespace WannererIrreducibleMk33

/-! ============================================================================
    SECTION 1 — PAIR INDEXING ON `Fin 3` & UNIVERSAL NON-HYPERPLANE COLLAPSE
    ============================================================================ -/

section NonHyperplaneCollapse33

/-- The ordered pair of indices in `Fin 3` complementary to missing vertex `c`:
    `0 ↦ (1, 2)`, `1 ↦ (0, 2)`, `2 ↦ (0, 1)`. -/
def pair3 : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

/-- For distinct `a, b : Fin 3`, returns the unique third index in `Fin 3`. -/
def other3 : Fin 3 → Fin 3 → Fin 3
  | 0, 1 => 2 | 1, 0 => 2
  | 0, 2 => 1 | 2, 0 => 1
  | 1, 2 => 0 | 2, 1 => 0
  | a, _ => a

/-- **Theorem 1 (Exact Collapse of All `9k + 18` Non-Hyperplane Equations of `M(k; 3, 3)`):**
    Over ANY field `K` (`2 ≠ 0`) and nonempty index type `ι`, solving `PUZ`, `UUZ`, `UZZ`
    forces all 9 transverse coordinates equal (`XUZ a b = c wu_a wz_b`), all 3 `XUU` and
    3 `XZZ` coordinates equal to `-2 c wu_{a1} wu_{a2}` and `-2 c wz_{b1} wz_{b2}`, and
    `XPU i a = (s_i - c/2) wp_i wu_a`, `XPZ i b = (-s_i - c/2) wp_i wz_b`. -/
theorem Mk33_nonH_unique_param {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {ι : Type*}
    (hι : Nonempty ι)
    {wp : ι → K} {wu wz : Fin 3 → K}
    (hwp : ∀ i, wp i ≠ 0) (hwu : ∀ a, wu a ≠ 0) (hwz : ∀ b, wz b ≠ 0)
    {XUU XZZ : Fin 3 → K} {XUZ : Fin 3 → Fin 3 → K}
    {XPU XPZ : ι → Fin 3 → K}
    (hPUZ : ∀ i a b, wz b * XPU i a + wu a * XPZ i b + wp i * XUZ a b = 0)
    (hUUZ : ∀ c b, wz b * XUU c + wu (pair3 c).2 * XUZ (pair3 c).1 b +
      wu (pair3 c).1 * XUZ (pair3 c).2 b = 0)
    (hUZZ : ∀ a c, wu a * XZZ c + wz (pair3 c).2 * XUZ a (pair3 c).1 +
      wz (pair3 c).1 * XUZ a (pair3 c).2 = 0) :
    ∃ (c : K) (s : ι → K),
      (∀ a b, XUZ a b = c * wu a * wz b) ∧
      (∀ d, XUU d = -2 * c * wu (pair3 d).1 * wu (pair3 d).2) ∧
      (∀ d, XZZ d = -2 * c * wz (pair3 d).1 * wz (pair3 d).2) ∧
      (∀ i a, XPU i a = (s i - c / 2) * wp i * wu a) ∧
      (∀ i b, XPZ i b = (-s i - c / 2) * wp i * wz b) := by
  rcases hι with ⟨i0⟩
  let α : ι → Fin 3 → K := fun i a => XPU i a / (wp i * wu a)
  let β : ι → Fin 3 → K := fun i b => XPZ i b / (wp i * wz b)
  let γ : Fin 3 → Fin 3 → K := fun a b => XUZ a b / (wu a * wz b)
  let uN : Fin 3 → K := fun d => XUU d / (wu (pair3 d).1 * wu (pair3 d).2)
  let zN : Fin 3 → K := fun d => XZZ d / (wz (pair3 d).1 * wz (pair3 d).2)
  have h1 : ∀ i a b, α i a + β i b + γ a b = 0 := by
    intro i a b
    have h0 := hPUZ i a b
    have hden : wp i * wu a * wz b ≠ 0 := mul_ne_zero (mul_ne_zero (hwp i) (hwu a)) (hwz b)
    dsimp only [α, β, γ]
    have hmul : (wp i * wu a * wz b) *
        (XPU i a / (wp i * wu a) + XPZ i b / (wp i * wz b) + XUZ a b / (wu a * wz b)) = 0 := by
      have : (wp i * wu a * wz b) *
          (XPU i a / (wp i * wu a) + XPZ i b / (wp i * wz b) + XUZ a b / (wu a * wz b)) =
          wz b * XPU i a + wu a * XPZ i b + wp i * XUZ a b := by
        field_simp [hwp i, hwu a, hwz b]
      rw [this, h0]
    exact (mul_eq_zero.mp hmul).resolve_left hden
  have h2u : ∀ d b, uN d + γ (pair3 d).1 b + γ (pair3 d).2 b = 0 := by
    intro d b
    have h0 := hUUZ d b
    have hden : wu (pair3 d).1 * wu (pair3 d).2 * wz b ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hwu _) (hwu _)) (hwz b)
    dsimp only [uN, γ]
    have hmul : (wu (pair3 d).1 * wu (pair3 d).2 * wz b) *
        (XUU d / (wu (pair3 d).1 * wu (pair3 d).2) +
         XUZ (pair3 d).1 b / (wu (pair3 d).1 * wz b) +
         XUZ (pair3 d).2 b / (wu (pair3 d).2 * wz b)) = 0 := by
      have : (wu (pair3 d).1 * wu (pair3 d).2 * wz b) *
          (XUU d / (wu (pair3 d).1 * wu (pair3 d).2) +
           XUZ (pair3 d).1 b / (wu (pair3 d).1 * wz b) +
           XUZ (pair3 d).2 b / (wu (pair3 d).2 * wz b)) =
          wz b * XUU d + wu (pair3 d).2 * XUZ (pair3 d).1 b +
          wu (pair3 d).1 * XUZ (pair3 d).2 b := by
        field_simp [hwu (pair3 d).1, hwu (pair3 d).2, hwz b]
      rw [this, h0]
    exact (mul_eq_zero.mp hmul).resolve_left hden
  have h2z : ∀ a d, zN d + γ a (pair3 d).1 + γ a (pair3 d).2 = 0 := by
    intro a d
    have h0 := hUZZ a d
    have hden : wu a * wz (pair3 d).1 * wz (pair3 d).2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hwu a) (hwz _)) (hwz _)
    dsimp only [zN, γ]
    have hmul : (wu a * wz (pair3 d).1 * wz (pair3 d).2) *
        (XZZ d / (wz (pair3 d).1 * wz (pair3 d).2) +
         XUZ a (pair3 d).1 / (wu a * wz (pair3 d).1) +
         XUZ a (pair3 d).2 / (wu a * wz (pair3 d).2)) = 0 := by
      have : (wu a * wz (pair3 d).1 * wz (pair3 d).2) *
          (XZZ d / (wz (pair3 d).1 * wz (pair3 d).2) +
           XUZ a (pair3 d).1 / (wu a * wz (pair3 d).1) +
           XUZ a (pair3 d).2 / (wu a * wz (pair3 d).2)) =
          wu a * XZZ d + wz (pair3 d).2 * XUZ a (pair3 d).1 +
          wz (pair3 d).1 * XUZ a (pair3 d).2 := by
        field_simp [hwu a, hwz (pair3 d).1, hwz (pair3 d).2]
      rw [this, h0]
    exact (mul_eq_zero.mp hmul).resolve_left hden
  have hrect : ∀ a1 a2 b1 b2 : Fin 3, γ a1 b1 + γ a2 b2 = γ a1 b2 + γ a2 b1 := fun a1 a2 b1 b2 => by
    have e1 := h1 i0 a1 b1; have e2 := h1 i0 a1 b2
    have e3 := h1 i0 a2 b1; have e4 := h1 i0 a2 b2
    linear_combination e1 + e4 - e2 - e3
  have hcol_eq : ∀ (d b1 b2 : Fin 3), γ (pair3 d).1 b1 = γ (pair3 d).1 b2 := fun d b1 b2 => by
    have hu1 := h2u d b1; have hu2 := h2u d b2
    have hr := hrect (pair3 d).1 (pair3 d).2 b1 b2
    have h2eq : 2 * (γ (pair3 d).1 b1 - γ (pair3 d).1 b2) = 0 := by
      linear_combination (hu1 - hu2) + hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2eq).resolve_left h2)
  have hrow_eq : ∀ (a1 a2 d : Fin 3), γ a1 (pair3 d).1 = γ a2 (pair3 d).1 := fun a1 a2 d => by
    have hz1 := h2z a1 d; have hz2 := h2z a2 d
    have hr := hrect a1 a2 (pair3 d).1 (pair3 d).2
    have h2eq : 2 * (γ a1 (pair3 d).1 - γ a2 (pair3 d).1) = 0 := by
      linear_combination (hz1 - hz2) + hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2eq).resolve_left h2)
  set c : K := γ 0 0
  have hγ_row0 : ∀ b : Fin 3, γ 0 b = c := fun b => (hcol_eq 2 0 b).symm
  have hγ_col0 : ∀ a : Fin 3, γ a 0 = c := fun a => (hrow_eq 0 a 2).symm
  have hγ_all : ∀ a b : Fin 3, γ a b = c := fun a b => by
    have hr := hrect 0 a 0 b
    rw [hγ_row0 b, hγ_col0 a] at hr
    linear_combination hr
  refine ⟨c, fun i => α i 0 + c / 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    have hab := hγ_all a b
    dsimp only [γ] at hab
    rw [div_eq_iff (mul_ne_zero (hwu a) (hwz b))] at hab
    linear_combination hab
  · intro d
    have hu0 := h2u d 0
    rw [hγ_all (pair3 d).1 0, hγ_all (pair3 d).2 0] at hu0
    dsimp only [uN] at hu0
    have hmul : XUU d / (wu (pair3 d).1 * wu (pair3 d).2) = -2 * c := by linear_combination hu0
    rw [div_eq_iff (mul_ne_zero (hwu _) (hwu _))] at hmul
    linear_combination hmul
  · intro d
    have hz0 := h2z 0 d
    rw [hγ_all 0 (pair3 d).1, hγ_all 0 (pair3 d).2] at hz0
    dsimp only [zN] at hz0
    have hmul : XZZ d / (wz (pair3 d).1 * wz (pair3 d).2) = -2 * c := by linear_combination hz0
    rw [div_eq_iff (mul_ne_zero (hwz _) (hwz _))] at hmul
    linear_combination hmul
  · intro i a
    have ha_eq : α i a = α i 0 := by
      have e1 := h1 i a 0; have e2 := h1 i 0 0
      rw [hγ_all a 0] at e1; rw [hγ_all 0 0] at e2
      linear_combination e1 - e2
    dsimp only [α] at ha_eq ⊢
    have hmul : XPU i a / (wp i * wu a) = (α i 0 + c / 2) - c / 2 := by
      rw [ha_eq]; dsimp only [α]; ring
    rw [div_eq_iff (mul_ne_zero (hwp i) (hwu a))] at hmul
    linear_combination hmul
  · intro i b
    have hb_eq : β i b = -(α i 0 + c / 2) - c / 2 := by
      have e1 := h1 i 0 b
      rw [hγ_all 0 b] at e1
      have hhalf : c / 2 + c / 2 = c := by field_simp [h2]; ring
      linear_combination e1 + hhalf
    dsimp only [β] at hb_eq
    rw [div_eq_iff (mul_ne_zero (hwp i) (hwz b))] at hb_eq
    linear_combination hb_eq

/-- **Theorem 2 (Exact 3D-to-2D Spatial-Triple Determinant Identity):**
    For ANY three vectors `(u_x a, u_y a, h a)` (`a : Fin 3`) in `ℝ³`, their three
    intersection vectors `v_c = h_{a2} u_{a1}^P - h_{a1} u_{a2}^P ∈ ℝ²` satisfy
    `det₂(v₀, v₁) = -h₂ det₃`, `det₂(v₀, v₂) = -h₁ det₃`, `det₂(v₁, v₂) = -h₀ det₃`. -/
theorem spatial_triple_det_identities {R : Type*} [CommRing R]
    (ux uy h : Fin 3 → R) :
    let vx : Fin 3 → R := fun c => h (pair3 c).2 * ux (pair3 c).1 - h (pair3 c).1 * ux (pair3 c).2
    let vy : Fin 3 → R := fun c => h (pair3 c).2 * uy (pair3 c).1 - h (pair3 c).1 * uy (pair3 c).2
    let det3 : R :=
      ux 0 * (uy 1 * h 2 - uy 2 * h 1) - uy 0 * (ux 1 * h 2 - ux 2 * h 1) +
      h 0 * (ux 1 * uy 2 - ux 2 * uy 1)
    vx 0 * vy 1 - vy 0 * vx 1 = -h 2 * det3 ∧
    vx 0 * vy 2 - vy 0 * vx 2 = -h 1 * det3 ∧
    vx 1 * vy 2 - vy 1 * vx 2 = -h 0 * det3 := by
  dsimp only [pair3]
  refine ⟨by ring, by ring, by ring⟩

end NonHyperplaneCollapse33

/-! ============================================================================
    SECTION 2 — EXACT MASTER PLANAR REDUCTION & MAIN THEOREM FOR `M(k; 3, 3)`
    ============================================================================ -/

section IrreducibleMk33MainTheorem

/-- The `k`-element subset of `Fin (k + 6)` indexing the `k` lines `p₁..p_k ∈ P = H₁ ∩ H₂`. -/
def Pset6 {n : ℕ} (iU iZ : Fin 3 → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n =>
    i ≠ iU 0 ∧ i ≠ iU 1 ∧ i ≠ iU 2 ∧ i ≠ iZ 0 ∧ i ≠ iZ 1 ∧ i ≠ iZ 2

private lemma S_symm33 {n : ℕ} (θ : Fin n → ℝ) (i j : Fin n) :
    S_mat θ i j = S_mat θ j i := by
  simp only [S_mat, Matrix.of_apply]
  rw [← neg_sub (θ j) (θ i), Real.sin_neg, abs_neg]

private lemma S_diag33 {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) :
    S_mat θ i i = 0 := by
  simp [S_mat]

private lemma sum_split_six {n : ℕ} {iU iZ : Fin 3 → Fin n}
    (hU : Function.Injective iU) (hZ : Function.Injective iZ)
    (hUZ : ∀ a b, iU a ≠ iZ b) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) =
      (∑ c : Fin 3, f (iU c)) + (∑ c : Fin 3, f (iZ c)) + ∑ i ∈ Pset6 iU iZ, f i := by
  have huniv : (Finset.univ : Finset (Fin n)) =
      insert (iU 0) (insert (iU 1) (insert (iU 2)
        (insert (iZ 0) (insert (iZ 1) (insert (iZ 2) (Pset6 iU iZ)))))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Pset6, Finset.mem_filter, true_and, true_iff]
    tauto
  have hU01 : iU 0 ≠ iU 1 := fun h => by have := hU h; contradiction
  have hU02 : iU 0 ≠ iU 2 := fun h => by have := hU h; contradiction
  have hU12 : iU 1 ≠ iU 2 := fun h => by have := hU h; contradiction
  have hZ01 : iZ 0 ≠ iZ 1 := fun h => by have := hZ h; contradiction
  have hZ02 : iZ 0 ≠ iZ 2 := fun h => by have := hZ h; contradiction
  have hZ12 : iZ 1 ≠ iZ 2 := fun h => by have := hZ h; contradiction
  rw [huniv]
  rw [Finset.sum_insert (by simp [Pset6, hU01, hU02, hUZ])]
  rw [Finset.sum_insert (by simp [Pset6, hU12, hUZ])]
  rw [Finset.sum_insert (by simp [Pset6, hUZ])]
  rw [Finset.sum_insert (by simp [Pset6, hZ01, hZ02])]
  rw [Finset.sum_insert (by simp [Pset6, hZ12])]
  rw [Finset.sum_insert (by simp [Pset6])]
  simp only [Fin.sum_univ_three]
  ring

private lemma bilin_split_six {n : ℕ} (θ : Fin n → ℝ) {iU iZ : Fin 3 → Fin n}
    (hU : Function.Injective iU) (hZ : Function.Injective iZ)
    (hUZ : ∀ a b, iU a ≠ iZ b) (A B : Fin n → ℝ) :
    bilinForm (S_mat θ) A B =
      (∑ c1 : Fin 3, ∑ c2 : Fin 3, A (iU c1) * S_mat θ (iU c1) (iU c2) * B (iU c2)) +
      (∑ c1 : Fin 3, ∑ c2 : Fin 3, A (iZ c1) * S_mat θ (iZ c1) (iZ c2) * B (iZ c2)) +
      (∑ c1 : Fin 3, ∑ c2 : Fin 3, (A (iU c1) * B (iZ c2) + A (iZ c2) * B (iU c1)) * S_mat θ (iU c1) (iZ c2)) +
      (∑ c : Fin 3, ∑ i ∈ Pset6 iU iZ, (A i * B (iU c) + A (iU c) * B i) * S_mat θ i (iU c)) +
      (∑ c : Fin 3, ∑ i ∈ Pset6 iU iZ, (A i * B (iZ c) + A (iZ c) * B i) * S_mat θ i (iZ c)) +
      (∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ, A i * S_mat θ i j * B j) := by
  unfold bilinForm
  rw [sum_split_six hU hZ hUZ]
  simp_rw [sum_split_six hU hZ hUZ]
  simp only [Finset.sum_add_distrib]
  have hUZ_swap :
      (∑ c2 : Fin 3, ∑ c1 : Fin 3, A (iZ c2) * S_mat θ (iZ c2) (iU c1) * B (iU c1)) =
      ∑ c1 : Fin 3, ∑ c2 : Fin 3, A (iZ c2) * B (iU c1) * S_mat θ (iU c1) (iZ c2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => by
      rw [S_symm33 θ (iZ c2) (iU c1)]; ring
  have hUZ_comb :
      (∑ c1 : Fin 3, ∑ c2 : Fin 3, A (iU c1) * S_mat θ (iU c1) (iZ c2) * B (iZ c2)) +
      (∑ c2 : Fin 3, ∑ c1 : Fin 3, A (iZ c2) * S_mat θ (iZ c2) (iU c1) * B (iU c1)) =
      ∑ c1 : Fin 3, ∑ c2 : Fin 3, (A (iU c1) * B (iZ c2) + A (iZ c2) * B (iU c1)) * S_mat θ (iU c1) (iZ c2) := by
    rw [hUZ_swap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c2 _ => by ring
  have hPU_comb :
      (∑ i ∈ Pset6 iU iZ, ∑ c : Fin 3, A i * S_mat θ i (iU c) * B (iU c)) +
      (∑ c : Fin 3, ∑ i ∈ Pset6 iU iZ, A (iU c) * S_mat θ (iU c) i * B i) =
      ∑ c : Fin 3, ∑ i ∈ Pset6 iU iZ, (A i * B (iU c) + A (iU c) * B i) * S_mat θ i (iU c) := by
    rw [Finset.sum_comm (s := Pset6 iU iZ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [S_symm33 θ (iU c) i]; ring
  have hPZ_comb :
      (∑ i ∈ Pset6 iU iZ, ∑ c : Fin 3, A i * S_mat θ i (iZ c) * B (iZ c)) +
      (∑ c : Fin 3, ∑ i ∈ Pset6 iU iZ, A (iZ c) * S_mat θ (iZ c) i * B i) =
      ∑ c : Fin 3, ∑ i ∈ Pset6 iU iZ, (A i * B (iZ c) + A (iZ c) * B i) * S_mat θ i (iZ c) := by
    rw [Finset.sum_comm (s := Pset6 iU iZ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [S_symm33 θ (iZ c) i]; ring
  linarith

/-- Full unnormalized-bivector Hodge–Riemann quadratic form on the `6k + 16` rank-2 flats
    of the spatial-triple irreducible rank-4 Euclidean matroid `M(k; 3, 3)` (`n = k + 6`). -/
noncomputable def Mk33Quad {n : ℕ} (θ : Fin n → ℝ) (iU iZ : Fin 3 → Fin n)
    (rU rZ h g : Fin 3 → ℝ)
    (XP : ℝ) (XUU XZZ : Fin 3 → ℝ) (XUZ : Fin 3 → Fin 3 → ℝ)
    (XPU XPZ : Fin n → Fin 3 → ℝ) : ℝ :=
  2 * XP * (∑ a : Fin 3, ∑ b : Fin 3, XUZ a b * h a * g b) +
  2 * (∑ cu : Fin 3, ∑ cz : Fin 3,
        (XUU cu * XZZ cz +
         XUZ (pair3 cu).1 (pair3 cz).1 * XUZ (pair3 cu).2 (pair3 cz).2 +
         XUZ (pair3 cu).1 (pair3 cz).2 * XUZ (pair3 cu).2 (pair3 cz).1) *
        (rU cu * rZ cz * S_mat θ (iU cu) (iZ cz))) +
  2 * (∑ cu : Fin 3, XUU cu *
        ∑ i ∈ Pset6 iU iZ, ∑ b : Fin 3, XPZ i b * g b * (rU cu * S_mat θ i (iU cu))) +
  2 * (∑ cz : Fin 3, XZZ cz *
        ∑ i ∈ Pset6 iU iZ, ∑ a : Fin 3, XPU i a * h a * (rZ cz * S_mat θ i (iZ cz))) +
  2 * (∑ cu : Fin 3, ∑ i ∈ Pset6 iU iZ, ∑ b : Fin 3,
        (XUZ (pair3 cu).1 b * XPU i (pair3 cu).2 + XUZ (pair3 cu).2 b * XPU i (pair3 cu).1) *
        g b * (rU cu * S_mat θ i (iU cu))) +
  2 * (∑ cz : Fin 3, ∑ i ∈ Pset6 iU iZ, ∑ a : Fin 3,
        (XUZ a (pair3 cz).1 * XPZ i (pair3 cz).2 + XUZ a (pair3 cz).2 * XPZ i (pair3 cz).1) *
        h a * (rZ cz * S_mat θ i (iZ cz))) +
  2 * (∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ, ∑ a : Fin 3, ∑ b : Fin 3,
        XPU i a * XPZ j b * h a * g b * S_mat θ i j)

/-- Exact hyperplane-`H₁` primitive equation of `M(k; 3, 3)` (including the 3D spatial volume `VU`). -/
noncomputable def Mk33H1 {n : ℕ} (θ : Fin n → ℝ) (iU iZ : Fin 3 → Fin n)
    (rU h : Fin 3 → ℝ) (VU : ℝ) (wp : Fin n → ℝ) (wu : Fin 3 → ℝ)
    (XP : ℝ) (XUU : Fin 3 → ℝ) (XPU : Fin n → Fin 3 → ℝ) : ℝ :=
  XP * (∑ a : Fin 3, wu a * h a) +
  (∑ c : Fin 3, XUU c * ((∑ i ∈ Pset6 iU iZ, wp i * (rU c * S_mat θ i (iU c))) + wu c * VU)) +
  (∑ i ∈ Pset6 iU iZ, ∑ c : Fin 3,
    (wu (pair3 c).2 * XPU i (pair3 c).1 + wu (pair3 c).1 * XPU i (pair3 c).2) * (rU c * S_mat θ i (iU c))) +
  (∑ i ∈ Pset6 iU iZ, ∑ a : Fin 3, XPU i a * h a * (∑ j ∈ Pset6 iU iZ, wp j * S_mat θ i j))

/-- Exact hyperplane-`H₂` primitive equation of `M(k; 3, 3)` (including the 3D spatial volume `VZ`). -/
noncomputable def Mk33H2 {n : ℕ} (θ : Fin n → ℝ) (iU iZ : Fin 3 → Fin n)
    (rZ g : Fin 3 → ℝ) (VZ : ℝ) (wp : Fin n → ℝ) (wz : Fin 3 → ℝ)
    (XP : ℝ) (XZZ : Fin 3 → ℝ) (XPZ : Fin n → Fin 3 → ℝ) : ℝ :=
  XP * (∑ b : Fin 3, wz b * g b) +
  (∑ c : Fin 3, XZZ c * ((∑ i ∈ Pset6 iU iZ, wp i * (rZ c * S_mat θ i (iZ c))) + wz c * VZ)) +
  (∑ i ∈ Pset6 iU iZ, ∑ c : Fin 3,
    (wz (pair3 c).2 * XPZ i (pair3 c).1 + wz (pair3 c).1 * XPZ i (pair3 c).2) * (rZ c * S_mat θ i (iZ c))) +
  (∑ i ∈ Pset6 iU iZ, ∑ b : Fin 3, XPZ i b * g b * (∑ j ∈ Pset6 iU iZ, wp j * S_mat θ i j))

private lemma mk33_master_pos_and_zero {Au Az Q YY WW SS c : ℝ}
    (hAu : 0 < Au) (hAz : 0 < Az) (hWW : 0 < WW) (hSS : 0 < SS) (hYY : YY ≤ 0)
    (hmaster : Q = 2 * Au * Az * (-YY + (3 / 4) * c ^ 2 * WW + (3 / 4) * c ^ 2 * SS)) :
    0 ≤ Q ∧ (Q = 0 → YY = 0 ∧ c = 0) := by
  have hfac : 0 < 2 * Au * Az := by positivity
  have ht1 : 0 ≤ -YY := by linarith
  have ht2 : 0 ≤ (3 / 4) * c ^ 2 * WW := by positivity
  have ht3 : 0 ≤ (3 / 4) * c ^ 2 * SS := by positivity
  refine ⟨by rw [hmaster]; exact mul_nonneg hfac.le (by linarith), fun hQ0 => ?_⟩
  rw [hQ0] at hmaster
  have hsum0 : -YY + (3 / 4) * c ^ 2 * WW + (3 / 4) * c ^ 2 * SS = 0 :=
    (mul_eq_zero.mp hmaster.symm).resolve_left (ne_of_gt hfac)
  have hYY0 : YY = 0 := by linarith
  have hc2_0 : (3 / 4) * c ^ 2 * WW = 0 := by linarith
  have hc0 : c = 0 := by
    have h1 : (3 / 4) * c ^ 2 = 0 := (mul_eq_zero.mp hc2_0).resolve_right (ne_of_gt hWW)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))
  exact ⟨hYY0, hc0⟩

/-- **Theorem 3 (MAIN THEOREM — Wannerer Conjecture 1.8 for the ENTIRE Infinite
    Spatial-Triple Irreducible Rank-4 Euclidean Family `M(k; 3, 3)`, ALL `k ≥ 2`):**
    Let `n = k + 6 ≥ 8`, `θ : Fin n → ℝ` strictly increasing spanning `< π`, six distinct
    intersection lines `iU, iZ : Fin 3 → Fin n` satisfying the exact 3D-to-2D Euclidean
    determinant compatibility `rU c₁ · rU c₂ · S(iU c₁, iU c₂) = h(other) · V_U` (and
    similarly for `V_Z`), positive heights `h, g > 0`, positive 3D volumes `V_U, V_Z > 0`,
    and positive weights `wp, wu, wz > 0`.
    For EVERY primitive class `(XP, XUU, XZZ, XUZ, XPU, XPZ) ∈ P²(M(k; 3, 3))` satisfying
    all `9k + 20` rank-3 flat equations (`PUZ`, `UUZ`, `UZZ`, `H₁`, `H₂`):
      1. `Mk33Quad ≥ 0` (via exact reduction to `hodge30.lean`'s `S_{k+6}(θ)` + positive
         3D volume bonus `(3/4) c² (S_UU + S_ZZ)`), and
      2. `Mk33Quad = 0` iff EVERY ONE of the `6k + 16` flat coordinates vanishes! -/
theorem wannerer_Mk33_irreducible_hodge_riemann
    {n : ℕ} (hn : 8 ≤ n) (θ : Fin n → ℝ)
    (hθ_lt : ∀ i j : Fin n, i < j → θ i < θ j)
    (hθ_span : θ (finLast (by omega : 3 ≤ n)) - θ (fin0 (by omega : 3 ≤ n)) < Real.pi)
    {iU iZ : Fin 3 → Fin n}
    (hiU : Function.Injective iU) (hiZ : Function.Injective iZ)
    (hUZ : ∀ a b, iU a ≠ iZ b)
    {rU rZ h g : Fin 3 → ℝ} {VU VZ : ℝ}
    (hrU : ∀ c, 0 < rU c) (hrZ : ∀ c, 0 < rZ c)
    (hh : ∀ a, 0 < h a) (hg : ∀ b, 0 < g b)
    (hVU : 0 < VU) (hVZ : 0 < VZ)
    (hU01 : rU 0 * rU 1 * S_mat θ (iU 0) (iU 1) = h 2 * VU)
    (hU02 : rU 0 * rU 2 * S_mat θ (iU 0) (iU 2) = h 1 * VU)
    (hU12 : rU 1 * rU 2 * S_mat θ (iU 1) (iU 2) = h 0 * VU)
    (hZ01 : rZ 0 * rZ 1 * S_mat θ (iZ 0) (iZ 1) = g 2 * VZ)
    (hZ02 : rZ 0 * rZ 2 * S_mat θ (iZ 0) (iZ 2) = g 1 * VZ)
    (hZ12 : rZ 1 * rZ 2 * S_mat θ (iZ 1) (iZ 2) = g 0 * VZ)
    {wp : Fin n → ℝ} {wu wz : Fin 3 → ℝ}
    (hwp : ∀ i, 0 < wp i) (hwu : ∀ a, 0 < wu a) (hwz : ∀ b, 0 < wz b)
    {XP : ℝ} {XUU XZZ : Fin 3 → ℝ} {XUZ : Fin 3 → Fin 3 → ℝ} {XPU XPZ : Fin n → Fin 3 → ℝ}
    (hPUZ : ∀ i ∈ Pset6 iU iZ, ∀ a b, wz b * XPU i a + wu a * XPZ i b + wp i * XUZ a b = 0)
    (hUUZ : ∀ c b, wz b * XUU c + wu (pair3 c).2 * XUZ (pair3 c).1 b +
      wu (pair3 c).1 * XUZ (pair3 c).2 b = 0)
    (hUZZ : ∀ a c, wu a * XZZ c + wz (pair3 c).2 * XUZ a (pair3 c).1 +
      wz (pair3 c).1 * XUZ a (pair3 c).2 = 0)
    (hH1 : Mk33H1 θ iU iZ rU h VU wp wu XP XUU XPU = 0)
    (hH2 : Mk33H2 θ iU iZ rZ g VZ wp wz XP XZZ XPZ = 0) :
    0 ≤ Mk33Quad θ iU iZ rU rZ h g XP XUU XZZ XUZ XPU XPZ ∧
    (Mk33Quad θ iU iZ rU rZ h g XP XUU XZZ XUZ XPU XPZ = 0 ↔
      XP = 0 ∧ (∀ c, XUU c = 0) ∧ (∀ c, XZZ c = 0) ∧ (∀ a b, XUZ a b = 0) ∧
      (∀ i ∈ Pset6 iU iZ, ∀ a, XPU i a = 0) ∧
      (∀ i ∈ Pset6 iU iZ, ∀ b, XPZ i b = 0)) := by
  have hP_card : 2 ≤ (Pset6 iU iZ).card := by
    have htot : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
    have huniv : (Finset.univ : Finset (Fin n)) =
        insert (iU 0) (insert (iU 1) (insert (iU 2)
          (insert (iZ 0) (insert (iZ 1) (insert (iZ 2) (Pset6 iU iZ)))))) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Pset6, Finset.mem_filter, true_and, true_iff]
      tauto
    have hU01 : iU 0 ≠ iU 1 := fun h => by have := hiU h; contradiction
    have hU02 : iU 0 ≠ iU 2 := fun h => by have := hiU h; contradiction
    have hU12 : iU 1 ≠ iU 2 := fun h => by have := hiU h; contradiction
    have hZ01 : iZ 0 ≠ iZ 1 := fun h => by have := hiZ h; contradiction
    have hZ02 : iZ 0 ≠ iZ 2 := fun h => by have := hiZ h; contradiction
    have hZ12 : iZ 1 ≠ iZ 2 := fun h => by have := hiZ h; contradiction
    rw [huniv] at htot
    rw [Finset.card_insert_of_notMem (by simp [Pset6, hU01, hU02, hUZ])] at htot
    rw [Finset.card_insert_of_notMem (by simp [Pset6, hU12, hUZ])] at htot
    rw [Finset.card_insert_of_notMem (by simp [Pset6, hUZ])] at htot
    rw [Finset.card_insert_of_notMem (by simp [Pset6, hZ01, hZ02])] at htot
    rw [Finset.card_insert_of_notMem (by simp [Pset6, hZ12])] at htot
    rw [Finset.card_insert_of_notMem (by simp [Pset6])] at htot
    omega
  have hP_nonempty : Nonempty { i : Fin n // i ∈ Pset6 iU iZ } := by
    obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < (Pset6 iU iZ).card)
    exact ⟨⟨i0, hi0⟩⟩
  -- Step 1: Collapse all 9k + 18 non-hyperplane equations via Theorem 1
  have hparam := Mk33_nonH_unique_param (K := ℝ) (by norm_num) hP_nonempty
    (wp := fun i => wp i.1) (wu := wu) (wz := wz)
    (fun i => ne_of_gt (hwp i.1)) (fun a => ne_of_gt (hwu a)) (fun b => ne_of_gt (hwz b))
    (XUU := XUU) (XZZ := XZZ) (XUZ := XUZ)
    (XPU := fun i a => XPU i.1 a) (XPZ := fun i b => XPZ i.1 b)
    (fun i a b => hPUZ i.1 i.2 a b) hUUZ hUZZ
  rcases hparam with ⟨c, sSub, hXUZ, hXUU, hXZZ, hXPU_sub, hXPZ_sub⟩
  let s : Fin n → ℝ := fun i => if hi : i ∈ Pset6 iU iZ then sSub ⟨i, hi⟩ else 0
  have hXPU : ∀ i ∈ Pset6 iU iZ, ∀ a, XPU i a = (s i - c / 2) * wp i * wu a := fun i hi a => by
    have hs : s i = sSub ⟨i, hi⟩ := by dsimp only [s]; split_ifs; rfl
    rw [hs]; exact hXPU_sub ⟨i, hi⟩ a
  have hXPZ : ∀ i ∈ Pset6 iU iZ, ∀ b, XPZ i b = (-s i - c / 2) * wp i * wz b := fun i hi b => by
    have hs : s i = sSub ⟨i, hi⟩ := by dsimp only [s]; split_ifs; rfl
    rw [hs]; exact hXPZ_sub ⟨i, hi⟩ b
  -- Step 2: Effective planar weights & vectors on the (k + 6)-line arrangement in P
  set Au : ℝ := ∑ a : Fin 3, wu a * h a
  set Az : ℝ := ∑ b : Fin 3, wz b * g b
  have hAu : 0 < Au := by
    dsimp only [Au]; rw [Fin.sum_univ_three]
    have := hwu 0; have := hwu 1; have := hwu 2; have := hh 0; have := hh 1; have := hh 2; positivity
  have hAz : 0 < Az := by
    dsimp only [Az]; rw [Fin.sum_univ_three]
    have := hwz 0; have := hwz 1; have := hwz 2; have := hg 0; have := hg 1; have := hg 2; positivity
  have hAu_ne : Au ≠ 0 := ne_of_gt hAu
  have hAz_ne : Az ≠ 0 := ne_of_gt hAz
  set WU : Fin 3 → ℝ := fun d => rU d * (2 * wu (pair3 d).1 * wu (pair3 d).2 / Au)
  set WZ : Fin 3 → ℝ := fun d => rZ d * (2 * wz (pair3 d).1 * wz (pair3 d).2 / Az)
  have hWU : ∀ d, 0 < WU d := fun d => by
    have := hrU d; have := hwu (pair3 d).1; have := hwu (pair3 d).2; dsimp only [WU]; positivity
  have hWZ : ∀ d, 0 < WZ d := fun d => by
    have := hrZ d; have := hwz (pair3 d).1; have := hwz (pair3 d).2; dsimp only [WZ]; positivity
  have hAuWU : ∀ d, Au * WU d = 2 * wu (pair3 d).1 * wu (pair3 d).2 * rU d := fun d => by
    calc Au * WU d = rU d * (Au * (2 * wu (pair3 d).1 * wu (pair3 d).2 / Au)) := by dsimp only [WU]; ring
      _ = rU d * (2 * wu (pair3 d).1 * wu (pair3 d).2) := by rw [mul_div_cancel₀ _ hAu_ne]
      _ = 2 * wu (pair3 d).1 * wu (pair3 d).2 * rU d := by ring
  have hAzWZ : ∀ d, Az * WZ d = 2 * wz (pair3 d).1 * wz (pair3 d).2 * rZ d := fun d => by
    calc Az * WZ d = rZ d * (Az * (2 * wz (pair3 d).1 * wz (pair3 d).2 / Az)) := by dsimp only [WZ]; ring
      _ = rZ d * (2 * wz (pair3 d).1 * wz (pair3 d).2) := by rw [mul_div_cancel₀ _ hAz_ne]
      _ = 2 * wz (pair3 d).1 * wz (pair3 d).2 * rZ d := by ring
  set y : Fin n → ℝ := fun i => wp i * s i
  set W_ext : Fin n → ℝ := fun i =>
    if i = iU 0 then (1 / 2) * WU 0
    else if i = iU 1 then (1 / 2) * WU 1
    else if i = iU 2 then (1 / 2) * WU 2
    else if i = iZ 0 then (1 / 2) * WZ 0
    else if i = iZ 1 then (1 / 2) * WZ 1
    else if i = iZ 2 then (1 / 2) * WZ 2
    else wp i
  set Y_ext : Fin n → ℝ := fun i =>
    if i = iU 0 then -(3 / 4) * c * WU 0
    else if i = iU 1 then -(3 / 4) * c * WU 1
    else if i = iU 2 then -(3 / 4) * c * WU 2
    else if i = iZ 0 then (3 / 4) * c * WZ 0
    else if i = iZ 1 then (3 / 4) * c * WZ 1
    else if i = iZ 2 then (3 / 4) * c * WZ 2
    else y i
  have hW_pos : ∀ i : Fin n, 0 < W_ext i := fun i => by
    dsimp only [W_ext]
    split_ifs <;> first | exact mul_pos (by norm_num) (hWU _) | exact mul_pos (by norm_num) (hWZ _) | exact hwp i
  have hU01_ne : iU 0 ≠ iU 1 := fun h => by have := hiU h; contradiction
  have hU02_ne : iU 0 ≠ iU 2 := fun h => by have := hiU h; contradiction
  have hU12_ne : iU 1 ≠ iU 2 := fun h => by have := hiU h; contradiction
  have hZ01_ne : iZ 0 ≠ iZ 1 := fun h => by have := hiZ h; contradiction
  have hZ02_ne : iZ 0 ≠ iZ 2 := fun h => by have := hiZ h; contradiction
  have hZ12_ne : iZ 1 ≠ iZ 2 := fun h => by have := hiZ h; contradiction
  have hW_U : ∀ d : Fin 3, W_ext (iU d) = (1 / 2) * WU d := fun d => by
    fin_cases d <;> simp [W_ext, hU01_ne.symm, hU02_ne.symm, hU12_ne.symm]
  have hW_Z : ∀ d : Fin 3, W_ext (iZ d) = (1 / 2) * WZ d := fun d => by
    fin_cases d <;> simp [W_ext, (hUZ _ _).symm, hZ01_ne.symm, hZ02_ne.symm, hZ12_ne.symm]
  have hW_P : ∀ i ∈ Pset6 iU iZ, W_ext i = wp i := fun i hi => by
    simp only [Pset6, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨h0, h1, h2, h3, h4, h5⟩
    simp [W_ext, h0, h1, h2, h3, h4, h5]
  have hY_U : ∀ d : Fin 3, Y_ext (iU d) = -(3 / 4) * c * WU d := fun d => by
    fin_cases d <;> simp [Y_ext, hU01_ne.symm, hU02_ne.symm, hU12_ne.symm]
  have hY_Z : ∀ d : Fin 3, Y_ext (iZ d) = (3 / 4) * c * WZ d := fun d => by
    fin_cases d <;> simp [Y_ext, (hUZ _ _).symm, hZ01_ne.symm, hZ02_ne.symm, hZ12_ne.symm]
  have hY_P : ∀ i ∈ Pset6 iU iZ, Y_ext i = y i := fun i hi => by
    simp only [Pset6, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨h0, h1, h2, h3, h4, h5⟩
    simp [Y_ext, h0, h1, h2, h3, h4, h5]
  -- Step 3: Exact 3D-to-2D cancellation `SUU = 8 wu₀ wu₁ wu₂ VU / Au` and `SZZ = 8 wz₀ wz₁ wz₂ VZ / Az`
  set Swp : ℝ := ∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ, wp i * S_mat θ i j * wp j
  set ySwp : ℝ := ∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ, y i * S_mat θ i j * wp j
  set ySy : ℝ := ∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ, y i * S_mat θ i j * y j
  set aU : ℝ := ∑ d : Fin 3, WU d * ∑ i ∈ Pset6 iU iZ, wp i * S_mat θ i (iU d)
  set aZ : ℝ := ∑ d : Fin 3, WZ d * ∑ i ∈ Pset6 iU iZ, wp i * S_mat θ i (iZ d)
  set LU : ℝ := ∑ d : Fin 3, WU d * ∑ i ∈ Pset6 iU iZ, y i * S_mat θ i (iU d)
  set LZ : ℝ := ∑ d : Fin 3, WZ d * ∑ i ∈ Pset6 iU iZ, y i * S_mat θ i (iZ d)
  set SUZ : ℝ := ∑ cu : Fin 3, ∑ cz : Fin 3, WU cu * WZ cz * S_mat θ (iU cu) (iZ cz)
  set SUU : ℝ := ∑ c1 : Fin 3, ∑ c2 : Fin 3, WU c1 * S_mat θ (iU c1) (iU c2) * WU c2
  set SZZ : ℝ := ∑ c1 : Fin 3, ∑ c2 : Fin 3, WZ c1 * S_mat θ (iZ c1) (iZ c2) * WZ c2
  have hSUU_eq : Au * SUU = 8 * wu 0 * wu 1 * wu 2 * VU := by
    have h1 : Au ^ 2 * SUU = 8 * wu 0 * wu 1 * wu 2 * VU * Au := by
      dsimp only [SUU]
      simp only [Fin.sum_univ_three, S_diag33, S_symm33 θ (iU 1) (iU 0),
        S_symm33 θ (iU 2) (iU 0), S_symm33 θ (iU 2) (iU 1)]
      have h0 : Au * WU 0 = 2 * wu 1 * wu 2 * rU 0 := hAuWU 0
      have h1' : Au * WU 1 = 2 * wu 0 * wu 2 * rU 1 := hAuWU 1
      have h2' : Au * WU 2 = 2 * wu 0 * wu 1 * rU 2 := hAuWU 2
      have hAu3 : Au = wu 0 * h 0 + wu 1 * h 1 + wu 2 * h 2 := by dsimp only [Au]; rw [Fin.sum_univ_three]
      calc Au ^ 2 * (WU 0 * 0 * WU 0 + WU 0 * S_mat θ (iU 0) (iU 1) * WU 1 + WU 0 * S_mat θ (iU 0) (iU 2) * WU 2 +
            (WU 1 * S_mat θ (iU 0) (iU 1) * WU 0 + WU 1 * 0 * WU 1 + WU 1 * S_mat θ (iU 1) (iU 2) * WU 2) +
            (WU 2 * S_mat θ (iU 0) (iU 2) * WU 0 + WU 2 * S_mat θ (iU 1) (iU 2) * WU 1 + WU 2 * 0 * WU 2))
          = 2 * ((Au * WU 0) * (Au * WU 1) * S_mat θ (iU 0) (iU 1) +
                 (Au * WU 0) * (Au * WU 2) * S_mat θ (iU 0) (iU 2) +
                 (Au * WU 1) * (Au * WU 2) * S_mat θ (iU 1) (iU 2)) := by ring
        _ = 8 * wu 0 * wu 1 * wu 2 *
              (wu 2 * (rU 0 * rU 1 * S_mat θ (iU 0) (iU 1)) +
               wu 1 * (rU 0 * rU 2 * S_mat θ (iU 0) (iU 2)) +
               wu 0 * (rU 1 * rU 2 * S_mat θ (iU 1) (iU 2))) := by rw [h0, h1', h2']; ring
        _ = 8 * wu 0 * wu 1 * wu 2 * (wu 2 * (h 2 * VU) + wu 1 * (h 1 * VU) + wu 0 * (h 0 * VU)) := by
              rw [hU01, hU02, hU12]
        _ = 8 * wu 0 * wu 1 * wu 2 * VU * Au := by rw [hAu3]; ring
    exact mul_left_cancel₀ hAu_ne (by linarith)
  have hSZZ_eq : Az * SZZ = 8 * wz 0 * wz 1 * wz 2 * VZ := by
    have h1 : Az ^ 2 * SZZ = 8 * wz 0 * wz 1 * wz 2 * VZ * Az := by
      dsimp only [SZZ]
      simp only [Fin.sum_univ_three, S_diag33, S_symm33 θ (iZ 1) (iZ 0),
        S_symm33 θ (iZ 2) (iZ 0), S_symm33 θ (iZ 2) (iZ 1)]
      have h0 : Az * WZ 0 = 2 * wz 1 * wz 2 * rZ 0 := hAzWZ 0
      have h1' : Az * WZ 1 = 2 * wz 0 * wz 2 * rZ 1 := hAzWZ 1
      have h2' : Az * WZ 2 = 2 * wz 0 * wz 1 * rZ 2 := hAzWZ 2
      have hAz3 : Az = wz 0 * g 0 + wz 1 * g 1 + wz 2 * g 2 := by dsimp only [Az]; rw [Fin.sum_univ_three]
      calc Az ^ 2 * (WZ 0 * 0 * WZ 0 + WZ 0 * S_mat θ (iZ 0) (iZ 1) * WZ 1 + WZ 0 * S_mat θ (iZ 0) (iZ 2) * WZ 2 +
            (WZ 1 * S_mat θ (iZ 0) (iZ 1) * WZ 0 + WZ 1 * 0 * WZ 1 + WZ 1 * S_mat θ (iZ 1) (iZ 2) * WZ 2) +
            (WZ 2 * S_mat θ (iZ 0) (iZ 2) * WZ 0 + WZ 2 * S_mat θ (iZ 1) (iZ 2) * WZ 1 + WZ 2 * 0 * WZ 2))
          = 2 * ((Az * WZ 0) * (Az * WZ 1) * S_mat θ (iZ 0) (iZ 1) +
                 (Az * WZ 0) * (Az * WZ 2) * S_mat θ (iZ 0) (iZ 2) +
                 (Az * WZ 1) * (Az * WZ 2) * S_mat θ (iZ 1) (iZ 2)) := by ring
        _ = 8 * wz 0 * wz 1 * wz 2 *
              (wz 2 * (rZ 0 * rZ 1 * S_mat θ (iZ 0) (iZ 1)) +
               wz 1 * (rZ 0 * rZ 2 * S_mat θ (iZ 0) (iZ 2)) +
               wz 0 * (rZ 1 * rZ 2 * S_mat θ (iZ 1) (iZ 2))) := by rw [h0, h1', h2']; ring
        _ = 8 * wz 0 * wz 1 * wz 2 * (wz 2 * (g 2 * VZ) + wz 1 * (g 1 * VZ) + wz 0 * (g 0 * VZ)) := by
              rw [hZ01, hZ02, hZ12]
        _ = 8 * wz 0 * wz 1 * wz 2 * VZ * Az := by rw [hAz3]; ring
    exact mul_left_cancel₀ hAz_ne (by linarith)
  have hSUU_pos : 0 < SUU := by
    have h0 := hwu 0; have h1 := hwu 1; have h2 := hwu 2
    exact pos_of_mul_pos_right (by rw [hSUU_eq]; positivity) hAu.le
  have hSZZ_pos : 0 < SZZ := by
    have h0 := hwz 0; have h1 := hwz 1; have h2 := hwz 2
    exact pos_of_mul_pos_right (by rw [hSZZ_eq]; positivity) hAz.le
  -- Step 4: Reduce H₁/Au and H₂/Az
  have hH1_red : XP + ySwp - (1 / 2) * c * Swp + LU - (3 / 2) * c * aU - (3 / 4) * c * SUU = 0 := by
    have hmul : Au * (XP + ySwp - (1 / 2) * c * Swp + LU - (3 / 2) * c * aU - (3 / 4) * c * SUU) = 0 := by
      rw [← hH1]; unfold Mk33H1
      have hterm_UU :
          (∑ d : Fin 3, XUU d * ((∑ i ∈ Pset6 iU iZ, wp i * (rU d * S_mat θ i (iU d))) + wu d * VU)) =
          -c * Au * aU - (3 / 4) * c * (Au * SUU) := by
        have hpt : ∀ d : Fin 3,
            XUU d * ((∑ i ∈ Pset6 iU iZ, wp i * (rU d * S_mat θ i (iU d))) + wu d * VU) =
            -c * (Au * WU d) * (∑ i ∈ Pset6 iU iZ, wp i * S_mat θ i (iU d)) -
              2 * c * wu d * wu (pair3 d).1 * wu (pair3 d).2 * VU := fun d => by
          rw [hXUU d, hAuWU d]
          have hpull : (∑ i ∈ Pset6 iU iZ, wp i * (rU d * S_mat θ i (iU d))) =
              rU d * ∑ i ∈ Pset6 iU iZ, wp i * S_mat θ i (iU d) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hpull]; ring
        simp_rw [hpt, Finset.sum_sub_distrib]
        have haU_eq : (∑ d : Fin 3, -c * (Au * WU d) * ∑ i ∈ Pset6 iU iZ, wp i * S_mat θ i (iU d)) =
            -c * Au * aU := by
          dsimp only [aU]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
        have hvol_eq : (∑ d : Fin 3, 2 * c * wu d * wu (pair3 d).1 * wu (pair3 d).2 * VU) =
            (3 / 4) * c * (Au * SUU) := by
          rw [hSUU_eq, Fin.sum_univ_three]; dsimp only [pair3]; ring
        rw [haU_eq, hvol_eq]
      have hterm_PU1 :
          (∑ i ∈ Pset6 iU iZ, ∑ d : Fin 3,
            (wu (pair3 d).2 * XPU i (pair3 d).1 + wu (pair3 d).1 * XPU i (pair3 d).2) * (rU d * S_mat θ i (iU d))) =
          Au * (LU - (1 / 2) * c * aU) := by
        rw [Finset.sum_comm]
        have hpt : ∀ d : Fin 3,
            (∑ i ∈ Pset6 iU iZ,
              (wu (pair3 d).2 * XPU i (pair3 d).1 + wu (pair3 d).1 * XPU i (pair3 d).2) * (rU d * S_mat θ i (iU d))) =
            Au * (WU d * ∑ i ∈ Pset6 iU iZ, y i * S_mat θ i (iU d)) -
              (1 / 2) * c * Au * (WU d * ∑ i ∈ Pset6 iU iZ, wp i * S_mat θ i (iU d)) := by
          intro d
          have hin : ∀ i ∈ Pset6 iU iZ,
              (wu (pair3 d).2 * XPU i (pair3 d).1 + wu (pair3 d).1 * XPU i (pair3 d).2) * (rU d * S_mat θ i (iU d)) =
              (Au * WU d) * (y i * S_mat θ i (iU d)) - (1 / 2) * c * (Au * WU d) * (wp i * S_mat θ i (iU d)) := by
            intro i hi
            rw [hXPU i hi (pair3 d).1, hXPU i hi (pair3 d).2, hAuWU d]; dsimp only [y]; ring
          rw [Finset.sum_congr rfl hin, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp only [LU, aU]; ring
      have hterm_PU2 :
          (∑ i ∈ Pset6 iU iZ, ∑ a : Fin 3, XPU i a * h a * (∑ j ∈ Pset6 iU iZ, wp j * S_mat θ i j)) =
          Au * (ySwp - (1 / 2) * c * Swp) := by
        have hpt : ∀ i ∈ Pset6 iU iZ,
            (∑ a : Fin 3, XPU i a * h a * (∑ j ∈ Pset6 iU iZ, wp j * S_mat θ i j)) =
            Au * (∑ j ∈ Pset6 iU iZ, y i * S_mat θ i j * wp j) -
              (1 / 2) * c * Au * (∑ j ∈ Pset6 iU iZ, wp i * S_mat θ i j * wp j) := by
          intro i hi
          rw [Fin.sum_univ_three, hXPU i hi 0, hXPU i hi 1, hXPU i hi 2]
          have hAu3 : Au = wu 0 * h 0 + wu 1 * h 1 + wu 2 * h 2 := by dsimp only [Au]; rw [Fin.sum_univ_three]
          have hS1 : (∑ j ∈ Pset6 iU iZ, y i * S_mat θ i j * wp j) = y i * ∑ j ∈ Pset6 iU iZ, wp j * S_mat θ i j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have hS2 : (∑ j ∈ Pset6 iU iZ, wp i * S_mat θ i j * wp j) = wp i * ∑ j ∈ Pset6 iU iZ, wp j * S_mat θ i j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hS1, hS2, hAu3]; dsimp only [y]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        dsimp only [ySwp, Swp]; ring
      rw [hterm_UU, hterm_PU1, hterm_PU2]
      change Au * (XP + ySwp - 1 / 2 * c * Swp + LU - 3 / 2 * c * aU - 3 / 4 * c * SUU) =
        XP * Au + (-c * Au * aU - 3 / 4 * c * (Au * SUU)) + Au * (LU - 1 / 2 * c * aU) +
        Au * (ySwp - 1 / 2 * c * Swp)
      ring
    exact (mul_eq_zero.mp hmul).resolve_left hAu_ne
  have hH2_red : XP - ySwp - (1 / 2) * c * Swp - LZ - (3 / 2) * c * aZ - (3 / 4) * c * SZZ = 0 := by
    have hmul : Az * (XP - ySwp - (1 / 2) * c * Swp - LZ - (3 / 2) * c * aZ - (3 / 4) * c * SZZ) = 0 := by
      rw [← hH2]; unfold Mk33H2
      have hterm_ZZ :
          (∑ d : Fin 3, XZZ d * ((∑ i ∈ Pset6 iU iZ, wp i * (rZ d * S_mat θ i (iZ d))) + wz d * VZ)) =
          -c * Az * aZ - (3 / 4) * c * (Az * SZZ) := by
        have hpt : ∀ d : Fin 3,
            XZZ d * ((∑ i ∈ Pset6 iU iZ, wp i * (rZ d * S_mat θ i (iZ d))) + wz d * VZ) =
            -c * (Az * WZ d) * (∑ i ∈ Pset6 iU iZ, wp i * S_mat θ i (iZ d)) -
              2 * c * wz d * wz (pair3 d).1 * wz (pair3 d).2 * VZ := fun d => by
          rw [hXZZ d, hAzWZ d]
          have hpull : (∑ i ∈ Pset6 iU iZ, wp i * (rZ d * S_mat θ i (iZ d))) =
              rZ d * ∑ i ∈ Pset6 iU iZ, wp i * S_mat θ i (iZ d) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hpull]; ring
        simp_rw [hpt, Finset.sum_sub_distrib]
        have haZ_eq : (∑ d : Fin 3, -c * (Az * WZ d) * ∑ i ∈ Pset6 iU iZ, wp i * S_mat θ i (iZ d)) =
            -c * Az * aZ := by
          dsimp only [aZ]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
        have hvol_eq : (∑ d : Fin 3, 2 * c * wz d * wz (pair3 d).1 * wz (pair3 d).2 * VZ) =
            (3 / 4) * c * (Az * SZZ) := by
          rw [hSZZ_eq, Fin.sum_univ_three]; dsimp only [pair3]; ring
        rw [haZ_eq, hvol_eq]
      have hterm_PZ1 :
          (∑ i ∈ Pset6 iU iZ, ∑ d : Fin 3,
            (wz (pair3 d).2 * XPZ i (pair3 d).1 + wz (pair3 d).1 * XPZ i (pair3 d).2) * (rZ d * S_mat θ i (iZ d))) =
          Az * (-LZ - (1 / 2) * c * aZ) := by
        rw [Finset.sum_comm]
        have hpt : ∀ d : Fin 3,
            (∑ i ∈ Pset6 iU iZ,
              (wz (pair3 d).2 * XPZ i (pair3 d).1 + wz (pair3 d).1 * XPZ i (pair3 d).2) * (rZ d * S_mat θ i (iZ d))) =
            -Az * (WZ d * ∑ i ∈ Pset6 iU iZ, y i * S_mat θ i (iZ d)) -
              (1 / 2) * c * Az * (WZ d * ∑ i ∈ Pset6 iU iZ, wp i * S_mat θ i (iZ d)) := by
          intro d
          have hin : ∀ i ∈ Pset6 iU iZ,
              (wz (pair3 d).2 * XPZ i (pair3 d).1 + wz (pair3 d).1 * XPZ i (pair3 d).2) * (rZ d * S_mat θ i (iZ d)) =
              -(Az * WZ d) * (y i * S_mat θ i (iZ d)) - (1 / 2) * c * (Az * WZ d) * (wp i * S_mat θ i (iZ d)) := by
            intro i hi
            rw [hXPZ i hi (pair3 d).1, hXPZ i hi (pair3 d).2, hAzWZ d]; dsimp only [y]; ring
          rw [Finset.sum_congr rfl hin, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp only [LZ, aZ]; ring
      have hterm_PZ2 :
          (∑ i ∈ Pset6 iU iZ, ∑ b : Fin 3, XPZ i b * g b * (∑ j ∈ Pset6 iU iZ, wp j * S_mat θ i j)) =
          Az * (-ySwp - (1 / 2) * c * Swp) := by
        have hpt : ∀ i ∈ Pset6 iU iZ,
            (∑ b : Fin 3, XPZ i b * g b * (∑ j ∈ Pset6 iU iZ, wp j * S_mat θ i j)) =
            -Az * (∑ j ∈ Pset6 iU iZ, y i * S_mat θ i j * wp j) -
              (1 / 2) * c * Az * (∑ j ∈ Pset6 iU iZ, wp i * S_mat θ i j * wp j) := by
          intro i hi
          rw [Fin.sum_univ_three, hXPZ i hi 0, hXPZ i hi 1, hXPZ i hi 2]
          have hAz3 : Az = wz 0 * g 0 + wz 1 * g 1 + wz 2 * g 2 := by dsimp only [Az]; rw [Fin.sum_univ_three]
          have hS1 : (∑ j ∈ Pset6 iU iZ, y i * S_mat θ i j * wp j) = y i * ∑ j ∈ Pset6 iU iZ, wp j * S_mat θ i j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have hS2 : (∑ j ∈ Pset6 iU iZ, wp i * S_mat θ i j * wp j) = wp i * ∑ j ∈ Pset6 iU iZ, wp j * S_mat θ i j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hS1, hS2, hAz3]; dsimp only [y]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        dsimp only [ySwp, Swp]; ring
      rw [hterm_ZZ, hterm_PZ1, hterm_PZ2]
      change Az * (XP - ySwp - 1 / 2 * c * Swp - LZ - 3 / 2 * c * aZ - 3 / 4 * c * SZZ) =
        XP * Az + (-c * Az * aZ - 3 / 4 * c * (Az * SZZ)) + Az * (-LZ - 1 / 2 * c * aZ) +
        Az * (-ySwp - 1 / 2 * c * Swp)
      ring
    exact (mul_eq_zero.mp hmul).resolve_left hAz_ne
  -- Step 5: Evaluate the 3 extended (k + 6)-line planar bilinear forms
  have hWY_val : bilinForm (S_mat θ) W_ext Y_ext =
      ySwp + (1 / 2) * (LU + LZ) - (3 / 4) * c * (aU - aZ) - (3 / 8) * c * (SUU - SZZ) := by
    rw [bilin_split_six θ hiU hiZ hUZ W_ext Y_ext]
    have hUU : (∑ c1 : Fin 3, ∑ c2 : Fin 3, W_ext (iU c1) * S_mat θ (iU c1) (iU c2) * Y_ext (iU c2)) =
        -(3 / 8) * c * SUU := by
      dsimp only [SUU]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c2 _ => by rw [hW_U c1, hY_U c2]; ring
    have hZZ : (∑ c1 : Fin 3, ∑ c2 : Fin 3, W_ext (iZ c1) * S_mat θ (iZ c1) (iZ c2) * Y_ext (iZ c2)) =
        (3 / 8) * c * SZZ := by
      dsimp only [SZZ]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c2 _ => by rw [hW_Z c1, hY_Z c2]; ring
    have hUZ0 : (∑ c1 : Fin 3, ∑ c2 : Fin 3,
        (W_ext (iU c1) * Y_ext (iZ c2) + W_ext (iZ c2) * Y_ext (iU c1)) * S_mat θ (iU c1) (iZ c2)) = 0 :=
      Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun c2 _ => by
        rw [hW_U c1, hY_Z c2, hW_Z c2, hY_U c1]; ring
    have hPU : (∑ d : Fin 3, ∑ i ∈ Pset6 iU iZ, (W_ext i * Y_ext (iU d) + W_ext (iU d) * Y_ext i) * S_mat θ i (iU d)) =
        -(3 / 4) * c * aU + (1 / 2) * LU := by
      have hpt : ∀ d : Fin 3, (∑ i ∈ Pset6 iU iZ, (W_ext i * Y_ext (iU d) + W_ext (iU d) * Y_ext i) * S_mat θ i (iU d)) =
          -(3 / 4) * c * (WU d * ∑ i ∈ Pset6 iU iZ, wp i * S_mat θ i (iU d)) +
          (1 / 2) * (WU d * ∑ i ∈ Pset6 iU iZ, y i * S_mat θ i (iU d)) := by
        intro d
        have hin : ∀ i ∈ Pset6 iU iZ, (W_ext i * Y_ext (iU d) + W_ext (iU d) * Y_ext i) * S_mat θ i (iU d) =
            (-(3 / 4) * c * WU d) * (wp i * S_mat θ i (iU d)) + ((1 / 2) * WU d) * (y i * S_mat θ i (iU d)) := by
          intro i hi; rw [hW_P i hi, hY_P i hi, hW_U d, hY_U d]; ring
        rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have hPZ : (∑ d : Fin 3, ∑ i ∈ Pset6 iU iZ, (W_ext i * Y_ext (iZ d) + W_ext (iZ d) * Y_ext i) * S_mat θ i (iZ d)) =
        (3 / 4) * c * aZ + (1 / 2) * LZ := by
      have hpt : ∀ d : Fin 3, (∑ i ∈ Pset6 iU iZ, (W_ext i * Y_ext (iZ d) + W_ext (iZ d) * Y_ext i) * S_mat θ i (iZ d)) =
          (3 / 4) * c * (WZ d * ∑ i ∈ Pset6 iU iZ, wp i * S_mat θ i (iZ d)) +
          (1 / 2) * (WZ d * ∑ i ∈ Pset6 iU iZ, y i * S_mat θ i (iZ d)) := by
        intro d
        have hin : ∀ i ∈ Pset6 iU iZ, (W_ext i * Y_ext (iZ d) + W_ext (iZ d) * Y_ext i) * S_mat θ i (iZ d) =
            ((3 / 4) * c * WZ d) * (wp i * S_mat θ i (iZ d)) + ((1 / 2) * WZ d) * (y i * S_mat θ i (iZ d)) := by
          intro i hi; rw [hW_P i hi, hY_P i hi, hW_Z d, hY_Z d]; ring
        rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have hPP : (∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ, W_ext i * S_mat θ i j * Y_ext j) = ySwp := by
      have hpt : ∀ i ∈ Pset6 iU iZ, (∑ j ∈ Pset6 iU iZ, W_ext i * S_mat θ i j * Y_ext j) =
          ∑ j ∈ Pset6 iU iZ, wp i * S_mat θ i j * y j := fun i hi =>
        Finset.sum_congr rfl fun j hj => by rw [hW_P i hi, hY_P j hj]
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        rw [S_symm33 θ i j]; ring
    rw [hUU, hZZ, hUZ0, hPU, hPZ, hPP]; ring
  have hWY0 : bilinForm (S_mat θ) W_ext Y_ext = 0 := by rw [hWY_val]; linarith [hH1_red, hH2_red]
  have hYY_val : bilinForm (S_mat θ) Y_ext Y_ext =
      ySy - (3 / 2) * c * (LU - LZ) - (9 / 8) * c ^ 2 * SUZ + (9 / 16) * c ^ 2 * (SUU + SZZ) := by
    rw [bilin_split_six θ hiU hiZ hUZ Y_ext Y_ext]
    have hUU : (∑ c1 : Fin 3, ∑ c2 : Fin 3, Y_ext (iU c1) * S_mat θ (iU c1) (iU c2) * Y_ext (iU c2)) =
        (9 / 16) * c ^ 2 * SUU := by
      dsimp only [SUU]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c2 _ => by rw [hY_U c1, hY_U c2]; ring
    have hZZ : (∑ c1 : Fin 3, ∑ c2 : Fin 3, Y_ext (iZ c1) * S_mat θ (iZ c1) (iZ c2) * Y_ext (iZ c2)) =
        (9 / 16) * c ^ 2 * SZZ := by
      dsimp only [SZZ]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c2 _ => by rw [hY_Z c1, hY_Z c2]; ring
    have hUZ' : (∑ c1 : Fin 3, ∑ c2 : Fin 3,
        (Y_ext (iU c1) * Y_ext (iZ c2) + Y_ext (iZ c2) * Y_ext (iU c1)) * S_mat θ (iU c1) (iZ c2)) =
        -(9 / 8) * c ^ 2 * SUZ := by
      dsimp only [SUZ]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c2 _ => by rw [hY_U c1, hY_Z c2]; ring
    have hPU : (∑ d : Fin 3, ∑ i ∈ Pset6 iU iZ, (Y_ext i * Y_ext (iU d) + Y_ext (iU d) * Y_ext i) * S_mat θ i (iU d)) =
        -(3 / 2) * c * LU := by
      dsimp only [LU]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hin : ∀ i ∈ Pset6 iU iZ, (Y_ext i * Y_ext (iU d) + Y_ext (iU d) * Y_ext i) * S_mat θ i (iU d) =
          (-(3 / 2) * c * WU d) * (y i * S_mat θ i (iU d)) := fun i hi => by rw [hY_P i hi, hY_U d]; ring
      rw [Finset.sum_congr rfl hin, ← Finset.mul_sum]; ring
    have hPZ : (∑ d : Fin 3, ∑ i ∈ Pset6 iU iZ, (Y_ext i * Y_ext (iZ d) + Y_ext (iZ d) * Y_ext i) * S_mat θ i (iZ d)) =
        (3 / 2) * c * LZ := by
      dsimp only [LZ]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hin : ∀ i ∈ Pset6 iU iZ, (Y_ext i * Y_ext (iZ d) + Y_ext (iZ d) * Y_ext i) * S_mat θ i (iZ d) =
          ((3 / 2) * c * WZ d) * (y i * S_mat θ i (iZ d)) := fun i hi => by rw [hY_P i hi, hY_Z d]; ring
      rw [Finset.sum_congr rfl hin, ← Finset.mul_sum]; ring
    have hPP : (∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ, Y_ext i * S_mat θ i j * Y_ext j) = ySy :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [hY_P i hi, hY_P j hj]
    rw [hUU, hZZ, hUZ', hPU, hPZ, hPP]; ring
  have hWW_val : bilinForm (S_mat θ) W_ext W_ext =
      Swp + aU + aZ + (1 / 2) * SUZ + (1 / 4) * (SUU + SZZ) := by
    rw [bilin_split_six θ hiU hiZ hUZ W_ext W_ext]
    have hUU : (∑ c1 : Fin 3, ∑ c2 : Fin 3, W_ext (iU c1) * S_mat θ (iU c1) (iU c2) * W_ext (iU c2)) =
        (1 / 4) * SUU := by
      dsimp only [SUU]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c2 _ => by rw [hW_U c1, hW_U c2]; ring
    have hZZ : (∑ c1 : Fin 3, ∑ c2 : Fin 3, W_ext (iZ c1) * S_mat θ (iZ c1) (iZ c2) * W_ext (iZ c2)) =
        (1 / 4) * SZZ := by
      dsimp only [SZZ]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c2 _ => by rw [hW_Z c1, hW_Z c2]; ring
    have hUZ' : (∑ c1 : Fin 3, ∑ c2 : Fin 3,
        (W_ext (iU c1) * W_ext (iZ c2) + W_ext (iZ c2) * W_ext (iU c1)) * S_mat θ (iU c1) (iZ c2)) =
        (1 / 2) * SUZ := by
      dsimp only [SUZ]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c2 _ => by rw [hW_U c1, hW_Z c2]; ring
    have hPU : (∑ d : Fin 3, ∑ i ∈ Pset6 iU iZ, (W_ext i * W_ext (iU d) + W_ext (iU d) * W_ext i) * S_mat θ i (iU d)) = aU := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have hin : ∀ i ∈ Pset6 iU iZ, (W_ext i * W_ext (iU d) + W_ext (iU d) * W_ext i) * S_mat θ i (iU d) =
          WU d * (wp i * S_mat θ i (iU d)) := fun i hi => by rw [hW_P i hi, hW_U d]; ring
      rw [Finset.sum_congr rfl hin, ← Finset.mul_sum]
    have hPZ : (∑ d : Fin 3, ∑ i ∈ Pset6 iU iZ, (W_ext i * W_ext (iZ d) + W_ext (iZ d) * W_ext i) * S_mat θ i (iZ d)) = aZ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have hin : ∀ i ∈ Pset6 iU iZ, (W_ext i * W_ext (iZ d) + W_ext (iZ d) * W_ext i) * S_mat θ i (iZ d) =
          WZ d * (wp i * S_mat θ i (iZ d)) := fun i hi => by rw [hW_P i hi, hW_Z d]; ring
      rw [Finset.sum_congr rfl hin, ← Finset.mul_sum]
    have hPP : (∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ, W_ext i * S_mat θ i j * W_ext j) = Swp :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [hW_P i hi, hW_P j hj]
    rw [hUU, hZZ, hUZ', hPU, hPZ, hPP]; ring
  -- Step 6: Exact Master Identity Q = 2 Au Az (-Y_extᵀ S Y_ext + (3/4) c² W_extᵀ S W_ext + (3/4) c² (SUU + SZZ))
  have hQ_master :
      Mk33Quad θ iU iZ rU rZ h g XP XUU XZZ XUZ XPU XPZ =
        2 * Au * Az * (-bilinForm (S_mat θ) Y_ext Y_ext +
          (3 / 4) * c ^ 2 * bilinForm (S_mat θ) W_ext W_ext +
          (3 / 4) * c ^ 2 * (SUU + SZZ)) := by
    have hXP_eq : XP = (1 / 2) * c * Swp + (3 / 4) * c * (aU + aZ) - (1 / 2) * (LU - LZ) + (3 / 8) * c * (SUU + SZZ) := by
      linarith [hH1_red, hH2_red]
    have hb1 : (∑ a : Fin 3, ∑ b : Fin 3, XUZ a b * h a * g b) = c * Au * Az := by
      have hAu3 : Au = wu 0 * h 0 + wu 1 * h 1 + wu 2 * h 2 := by dsimp only [Au]; rw [Fin.sum_univ_three]
      have hAz3 : Az = wz 0 * g 0 + wz 1 * g 1 + wz 2 * g 2 := by dsimp only [Az]; rw [Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, hXUZ]; rw [hAu3, hAz3]; ring
    have hb2 :
        2 * (∑ cu : Fin 3, ∑ cz : Fin 3,
          (XUU cu * XZZ cz +
           XUZ (pair3 cu).1 (pair3 cz).1 * XUZ (pair3 cu).2 (pair3 cz).2 +
           XUZ (pair3 cu).1 (pair3 cz).2 * XUZ (pair3 cu).2 (pair3 cz).1) *
          (rU cu * rZ cz * S_mat θ (iU cu) (iZ cz))) =
        3 * Au * Az * c ^ 2 * SUZ := by
      dsimp only [SUZ]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun cu _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun cz _ => ?_
      rw [hXUU cu, hXZZ cz, hXUZ, hXUZ, hXUZ, hXUZ]
      have hU := hAuWU cu; have hZ := hAzWZ cz
      calc 2 * (((-2 * c * wu (pair3 cu).1 * wu (pair3 cu).2) * (-2 * c * wz (pair3 cz).1 * wz (pair3 cz).2) +
                c * wu (pair3 cu).1 * wz (pair3 cz).1 * (c * wu (pair3 cu).2 * wz (pair3 cz).2) +
                c * wu (pair3 cu).1 * wz (pair3 cz).2 * (c * wu (pair3 cu).2 * wz (pair3 cz).1)) *
                (rU cu * rZ cz * S_mat θ (iU cu) (iZ cz)))
          = 3 * c ^ 2 * (2 * wu (pair3 cu).1 * wu (pair3 cu).2 * rU cu) *
              (2 * wz (pair3 cz).1 * wz (pair3 cz).2 * rZ cz) * S_mat θ (iU cu) (iZ cz) := by ring
        _ = 3 * c ^ 2 * (Au * WU cu) * (Az * WZ cz) * S_mat θ (iU cu) (iZ cz) := by rw [← hU, ← hZ]
        _ = 3 * Au * Az * c ^ 2 * (WU cu * WZ cz * S_mat θ (iU cu) (iZ cz)) := by ring
    have hb3 :
        2 * (∑ cu : Fin 3, XUU cu * ∑ i ∈ Pset6 iU iZ, ∑ b : Fin 3, XPZ i b * g b * (rU cu * S_mat θ i (iU cu))) +
        2 * (∑ cu : Fin 3, ∑ i ∈ Pset6 iU iZ, ∑ b : Fin 3,
          (XUZ (pair3 cu).1 b * XPU i (pair3 cu).2 + XUZ (pair3 cu).2 b * XPU i (pair3 cu).1) *
          g b * (rU cu * S_mat θ i (iU cu))) =
        4 * Au * Az * c * LU := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      dsimp only [LU]; rw [Finset.mul_sum]
      have hAz3 : Az = wz 0 * g 0 + wz 1 * g 1 + wz 2 * g 2 := by dsimp only [Az]; rw [Fin.sum_univ_three]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cu _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hin : ∀ i ∈ Pset6 iU iZ,
          2 * (XUU cu * (∑ b : Fin 3, XPZ i b * g b * (rU cu * S_mat θ i (iU cu))) +
               ∑ b : Fin 3, (XUZ (pair3 cu).1 b * XPU i (pair3 cu).2 + XUZ (pair3 cu).2 b * XPU i (pair3 cu).1) *
                 g b * (rU cu * S_mat θ i (iU cu))) =
          4 * Au * Az * c * (WU cu * (y i * S_mat θ i (iU cu))) := by
        intro i hi
        simp only [Fin.sum_univ_three, hXUU cu, hXUZ, hXPU i hi, hXPZ i hi]
        have hU := hAuWU cu
        calc 2 * (-2 * c * wu (pair3 cu).1 * wu (pair3 cu).2 *
                ((-s i - c / 2) * wp i * wz 0 * g 0 * (rU cu * S_mat θ i (iU cu)) +
                 (-s i - c / 2) * wp i * wz 1 * g 1 * (rU cu * S_mat θ i (iU cu)) +
                 (-s i - c / 2) * wp i * wz 2 * g 2 * (rU cu * S_mat θ i (iU cu))) +
                ((c * wu (pair3 cu).1 * wz 0 * ((s i - c / 2) * wp i * wu (pair3 cu).2) +
                  c * wu (pair3 cu).2 * wz 0 * ((s i - c / 2) * wp i * wu (pair3 cu).1)) * g 0 * (rU cu * S_mat θ i (iU cu)) +
                 (c * wu (pair3 cu).1 * wz 1 * ((s i - c / 2) * wp i * wu (pair3 cu).2) +
                  c * wu (pair3 cu).2 * wz 1 * ((s i - c / 2) * wp i * wu (pair3 cu).1)) * g 1 * (rU cu * S_mat θ i (iU cu)) +
                 (c * wu (pair3 cu).1 * wz 2 * ((s i - c / 2) * wp i * wu (pair3 cu).2) +
                  c * wu (pair3 cu).2 * wz 2 * ((s i - c / 2) * wp i * wu (pair3 cu).1)) * g 2 * (rU cu * S_mat θ i (iU cu))))
            = 4 * c * (wz 0 * g 0 + wz 1 * g 1 + wz 2 * g 2) *
                (2 * wu (pair3 cu).1 * wu (pair3 cu).2 * rU cu) * (wp i * s i * S_mat θ i (iU cu)) := by ring
          _ = 4 * c * Az * (Au * WU cu) * (y i * S_mat θ i (iU cu)) := by rw [← hAz3, ← hU]
          _ = 4 * Au * Az * c * (WU cu * (y i * S_mat θ i (iU cu))) := by ring
      rw [Finset.mul_sum, Finset.sum_congr rfl hin, ← Finset.mul_sum, ← Finset.mul_sum]
    have hb4 :
        2 * (∑ cz : Fin 3, XZZ cz * ∑ i ∈ Pset6 iU iZ, ∑ a : Fin 3, XPU i a * h a * (rZ cz * S_mat θ i (iZ cz))) +
        2 * (∑ cz : Fin 3, ∑ i ∈ Pset6 iU iZ, ∑ a : Fin 3,
          (XUZ a (pair3 cz).1 * XPZ i (pair3 cz).2 + XUZ a (pair3 cz).2 * XPZ i (pair3 cz).1) *
          h a * (rZ cz * S_mat θ i (iZ cz))) =
        -4 * Au * Az * c * LZ := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      dsimp only [LZ]; rw [Finset.mul_sum]
      have hAu3 : Au = wu 0 * h 0 + wu 1 * h 1 + wu 2 * h 2 := by dsimp only [Au]; rw [Fin.sum_univ_three]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cz _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hin : ∀ i ∈ Pset6 iU iZ,
          2 * (XZZ cz * (∑ a : Fin 3, XPU i a * h a * (rZ cz * S_mat θ i (iZ cz))) +
               ∑ a : Fin 3, (XUZ a (pair3 cz).1 * XPZ i (pair3 cz).2 + XUZ a (pair3 cz).2 * XPZ i (pair3 cz).1) *
                 h a * (rZ cz * S_mat θ i (iZ cz))) =
          -4 * Au * Az * c * (WZ cz * (y i * S_mat θ i (iZ cz))) := by
        intro i hi
        simp only [Fin.sum_univ_three, hXZZ cz, hXUZ, hXPU i hi, hXPZ i hi]
        have hZ := hAzWZ cz
        calc 2 * (-2 * c * wz (pair3 cz).1 * wz (pair3 cz).2 *
                ((s i - c / 2) * wp i * wu 0 * h 0 * (rZ cz * S_mat θ i (iZ cz)) +
                 (s i - c / 2) * wp i * wu 1 * h 1 * (rZ cz * S_mat θ i (iZ cz)) +
                 (s i - c / 2) * wp i * wu 2 * h 2 * (rZ cz * S_mat θ i (iZ cz))) +
                ((c * wu 0 * wz (pair3 cz).1 * ((-s i - c / 2) * wp i * wz (pair3 cz).2) +
                  c * wu 0 * wz (pair3 cz).2 * ((-s i - c / 2) * wp i * wz (pair3 cz).1)) * h 0 * (rZ cz * S_mat θ i (iZ cz)) +
                 (c * wu 1 * wz (pair3 cz).1 * ((-s i - c / 2) * wp i * wz (pair3 cz).2) +
                  c * wu 1 * wz (pair3 cz).2 * ((-s i - c / 2) * wp i * wz (pair3 cz).1)) * h 1 * (rZ cz * S_mat θ i (iZ cz)) +
                 (c * wu 2 * wz (pair3 cz).1 * ((-s i - c / 2) * wp i * wz (pair3 cz).2) +
                  c * wu 2 * wz (pair3 cz).2 * ((-s i - c / 2) * wp i * wz (pair3 cz).1)) * h 2 * (rZ cz * S_mat θ i (iZ cz))))
            = -4 * c * (wu 0 * h 0 + wu 1 * h 1 + wu 2 * h 2) *
                (2 * wz (pair3 cz).1 * wz (pair3 cz).2 * rZ cz) * (wp i * s i * S_mat θ i (iZ cz)) := by ring
          _ = -4 * c * Au * (Az * WZ cz) * (y i * S_mat θ i (iZ cz)) := by rw [← hAu3, ← hZ]
          _ = -4 * Au * Az * c * (WZ cz * (y i * S_mat θ i (iZ cz))) := by ring
      rw [Finset.mul_sum, Finset.sum_congr rfl hin, ← Finset.mul_sum, ← Finset.mul_sum]
    have hb5 :
        2 * (∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ, ∑ a : Fin 3, ∑ b : Fin 3,
          XPU i a * XPZ j b * h a * g b * S_mat θ i j) =
        2 * Au * Az * (-ySy + (1 / 4) * c ^ 2 * Swp) := by
      have hAu3 : Au = wu 0 * h 0 + wu 1 * h 1 + wu 2 * h 2 := by dsimp only [Au]; rw [Fin.sum_univ_three]
      have hAz3 : Az = wz 0 * g 0 + wz 1 * g 1 + wz 2 * g 2 := by dsimp only [Az]; rw [Fin.sum_univ_three]
      have hinner : ∀ i ∈ Pset6 iU iZ, ∀ j ∈ Pset6 iU iZ,
          (∑ a : Fin 3, ∑ b : Fin 3, XPU i a * XPZ j b * h a * g b * S_mat θ i j) =
          Au * Az * (-(y i * S_mat θ i j * y j) + (1 / 4) * c ^ 2 * (wp i * S_mat θ i j * wp j) +
            (c / 2) * (wp i * S_mat θ i j * y j - y i * S_mat θ i j * wp j)) := by
        intro i hi j hj
        simp only [Fin.sum_univ_three, hXPU i hi, hXPZ j hj]
        rw [hAu3, hAz3]; dsimp only [y]; ring
      have hcross : (∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ,
          (wp i * S_mat θ i j * y j - y i * S_mat θ i j * wp j)) = 0 := by
        simp only [Finset.sum_sub_distrib]
        have hswap : (∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ, wp i * S_mat θ i j * y j) =
            ∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ, y i * S_mat θ i j * wp j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
            rw [S_symm33 θ i j]; ring
        linarith
      have hcongr :
          (∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ, ∑ a : Fin 3, ∑ b : Fin 3,
            XPU i a * XPZ j b * h a * g b * S_mat θ i j) =
          Au * Az * ∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ,
            (-(y i * S_mat θ i j * y j) + (1 / 4) * c ^ 2 * (wp i * S_mat θ i j * wp j) +
              (c / 2) * (wp i * S_mat θ i j * y j - y i * S_mat θ i j * wp j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj => hinner i hi j hj
      rw [hcongr]
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hcross]; dsimp only [ySy, Swp]; ring
    unfold Mk33Quad
    rw [hb1, hb2, hb5, hYY_val, hWW_val]
    linear_combination hb3 + hb4 + 2 * c * Au * Az * hXP_eq
  -- Step 7: Apply `hodge30.lean`'s `planar_S_orthogonal_neg_def` (via `hodge16.lean`)
  have hm3 : 3 ≤ n := by omega
  have hWW_pos : 0 < bilinForm (S_mat θ) W_ext W_ext :=
    bilinForm_S_pos_all hm3 θ hθ_lt hθ_span hW_pos
  obtain ⟨hYY_le, hYY_iff⟩ :=
    planar_S_orthogonal_neg_def hm3 θ hθ_lt hθ_span hW_pos hWY0
  obtain ⟨hQ_nn, hQ_zero⟩ :=
    mk33_master_pos_and_zero hAu hAz hWW_pos (add_pos hSUU_pos hSZZ_pos) hYY_le hQ_master
  refine ⟨hQ_nn, ⟨fun hQ0 => ?_, ?_⟩⟩
  · obtain ⟨hYY0, hc0⟩ := hQ_zero hQ0
    have hYext0 : Y_ext = 0 := hYY_iff.mp hYY0
    have hy_zero : ∀ i ∈ Pset6 iU iZ, y i = 0 := fun i hi => by
      have h0 := congrFun hYext0 i; rwa [hY_P i hi] at h0
    have hs_zero : ∀ i ∈ Pset6 iU iZ, s i = 0 := fun i hi => by
      have hyi := hy_zero i hi; dsimp only [y] at hyi
      exact (mul_eq_zero.mp hyi).resolve_left (ne_of_gt (hwp i))
    have hXUU0 : ∀ d, XUU d = 0 := fun d => by rw [hXUU d, hc0]; ring
    have hXZZ0 : ∀ d, XZZ d = 0 := fun d => by rw [hXZZ d, hc0]; ring
    have hXUZ0 : ∀ a b, XUZ a b = 0 := fun a b => by rw [hXUZ a b, hc0]; ring
    have hXPU0 : ∀ i ∈ Pset6 iU iZ, ∀ a, XPU i a = 0 := fun i hi a => by
      rw [hXPU i hi a, hs_zero i hi, hc0]; ring
    have hXPZ0 : ∀ i ∈ Pset6 iU iZ, ∀ b, XPZ i b = 0 := fun i hi b => by
      rw [hXPZ i hi b, hs_zero i hi, hc0]; ring
    have hXP0 : XP = 0 := by
      have hySwp0 : ySwp = 0 := Finset.sum_eq_zero fun i hi =>
        Finset.sum_eq_zero fun j _ => by rw [hy_zero i hi]; ring
      have hLU0 : LU = 0 := Finset.sum_eq_zero fun d _ => by
        rw [Finset.sum_eq_zero fun i hi => by rw [hy_zero i hi]; ring, mul_zero]
      rw [hySwp0, hLU0, hc0] at hH1_red; linarith
    exact ⟨hXP0, hXUU0, hXZZ0, hXUZ0, hXPU0, hXPZ0⟩
  · rintro ⟨rfl, hXUU0, hXZZ0, hXUZ0, hXPU0, hXPZ0⟩
    unfold Mk33Quad
    have hs1 : (∑ cu : Fin 3, XUU cu * ∑ i ∈ Pset6 iU iZ, ∑ b : Fin 3, XPZ i b * g b * (rU cu * S_mat θ i (iU cu))) = 0 :=
      Finset.sum_eq_zero fun cu _ => by rw [hXUU0 cu, zero_mul]
    have hs2 : (∑ cz : Fin 3, XZZ cz * ∑ i ∈ Pset6 iU iZ, ∑ a : Fin 3, XPU i a * h a * (rZ cz * S_mat θ i (iZ cz))) = 0 :=
      Finset.sum_eq_zero fun cz _ => by rw [hXZZ0 cz, zero_mul]
    have hs3 : (∑ cu : Fin 3, ∑ i ∈ Pset6 iU iZ, ∑ b : Fin 3,
        (XUZ (pair3 cu).1 b * XPU i (pair3 cu).2 + XUZ (pair3 cu).2 b * XPU i (pair3 cu).1) *
        g b * (rU cu * S_mat θ i (iU cu))) = 0 :=
      Finset.sum_eq_zero fun cu _ => Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun b _ => by
        rw [hXPU0 i hi, hXPU0 i hi]; ring
    have hs4 : (∑ cz : Fin 3, ∑ i ∈ Pset6 iU iZ, ∑ a : Fin 3,
        (XUZ a (pair3 cz).1 * XPZ i (pair3 cz).2 + XUZ a (pair3 cz).2 * XPZ i (pair3 cz).1) *
        h a * (rZ cz * S_mat θ i (iZ cz))) = 0 :=
      Finset.sum_eq_zero fun cz _ => Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun a _ => by
        rw [hXPZ0 i hi, hXPZ0 i hi]; ring
    have hs5 : (∑ i ∈ Pset6 iU iZ, ∑ j ∈ Pset6 iU iZ, ∑ a : Fin 3, ∑ b : Fin 3,
        XPU i a * XPZ j b * h a * g b * S_mat θ i j) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun b _ => by rw [hXPU0 i hi a]; ring
    have hs0 : (∑ cu : Fin 3, ∑ cz : Fin 3,
        (XUU cu * XZZ cz +
         XUZ (pair3 cu).1 (pair3 cz).1 * XUZ (pair3 cu).2 (pair3 cz).2 +
         XUZ (pair3 cu).1 (pair3 cz).2 * XUZ (pair3 cu).2 (pair3 cz).1) *
        (rU cu * rZ cz * S_mat θ (iU cu) (iZ cz))) = 0 :=
      Finset.sum_eq_zero fun cu _ => Finset.sum_eq_zero fun cz _ => by
        rw [hXUU0, hXZZ0, hXUZ0, hXUZ0, hXUZ0, hXUZ0]; ring
    rw [hs0, hs1, hs2, hs3, hs4, hs5]; ring

end IrreducibleMk33MainTheorem

end WannererIrreducibleMk33

#print axioms WannererIrreducibleMk33.Mk33_nonH_unique_param
#print axioms WannererIrreducibleMk33.spatial_triple_det_identities
#print axioms WannererIrreducibleMk33.wannerer_Mk33_irreducible_hodge_riemann
