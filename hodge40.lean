/-
  hodge39.lean (WannererAllRankIrreducibleSpine)

  Self-contained Lean 4 + Mathlib4 proof of Wannerer Conjecture 1.8 (arXiv:2504.16678)
  for an INFINITE ALL-RANK IRREDUCIBLE (CONNECTED, ZERO-COLOOP, NON-DIRECT-SUM)
  EUCLIDEAN MATROID FAMILY in EVERY rank r = m + 2 ≥ 4 (m ≥ 2 wings) and EVERY
  spine size k ≥ 2:
    Spine_{m+2}(k; 2, ..., 2)
      (a shared 2-plane P ≅ ℝ² carrying k lines p₁..p_k, glued to m = r - 2
       independent 3-plane wings H_a = P ⊕ ℝ e_{2+a} each carrying 2 oblique
       lines u_{a,0}, u_{a,1} ∈ H_a \ P; dim P² = (r - 3) k + (r - 3)(r - 4)/2;
       recovers `hodge30.lean`'s M(k; 2, 2) at m = 2),
  directly importing `planar_S_orthogonal_neg_def` and `bilinForm_S_pos_all` from
  `hodge30.lean` (via `hodge16.lean`):

    1. Universal All-Rank Non-Hyperplane Collapse (`spine_nonH_unique_param_norm`
       and `spine_nonH_unique_param`): over any field K with 2 ≠ 0 and m ≠ 0,
       solving all transverse rank-(m + 1) primitive equations collapses all wing
       coordinates to symmetric c_{ab} (c_{aa} = 0), uN_a = -(C_tot + C_a), and
       wing-invariant α_{i, a} satisfying ∑_a α_{i, a} + C_tot = 0.
    2. Exact All-Rank Hyperplane Collapse (`spine_hyperplane_shift_const`):
       with W_ext = (w_{p₁}..w_{p_k}, ½ W₀..½ W_{m-1}) on the (k + m)-line planar
       sine matrix S_{k+m}(θ) and m zero-sum shifted vectors U_a (∑_a U_a = 0),
         spineHNorm a + U_aᵀ S W_ext = spineConst0   (independent of a!).
       On P² (∀ a, spineHNorm a = 0), summing over a forces U_aᵀ S W_ext = 0 for
       every wing a ∈ Fin m and spineConst0 = 0.
    3. Exact Off-Shell All-Rank Master Identity (`spine_master_quad_identity`):
         spineQuadNorm = ∑_a C_a · spineHNorm a
                       + ∑_a (-U_aᵀ S U_a)
                       + ((1/4) ∑_a C_a² + (1/2) C_tot² + (1/4) ∑_{a,b} c_{ab}²) · (W_extᵀ S W_ext).
    4. Main Theorem (`wannerer_spine_all_rank_irreducible_hodge_riemann`): for EVERY
       rank r = m + 2 ≥ 4 (m ≥ 2), EVERY k ≥ 2 (n = k + m ≥ m + 2), EVERY ordered
       planar arrangement θ spanning < π, and ALL positive weights:
         • spineQuadNorm ≥ 0, and
         • spineQuadNorm = 0 ↔ XP = 0 ∧ (∀ a b, c a b = 0) ∧ (∀ a, uN a = 0) ∧
                               (∀ i ∈ Pset, ∀ a, alpha i a = 0).

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib
import hodge16
import hodge30

open scoped BigOperators
open WannererAllM
open WannererIrreducibleMk22

namespace WannererAllRankIrreducibleSpine

/-! ============================================================================
    SECTION 1 — ALL-RANK UNIVERSAL NON-HYPERPLANE COLLAPSE (∀ m ≥ 2)
    ============================================================================ -/

section AllRankNonHyperplaneCollapse

private def flip0 (m : ℕ) : Fin m → Fin 2 := fun _ => 0
private def flip1 {m : ℕ} (a : Fin m) : Fin m → Fin 2 := fun x => if x = a then 1 else 0
private def flip2 {m : ℕ} (a d : Fin m) : Fin m → Fin 2 := fun x => if x = a ∨ x = d then 1 else 0

/-- **Theorem 1A (All-Rank Non-Hyperplane Collapse — Normalized Coordinates, ∀ m ≥ 2):**
    Over ANY field `K` with `(2 : K) ≠ 0` and `(m : K) ≠ 0`, and ANY nonempty index type `ι`,
    solving all transverse `(1,...,1)` equations `h1` and all wing-pair `(0,...,2_a,...,1)`
    equations `h2` forces:
      1. Every cross-wing coordinate `γ a d s₁ s₂ = c a d` is independent of `(s₁, s₂)`;
      2. Every spine-wing coordinate `α i a s = alpha i a` is independent of `s`;
      3. `∑ a, alpha i a + C_tot = 0` for all `i : ι`;
      4. `uN a = -(C_tot + C_a)` for all `a : Fin m`. -/
theorem spine_nonH_unique_param_norm {K : Type*} [Field K] {m : ℕ}
    (h2K : (2 : K) ≠ 0) (hmK : (m : K) ≠ 0) {ι : Type*} (hι : Nonempty ι)
    {α : ι → Fin m → Fin 2 → K}
    {γ : Fin m → Fin m → Fin 2 → Fin 2 → K}
    {uN : Fin m → K}
    (hγ_diag : ∀ a s1 s2, γ a a s1 s2 = 0)
    (hγ_symm : ∀ a d s1 s2, γ a d s1 s2 = γ d a s2 s1)
    (h1 : ∀ (i : ι) (b : Fin m → Fin 2),
      (∑ a : Fin m, α i a (b a)) +
        (1 / 2 : K) * (∑ p : Fin m, ∑ q : Fin m, γ p q (b p) (b q)) = 0)
    (h2 : ∀ (a : Fin m) (b : Fin m → Fin 2),
      uN a +
        (∑ d : Fin m, if d = a then 0 else γ a d 0 (b d) + γ a d 1 (b d)) +
        (1 / 2 : K) * (∑ p : Fin m, ∑ q : Fin m, if p = a ∨ q = a then 0 else γ p q (b p) (b q)) = 0) :
    ∃ (c : Fin m → Fin m → K) (alpha : ι → Fin m → K),
      (∀ a, c a a = 0) ∧
      (∀ a d, c a d = c d a) ∧
      (∀ a d s1 s2, γ a d s1 s2 = c a d) ∧
      (∀ i a s, α i a s = alpha i a) ∧
      (∀ i, (∑ a : Fin m, alpha i a) + (1 / 2 : K) * (∑ p : Fin m, ∑ q : Fin m, c p q) = 0) ∧
      (∀ a, uN a = -((1 / 2 : K) * (∑ p : Fin m, ∑ q : Fin m, c p q) + ∑ d : Fin m, c a d)) := by
  rcases hι with ⟨i0⟩
  -- Step 1: Rectangle law γ a d 0 0 + γ a d 1 1 = γ a d 1 0 + γ a d 0 1 for all a ≠ d
  have hrect : ∀ {a d : Fin m}, a ≠ d →
      γ a d 0 0 + γ a d 1 1 = γ a d 1 0 + γ a d 0 1 := by
    intro a d had
    have e00 := h1 i0 (flip0 m)
    have e10 := h1 i0 (flip1 a)
    have e01 := h1 i0 (flip1 d)
    have e11 := h1 i0 (flip2 a d)
    have hcomb :
        (∑ x : Fin m, (α i0 x (flip0 m x) + α i0 x (flip2 a d x) -
          α i0 x (flip1 a x) - α i0 x (flip1 d x))) +
        (1 / 2 : K) * (∑ p : Fin m, ∑ q : Fin m,
          (γ p q (flip0 m p) (flip0 m q) + γ p q (flip2 a d p) (flip2 a d q) -
           γ p q (flip1 a p) (flip1 a q) - γ p q (flip1 d p) (flip1 d q))) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      linear_combination e00 + e11 - e10 - e01
    have hα0 : (∑ x : Fin m, (α i0 x (flip0 m x) + α i0 x (flip2 a d x) -
        α i0 x (flip1 a x) - α i0 x (flip1 d x))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxa : x = a
      · subst hxa; simp [flip0, flip1, flip2, had]
      · by_cases hxd : x = d
        · subst hxd; simp [flip0, flip1, flip2, Ne.symm had]
        · simp [flip0, flip1, flip2, hxa, hxd]
    rw [hα0, zero_add] at hcomb
    have hγ_sum :
        (∑ p : Fin m, ∑ q : Fin m,
          (γ p q (flip0 m p) (flip0 m q) + γ p q (flip2 a d p) (flip2 a d q) -
           γ p q (flip1 a p) (flip1 a q) - γ p q (flip1 d p) (flip1 d q))) =
        2 * (γ a d 0 0 + γ a d 1 1 - γ a d 1 0 - γ a d 0 1) := by
      have hterm : ∀ p q : Fin m,
          (γ p q (flip0 m p) (flip0 m q) + γ p q (flip2 a d p) (flip2 a d q) -
           γ p q (flip1 a p) (flip1 a q) - γ p q (flip1 d p) (flip1 d q)) =
          (if p = a ∧ q = d then γ a d 0 0 + γ a d 1 1 - γ a d 1 0 - γ a d 0 1 else 0) +
          (if p = d ∧ q = a then γ a d 0 0 + γ a d 1 1 - γ a d 1 0 - γ a d 0 1 else 0) := by
        intro p q
        by_cases hpa : p = a
        · subst p
          by_cases hqd : q = d
          · subst q; simp [flip0, flip1, flip2, had, Ne.symm had]
          · by_cases hqa : q = a
            · subst q; simp [hγ_diag, had]
            · simp [flip0, flip1, flip2, hqa, hqd, had]
        · by_cases hpd : p = d
          · subst p
            by_cases hqa : q = a
            · subst q
              simp [flip0, flip1, flip2, had, Ne.symm had]
              rw [hγ_symm d a 0 0, hγ_symm d a 1 1, hγ_symm d a 0 1, hγ_symm d a 1 0]
            · by_cases hqd : q = d
              · subst q; simp [hγ_diag, Ne.symm had]
              · simp [flip0, flip1, flip2, hqa, hqd, Ne.symm had]
          · by_cases hqa : q = a
            · subst q; simp [flip0, flip1, flip2, hpa, hpd, had]
            · by_cases hqd : q = d
              · subst q; simp [flip0, flip1, flip2, hpa, hpd, Ne.symm had]
              · simp [flip0, flip1, flip2, hpa, hpd, hqa, hqd]
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1s : (∑ p : Fin m, ∑ q : Fin m,
          if p = a ∧ q = d then γ a d 0 0 + γ a d 1 1 - γ a d 1 0 - γ a d 0 1 else 0) =
          γ a d 0 0 + γ a d 1 1 - γ a d 1 0 - γ a d 0 1 := by
        have hinner : ∀ p : Fin m,
            (∑ q : Fin m, if p = a ∧ q = d then γ a d 0 0 + γ a d 1 1 - γ a d 1 0 - γ a d 0 1 else 0) =
            if p = a then γ a d 0 0 + γ a d 1 1 - γ a d 1 0 - γ a d 0 1 else 0 := fun p => by
          by_cases hp : p = a <;> simp [hp]
        simp_rw [hinner]; simp
      have h2s : (∑ p : Fin m, ∑ q : Fin m,
          if p = d ∧ q = a then γ a d 0 0 + γ a d 1 1 - γ a d 1 0 - γ a d 0 1 else 0) =
          γ a d 0 0 + γ a d 1 1 - γ a d 1 0 - γ a d 0 1 := by
        have hinner : ∀ p : Fin m,
            (∑ q : Fin m, if p = d ∧ q = a then γ a d 0 0 + γ a d 1 1 - γ a d 1 0 - γ a d 0 1 else 0) =
            if p = d then γ a d 0 0 + γ a d 1 1 - γ a d 1 0 - γ a d 0 1 else 0 := fun p => by
          by_cases hp : p = d <;> simp [hp]
        simp_rw [hinner]; simp
      rw [h1s, h2s]; ring
    rw [hγ_sum] at hcomb
    have hhalf2 : (1 / 2 : K) * (2 * (γ a d 0 0 + γ a d 1 1 - γ a d 1 0 - γ a d 0 1)) =
        γ a d 0 0 + γ a d 1 1 - γ a d 1 0 - γ a d 0 1 := by field_simp [h2K]
    rw [hhalf2] at hcomb
    linear_combination hcomb
  -- Step 2: Define D p d = γ p d 0 0 - γ p d 0 1 and show D a d + ∑ p, D p d = 0 for a ≠ d
  let D : Fin m → Fin m → K := fun p d => γ p d 0 0 - γ p d 0 1
  have hD_diag : ∀ d : Fin m, D d d = 0 := fun d => by dsimp only [D]; simp [hγ_diag]
  have hD_eq : ∀ {a d : Fin m}, a ≠ d → D a d + ∑ p : Fin m, D p d = 0 := by
    intro a d had
    have e0 := h2 a (flip0 m)
    have e1 := h2 a (flip1 d)
    have hdiff :
        (∑ x : Fin m, ((if x = a then (0 : K) else γ a x 0 (flip0 m x) + γ a x 1 (flip0 m x)) -
                       (if x = a then (0 : K) else γ a x 0 (flip1 d x) + γ a x 1 (flip1 d x)))) +
        (1 / 2 : K) * (∑ p : Fin m, ∑ q : Fin m,
          ((if p = a ∨ q = a then (0 : K) else γ p q (flip0 m p) (flip0 m q)) -
           (if p = a ∨ q = a then (0 : K) else γ p q (flip1 d p) (flip1 d q)))) = 0 := by
      simp only [Finset.sum_sub_distrib]
      linear_combination e0 - e1
    have hsingle :
        (∑ x : Fin m, ((if x = a then (0 : K) else γ a x 0 (flip0 m x) + γ a x 1 (flip0 m x)) -
                       (if x = a then (0 : K) else γ a x 0 (flip1 d x) + γ a x 1 (flip1 d x)))) =
        2 * D a d := by
      have hpt : ∀ x : Fin m,
          ((if x = a then (0 : K) else γ a x 0 (flip0 m x) + γ a x 1 (flip0 m x)) -
           (if x = a then (0 : K) else γ a x 0 (flip1 d x) + γ a x 1 (flip1 d x))) =
          if x = d then 2 * D a d else 0 := by
        intro x
        by_cases hxd : x = d
        · subst x
          simp only [Ne.symm had, ↓reduceIte, flip0, flip1, D]
          linear_combination -hrect had
        · by_cases hxa : x = a
          · subst x; simp [had]
          · simp [hxa, hxd, flip0, flip1]
      simp_rw [hpt]; simp
    have hdouble :
        (∑ p : Fin m, ∑ q : Fin m,
          ((if p = a ∨ q = a then (0 : K) else γ p q (flip0 m p) (flip0 m q)) -
           (if p = a ∨ q = a then (0 : K) else γ p q (flip1 d p) (flip1 d q)))) =
        2 * (∑ p : Fin m, if p = a ∨ p = d then 0 else D p d) := by
      have hpt : ∀ p q : Fin m,
          ((if p = a ∨ q = a then (0 : K) else γ p q (flip0 m p) (flip0 m q)) -
           (if p = a ∨ q = a then (0 : K) else γ p q (flip1 d p) (flip1 d q))) =
          (if p = d ∧ q ≠ a ∧ q ≠ d then D q d else 0) +
          (if q = d ∧ p ≠ a ∧ p ≠ d then D p d else 0) := by
        intro p q
        by_cases hpa : p = a
        · subst p; simp [had]
        · by_cases hqa : q = a
          · subst q; simp [had]
          · by_cases hpd : p = d
            · subst p
              by_cases hqd : q = d
              · subst q; simp [hγ_diag]
              · simp [hpa, hqa, hqd, flip0, flip1, D]
                rw [hγ_symm d q 0 0, hγ_symm d q 1 0]
            · by_cases hqd : q = d
              · subst q
                simp [hpa, hqa, hpd, flip0, flip1, D]
              · simp [hpa, hqa, hpd, hqd, flip0, flip1]
      simp_rw [hpt, Finset.sum_add_distrib]
      have hs1 : (∑ p : Fin m, ∑ q : Fin m, if p = d ∧ q ≠ a ∧ q ≠ d then D q d else 0) =
          ∑ q : Fin m, if q = a ∨ q = d then 0 else D q d := by
        have hin : ∀ p : Fin m,
            (∑ q : Fin m, if p = d ∧ q ≠ a ∧ q ≠ d then D q d else 0) =
            if p = d then (∑ q : Fin m, if q = a ∨ q = d then 0 else D q d) else 0 := fun p => by
          by_cases hp : p = d
          · subst p; simp only [↓reduceIte, true_and]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hqa : q = a <;> by_cases hqd : q = d <;> simp [hqa, hqd]
          · simp [hp]
        simp_rw [hin]; simp
      have hs2 : (∑ p : Fin m, ∑ q : Fin m, if q = d ∧ p ≠ a ∧ p ≠ d then D p d else 0) =
          ∑ p : Fin m, if p = a ∨ p = d then 0 else D p d := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hpa : p = a
        · simp [hpa]
        · by_cases hpd : p = d
          · simp [hpd]
          · simp [hpa, hpd]
      rw [hs1, hs2]; ring
    rw [hsingle, hdouble] at hdiff
    have hhalf2 : (1 / 2 : K) * (2 * (∑ p : Fin m, if p = a ∨ p = d then 0 else D p d)) =
        ∑ p : Fin m, if p = a ∨ p = d then 0 else D p d := by field_simp [h2K]
    rw [hhalf2] at hdiff
    have hsplit : (∑ p : Fin m, if p = a ∨ p = d then 0 else D p d) =
        (∑ p : Fin m, D p d) - D a d := by
      have hpt : ∀ p : Fin m,
          (if p = a ∨ p = d then (0 : K) else D p d) =
          D p d - (if p = a then D p d else 0) := fun p => by
        by_cases hpa : p = a
        · subst hpa; simp
        · by_cases hpd : p = d
          · subst hpd; simp [hD_diag]
          · simp [hpa, hpd]
      simp_rw [hpt, Finset.sum_sub_distrib]; simp
    rw [hsplit] at hdiff
    linear_combination hdiff
  -- Step 3: Summing (D a d + S d) over all a : Fin m gives m * S d = 0, hence S d = 0 and D a d = 0
  have hD_zero : ∀ a d : Fin m, D a d = 0 := by
    intro a d
    set S : K := ∑ p : Fin m, D p d
    have hsum1 : (∑ x : Fin m, (D x d + S)) = S := by
      have hpt : ∀ x : Fin m, D x d + S = if x = d then S else 0 := fun x => by
        by_cases hxd : x = d
        · subst hxd; simp [hD_diag]
        · have h0 : D x d + S = 0 := hD_eq hxd
          simp [hxd, h0]
      simp_rw [hpt]; simp
    have hsum2 : (∑ x : Fin m, (D x d + S)) = S + (m : K) * S := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmS : (m : K) * S = 0 := by linear_combination hsum1 - hsum2
    have hS0 : S = 0 := (mul_eq_zero.mp hmS).resolve_left hmK
    by_cases had : a = d
    · subst had; exact hD_diag a
    · have := hD_eq had; dsimp only [S] at hS0; linear_combination this - hS0
  -- Step 4: Every γ a d s1 s2 equals c a d := γ a d 0 0
  let c : Fin m → Fin m → K := fun a d => γ a d 0 0
  have hc_diag : ∀ a, c a a = 0 := fun a => hγ_diag a 0 0
  have hc_symm : ∀ a d, c a d = c d a := fun a d => hγ_symm a d 0 0
  have hγ_const : ∀ a d s1 s2, γ a d s1 s2 = c a d := by
    intro a d s1 s2
    by_cases had : a = d
    · subst had; simp [c, hγ_diag]
    · have h01 : γ a d 0 1 = γ a d 0 0 := (sub_eq_zero.mp (hD_zero a d)).symm
      have h10 : γ a d 1 0 = γ a d 0 0 := by
        rw [hγ_symm a d 1 0, hγ_symm a d 0 0]
        exact (sub_eq_zero.mp (hD_zero d a)).symm
      have h11 : γ a d 1 1 = γ a d 0 0 := by linear_combination hrect had + h10 + h01
      fin_cases s1 <;> fin_cases s2
      · rfl
      · exact h01
      · exact h10
      · exact h11
  -- Step 5: Every α i a s equals alpha i a := α i a 0
  let alpha : ι → Fin m → K := fun i a => α i a 0
  have hα_const : ∀ i a s, α i a s = alpha i a := by
    intro i a s
    fin_cases s
    · rfl
    · change α i a 1 = α i a 0
      have e0 := h1 i (flip0 m)
      have e1 := h1 i (flip1 a)
      simp only [hγ_const] at e0 e1
      have hsub : (∑ x : Fin m, (α i x (flip0 m x) - α i x (flip1 a x))) = 0 := by
        rw [Finset.sum_sub_distrib]; linear_combination e0 - e1
      have hpt : ∀ x : Fin m, α i x (flip0 m x) - α i x (flip1 a x) =
          if x = a then α i a 0 - α i a 1 else 0 := fun x => by
        by_cases hxa : x = a
        · subst hxa; simp [flip0, flip1]
        · simp [flip0, flip1, hxa]
      simp_rw [hpt] at hsub
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsub
      linear_combination -hsub
  -- Step 6 & 7: Substitute γ = c and α = alpha into h1 i flip0 and h2 a flip0
  refine ⟨c, alpha, hc_diag, hc_symm, hγ_const, hα_const, ?_, ?_⟩
  · intro i
    have e0 := h1 i (flip0 m)
    simpa [hγ_const, hα_const, flip0] using e0
  · intro a
    have e0 := h2 a (flip0 m)
    simp only [hγ_const] at e0
    have hsum1 : (∑ d : Fin m, if d = a then (0 : K) else c a d + c a d) =
        2 * ∑ d : Fin m, c a d := by
      have hpt : ∀ d : Fin m, (if d = a then (0 : K) else c a d + c a d) = 2 * c a d := fun d => by
        by_cases hd : d = a
        · subst hd; simp [hc_diag]
        · simp [hd]; ring
      simp_rw [hpt, ← Finset.mul_sum]
    have hsum2 : (∑ p : Fin m, ∑ q : Fin m, if p = a ∨ q = a then (0 : K) else c p q) =
        (∑ p : Fin m, ∑ q : Fin m, c p q) - 2 * ∑ d : Fin m, c a d := by
      have hpt : ∀ p q : Fin m,
          (if p = a ∨ q = a then (0 : K) else c p q) =
          c p q - (if p = a then c p q else 0) - (if q = a then c p q else 0) := fun p q => by
        by_cases hp : p = a
        · subst p
          by_cases hq : q = a
          · subst q; simp [hc_diag]
          · simp [hq]
        · by_cases hq : q = a <;> simp [hp, hq]
      simp_rw [hpt, Finset.sum_sub_distrib]
      have ha1 : (∑ p : Fin m, ∑ q : Fin m, if p = a then c p q else 0) = ∑ q : Fin m, c a q := by
        have hin : ∀ p : Fin m, (∑ q : Fin m, if p = a then c p q else 0) =
            if p = a then ∑ q : Fin m, c a q else 0 := fun p => by
          by_cases hp : p = a <;> simp [hp]
        simp_rw [hin]; simp
      have ha2 : (∑ p : Fin m, ∑ q : Fin m, if q = a then c p q else 0) = ∑ p : Fin m, c a p := by
        have hin : ∀ p : Fin m, (∑ q : Fin m, if q = a then c p q else 0) = c a p := fun p => by
          simp [hc_symm p a]
        simp_rw [hin]
      rw [ha1, ha2]; ring
    rw [hsum1, hsum2] at e0
    have hhalf2 : (1 / 2 : K) * ((∑ p : Fin m, ∑ q : Fin m, c p q) - 2 * ∑ d : Fin m, c a d) =
        (1 / 2 : K) * (∑ p : Fin m, ∑ q : Fin m, c p q) - ∑ d : Fin m, c a d := by
      field_simp [h2K]
    rw [hhalf2] at e0
    linear_combination e0

/-- **Theorem 1B (Unnormalized Flat-Coordinate Form of All-Rank Non-Hyperplane Collapse):**
    Direct wrapper turning flat equations on `(XPU, XUZ, XU)` with nonzero weights `(wp, wW)`
    into the exact universal parameterization over any field `K` (`2 ≠ 0, m ≠ 0`). -/
theorem spine_nonH_unique_param {K : Type*} [Field K] {m : ℕ}
    (h2K : (2 : K) ≠ 0) (hmK : (m : K) ≠ 0) {ι : Type*} (hι : Nonempty ι)
    {wp : ι → K} {wW : Fin m → Fin 2 → K}
    (hwp : ∀ i, wp i ≠ 0) (hwW : ∀ a s, wW a s ≠ 0)
    {XPU : ι → Fin m → Fin 2 → K}
    {XUZ : Fin m → Fin m → Fin 2 → Fin 2 → K}
    {XU : Fin m → K}
    (hXUZ_diag : ∀ a s1 s2, XUZ a a s1 s2 = 0)
    (hXUZ_symm : ∀ a d s1 s2, XUZ a d s1 s2 = XUZ d a s2 s1)
    (hPUZ : ∀ (i : ι) (b : Fin m → Fin 2),
      (∑ a : Fin m, XPU i a (b a) / (wp i * wW a (b a))) +
        (1 / 2 : K) * (∑ p : Fin m, ∑ q : Fin m, XUZ p q (b p) (b q) / (wW p (b p) * wW q (b q))) = 0)
    (hUUZ : ∀ (a : Fin m) (b : Fin m → Fin 2),
      XU a / (wW a 0 * wW a 1) +
        (∑ d : Fin m, if d = a then 0 else
          XUZ a d 0 (b d) / (wW a 0 * wW d (b d)) + XUZ a d 1 (b d) / (wW a 1 * wW d (b d))) +
        (1 / 2 : K) * (∑ p : Fin m, ∑ q : Fin m, if p = a ∨ q = a then 0 else
          XUZ p q (b p) (b q) / (wW p (b p) * wW q (b q))) = 0) :
    ∃ (c : Fin m → Fin m → K) (alpha : ι → Fin m → K),
      (∀ a, c a a = 0) ∧
      (∀ a d, c a d = c d a) ∧
      (∀ a d s1 s2, XUZ a d s1 s2 = c a d * wW a s1 * wW d s2) ∧
      (∀ i a s, XPU i a s = alpha i a * wp i * wW a s) ∧
      (∀ i, (∑ a : Fin m, alpha i a) + (1 / 2 : K) * (∑ p : Fin m, ∑ q : Fin m, c p q) = 0) ∧
      (∀ a, XU a = -((1 / 2 : K) * (∑ p : Fin m, ∑ q : Fin m, c p q) + ∑ d : Fin m, c a d) *
          wW a 0 * wW a 1) := by
  have hnorm := spine_nonH_unique_param_norm h2K hmK hι
    (α := fun i a s => XPU i a s / (wp i * wW a s))
    (γ := fun a d s1 s2 => XUZ a d s1 s2 / (wW a s1 * wW d s2))
    (uN := fun a => XU a / (wW a 0 * wW a 1))
    (fun a s1 s2 => by simp [hXUZ_diag])
    (fun a d s1 s2 => by rw [hXUZ_symm a d s1 s2, mul_comm (wW a s1)])
    hPUZ hUUZ
  rcases hnorm with ⟨c, alpha, hcd, hcs, hγ, hα, hsum, huN⟩
  refine ⟨c, alpha, hcd, hcs, ?_, ?_, hsum, ?_⟩
  · intro a d s1 s2
    have h := hγ a d s1 s2
    rw [div_eq_iff (mul_ne_zero (hwW a s1) (hwW d s2))] at h
    linear_combination h
  · intro i a s
    have h := hα i a s
    rw [div_eq_iff (mul_ne_zero (hwp i) (hwW a s))] at h
    linear_combination h
  · intro a
    have h := huN a
    rw [div_eq_iff (mul_ne_zero (hwW a 0) (hwW a 1))] at h
    linear_combination h

end AllRankNonHyperplaneCollapse

/-! ============================================================================
    SECTION 2 — PLANAR BILINEAR INFRASTRUCTURE & ALL-RANK HYPERPLANE COLLAPSE
    ============================================================================ -/

section PlanarBilinAndHyperplaneCollapse

/-- Spine index subset `P = {p₁..p_k} ⊆ Fin (k + m)` complementary to the `m` wing
    intersection lines `iW : Fin m → Fin n`. -/
def PsetM {n m : ℕ} (iW : Fin m → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => ∀ a : Fin m, i ≠ iW a

/-- Single-wing planar basis vector `W_a · e_{iW a} ∈ ℝ^n`. -/
def wingVec {n m : ℕ} (iW : Fin m → Fin n) (W_wing : Fin m → ℝ) (a : Fin m) : Fin n → ℝ :=
  fun i => if i = iW a then W_wing a else 0

/-- Spine-supported weight vector `w_p · 1_P ∈ ℝ^n`. -/
def wpExt {n m : ℕ} (iW : Fin m → Fin n) (wp : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i ∈ PsetM iW then wp i else 0

/-- Sum of all `m` wing vectors `E = ∑_a W_a · e_{iW a} ∈ ℝ^n`. -/
def Evec {n m : ℕ} (iW : Fin m → Fin n) (W_wing : Fin m → ℝ) : Fin n → ℝ :=
  fun i => ∑ a : Fin m, wingVec iW W_wing a i

/-- Extended strictly-positive planar weight vector `W_ext = w_p · 1_P + (1/2) E ∈ ℝ^n`. -/
noncomputable def WextM {n m : ℕ} (iW : Fin m → Fin n) (wp : Fin n → ℝ) (W_wing : Fin m → ℝ) : Fin n → ℝ :=
  fun i => wpExt iW wp i + (1 / 2) * Evec iW W_wing i

/-- Spine-supported coordinate vector `y_a = w_p · α_{·, a} · 1_P ∈ ℝ^n` for wing `a`. -/
def yVec {n m : ℕ} (iW : Fin m → Fin n) (wp : Fin n → ℝ) (alpha : Fin n → Fin m → ℝ)
    (a : Fin m) : Fin n → ℝ :=
  fun i => if i ∈ PsetM iW then wp i * alpha i a else 0

/-- Degree sum `C_a = ∑_b c_{ab}` for wing `a`. -/
def Cdeg {m : ℕ} (c : Fin m → Fin m → ℝ) (a : Fin m) : ℝ := ∑ b : Fin m, c a b

/-- Total cross-wing sum `C_tot = (1/2) ∑_a C_a = ∑_{a < b} c_{ab}`. -/
noncomputable def Ctot {m : ℕ} (c : Fin m → Fin m → ℝ) : ℝ := (1 / 2) * ∑ a : Fin m, Cdeg c a

/-- Wing-internal coordinate `uN_a = -(C_tot + C_a)`. -/
noncomputable def uNval {m : ℕ} (c : Fin m → Fin m → ℝ) (a : Fin m) : ℝ := -(Ctot c + Cdeg c a)

/-- The `m` zero-sum shifted extended planar vectors `U_a ∈ ℝ^n` (`∑_a U_a = 0`):
    `U_a = y_a + (1/2) C_a W_ext + (1/2) uN_a e_a + (1/2) ∑_b c_{ab} e_b`. -/
noncomputable def Uvec {n m : ℕ} (iW : Fin m → Fin n) (wp : Fin n → ℝ) (W_wing : Fin m → ℝ)
    (c : Fin m → Fin m → ℝ) (alpha : Fin n → Fin m → ℝ) (a : Fin m) : Fin n → ℝ :=
  fun i =>
    yVec iW wp alpha a i +
    (1 / 2) * Cdeg c a * WextM iW wp W_wing i +
    (1 / 2) * uNval c a * wingVec iW W_wing a i +
    (1 / 2) * ∑ b : Fin m, c a b * wingVec iW W_wing b i

/-- Normalized hyperplane functional `spineHNorm a = H_a / ((m - 1)! ∏_{b ≠ a} A_b)`
    for the rank-`(m + 1)` hyperplane `H_a` omitting wing `a`. -/
noncomputable def spineHNorm {n m : ℕ} (θ : Fin n → ℝ) (iW : Fin m → Fin n)
    (wp : Fin n → ℝ) (W_wing : Fin m → ℝ)
    (XP : ℝ) (c : Fin m → Fin m → ℝ) (alpha : Fin n → Fin m → ℝ) (a : Fin m) : ℝ :=
  let W := WextM iW wp W_wing
  let eb := wingVec iW W_wing
  let y := yVec iW wp alpha
  let Wa : Fin n → ℝ := fun i => W i - (1 / 2) * eb a i
  XP +
  (∑ b : Fin m, if b = a then 0 else
    bilinForm (S_mat θ) (y b) (fun i => Wa i + (1 / 2) * eb b i)) +
  (∑ b : Fin m, if b = a then 0 else
    (1 / 2) * uNval c b * bilinForm (S_mat θ) (eb b) Wa) +
  (1 / 4) * ∑ b : Fin m, ∑ d : Fin m,
    if b = a ∨ d = a then 0 else
      c b d * bilinForm (S_mat θ)
        (fun i => Wa i + (1 / 2) * eb b i + (1 / 2) * eb d i)
        (fun i => Wa i + (1 / 2) * eb b i + (1 / 2) * eb d i)

/-- The universal wing-independent constant `spineConst0 = spineHNorm a + U_aᵀ S W_ext`. -/
noncomputable def spineConst0 {n m : ℕ} (θ : Fin n → ℝ) (iW : Fin m → Fin n)
    (wp : Fin n → ℝ) (W_wing : Fin m → ℝ)
    (XP : ℝ) (c : Fin m → Fin m → ℝ) (alpha : Fin n → Fin m → ℝ) : ℝ :=
  XP - (1 / 2) * Ctot c * bilinForm (S_mat θ) (WextM iW wp W_wing) (WextM iW wp W_wing) +
  (1 / 2) * (∑ b : Fin m, bilinForm (S_mat θ) (yVec iW wp alpha b) (wingVec iW W_wing b)) +
  (1 / 8) * (∑ b : Fin m, ∑ d : Fin m, c b d *
    bilinForm (S_mat θ) (wingVec iW W_wing b) (wingVec iW W_wing d))

/-! ### Elementary Bilinearity & Sum Helper Lemmas -/

private noncomputable abbrev Bmat {n : ℕ} (θ : Fin n → ℝ) (u v : Fin n → ℝ) : ℝ :=
  bilinForm (S_mat θ) u v

private lemma S_symm39 {n : ℕ} (θ : Fin n → ℝ) (i j : Fin n) :
    S_mat θ i j = S_mat θ j i := by
  simp only [S_mat, Matrix.of_apply]
  rw [← neg_sub (θ j) (θ i), Real.sin_neg, abs_neg]

private lemma S_diag39 {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) :
    S_mat θ i i = 0 := by
  simp [S_mat]

private lemma B_symm {n : ℕ} (θ : Fin n → ℝ) (u v : Fin n → ℝ) :
    Bmat θ u v = Bmat θ v u := by
  unfold Bmat bilinForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [S_symm39 θ i j]; ring

private lemma B_add_left {n : ℕ} (θ : Fin n → ℝ) (u v w : Fin n → ℝ) :
    Bmat θ (fun i => u i + v i) w = Bmat θ u w + Bmat θ v w := by
  unfold Bmat bilinForm
  have h : ∀ i j : Fin n, (u i + v i) * S_mat θ i j * w j =
      u i * S_mat θ i j * w j + v i * S_mat θ i j * w j := fun i j => by ring
  simp_rw [h, Finset.sum_add_distrib]

private lemma B_add_right {n : ℕ} (θ : Fin n → ℝ) (u v w : Fin n → ℝ) :
    Bmat θ u (fun i => v i + w i) = Bmat θ u v + Bmat θ u w := by
  rw [B_symm, B_add_left, B_symm θ v u, B_symm θ w u]

private lemma B_sub_right {n : ℕ} (θ : Fin n → ℝ) (u v w : Fin n → ℝ) :
    Bmat θ u (fun i => v i - w i) = Bmat θ u v - Bmat θ u w := by
  unfold Bmat bilinForm
  have h : ∀ i j : Fin n, u i * S_mat θ i j * (v j - w j) =
      u i * S_mat θ i j * v j - u i * S_mat θ i j * w j := fun i j => by ring
  simp_rw [h, Finset.sum_sub_distrib]

private lemma B_sub_left {n : ℕ} (θ : Fin n → ℝ) (u v w : Fin n → ℝ) :
    Bmat θ (fun i => u i - v i) w = Bmat θ u w - Bmat θ v w := by
  rw [B_symm, B_sub_right, B_symm θ u w, B_symm θ v w]

private lemma B_smul_left {n : ℕ} (θ : Fin n → ℝ) (k : ℝ) (u v : Fin n → ℝ) :
    Bmat θ (fun i => k * u i) v = k * Bmat θ u v := by
  unfold Bmat bilinForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma B_smul_right {n : ℕ} (θ : Fin n → ℝ) (k : ℝ) (u v : Fin n → ℝ) :
    Bmat θ u (fun i => k * v i) = k * Bmat θ u v := by
  rw [B_symm, B_smul_left, B_symm]

private lemma B_sum_left {n m : ℕ} (θ : Fin n → ℝ) (f : Fin m → Fin n → ℝ) (v : Fin n → ℝ) :
    Bmat θ (fun i => ∑ a : Fin m, f a i) v = ∑ a : Fin m, Bmat θ (f a) v := by
  unfold Bmat bilinForm
  have h1 : ∀ i j : Fin n, (∑ a : Fin m, f a i) * S_mat θ i j * v j =
      ∑ a : Fin m, f a i * S_mat θ i j * v j := fun i j => by
    rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [h1]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma B_sum_right {n m : ℕ} (θ : Fin n → ℝ) (u : Fin n → ℝ) (f : Fin m → Fin n → ℝ) :
    Bmat θ u (fun i => ∑ a : Fin m, f a i) = ∑ a : Fin m, Bmat θ u (f a) := by
  rw [B_symm, B_sum_left]
  refine Finset.sum_congr rfl fun a _ => B_symm θ (f a) u

private lemma B_wingVec_self {n m : ℕ} (θ : Fin n → ℝ) (iW : Fin m → Fin n)
    (W_wing : Fin m → ℝ) (a : Fin m) :
    Bmat θ (wingVec iW W_wing a) (wingVec iW W_wing a) = 0 := by
  unfold Bmat bilinForm wingVec
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : i = iW a
  · subst hi
    by_cases hj : j = iW a
    · subst hj; simp [S_diag39]
    · simp [hj]
  · simp [hi]

private lemma sum_ite_ne_zero {m : ℕ} (a : Fin m) (f : Fin m → ℝ) :
    (∑ b : Fin m, if b = a then 0 else f b) = (∑ b : Fin m, f b) - f a := by
  have h : ∀ b : Fin m, (if b = a then (0 : ℝ) else f b) = f b - (if b = a then f b else 0) :=
    fun b => by by_cases hb : b = a <;> simp [hb]
  simp_rw [h, Finset.sum_sub_distrib]
  simp

private lemma WextM_pos {n m : ℕ} {iW : Fin m → Fin n} (hiW : Function.Injective iW)
    {wp : Fin n → ℝ} {W_wing : Fin m → ℝ}
    (hwp : ∀ i, 0 < wp i) (hW_wing : ∀ a, 0 < W_wing a) (i : Fin n) :
    0 < WextM iW wp W_wing i := by
  unfold WextM wpExt Evec wingVec
  by_cases hi : i ∈ PsetM iW
  · have hE0 : (∑ a : Fin m, if i = iW a then W_wing a else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      simp only [PsetM, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi a]
    rw [hE0]; simp [hi, hwp i]
  · have hex : ∃ a0 : Fin m, i = iW a0 := by
      simp only [PsetM, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hi
      exact hi
    rcases hex with ⟨a0, rfl⟩
    have hE : (∑ a : Fin m, if iW a0 = iW a then W_wing a else 0) = W_wing a0 := by
      have hpt : ∀ a : Fin m, (if iW a0 = iW a then W_wing a else 0) =
          if a = a0 then W_wing a else 0 := fun a => by
        by_cases ha : a = a0
        · subst ha; simp
        · have hne : iW a0 ≠ iW a := fun heq => ha (hiW heq).symm
          simp [ha, hne]
      simp_rw [hpt]; simp
    simp only [hi, ↓reduceIte, zero_add, hE]
    have := hW_wing a0; positivity

private lemma sum_yVec_eq {n m : ℕ} (iW : Fin m → Fin n) (wp : Fin n → ℝ)
    (c : Fin m → Fin m → ℝ) (alpha : Fin n → Fin m → ℝ)
    (hsum : ∀ i ∈ PsetM iW, (∑ a : Fin m, alpha i a) + Ctot c = 0) (i : Fin n) :
    (∑ a : Fin m, yVec iW wp alpha a i) = -(Ctot c) * wpExt iW wp i := by
  unfold yVec wpExt
  by_cases hi : i ∈ PsetM iW
  · simp only [hi, ↓reduceIte, ← Finset.mul_sum]
    have h0 := hsum i hi
    have h1 : (∑ a : Fin m, alpha i a) = -Ctot c := by linarith
    rw [h1]; ring
  · simp [hi]

private lemma sum_Cdeg_eq {m : ℕ} (c : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, Cdeg c a) = 2 * Ctot c := by
  unfold Ctot; ring

private lemma sum_c_double {m : ℕ} (c : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, c a b) = 2 * Ctot c := by
  have : (∑ a : Fin m, ∑ b : Fin m, c a b) = ∑ a : Fin m, Cdeg c a := rfl
  rw [this, sum_Cdeg_eq]

private lemma sum_Uvec_zero {n m : ℕ} (iW : Fin m → Fin n) (wp : Fin n → ℝ) (W_wing : Fin m → ℝ)
    (c : Fin m → Fin m → ℝ) (hc_symm : ∀ a b, c a b = c b a)
    (alpha : Fin n → Fin m → ℝ)
    (hsum : ∀ i ∈ PsetM iW, (∑ a : Fin m, alpha i a) + Ctot c = 0) (i : Fin n) :
    (∑ a : Fin m, Uvec iW wp W_wing c alpha a i) = 0 := by
  unfold Uvec uNval
  simp only [Finset.sum_add_distrib]
  rw [sum_yVec_eq iW wp c alpha hsum i]
  have h1 : (∑ a : Fin m, (1 / 2) * Cdeg c a * WextM iW wp W_wing i) =
      Ctot c * WextM iW wp W_wing i := by
    have : (∑ a : Fin m, (1 / 2) * Cdeg c a * WextM iW wp W_wing i) =
        (1 / 2) * (∑ a : Fin m, Cdeg c a) * WextM iW wp W_wing i := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [this, sum_Cdeg_eq]; ring
  have h2 : (∑ a : Fin m, (1 / 2) * -(Ctot c + Cdeg c a) * wingVec iW W_wing a i) =
      -(1 / 2) * Ctot c * Evec iW W_wing i -
      (1 / 2) * ∑ a : Fin m, Cdeg c a * wingVec iW W_wing a i := by
    have hpt : ∀ a : Fin m, (1 / 2) * -(Ctot c + Cdeg c a) * wingVec iW W_wing a i =
        (-(1 / 2) * Ctot c) * wingVec iW W_wing a i -
        (1 / 2) * (Cdeg c a * wingVec iW W_wing a i) := fun a => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have h3 : (∑ a : Fin m, (1 / 2) * ∑ b : Fin m, c a b * wingVec iW W_wing b i) =
      (1 / 2) * ∑ b : Fin m, Cdeg c b * wingVec iW W_wing b i := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold Cdeg
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by rw [hc_symm a b]
  rw [h1, h2, h3]
  unfold WextM
  ring

/-- **Theorem 2A (Exact All-Rank Hyperplane Collapse, ∀ m ≥ 2):**
    For EVERY wing `a : Fin m`, `spineHNorm a + U_aᵀ S W_ext = spineConst0` (independent of `a`)! -/
theorem spine_hyperplane_shift_const {n m : ℕ} (θ : Fin n → ℝ) (iW : Fin m → Fin n)
    (wp : Fin n → ℝ) (W_wing : Fin m → ℝ)
    (XP : ℝ) (c : Fin m → Fin m → ℝ)
    (hc_symm : ∀ a b, c a b = c b a) (hc_diag : ∀ a, c a a = 0)
    (alpha : Fin n → Fin m → ℝ)
    (hsum : ∀ i ∈ PsetM iW, (∑ a : Fin m, alpha i a) + Ctot c = 0)
    (a : Fin m) :
    spineHNorm θ iW wp W_wing XP c alpha a +
      bilinForm (S_mat θ) (Uvec iW wp W_wing c alpha a) (WextM iW wp W_wing) =
    spineConst0 θ iW wp W_wing XP c alpha := by
  set W := WextM iW wp W_wing
  set eb := wingVec iW W_wing
  set y := yVec iW wp alpha
  set E := Evec iW W_wing
  have hB_self : ∀ x : Fin m, Bmat θ (eb x) (eb x) = 0 := fun x => B_wingVec_self θ iW W_wing x
  have hW_split : ∀ i, wpExt iW wp i = W i - (1 / 2) * E i := fun i => by
    dsimp only [W, E, WextM]; ring
  have hB_wp : ∀ v, Bmat θ (wpExt iW wp) v = Bmat θ W v - (1 / 2) * Bmat θ E v := fun v => by
    have : wpExt iW wp = fun i => W i - (1 / 2) * E i := funext hW_split
    rw [this, B_sub_left, B_smul_left]
  have hB_E : ∀ v, Bmat θ E v = ∑ b : Fin m, Bmat θ (eb b) v := fun v => B_sum_left θ eb v
  have hB_sum_y : ∀ v, (∑ b : Fin m, Bmat θ (y b) v) = -(Ctot c) * Bmat θ (wpExt iW wp) v := fun v => by
    rw [← B_sum_left]
    have hfun : (fun i => ∑ b : Fin m, y b i) = fun i => -(Ctot c) * wpExt iW wp i :=
      funext (sum_yVec_eq iW wp c alpha hsum)
    rw [hfun, B_smul_left]
  -- 1. Expand U_a^T S W
  have hBUW : Bmat θ (Uvec iW wp W_wing c alpha a) W =
      Bmat θ (y a) W + (1 / 2) * Cdeg c a * Bmat θ W W + (1 / 2) * uNval c a * Bmat θ (eb a) W +
      (1 / 2) * ∑ b : Fin m, c a b * Bmat θ (eb b) W := by
    unfold Uvec
    simp only [B_add_left, B_smul_left, B_sum_left]
    rfl
  -- 2. Expand the y-sum in spineHNorm a
  have hHy : (∑ b : Fin m, if b = a then 0 else
      Bmat θ (y b) (fun i => (W i - (1 / 2) * eb a i) + (1 / 2) * eb b i)) =
      -(Ctot c) * (Bmat θ W W - (1 / 2) * Bmat θ E W) + (1 / 2) * (∑ b : Fin m, Bmat θ (y b) (eb b)) -
      Bmat θ (y a) W + (1 / 2) * Ctot c * (Bmat θ W (eb a) - (1 / 2) * Bmat θ E (eb a)) := by
    have hpt : ∀ b : Fin m,
        Bmat θ (y b) (fun i => (W i - (1 / 2) * eb a i) + (1 / 2) * eb b i) =
        Bmat θ (y b) W - (1 / 2) * Bmat θ (y b) (eb a) + (1 / 2) * Bmat θ (y b) (eb b) := fun b => by
      rw [B_add_right, B_sub_right, B_smul_right, B_smul_right]
    rw [sum_ite_ne_zero a]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hB_sum_y W, hB_sum_y (eb a), hB_wp W, hB_wp (eb a)]
    ring
  -- 3. Expand the uN-sum in spineHNorm a
  have hHu : (∑ b : Fin m, if b = a then 0 else
      (1 / 2) * uNval c b * Bmat θ (eb b) (fun i => W i - (1 / 2) * eb a i)) =
      (1 / 2) * (∑ b : Fin m, uNval c b * Bmat θ (eb b) W) - (1 / 2) * uNval c a * Bmat θ (eb a) W -
      (1 / 4) * (∑ b : Fin m, uNval c b * Bmat θ (eb b) (eb a)) := by
    rw [sum_ite_ne_zero a]
    have hpt : ∀ b : Fin m, (1 / 2) * uNval c b * Bmat θ (eb b) (fun i => W i - (1 / 2) * eb a i) =
        (1 / 2) * (uNval c b * Bmat θ (eb b) W) - (1 / 4) * (uNval c b * Bmat θ (eb b) (eb a)) := fun b => by
      rw [B_sub_right, B_smul_right]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [B_wingVec_self θ iW W_wing a]
    ring
  -- 4. Expand the c-double-sum in spineHNorm a
  have hHc : (1 / 4) * (∑ b : Fin m, ∑ d : Fin m, if b = a ∨ d = a then 0 else
      c b d * Bmat θ (fun i => (W i - (1 / 2) * eb a i) + (1 / 2) * eb b i + (1 / 2) * eb d i)
                     (fun i => (W i - (1 / 2) * eb a i) + (1 / 2) * eb b i + (1 / 2) * eb d i)) =
      (1 / 2) * (Ctot c - Cdeg c a) * (Bmat θ W W - Bmat θ (eb a) W) +
      (1 / 2) * (∑ b : Fin m, Cdeg c b * Bmat θ (eb b) W) - (1 / 2) * Cdeg c a * Bmat θ (eb a) W -
      (1 / 2) * (∑ b : Fin m, c a b * Bmat θ (eb b) W) -
      (1 / 4) * (∑ b : Fin m, Cdeg c b * Bmat θ (eb b) (eb a)) +
      (1 / 8) * (∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (eb b) (eb d)) := by
    have hquad_bd : ∀ b d : Fin m,
        Bmat θ (fun i => (W i - (1 / 2) * eb a i) + (1 / 2) * eb b i + (1 / 2) * eb d i)
               (fun i => (W i - (1 / 2) * eb a i) + (1 / 2) * eb b i + (1 / 2) * eb d i) =
        (Bmat θ W W - Bmat θ (eb a) W) + (Bmat θ (eb b) W + Bmat θ (eb d) W) -
        (1 / 2) * (Bmat θ (eb b) (eb a) + Bmat θ (eb d) (eb a)) + (1 / 2) * Bmat θ (eb b) (eb d) := fun b d => by
      simp only [B_add_left, B_add_right, B_sub_left, B_sub_right, B_smul_left, B_smul_right,
        hB_self]
      rw [B_symm θ W (eb a), B_symm θ W (eb b), B_symm θ W (eb d),
          B_symm θ (eb a) (eb b), B_symm θ (eb a) (eb d), B_symm θ (eb d) (eb b)]
      ring
    have hsplit_c : ∀ f : Fin m → Fin m → ℝ, (∀ b d, f b d = f d b) →
        (∑ b : Fin m, ∑ d : Fin m, if b = a ∨ d = a then (0 : ℝ) else c b d * f b d) =
        (∑ b : Fin m, ∑ d : Fin m, c b d * f b d) - 2 * ∑ b : Fin m, c a b * f a b := by
      intro f hfs
      have hpt : ∀ b d : Fin m,
          (if b = a ∨ d = a then (0 : ℝ) else c b d * f b d) =
          c b d * f b d - (if b = a then c b d * f b d else 0) -
          (if d = a then c b d * f b d else 0) := fun b d => by
        by_cases hb : b = a
        · subst b
          by_cases hd : d = a
          · subst d; simp [hc_diag]
          · simp [hd]
        · by_cases hd : d = a <;> simp [hb, hd]
      simp_rw [hpt, Finset.sum_sub_distrib]
      have hs1 : (∑ b : Fin m, ∑ d : Fin m, if b = a then c b d * f b d else 0) =
          ∑ d : Fin m, c a d * f a d := by
        have hin : ∀ b : Fin m, (∑ d : Fin m, if b = a then c b d * f b d else 0) =
            if b = a then ∑ d : Fin m, c a d * f a d else 0 := fun b => by
          by_cases hb : b = a <;> simp [hb]
        simp_rw [hin]; simp
      have hs2 : (∑ b : Fin m, ∑ d : Fin m, if d = a then c b d * f b d else 0) =
          ∑ b : Fin m, c a b * f a b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [hc_symm b a, hfs b a]
      rw [hs1, hs2]; ring
    have hpt_all : ∀ b d : Fin m,
        (if b = a ∨ d = a then (0 : ℝ) else
          c b d * Bmat θ (fun i => (W i - (1 / 2) * eb a i) + (1 / 2) * eb b i + (1 / 2) * eb d i)
                         (fun i => (W i - (1 / 2) * eb a i) + (1 / 2) * eb b i + (1 / 2) * eb d i)) =
        (if b = a ∨ d = a then 0 else c b d * (Bmat θ W W - Bmat θ (eb a) W)) +
        (if b = a ∨ d = a then 0 else c b d * (Bmat θ (eb b) W + Bmat θ (eb d) W)) -
        (1 / 2) * (if b = a ∨ d = a then 0 else c b d * (Bmat θ (eb b) (eb a) + Bmat θ (eb d) (eb a))) +
        (1 / 2) * (if b = a ∨ d = a then 0 else c b d * Bmat θ (eb b) (eb d)) := fun b d => by
      by_cases h : b = a ∨ d = a
      · simp [h]
      · simp only [h, ↓reduceIte, hquad_bd b d]; ring
    simp only [hpt_all, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hpart1 := hsplit_c (fun _ _ => Bmat θ W W - Bmat θ (eb a) W) (fun _ _ => rfl)
    have hpart2 := hsplit_c (fun b d => Bmat θ (eb b) W + Bmat θ (eb d) W) (fun b d => by ring)
    have hpart3 := hsplit_c (fun b d => Bmat θ (eb b) (eb a) + Bmat θ (eb d) (eb a)) (fun b d => by ring)
    have hpart4 := hsplit_c (fun b d => Bmat θ (eb b) (eb d)) (fun b d => B_symm θ (eb b) (eb d))
    rw [hpart1, hpart2, hpart3, hpart4]
    have hc1_a : (∑ b : Fin m, ∑ d : Fin m, c b d * (Bmat θ W W - Bmat θ (eb a) W)) =
        2 * Ctot c * (Bmat θ W W - Bmat θ (eb a) W) := by
      simp_rw [← Finset.sum_mul, sum_c_double]
    have hc1_b : (∑ b : Fin m, c a b * (Bmat θ W W - Bmat θ (eb a) W)) =
        Cdeg c a * (Bmat θ W W - Bmat θ (eb a) W) := by rw [← Finset.sum_mul]; rfl
    have hc2_a : (∑ b : Fin m, ∑ d : Fin m, c b d * (Bmat θ (eb b) W + Bmat θ (eb d) W)) =
        2 * ∑ b : Fin m, Cdeg c b * Bmat θ (eb b) W := by
      have hsp : ∀ b d, c b d * (Bmat θ (eb b) W + Bmat θ (eb d) W) =
          c b d * Bmat θ (eb b) W + c b d * Bmat θ (eb d) W := fun b d => by ring
      simp_rw [hsp, Finset.sum_add_distrib]
      have hL : (∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (eb b) W) = ∑ b : Fin m, Cdeg c b * Bmat θ (eb b) W :=
        Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul]; rfl
      have hR : (∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (eb d) W) = ∑ d : Fin m, Cdeg c d * Bmat θ (eb d) W := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold Cdeg; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by rw [hc_symm b d]
      rw [hL, hR]; ring
    have hc2_b : (∑ b : Fin m, c a b * (Bmat θ (eb a) W + Bmat θ (eb b) W)) =
        Cdeg c a * Bmat θ (eb a) W + ∑ b : Fin m, c a b * Bmat θ (eb b) W := by
      have hsp : ∀ b, c a b * (Bmat θ (eb a) W + Bmat θ (eb b) W) =
          c a b * Bmat θ (eb a) W + c a b * Bmat θ (eb b) W := fun b => by ring
      simp_rw [hsp, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
    have hc3_a : (∑ b : Fin m, ∑ d : Fin m, c b d * (Bmat θ (eb b) (eb a) + Bmat θ (eb d) (eb a))) =
        2 * ∑ b : Fin m, Cdeg c b * Bmat θ (eb b) (eb a) := by
      have hsp : ∀ b d, c b d * (Bmat θ (eb b) (eb a) + Bmat θ (eb d) (eb a)) =
          c b d * Bmat θ (eb b) (eb a) + c b d * Bmat θ (eb d) (eb a) := fun b d => by ring
      simp_rw [hsp, Finset.sum_add_distrib]
      have hL : (∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (eb b) (eb a)) =
          ∑ b : Fin m, Cdeg c b * Bmat θ (eb b) (eb a) :=
        Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul]; rfl
      have hR : (∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (eb d) (eb a)) =
          ∑ d : Fin m, Cdeg c d * Bmat θ (eb d) (eb a) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold Cdeg; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by rw [hc_symm b d]
      rw [hL, hR]; ring
    have hc3_b : (∑ b : Fin m, c a b * (Bmat θ (eb a) (eb a) + Bmat θ (eb b) (eb a))) =
        ∑ b : Fin m, c a b * Bmat θ (eb b) (eb a) := by
      simp [hB_self]
    have hc4_b : (∑ b : Fin m, c a b * Bmat θ (eb a) (eb b)) = ∑ b : Fin m, c a b * Bmat θ (eb b) (eb a) :=
      Finset.sum_congr rfl fun b _ => by rw [B_symm θ (eb a) (eb b)]
    rw [hc1_a, hc1_b, hc2_a, hc2_b, hc3_a, hc3_b, hc4_b]
    ring
  -- 5. Combine all pieces: every `a`-dependent term cancels identically!
  have huN_W : (∑ b : Fin m, uNval c b * Bmat θ (eb b) W) =
      -(Ctot c) * Bmat θ E W - ∑ b : Fin m, Cdeg c b * Bmat θ (eb b) W := by
    rw [hB_E W]
    have hpt : ∀ b : Fin m, uNval c b * Bmat θ (eb b) W =
        -(Ctot c * Bmat θ (eb b) W) - Cdeg c b * Bmat θ (eb b) W := fun b => by unfold uNval; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  have huN_ea : (∑ b : Fin m, uNval c b * Bmat θ (eb b) (eb a)) =
      -(Ctot c) * Bmat θ E (eb a) - ∑ b : Fin m, Cdeg c b * Bmat θ (eb b) (eb a) := by
    rw [hB_E (eb a)]
    have hpt : ∀ b : Fin m, uNval c b * Bmat θ (eb b) (eb a) =
        -(Ctot c * Bmat θ (eb b) (eb a)) - Cdeg c b * Bmat θ (eb b) (eb a) := fun b => by unfold uNval; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  have hWea : Bmat θ W (eb a) = Bmat θ (eb a) W := B_symm θ W (eb a)
  unfold spineHNorm spineConst0
  dsimp only
  change XP +
    (∑ b : Fin m, if b = a then 0 else Bmat θ (y b) (fun i => (W i - (1 / 2) * eb a i) + (1 / 2) * eb b i)) +
    (∑ b : Fin m, if b = a then 0 else (1 / 2) * uNval c b * Bmat θ (eb b) (fun i => W i - (1 / 2) * eb a i)) +
    (1 / 4) * (∑ b : Fin m, ∑ d : Fin m, if b = a ∨ d = a then 0 else
      c b d * Bmat θ (fun i => (W i - (1 / 2) * eb a i) + (1 / 2) * eb b i + (1 / 2) * eb d i)
                     (fun i => (W i - (1 / 2) * eb a i) + (1 / 2) * eb b i + (1 / 2) * eb d i)) +
    Bmat θ (Uvec iW wp W_wing c alpha a) W =
    XP - (1 / 2) * Ctot c * Bmat θ W W + (1 / 2) * (∑ b : Fin m, Bmat θ (y b) (eb b)) +
    (1 / 8) * (∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (eb b) (eb d))
  rw [hHy, hHu, hHc, hBUW, huN_W, huN_ea, hWea]
  ring

/-- **Theorem 2B (Orthogonality Corollary on `P²`):**
    If `m ≥ 1` and `∀ a, spineHNorm a = 0`, then `spineConst0 = 0` AND
    `U_aᵀ S W_ext = 0` for EVERY wing `a : Fin m`! -/
theorem spine_primitive_orthogonal {n m : ℕ} (hm : 1 ≤ m) (θ : Fin n → ℝ) (iW : Fin m → Fin n)
    (wp : Fin n → ℝ) (W_wing : Fin m → ℝ)
    (XP : ℝ) (c : Fin m → Fin m → ℝ)
    (hc_symm : ∀ a b, c a b = c b a) (hc_diag : ∀ a, c a a = 0)
    (alpha : Fin n → Fin m → ℝ)
    (hsum : ∀ i ∈ PsetM iW, (∑ a : Fin m, alpha i a) + Ctot c = 0)
    (hH : ∀ a : Fin m, spineHNorm θ iW wp W_wing XP c alpha a = 0) :
    spineConst0 θ iW wp W_wing XP c alpha = 0 ∧
    ∀ a : Fin m, bilinForm (S_mat θ) (Uvec iW wp W_wing c alpha a) (WextM iW wp W_wing) = 0 := by
  have hshift := spine_hyperplane_shift_const θ iW wp W_wing XP c hc_symm hc_diag alpha hsum
  have hsum_U : (∑ a : Fin m, Bmat θ (Uvec iW wp W_wing c alpha a) (WextM iW wp W_wing)) = 0 := by
    rw [← B_sum_left]
    have hz : (fun i => ∑ a : Fin m, Uvec iW wp W_wing c alpha a i) = 0 :=
      funext (sum_Uvec_zero iW wp W_wing c hc_symm alpha hsum)
    rw [hz]; unfold Bmat bilinForm; simp
  have hsum_eq : (∑ a : Fin m, (spineHNorm θ iW wp W_wing XP c alpha a +
      Bmat θ (Uvec iW wp W_wing c alpha a) (WextM iW wp W_wing))) =
      (m : ℝ) * spineConst0 θ iW wp W_wing XP c alpha := by
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_eq_zero (fun a _ => hH a), hsum_U, zero_add] at hsum_eq
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC0 : spineConst0 θ iW wp W_wing XP c alpha = 0 :=
    (mul_eq_zero.mp hsum_eq.symm).resolve_left hm_ne
  refine ⟨hC0, fun a => ?_⟩
  have ha := hshift a
  rw [hH a, hC0, zero_add] at ha
  exact ha

end PlanarBilinAndHyperplaneCollapse

/-! ============================================================================
    SECTION 3 — EXACT OFF-SHELL ALL-RANK MASTER QUADRATIC IDENTITY &
                MAIN HODGE–RIEMANN THEOREM FOR `Spine_{m+2}(k; 2, ..., 2)`
    ============================================================================ -/

section AllRankMasterIdentityAndMainTheorem

/-- The 4-wing intersection kernel `K₇(a, b, p, q)` inside the `c · c` quartic term `T₇`. -/
noncomputable def spineK7 {n m : ℕ} (θ : Fin n → ℝ) (iW : Fin m → Fin n)
    (wp : Fin n → ℝ) (W_wing : Fin m → ℝ) (a b p q : Fin m) : ℝ :=
  let W := WextM iW wp W_wing
  let eb := wingVec iW W_wing
  if a = b ∨ p = q then 0
  else if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then Bmat θ (eb a) (eb b)
  else if a = p then Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb q i))
  else if a = q then Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb p i))
  else if b = p then Bmat θ (eb b) (fun i => W i + (1 / 2) * (eb a i + eb q i))
  else if b = q then Bmat θ (eb b) (fun i => W i + (1 / 2) * (eb a i + eb p i))
  else (1 / 2) * Bmat θ (fun i => W i + (1 / 2) * (eb a i + eb b i + eb p i + eb q i))
                        (fun i => W i + (1 / 2) * (eb a i + eb b i + eb p i + eb q i))

/-- Exact normalized degree-2 Hodge–Riemann quadratic form
    `spineQuadNorm = Q(x) / ((m - 2)! ∏_a A_a)` of the all-rank irreducible matroid
    `Spine_{m+2}(k; 2, ..., 2)` on the non-hyperplane-reduced parameter space `(XP, c, alpha)`. -/
noncomputable def spineQuadNorm {n m : ℕ} (θ : Fin n → ℝ) (iW : Fin m → Fin n)
    (wp : Fin n → ℝ) (W_wing : Fin m → ℝ)
    (XP : ℝ) (c : Fin m → Fin m → ℝ) (alpha : Fin n → Fin m → ℝ) : ℝ :=
  let W := WextM iW wp W_wing
  let eb := wingVec iW W_wing
  let y := yVec iW wp alpha
  (2 * XP * Ctot c) +
  (∑ a : Fin m, ∑ b : Fin m, if a = b then 0 else Bmat θ (y a) (y b)) +
  (∑ a : Fin m, ∑ b : Fin m, if a = b then 0 else uNval c b * Bmat θ (y a) (eb b)) +
  (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, c b d *
    (if a = b ∨ a = d then Bmat θ (y a) (eb a)
     else Bmat θ (y a) (fun i => W i + (1 / 2) * (eb a i + eb b i + eb d i)))) +
  ((1 / 4) * ∑ a : Fin m, ∑ b : Fin m, uNval c a * uNval c b * Bmat θ (eb a) (eb b)) +
  ((1 / 2) * ∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m,
    if a = b ∨ a = d then 0 else
      uNval c a * c b d * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb d i))) +
  ((1 / 4) * ∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
    c a b * c p q * spineK7 θ iW wp W_wing a b p q)

/-! ### Exact 4-Wing Quartic Reduction `T₇` -/

private lemma T7_expand {n m : ℕ} (θ : Fin n → ℝ) (iW : Fin m → Fin n)
    (wp : Fin n → ℝ) (W_wing : Fin m → ℝ)
    (c : Fin m → Fin m → ℝ) (hc_symm : ∀ a b, c a b = c b a) (hc_diag : ∀ a, c a a = 0) :
    let W := WextM iW wp W_wing
    let eb := wingVec iW W_wing
    (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        c a b * c p q * spineK7 θ iW wp W_wing a b p q) =
      ((1 / 2) * Ctot c ^ 2 - (1 / 2) * (∑ a : Fin m, Cdeg c a ^ 2) +
        (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, c a b ^ 2)) * Bmat θ W W +
      Ctot c * (∑ a : Fin m, Cdeg c a * Bmat θ (eb a) W) -
      (∑ a : Fin m, ∑ b : Fin m, c a b * Cdeg c b * Bmat θ (eb a) W) +
      (1 / 4) * Ctot c * (∑ a : Fin m, ∑ b : Fin m, c a b * Bmat θ (eb a) (eb b)) +
      (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, Cdeg c a * Cdeg c b * Bmat θ (eb a) (eb b)) -
      (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, c a b * c a d * Bmat θ (eb b) (eb d)) := by
  dsimp only
  set W := WextM iW wp W_wing
  set eb := wingVec iW W_wing
  have hB_self : ∀ x : Fin m, Bmat θ (eb x) (eb x) = 0 := fun x => B_wingVec_self θ iW W_wing x
  set sumC2 : ℝ := ∑ a : Fin m, Cdeg c a ^ 2
  set sumc2 : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b ^ 2
  set sCeW : ℝ := ∑ a : Fin m, Cdeg c a * Bmat θ (eb a) W
  set sC2eW : ℝ := ∑ a : Fin m, Cdeg c a ^ 2 * Bmat θ (eb a) W
  set scCeW : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b * Cdeg c b * Bmat θ (eb a) W
  set sc2eW : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b ^ 2 * Bmat θ (eb a) W
  set sce : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b * Bmat θ (eb a) (eb b)
  set scCe : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb a) (eb b)
  set sCCe : ℝ := ∑ a : Fin m, ∑ b : Fin m, Cdeg c a * Cdeg c b * Bmat θ (eb a) (eb b)
  set sc2e : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b ^ 2 * Bmat θ (eb a) (eb b)
  set sccbd : ℝ := ∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, c a b * c a d * Bmat θ (eb b) (eb d)
  let f2 : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b p q =>
    if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then c a b * c p q * Bmat θ (eb a) (eb b) else 0
  let f3ap : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b p q =>
    if a = p ∧ b ≠ q then c a b * c p q * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb q i)) else 0
  let f3aq : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b p q =>
    if a = q ∧ b ≠ p then c a b * c p q * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb p i)) else 0
  let f3bp : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b p q =>
    if b = p ∧ a ≠ q then c a b * c p q * Bmat θ (eb b) (fun i => W i + (1 / 2) * (eb a i + eb q i)) else 0
  let f3bq : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b p q =>
    if b = q ∧ a ≠ p then c a b * c p q * Bmat θ (eb b) (fun i => W i + (1 / 2) * (eb a i + eb p i)) else 0
  let f4 : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b p q =>
    if a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q then
      c a b * c p q * ((1 / 2) *
        Bmat θ (fun i => W i + (1 / 2) * (eb a i + eb b i + eb p i + eb q i))
               (fun i => W i + (1 / 2) * (eb a i + eb b i + eb p i + eb q i)))
    else 0
  have hsplit : ∀ a b p q : Fin m,
      c a b * c p q * spineK7 θ iW wp W_wing a b p q =
      f2 a b p q + f3ap a b p q + f3aq a b p q + f3bp a b p q + f3bq a b p q + f4 a b p q := by
    intro a b p q
    by_cases hab : a = b
    · subst a; simp [spineK7, f2, f3ap, f3aq, f3bp, f3bq, f4, hc_diag]
    · by_cases hpq : p = q
      · subst p; simp [spineK7, f2, f3ap, f3aq, f3bp, f3bq, f4, hc_diag]
      · unfold spineK7 f2 f3ap f3aq f3bp f3bq f4
        dsimp only [W, eb]
        by_cases hap : a = p
        · subst p
          by_cases hbq : b = q
          · subst q; simp [hab, Ne.symm hab]
          · simp [hab, hpq, hbq, Ne.symm hab]
        · by_cases haq : a = q
          · subst q
            by_cases hbp : b = p
            · subst p; simp [hab, Ne.symm hab]
            · simp [hab, hpq, hap, hbp, Ne.symm hab]
          · by_cases hbp : b = p
            · subst p; simp [hab, hpq, haq]
            · by_cases hbq : b = q
              · subst q; simp [hab, hpq, hap, hbp]
              · simp [hab, hpq, hap, haq, hbp, hbq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  -- Part 2: ∑ f2 = 2 * sc2e
  have hS2 : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, f2 a b p q) = 2 * sc2e := by
    have hpt : ∀ a b p q : Fin m, f2 a b p q =
        (if p = a ∧ q = b then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0) +
        (if p = b ∧ q = a then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0) := fun a b p q => by
      dsimp only [f2]
      by_cases hab : a = b
      · subst a; simp [hc_diag]
      · by_cases h1 : p = a ∧ q = b
        · rcases h1 with ⟨hp, hq⟩; subst p; subst q; simp [hab, Ne.symm hab, sq]
        · by_cases h2 : p = b ∧ q = a
          · rcases h2 with ⟨hp, hq⟩; subst p; subst q
            simp [h1, hc_symm b a, sq]
          · have h1' : ¬(a = p ∧ b = q) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
            have h2' : ¬(a = q ∧ b = p) := fun h => h2 ⟨h.2.symm, h.1.symm⟩
            simp [h1, h2, h1', h2']
    simp_rw [hpt, Finset.sum_add_distrib]
    have hsA : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        if p = a ∧ q = b then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0) = sc2e := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hin : ∀ p : Fin m, (∑ q : Fin m, if p = a ∧ q = b then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0) =
          if p = a then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0 := fun p => by
        by_cases hp : p = a <;> simp [hp]
      simp_rw [hin]; simp
    have hsB : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        if p = b ∧ q = a then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0) = sc2e := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hin : ∀ p : Fin m, (∑ q : Fin m, if p = b ∧ q = a then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0) =
          if p = b then c a b ^ 2 * Bmat θ (eb a) (eb b) else 0 := fun p => by
        by_cases hp : p = b <;> simp [hp]
      simp_rw [hin]; simp
    rw [hsA, hsB]; ring
  -- Part 3: all 4 branches equal sC2eW - sc2eW + scCe - sc2e
  have hS3ap : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, f3ap a b p q) =
      sC2eW - sc2eW + scCe - sc2e := by
    have helim : ∀ a b : Fin m, (∑ p : Fin m, ∑ q : Fin m, f3ap a b p q) =
        ∑ q : Fin m, if q = b then 0 else
          c a b * c a q * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb q i)) := fun a b => by
      dsimp only [f3ap]
      have hin : ∀ p : Fin m,
          (∑ q : Fin m, if a = p ∧ b ≠ q then
            c a b * c p q * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb q i)) else 0) =
          if p = a then (∑ q : Fin m, if q = b then 0 else
            c a b * c a q * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb q i))) else 0 := fun p => by
        by_cases hp : p = a
        · subst p; simp only [↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hqb : q = b
          · subst q; simp
          · simp [hqb, Ne.symm hqb]
        · simp [hp, Ne.symm hp]
      simp_rw [hin]; simp
    simp_rw [helim, sum_ite_ne_zero]
    have hexp : ∀ a b q : Fin m,
        c a b * c a q * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb q i)) =
        (c a b * c a q) * Bmat θ (eb a) W +
        (1 / 2) * (c a b * c a q * Bmat θ (eb a) (eb b)) +
        (1 / 2) * (c a b * c a q * Bmat θ (eb a) (eb q)) := fun a b q => by
      rw [B_add_right, B_smul_right, B_add_right]; ring
    simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin m, c a b * c a q * Bmat θ (eb a) W) = sC2eW := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hq : ∀ b : Fin m, (∑ q : Fin m, c a b * c a q * Bmat θ (eb a) W) =
          c a b * (Cdeg c a * Bmat θ (eb a) W) := fun b => by
        unfold Cdeg; rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      simp_rw [hq, ← Finset.sum_mul]; unfold Cdeg; ring
    have h2 : (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin m, c a b * c a q * Bmat θ (eb a) (eb b)) = scCe := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]
    have h3 : (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin m, c a b * c a q * Bmat θ (eb a) (eb q)) = scCe := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    have h4 : (∑ a : Fin m, ∑ b : Fin m, c a b * c a b * Bmat θ (eb a) W) = sc2eW :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have h5 : (∑ a : Fin m, ∑ b : Fin m, c a b * c a b * Bmat θ (eb a) (eb b)) = sc2e :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h1, h2, h3, h4, h5]; ring
  have hS3aq : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, f3aq a b p q) =
      sC2eW - sc2eW + scCe - sc2e := by
    rw [← hS3ap]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    dsimp only [f3aq, f3ap]; rw [hc_symm p q]
  have hS3bp : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, f3bp a b p q) =
      sC2eW - sc2eW + scCe - sc2e := by
    rw [← hS3ap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    dsimp only [f3bp, f3ap]; rw [hc_symm a b]
  have hS3bq : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, f3bq a b p q) =
      sC2eW - sc2eW + scCe - sc2e := by
    rw [← hS3ap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    dsimp only [f3bq, f3ap]; rw [hc_symm a b, hc_symm p q]
  -- Part 4: inclusion-exclusion expansion of ∑ f4
  have hS4 : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, f4 a b p q) =
      (2 * Ctot c ^ 2 - 2 * sumC2 + sumc2) * Bmat θ W W +
      4 * Ctot c * sCeW - 4 * scCeW - 4 * sC2eW + 4 * sc2eW +
      Ctot c * sce + sCCe - sccbd - 4 * scCe + 2 * sc2e := by
    let g4 : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b p q =>
      (1 / 2) * Bmat θ (fun i => W i + (1 / 2) * (eb a i + eb b i + eb p i + eb q i))
                       (fun i => W i + (1 / 2) * (eb a i + eb b i + eb p i + eb q i))
    have hg4_exp : ∀ a b p q : Fin m, g4 a b p q =
        (1 / 2) * Bmat θ W W +
        (1 / 2) * (Bmat θ (eb a) W + Bmat θ (eb b) W + Bmat θ (eb p) W + Bmat θ (eb q) W) +
        (1 / 4) * (Bmat θ (eb a) (eb b) + Bmat θ (eb p) (eb q) +
                   Bmat θ (eb a) (eb p) + Bmat θ (eb a) (eb q) +
                   Bmat θ (eb b) (eb p) + Bmat θ (eb b) (eb q)) := fun a b p q => by
      dsimp only [g4]
      simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, hB_self]
      rw [B_symm θ W (eb a), B_symm θ W (eb b), B_symm θ W (eb p), B_symm θ W (eb q),
          B_symm θ (eb b) (eb a), B_symm θ (eb p) (eb a), B_symm θ (eb q) (eb a),
          B_symm θ (eb p) (eb b), B_symm θ (eb q) (eb b), B_symm θ (eb q) (eb p)]
      ring
    have hg4_swap_pq : ∀ a b p q : Fin m, g4 a b p q = g4 a b q p := fun a b p q => by
      rw [hg4_exp, hg4_exp, B_symm θ (eb q) (eb p)]; ring
    have hg4_swap_ab : ∀ a b p q : Fin m, g4 a b p q = g4 b a p q := fun a b p q => by
      rw [hg4_exp, hg4_exp, B_symm θ (eb b) (eb a)]; ring
    have hIE : ∀ a b p q : Fin m,
        f4 a b p q =
        c a b * c p q * g4 a b p q -
        (if a = p then c a b * c p q * g4 a b p q else 0) -
        (if a = q then c a b * c p q * g4 a b p q else 0) -
        (if b = p then c a b * c p q * g4 a b p q else 0) -
        (if b = q then c a b * c p q * g4 a b p q else 0) +
        (if a = p ∧ b = q then c a b * c p q * g4 a b p q else 0) +
        (if a = q ∧ b = p then c a b * c p q * g4 a b p q else 0) := by
      intro a b p q
      by_cases hab : a = b
      · subst a; simp [f4, hc_diag]
      · by_cases hpq : p = q
        · subst p; simp [f4, hc_diag]
        · dsimp only [f4]
          change (if a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q then c a b * c p q * g4 a b p q else 0) = _
          by_cases hap : a = p
          · subst p
            by_cases hbq : b = q
            · subst q; simp [hab, Ne.symm hab]
            · simp [hpq, hbq, Ne.symm hab]
          · by_cases haq : a = q
            · subst q
              by_cases hbp : b = p
              · subst p; simp [hab, Ne.symm hab]
              · simp [hap, hbp, Ne.symm hab]
            · by_cases hbp : b = p
              · subst p; simp [hab, hpq, haq]
              · by_cases hbq : b = q
                · subst q; simp [hab, hap, hbp]
                · simp [hap, haq, hbp, hbq]
    simp only [hIE, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    -- 4A: Full unconstrained sum
    have hFull : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, c a b * c p q * g4 a b p q) =
        2 * Ctot c ^ 2 * Bmat θ W W + 4 * Ctot c * sCeW + Ctot c * sce + sCCe := by
      have hpt : ∀ a b p q : Fin m, c a b * c p q * g4 a b p q =
          (1 / 2) * (c a b * c p q * Bmat θ W W) +
          (1 / 2) * (c a b * c p q * Bmat θ (eb a) W) + (1 / 2) * (c a b * c p q * Bmat θ (eb b) W) +
          (1 / 2) * (c a b * c p q * Bmat θ (eb p) W) + (1 / 2) * (c a b * c p q * Bmat θ (eb q) W) +
          (1 / 4) * (c a b * c p q * Bmat θ (eb a) (eb b)) + (1 / 4) * (c a b * c p q * Bmat θ (eb p) (eb q)) +
          (1 / 4) * (c a b * c p q * Bmat θ (eb a) (eb p)) + (1 / 4) * (c a b * c p q * Bmat θ (eb a) (eb q)) +
          (1 / 4) * (c a b * c p q * Bmat θ (eb b) (eb p)) + (1 / 4) * (c a b * c p q * Bmat θ (eb b) (eb q)) :=
        fun a b p q => by rw [hg4_exp]; ring
      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hW0 : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ W W) =
          4 * Ctot c ^ 2 * Bmat θ W W := by
        have hin : ∀ a b : Fin m, (∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ W W) =
            c a b * (2 * Ctot c * Bmat θ W W) := fun a b => by
          have : (∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ W W) =
              (∑ p : Fin m, ∑ q : Fin m, c p q) * (c a b * Bmat θ W W) := by
            simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
          rw [this, sum_c_double]; ring
        simp_rw [hin, ← Finset.sum_mul, sum_c_double]; ring
      have hEa : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb a) W) =
          2 * Ctot c * sCeW := by
        have hin : ∀ a b : Fin m, (∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb a) W) =
            2 * Ctot c * (c a b * Bmat θ (eb a) W) := fun a b => by
          have : (∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb a) W) =
              (∑ p : Fin m, ∑ q : Fin m, c p q) * (c a b * Bmat θ (eb a) W) := by
            simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
          rw [this, sum_c_double]
        simp_rw [hin, ← Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul]; rfl
      have hEb : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb b) W) =
          2 * Ctot c * sCeW := by
        rw [← hEa, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hc_symm a b]
      have hEp : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb p) W) =
          2 * Ctot c * sCeW := by
        rw [← hEa]
        have hswap : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb p) W) =
            ∑ p : Fin m, ∑ q : Fin m, ∑ a : Fin m, ∑ b : Fin m, c p q * c a b * Bmat θ (eb p) W := by
          conv_lhs =>
            arg 2; ext a; rw [Finset.sum_comm]
            arg 2; ext p; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => by ring
        exact hswap
      have hEq : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb q) W) =
          2 * Ctot c * sCeW := by
        rw [← hEp]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by rw [hc_symm p q]
      have hEab : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb a) (eb b)) =
          2 * Ctot c * sce := by
        have hin : ∀ a b : Fin m, (∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb a) (eb b)) =
            2 * Ctot c * (c a b * Bmat θ (eb a) (eb b)) := fun a b => by
          have : (∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb a) (eb b)) =
              (∑ p : Fin m, ∑ q : Fin m, c p q) * (c a b * Bmat θ (eb a) (eb b)) := by
            simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
          rw [this, sum_c_double]
        simp_rw [hin, ← Finset.mul_sum]; rfl
      have hEpq : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb p) (eb q)) =
          2 * Ctot c * sce := by
        rw [← hEab]
        conv_lhs =>
          arg 2; ext a; rw [Finset.sum_comm]
          arg 2; ext p; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => by ring
      have hEap : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb a) (eb p)) =
          sCCe := by
        have h1 : ∀ a b : Fin m, (∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb a) (eb p)) =
            ∑ p : Fin m, c a b * Cdeg c p * Bmat θ (eb a) (eb p) := fun a b =>
          Finset.sum_congr rfl fun p _ => by
            unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]
        simp_rw [h1]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold Cdeg; rw [Finset.sum_mul, Finset.sum_mul]
      have hEaq : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb a) (eb q)) =
          sCCe := by
        rw [← hEap]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by rw [hc_symm p q]
      have hEbp : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb b) (eb p)) =
          sCCe := by
        rw [← hEap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hc_symm a b]
      have hEbq : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m, c a b * c p q * Bmat θ (eb b) (eb q)) =
          sCCe := by
        rw [← hEap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by rw [hc_symm a b, hc_symm p q]
      rw [hW0, hEa, hEb, hEp, hEq, hEab, hEpq, hEap, hEaq, hEbp, hEbq]; ring
    -- 4B: Single-equality sums (all four equal)
    have hEq_ap : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        if a = p then c a b * c p q * g4 a b p q else 0) =
        (1 / 2) * sumC2 * Bmat θ W W + sC2eW + scCeW + scCe + (1 / 4) * sccbd := by
      have helim : ∀ a b : Fin m, (∑ p : Fin m, ∑ q : Fin m,
          if a = p then c a b * c p q * g4 a b p q else 0) =
          ∑ q : Fin m, c a b * c a q * g4 a b a q := fun a b => by
        have hin : ∀ p : Fin m, (∑ q : Fin m, if a = p then c a b * c p q * g4 a b p q else 0) =
            if p = a then ∑ q : Fin m, c a b * c a q * g4 a b a q else 0 := fun p => by
          by_cases hp : p = a
          · subst p; simp
          · simp [hp, Ne.symm hp]
        simp_rw [hin]; simp
      simp_rw [helim]
      have hpt : ∀ a b q : Fin m, c a b * c a q * g4 a b a q =
          (1 / 2) * (c a b * c a q * Bmat θ W W) +
          (c a b * c a q * Bmat θ (eb a) W) +
          (1 / 2) * (c a b * c a q * Bmat θ (eb b) W) + (1 / 2) * (c a b * c a q * Bmat θ (eb q) W) +
          (1 / 2) * (c a b * c a q * Bmat θ (eb a) (eb b)) + (1 / 2) * (c a b * c a q * Bmat θ (eb a) (eb q)) +
          (1 / 4) * (c a b * c a q * Bmat θ (eb b) (eb q)) := fun a b q => by
        rw [hg4_exp, hB_self, B_symm θ (eb b) (eb a)]; ring
      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hA : (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin m, c a b * c a q * Bmat θ W W) =
          sumC2 * Bmat θ W W := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hq : ∀ b, (∑ q : Fin m, c a b * c a q * Bmat θ W W) = c a b * (Cdeg c a * Bmat θ W W) := fun b => by
          unfold Cdeg; rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        simp_rw [hq, ← Finset.sum_mul]; unfold Cdeg; ring
      have hB : (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin m, c a b * c a q * Bmat θ (eb a) W) = sC2eW := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hq : ∀ b, (∑ q : Fin m, c a b * c a q * Bmat θ (eb a) W) = c a b * (Cdeg c a * Bmat θ (eb a) W) := fun b => by
          unfold Cdeg; rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        simp_rw [hq, ← Finset.sum_mul]; unfold Cdeg; ring
      have hC : (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin m, c a b * c a q * Bmat θ (eb b) W) = scCeW := by
        have h1 : ∀ a b : Fin m, (∑ q : Fin m, c a b * c a q * Bmat θ (eb b) W) =
            c b a * Cdeg c a * Bmat θ (eb b) W := fun a b => by
          unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by rw [hc_symm b a]
        simp_rw [h1]; rw [Finset.sum_comm]
      have hD : (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin m, c a b * c a q * Bmat θ (eb q) W) = scCeW := by
        rw [← hC]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => by ring
      have hE : (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin m, c a b * c a q * Bmat θ (eb a) (eb b)) = scCe := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]
      have hF : (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin m, c a b * c a q * Bmat θ (eb a) (eb q)) = scCe := by
        rw [← hE]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hA, hB, hC, hD, hE, hF]; ring
    have hEq_aq : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        if a = q then c a b * c p q * g4 a b p q else 0) =
        (1 / 2) * sumC2 * Bmat θ W W + sC2eW + scCeW + scCe + (1 / 4) * sccbd := by
      rw [← hEq_ap]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by
        rw [hc_symm p q, hg4_swap_pq]
    have hEq_bp : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        if b = p then c a b * c p q * g4 a b p q else 0) =
        (1 / 2) * sumC2 * Bmat θ W W + sC2eW + scCeW + scCe + (1 / 4) * sccbd := by
      rw [← hEq_ap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          rw [hc_symm a b, hg4_swap_ab]
    have hEq_bq : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        if b = q then c a b * c p q * g4 a b p q else 0) =
        (1 / 2) * sumC2 * Bmat θ W W + sC2eW + scCeW + scCe + (1 / 4) * sccbd := by
      rw [← hEq_ap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by
        rw [hc_symm a b, hc_symm p q, hg4_swap_ab, hg4_swap_pq]
    -- 4C: Double-equality sums (both equal)
    have hEq_apbq : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        if a = p ∧ b = q then c a b * c p q * g4 a b p q else 0) =
        (1 / 2) * sumc2 * Bmat θ W W + 2 * sc2eW + sc2e := by
      have helim : ∀ a b : Fin m, (∑ p : Fin m, ∑ q : Fin m,
          if a = p ∧ b = q then c a b * c p q * g4 a b p q else 0) =
          c a b ^ 2 * g4 a b a b := fun a b => by
        have hin : ∀ p : Fin m, (∑ q : Fin m, if a = p ∧ b = q then c a b * c p q * g4 a b p q else 0) =
            if p = a then c a b ^ 2 * g4 a b a b else 0 := fun p => by
          by_cases hp : p = a
          · subst p
            have hq : ∀ q : Fin m, (if a = a ∧ b = q then c a b * c a q * g4 a b a q else 0) =
                if q = b then c a b ^ 2 * g4 a b a b else 0 := fun q => by
              by_cases hqb : q = b
              · subst q; simp [sq]
              · simp [hqb, Ne.symm hqb]
            rw [Finset.sum_congr rfl fun q _ => hq q]; simp
          · simp [hp, Ne.symm hp]
        simp_rw [hin]; simp
      simp_rw [helim]
      have hpt : ∀ a b : Fin m, c a b ^ 2 * g4 a b a b =
          (1 / 2) * (c a b ^ 2 * Bmat θ W W) +
          (c a b ^ 2 * Bmat θ (eb a) W) + (c a b ^ 2 * Bmat θ (eb b) W) +
          (c a b ^ 2 * Bmat θ (eb a) (eb b)) := fun a b => by
        rw [hg4_exp, hB_self, hB_self, B_symm θ (eb b) (eb a)]; ring
      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hW2 : (∑ a : Fin m, ∑ b : Fin m, c a b ^ 2 * Bmat θ W W) = sumc2 * Bmat θ W W := by
        simp_rw [← Finset.sum_mul]; rfl
      have hEb2 : (∑ a : Fin m, ∑ b : Fin m, c a b ^ 2 * Bmat θ (eb b) W) = sc2eW := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hc_symm a b]
      rw [hW2, hEb2]; ring
    have hEq_aqbp : (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        if a = q ∧ b = p then c a b * c p q * g4 a b p q else 0) =
        (1 / 2) * sumc2 * Bmat θ W W + 2 * sc2eW + sc2e := by
      rw [← hEq_apbq]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by
        rw [hc_symm p q, hg4_swap_pq]
    rw [hFull, hEq_ap, hEq_aq, hEq_bp, hEq_bq, hEq_apbq, hEq_aqbp]; ring
  rw [hS2, hS3ap, hS3aq, hS3bp, hS3bq, hS4]; ring

/-- **Theorem 3A (Exact Off-Shell All-Rank Master Quadratic Identity, ∀ m ≥ 2):**
    For EVERY `m` and EVERY `(XP, c, alpha)` satisfying `hc_symm`, `hc_diag`, `hsum`:
      `spineQuadNorm = ∑_a C_a · spineHNorm a + ∑_a (-U_aᵀ S U_a)
                     + ((1/4) ∑_a C_a² + (1/2) C_tot² + (1/4) ∑_{a,b} c_{ab}²) · (W_extᵀ S W_ext)`. -/
theorem spine_master_quad_identity {n m : ℕ} (θ : Fin n → ℝ) (iW : Fin m → Fin n)
    (wp : Fin n → ℝ) (W_wing : Fin m → ℝ)
    (XP : ℝ) (c : Fin m → Fin m → ℝ)
    (hc_symm : ∀ a b, c a b = c b a) (hc_diag : ∀ a, c a a = 0)
    (alpha : Fin n → Fin m → ℝ)
    (hsum : ∀ i ∈ PsetM iW, (∑ a : Fin m, alpha i a) + Ctot c = 0) :
    spineQuadNorm θ iW wp W_wing XP c alpha =
      (∑ a : Fin m, Cdeg c a * spineHNorm θ iW wp W_wing XP c alpha a) +
      (∑ a : Fin m, -bilinForm (S_mat θ) (Uvec iW wp W_wing c alpha a) (Uvec iW wp W_wing c alpha a)) +
      ((1 / 4) * (∑ a : Fin m, Cdeg c a ^ 2) + (1 / 2) * Ctot c ^ 2 +
        (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, c a b ^ 2)) *
        bilinForm (S_mat θ) (WextM iW wp W_wing) (WextM iW wp W_wing) := by
  set W := WextM iW wp W_wing
  set eb := wingVec iW W_wing
  set y := yVec iW wp alpha
  set E := Evec iW W_wing
  have hB_self : ∀ x : Fin m, Bmat θ (eb x) (eb x) = 0 := fun x => B_wingVec_self θ iW W_wing x
  set sumC2 : ℝ := ∑ a : Fin m, Cdeg c a ^ 2
  set sumc2 : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b ^ 2
  set syya : ℝ := ∑ a : Fin m, Bmat θ (y a) (y a)
  set syea : ℝ := ∑ a : Fin m, Bmat θ (y a) (eb a)
  set sCyW : ℝ := ∑ a : Fin m, Cdeg c a * Bmat θ (y a) W
  set sCyea : ℝ := ∑ a : Fin m, Cdeg c a * Bmat θ (y a) (eb a)
  set scyeb : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b * Bmat θ (y a) (eb b)
  set sCeW : ℝ := ∑ a : Fin m, Cdeg c a * Bmat θ (eb a) W
  set sC2eW : ℝ := ∑ a : Fin m, Cdeg c a ^ 2 * Bmat θ (eb a) W
  set scCeW : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b * Cdeg c b * Bmat θ (eb a) W
  set sCeE : ℝ := ∑ a : Fin m, Cdeg c a * Bmat θ (eb a) E
  set sce : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b * Bmat θ (eb a) (eb b)
  set scCe : ℝ := ∑ a : Fin m, ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb a) (eb b)
  set sCCe : ℝ := ∑ a : Fin m, ∑ b : Fin m, Cdeg c a * Cdeg c b * Bmat θ (eb a) (eb b)
  set sccbd : ℝ := ∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, c a b * c a d * Bmat θ (eb b) (eb d)
  have hW_split : ∀ i, wpExt iW wp i = W i - (1 / 2) * E i := fun i => by
    dsimp only [W, E, WextM]; ring
  have hB_wp : ∀ v, Bmat θ (wpExt iW wp) v = Bmat θ W v - (1 / 2) * Bmat θ E v := fun v => by
    have : wpExt iW wp = fun i => W i - (1 / 2) * E i := funext hW_split
    rw [this, B_sub_left, B_smul_left]
  have hB_E : ∀ v, Bmat θ E v = ∑ b : Fin m, Bmat θ (eb b) v := fun v => B_sum_left θ eb v
  have hB_sum_y : ∀ v, (∑ b : Fin m, Bmat θ (y b) v) = -(Ctot c) * (Bmat θ W v - (1 / 2) * Bmat θ E v) := fun v => by
    rw [← B_sum_left]
    have hfun : (fun i => ∑ b : Fin m, y b i) = fun i => -(Ctot c) * wpExt iW wp i :=
      funext (sum_yVec_eq iW wp c alpha hsum)
    rw [hfun, B_smul_left, hB_wp]
  -- 1. Collapse ∑_a C_a · spineHNorm a via Theorem 2A (`spine_hyperplane_shift_const`)
  have hCH : (∑ a : Fin m, Cdeg c a * spineHNorm θ iW wp W_wing XP c alpha a) =
      2 * Ctot c * spineConst0 θ iW wp W_wing XP c alpha -
      (sCyW + (1 / 2) * sumC2 * Bmat θ W W -
        (1 / 2) * Ctot c * sCeW - (1 / 2) * sC2eW + (1 / 2) * scCeW) := by
    have hpt : ∀ a : Fin m, Cdeg c a * spineHNorm θ iW wp W_wing XP c alpha a =
        Cdeg c a * spineConst0 θ iW wp W_wing XP c alpha -
        Cdeg c a * Bmat θ (Uvec iW wp W_wing c alpha a) W := fun a => by
      have hs := spine_hyperplane_shift_const θ iW wp W_wing XP c hc_symm hc_diag alpha hsum a
      linear_combination Cdeg c a * hs
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_Cdeg_eq]
    congr 1
    have hUW : ∀ a : Fin m, Cdeg c a * Bmat θ (Uvec iW wp W_wing c alpha a) W =
        Cdeg c a * Bmat θ (y a) W + (1 / 2) * (Cdeg c a ^ 2 * Bmat θ W W) -
        (1 / 2) * Ctot c * (Cdeg c a * Bmat θ (eb a) W) -
        (1 / 2) * (Cdeg c a ^ 2 * Bmat θ (eb a) W) +
        (1 / 2) * (∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W) := fun a => by
      have hU : Bmat θ (Uvec iW wp W_wing c alpha a) W =
          Bmat θ (y a) W + (1 / 2) * Cdeg c a * Bmat θ W W +
          (1 / 2) * uNval c a * Bmat θ (eb a) W +
          (1 / 2) * ∑ b : Fin m, c a b * Bmat θ (eb b) W := by
        unfold Uvec; simp only [B_add_left, B_smul_left, B_sum_left]; rfl
      have hring : Cdeg c a * ((1 / 2) * ∑ b : Fin m, c a b * Bmat θ (eb b) W) =
          (1 / 2) * ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W := by
        rw [← mul_assoc, mul_comm (Cdeg c a) (1 / 2), mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hU]; unfold uNval; linear_combination hring
    simp only [hUW, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hW2 : (∑ a : Fin m, Cdeg c a ^ 2 * Bmat θ W W) = sumC2 * Bmat θ W W := by
      rw [← Finset.sum_mul]
    have hsc : (∑ a : Fin m, ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W) = scCeW := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hc_symm a b]
    rw [hW2, hsc]; ring
  -- 2. Expand ∑_a U_aᵀ S U_a
  have hUU : (∑ a : Fin m, Bmat θ (Uvec iW wp W_wing c alpha a) (Uvec iW wp W_wing c alpha a)) =
      syya + sCyW - Ctot c * syea - sCyea + scyeb +
      (1 / 4) * sumC2 * Bmat θ W W - (1 / 2) * Ctot c * sCeW - (1 / 2) * sC2eW +
      (1 / 2) * scCeW - (1 / 2) * Ctot c * sce - (1 / 2) * scCe + (1 / 4) * sccbd := by
    have hpt : ∀ a : Fin m, Bmat θ (Uvec iW wp W_wing c alpha a) (Uvec iW wp W_wing c alpha a) =
        Bmat θ (y a) (y a) +
        Cdeg c a * Bmat θ (y a) W - Ctot c * Bmat θ (y a) (eb a) - Cdeg c a * Bmat θ (y a) (eb a) +
        (∑ b : Fin m, c a b * Bmat θ (y a) (eb b)) +
        (1 / 4) * (Cdeg c a ^ 2 * Bmat θ W W) -
        (1 / 2) * Ctot c * (Cdeg c a * Bmat θ (eb a) W) -
        (1 / 2) * (Cdeg c a ^ 2 * Bmat θ (eb a) W) +
        (1 / 2) * (∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W) -
        (1 / 2) * Ctot c * (∑ b : Fin m, c a b * Bmat θ (eb a) (eb b)) -
        (1 / 2) * (∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb a) (eb b)) +
        (1 / 4) * (∑ b : Fin m, ∑ d : Fin m, c a b * c a d * Bmat θ (eb b) (eb d)) := fun a => by
      have hU_eq : Uvec iW wp W_wing c alpha a =
          fun i => y a i + (1 / 2) * Cdeg c a * W i + (1 / 2) * uNval c a * eb a i +
            (1 / 2) * ∑ b : Fin m, c a b * eb b i := rfl
      rw [hU_eq]
      simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, B_sum_left, B_sum_right,
        hB_self]
      have hsym1 : Bmat θ W (y a) = Bmat θ (y a) W := B_symm θ W (y a)
      have hsym2 : Bmat θ (eb a) (y a) = Bmat θ (y a) (eb a) := B_symm θ (eb a) (y a)
      have hsym3 : Bmat θ W (eb a) = Bmat θ (eb a) W := B_symm θ W (eb a)
      have hsym4 : (∑ b : Fin m, c a b * Bmat θ (eb b) (y a)) =
          ∑ b : Fin m, c a b * Bmat θ (y a) (eb b) :=
        Finset.sum_congr rfl fun b _ => by rw [B_symm θ (eb b) (y a)]
      have hsym6 : (∑ b : Fin m, c a b * Bmat θ (eb b) (eb a)) =
          ∑ b : Fin m, c a b * Bmat θ (eb a) (eb b) :=
        Finset.sum_congr rfl fun b _ => by rw [B_symm θ (eb b) (eb a)]
      have hlast :
          (∑ b : Fin m, c a b *
            (Bmat θ (y a) (eb b) + (1 / 2) * Cdeg c a * Bmat θ W (eb b) +
             (1 / 2) * uNval c a * Bmat θ (eb a) (eb b) +
             (1 / 2) * ∑ d : Fin m, c a d * Bmat θ (eb d) (eb b))) =
          (∑ b : Fin m, c a b * Bmat θ (y a) (eb b)) +
          (1 / 2) * (∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W) +
          (1 / 2) * uNval c a * (∑ b : Fin m, c a b * Bmat θ (eb a) (eb b)) +
          (1 / 2) * (∑ b : Fin m, ∑ d : Fin m, c a b * c a d * Bmat θ (eb b) (eb d)) := by
        have hdist : ∀ b : Fin m,
            c a b * (Bmat θ (y a) (eb b) + (1 / 2) * Cdeg c a * Bmat θ W (eb b) +
              (1 / 2) * uNval c a * Bmat θ (eb a) (eb b) +
              (1 / 2) * ∑ d : Fin m, c a d * Bmat θ (eb d) (eb b)) =
            c a b * Bmat θ (y a) (eb b) +
            (1 / 2) * (c a b * Cdeg c a * Bmat θ (eb b) W) +
            ((1 / 2) * uNval c a) * (c a b * Bmat θ (eb a) (eb b)) +
            (1 / 2) * (∑ d : Fin m, c a b * c a d * Bmat θ (eb b) (eb d)) := fun b => by
          have hinner : c a b * ((1 / 2) * ∑ d : Fin m, c a d * Bmat θ (eb d) (eb b)) =
              (1 / 2) * ∑ d : Fin m, c a b * c a d * Bmat θ (eb b) (eb d) := by
            rw [← mul_assoc, mul_comm (c a b) (1 / 2), mul_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun d _ => by rw [B_symm θ (eb d) (eb b)]; ring
          rw [B_symm θ W (eb b)]
          linear_combination hinner
        simp only [hdist, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hmulW : Cdeg c a * (∑ b : Fin m, c a b * Bmat θ (eb b) W) =
          ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have hmulE : Cdeg c a * (∑ b : Fin m, c a b * Bmat θ (eb a) (eb b)) =
          ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb a) (eb b) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsym1, hsym2, hsym3, hsym4, hsym6, hlast]
      unfold uNval
      linear_combination (1 / 4) * hmulW - (1 / 2) * hmulE
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hW2 : (∑ a : Fin m, Cdeg c a ^ 2 * Bmat θ W W) = sumC2 * Bmat θ W W := by
      rw [← Finset.sum_mul]
    have hsc : (∑ a : Fin m, ∑ b : Fin m, c a b * Cdeg c a * Bmat θ (eb b) W) = scCeW := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hc_symm a b]
    rw [hW2, hsc]; ring
  -- 3. Expand terms T₂..T₆ of spineQuadNorm (T₇ is handled by `T7_expand`)
  have hT2 : (∑ a : Fin m, ∑ b : Fin m, if a = b then 0 else Bmat θ (y a) (y b)) =
      Ctot c ^ 2 * (Bmat θ W W - Bmat θ E W + (1 / 4) * Bmat θ E E) - syya := by
    have hpt : ∀ a : Fin m, (∑ b : Fin m, if a = b then 0 else Bmat θ (y a) (y b)) =
        (∑ b : Fin m, Bmat θ (y a) (y b)) - Bmat θ (y a) (y a) := fun a => by
      have : ∀ b : Fin m, (if a = b then (0 : ℝ) else Bmat θ (y a) (y b)) =
          if b = a then 0 else Bmat θ (y a) (y b) := fun b => by
        by_cases h : b = a
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [this, sum_ite_ne_zero a]
    simp_rw [hpt, Finset.sum_sub_distrib]
    congr 1
    have hsym : ∀ a : Fin m, (∑ b : Fin m, Bmat θ (y a) (y b)) =
        -(Ctot c) * (Bmat θ (y a) W - (1 / 2) * Bmat θ (y a) E) := fun a => by
      have : (∑ b : Fin m, Bmat θ (y a) (y b)) = ∑ b : Fin m, Bmat θ (y b) (y a) :=
        Finset.sum_congr rfl fun b _ => B_symm θ (y a) (y b)
      rw [this, hB_sum_y (y a), B_symm θ W (y a), B_symm θ E (y a)]
    simp_rw [hsym, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hB_sum_y W, hB_sum_y E, B_symm θ W E]
    ring
  have hT3 : (∑ a : Fin m, ∑ b : Fin m, if a = b then 0 else uNval c b * Bmat θ (y a) (eb b)) =
      Ctot c ^ 2 * (Bmat θ E W - (1 / 2) * Bmat θ E E) +
      Ctot c * (sCeW - (1 / 2) * sCeE) + Ctot c * syea + sCyea := by
    rw [Finset.sum_comm]
    have hpt : ∀ b : Fin m, (∑ a : Fin m, if a = b then 0 else uNval c b * Bmat θ (y a) (eb b)) =
        uNval c b * (∑ a : Fin m, Bmat θ (y a) (eb b)) - uNval c b * Bmat θ (y b) (eb b) := fun b => by
      rw [sum_ite_ne_zero b, ← Finset.mul_sum]
    simp_rw [hpt, Finset.sum_sub_distrib, hB_sum_y]
    have hL : (∑ b : Fin m, uNval c b * (-(Ctot c) * (Bmat θ W (eb b) - (1 / 2) * Bmat θ E (eb b)))) =
        Ctot c ^ 2 * (Bmat θ E W - (1 / 2) * Bmat θ E E) + Ctot c * (sCeW - (1 / 2) * sCeE) := by
      have hexp : ∀ b : Fin m,
          uNval c b * (-(Ctot c) * (Bmat θ W (eb b) - (1 / 2) * Bmat θ E (eb b))) =
          Ctot c ^ 2 * Bmat θ (eb b) W - (1 / 2) * Ctot c ^ 2 * Bmat θ (eb b) E +
          Ctot c * (Cdeg c b * Bmat θ (eb b) W) - (1 / 2) * Ctot c * (Cdeg c b * Bmat θ (eb b) E) := fun b => by
        unfold uNval; rw [B_symm θ W (eb b), B_symm θ E (eb b)]; ring
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hB_E]
      ring
    have hR : (∑ b : Fin m, uNval c b * Bmat θ (y b) (eb b)) = -(Ctot c * syea + sCyea) := by
      have hexp : ∀ b : Fin m, uNval c b * Bmat θ (y b) (eb b) =
          -(Ctot c * Bmat θ (y b) (eb b)) - Cdeg c b * Bmat θ (y b) (eb b) := fun b => by
        unfold uNval; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    rw [hL, hR]; ring
  have hT4 : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, c b d *
      (if a = b ∨ a = d then Bmat θ (y a) (eb a)
       else Bmat θ (y a) (fun i => W i + (1 / 2) * (eb a i + eb b i + eb d i)))) =
      -2 * Ctot c ^ 2 * (Bmat θ W W - (1 / 2) * Bmat θ E W) + Ctot c * syea -
      Ctot c * (sCeW - (1 / 2) * sCeE) - 2 * sCyW - scyeb := by
    have hsplit : ∀ a b d : Fin m,
        c b d * (if a = b ∨ a = d then Bmat θ (y a) (eb a)
                 else Bmat θ (y a) (fun i => W i + (1 / 2) * (eb a i + eb b i + eb d i))) =
        c b d * (Bmat θ (y a) W + (1 / 2) * Bmat θ (y a) (eb a) +
                 (1 / 2) * Bmat θ (y a) (eb b) + (1 / 2) * Bmat θ (y a) (eb d)) -
        (if b = a then c a d * (Bmat θ (y a) W + (1 / 2) * Bmat θ (y a) (eb d)) else 0) -
        (if d = a then c b a * (Bmat θ (y a) W + (1 / 2) * Bmat θ (y a) (eb b)) else 0) := by
      intro a b d
      have hlin : Bmat θ (y a) (fun i => W i + (1 / 2) * (eb a i + eb b i + eb d i)) =
          Bmat θ (y a) W + (1 / 2) * Bmat θ (y a) (eb a) +
          (1 / 2) * Bmat θ (y a) (eb b) + (1 / 2) * Bmat θ (y a) (eb d) := by
        simp only [B_add_right, B_smul_right]; ring
      by_cases hb : b = a
      · subst b
        by_cases hd : d = a
        · subst d; simp [hc_diag]
        · simp [hd, Ne.symm hd]; ring
      · by_cases hd : d = a
        · subst d; simp [hb, Ne.symm hb]; ring
        · simp only [hb, hd, Ne.symm hb, Ne.symm hd, or_self, ↓reduceIte, sub_zero, hlin]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hFull4 : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m,
        c b d * (Bmat θ (y a) W + (1 / 2) * Bmat θ (y a) (eb a) +
                 (1 / 2) * Bmat θ (y a) (eb b) + (1 / 2) * Bmat θ (y a) (eb d))) =
        -2 * Ctot c ^ 2 * (Bmat θ W W - (1 / 2) * Bmat θ E W) + Ctot c * syea -
        Ctot c * (sCeW - (1 / 2) * sCeE) := by
      have hpt : ∀ a b d : Fin m,
          c b d * (Bmat θ (y a) W + (1 / 2) * Bmat θ (y a) (eb a) +
                   (1 / 2) * Bmat θ (y a) (eb b) + (1 / 2) * Bmat θ (y a) (eb d)) =
          c b d * Bmat θ (y a) W + (1 / 2) * (c b d * Bmat θ (y a) (eb a)) +
          (1 / 2) * (c b d * Bmat θ (y a) (eb b)) + (1 / 2) * (c b d * Bmat θ (y a) (eb d)) :=
        fun a b d => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hA : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (y a) W) =
          -2 * Ctot c ^ 2 * (Bmat θ W W - (1 / 2) * Bmat θ E W) := by
        have hin : ∀ a : Fin m, (∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (y a) W) =
            2 * Ctot c * Bmat θ (y a) W := fun a => by
          simp_rw [← Finset.sum_mul, sum_c_double]
        simp_rw [hin, ← Finset.mul_sum, hB_sum_y W]; ring
      have hB : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (y a) (eb a)) =
          2 * Ctot c * syea := by
        have hin : ∀ a : Fin m, (∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (y a) (eb a)) =
            2 * Ctot c * Bmat θ (y a) (eb a) := fun a => by
          simp_rw [← Finset.sum_mul, sum_c_double]
        simp_rw [hin, ← Finset.mul_sum]; rfl
      have hC : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (y a) (eb b)) =
          -Ctot c * (sCeW - (1 / 2) * sCeE) := by
        have hin : ∀ a : Fin m, (∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (y a) (eb b)) =
            ∑ b : Fin m, Cdeg c b * Bmat θ (y a) (eb b) := fun a =>
          Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul]; rfl
        simp_rw [hin]; rw [Finset.sum_comm]
        have hb : ∀ b : Fin m, (∑ a : Fin m, Cdeg c b * Bmat θ (y a) (eb b)) =
            -Ctot c * (Cdeg c b * Bmat θ (eb b) W) + (1 / 2) * Ctot c * (Cdeg c b * Bmat θ (eb b) E) := fun b => by
          rw [← Finset.mul_sum, hB_sum_y (eb b), B_symm θ W (eb b), B_symm θ E (eb b)]; ring
        simp_rw [hb, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have hD : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, c b d * Bmat θ (y a) (eb d)) =
          -Ctot c * (sCeW - (1 / 2) * sCeE) := by
        rw [← hC]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by rw [hc_symm b d]
      rw [hA, hB, hC, hD]; ring
    have hSub1 : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m,
        if b = a then c a d * (Bmat θ (y a) W + (1 / 2) * Bmat θ (y a) (eb d)) else 0) =
        sCyW + (1 / 2) * scyeb := by
      have hin : ∀ a : Fin m, (∑ b : Fin m, ∑ d : Fin m,
          if b = a then c a d * (Bmat θ (y a) W + (1 / 2) * Bmat θ (y a) (eb d)) else 0) =
          Cdeg c a * Bmat θ (y a) W + (1 / 2) * ∑ d : Fin m, c a d * Bmat θ (y a) (eb d) := fun a => by
        have hb : ∀ b : Fin m, (∑ d : Fin m,
            if b = a then c a d * (Bmat θ (y a) W + (1 / 2) * Bmat θ (y a) (eb d)) else 0) =
            if b = a then ∑ d : Fin m, c a d * (Bmat θ (y a) W + (1 / 2) * Bmat θ (y a) (eb d)) else 0 := fun b => by
          by_cases hba : b = a <;> simp [hba]
        simp_rw [hb]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hd : ∀ d : Fin m, c a d * (Bmat θ (y a) W + (1 / 2) * Bmat θ (y a) (eb d)) =
            c a d * Bmat θ (y a) W + (1 / 2) * (c a d * Bmat θ (y a) (eb d)) := fun d => by ring
        simp_rw [hd, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
      simp_rw [hin, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have hSub2 : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m,
        if d = a then c b a * (Bmat θ (y a) W + (1 / 2) * Bmat θ (y a) (eb b)) else 0) =
        sCyW + (1 / 2) * scyeb := by
      rw [← hSub1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by rw [hc_symm b a]
    rw [hFull4, hSub1, hSub2]; ring
  have hT5 : (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, uNval c a * uNval c b * Bmat θ (eb a) (eb b)) =
      (1 / 4) * Ctot c ^ 2 * Bmat θ E E + (1 / 2) * Ctot c * sCeE + (1 / 4) * sCCe := by
    have hpt : ∀ a b : Fin m, uNval c a * uNval c b * Bmat θ (eb a) (eb b) =
        Ctot c ^ 2 * Bmat θ (eb a) (eb b) +
        Ctot c * (Cdeg c a * Bmat θ (eb a) (eb b)) +
        Ctot c * (Cdeg c b * Bmat θ (eb a) (eb b)) +
        Cdeg c a * Cdeg c b * Bmat θ (eb a) (eb b) := fun a b => by unfold uNval; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ a : Fin m, ∑ b : Fin m, Bmat θ (eb a) (eb b)) = Bmat θ E E := by
      simp_rw [← B_sum_right, ← B_sum_left]; rfl
    have h2 : (∑ a : Fin m, Cdeg c a * ∑ b : Fin m, Bmat θ (eb a) (eb b)) = sCeE :=
      Finset.sum_congr rfl fun a _ => by rw [← B_sum_right]; rfl
    have h3 : (∑ a : Fin m, ∑ b : Fin m, Cdeg c b * Bmat θ (eb a) (eb b)) = sCeE := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have : (∑ a : Fin m, Cdeg c b * Bmat θ (eb a) (eb b)) =
          Cdeg c b * ∑ a : Fin m, Bmat θ (eb b) (eb a) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [B_symm θ (eb a) (eb b)]
      rw [this, ← B_sum_right]; rfl
    rw [h1, h2, h3]; ring
  have hT6 : (1 / 2) * (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m,
      if a = b ∨ a = d then 0 else
        uNval c a * c b d * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb d i))) =
      -Ctot c ^ 2 * Bmat θ E W - (1 / 2) * Ctot c * sCeE - (1 / 2) * sCCe +
      sC2eW + (1 / 2) * Ctot c * sce + (1 / 2) * scCe := by
    have hsplit : ∀ a b d : Fin m,
        (if a = b ∨ a = d then (0 : ℝ) else
          uNval c a * c b d * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb d i))) =
        uNval c a * c b d * (Bmat θ (eb a) W + (1 / 2) * Bmat θ (eb a) (eb b) + (1 / 2) * Bmat θ (eb a) (eb d)) -
        (if b = a then uNval c a * c a d * (Bmat θ (eb a) W + (1 / 2) * Bmat θ (eb a) (eb d)) else 0) -
        (if d = a then uNval c a * c b a * (Bmat θ (eb a) W + (1 / 2) * Bmat θ (eb a) (eb b)) else 0) := by
      intro a b d
      have hlin : Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb d i)) =
          Bmat θ (eb a) W + (1 / 2) * Bmat θ (eb a) (eb b) + (1 / 2) * Bmat θ (eb a) (eb d) := by
        simp only [B_add_right, B_smul_right]; ring
      by_cases hb : b = a
      · subst b
        by_cases hd : d = a
        · subst d; simp [hc_diag]
        · rw [hB_self]; simp [hd, Ne.symm hd]
      · by_cases hd : d = a
        · subst d; rw [hB_self]; simp [hb, Ne.symm hb]
        · simp only [hb, hd, Ne.symm hb, Ne.symm hd, or_self, ↓reduceIte, sub_zero, hlin]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hFull6 : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m,
        uNval c a * c b d * (Bmat θ (eb a) W + (1 / 2) * Bmat θ (eb a) (eb b) + (1 / 2) * Bmat θ (eb a) (eb d))) =
        -2 * Ctot c ^ 2 * Bmat θ E W - 2 * Ctot c * sCeW - Ctot c * sCeE - sCCe := by
      have hpt : ∀ a b d : Fin m,
          uNval c a * c b d * (Bmat θ (eb a) W + (1 / 2) * Bmat θ (eb a) (eb b) + (1 / 2) * Bmat θ (eb a) (eb d)) =
          uNval c a * c b d * Bmat θ (eb a) W +
          (1 / 2) * (uNval c a * c b d * Bmat θ (eb a) (eb b)) +
          (1 / 2) * (uNval c a * c b d * Bmat θ (eb a) (eb d)) := fun a b d => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hA : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, uNval c a * c b d * Bmat θ (eb a) W) =
          -2 * Ctot c ^ 2 * Bmat θ E W - 2 * Ctot c * sCeW := by
        have hin : ∀ a : Fin m, (∑ b : Fin m, ∑ d : Fin m, uNval c a * c b d * Bmat θ (eb a) W) =
            2 * Ctot c * (uNval c a * Bmat θ (eb a) W) := fun a => by
          have : (∑ b : Fin m, ∑ d : Fin m, uNval c a * c b d * Bmat θ (eb a) W) =
              (∑ b : Fin m, ∑ d : Fin m, c b d) * (uNval c a * Bmat θ (eb a) W) := by
            simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
          rw [this, sum_c_double]
        simp_rw [hin, ← Finset.mul_sum]
        have hu : (∑ a : Fin m, uNval c a * Bmat θ (eb a) W) = -Ctot c * Bmat θ E W - sCeW := by
          rw [hB_E W]
          have h1 : ∀ a : Fin m, uNval c a * Bmat θ (eb a) W =
              -(Ctot c * Bmat θ (eb a) W) - Cdeg c a * Bmat θ (eb a) W := fun a => by unfold uNval; ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
        rw [hu]; ring
      have hB : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, uNval c a * c b d * Bmat θ (eb a) (eb b)) =
          -Ctot c * sCeE - sCCe := by
        have hin : ∀ a : Fin m, (∑ b : Fin m, ∑ d : Fin m, uNval c a * c b d * Bmat θ (eb a) (eb b)) =
            ∑ b : Fin m, uNval c a * Cdeg c b * Bmat θ (eb a) (eb b) := fun a =>
          Finset.sum_congr rfl fun b _ => by
            unfold Cdeg; rw [Finset.mul_sum, Finset.sum_mul]
        simp_rw [hin]
        have hexp : ∀ a b : Fin m, uNval c a * Cdeg c b * Bmat θ (eb a) (eb b) =
            -(Ctot c * (Cdeg c b * Bmat θ (eb b) (eb a))) - Cdeg c a * Cdeg c b * Bmat θ (eb a) (eb b) := fun a b => by
          unfold uNval; rw [B_symm θ (eb a) (eb b)]; ring
        simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        have hswap : (∑ a : Fin m, ∑ b : Fin m, Cdeg c b * Bmat θ (eb b) (eb a)) = sCeE := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum, ← B_sum_right]; rfl
        rw [hswap]; ring
      have hC : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, uNval c a * c b d * Bmat θ (eb a) (eb d)) =
          -Ctot c * sCeE - sCCe := by
        rw [← hB]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by rw [hc_symm b d]
      rw [hA, hB, hC]; ring
    have hSub1 : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m,
        if b = a then uNval c a * c a d * (Bmat θ (eb a) W + (1 / 2) * Bmat θ (eb a) (eb d)) else 0) =
        -Ctot c * sCeW - sC2eW - (1 / 2) * Ctot c * sce - (1 / 2) * scCe := by
      have hin : ∀ a : Fin m, (∑ b : Fin m, ∑ d : Fin m,
          if b = a then uNval c a * c a d * (Bmat θ (eb a) W + (1 / 2) * Bmat θ (eb a) (eb d)) else 0) =
          -(Ctot c * (Cdeg c a * Bmat θ (eb a) W)) - Cdeg c a ^ 2 * Bmat θ (eb a) W -
          (1 / 2) * Ctot c * (∑ d : Fin m, c a d * Bmat θ (eb a) (eb d)) -
          (1 / 2) * (∑ d : Fin m, c a d * Cdeg c a * Bmat θ (eb a) (eb d)) := fun a => by
        have hb : ∀ b : Fin m, (∑ d : Fin m,
            if b = a then uNval c a * c a d * (Bmat θ (eb a) W + (1 / 2) * Bmat θ (eb a) (eb d)) else 0) =
            if b = a then ∑ d : Fin m, uNval c a * c a d * (Bmat θ (eb a) W + (1 / 2) * Bmat θ (eb a) (eb d)) else 0 := fun b => by
          by_cases hba : b = a <;> simp [hba]
        simp_rw [hb]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hd : ∀ d : Fin m, uNval c a * c a d * (Bmat θ (eb a) W + (1 / 2) * Bmat θ (eb a) (eb d)) =
            -(Ctot c * (c a d * Bmat θ (eb a) W)) - Cdeg c a * (c a d * Bmat θ (eb a) W) -
            (1 / 2) * Ctot c * (c a d * Bmat θ (eb a) (eb d)) -
            (1 / 2) * (c a d * Cdeg c a * Bmat θ (eb a) (eb d)) := fun d => by unfold uNval; ring
        simp_rw [hd, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        unfold Cdeg; ring
      simp_rw [hin, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    have hSub2 : (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m,
        if d = a then uNval c a * c b a * (Bmat θ (eb a) W + (1 / 2) * Bmat θ (eb a) (eb b)) else 0) =
        -Ctot c * sCeW - sC2eW - (1 / 2) * Ctot c * sce - (1 / 2) * scCe := by
      rw [← hSub1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by rw [hc_symm b a]
    rw [hFull6, hSub1, hSub2]; ring
  have hT7 := T7_expand θ iW wp W_wing c hc_symm hc_diag
  dsimp only at hT7
  -- 4. Combine LHS and RHS: every term cancels identically!
  unfold spineQuadNorm
  dsimp only
  change (2 * XP * Ctot c) +
    (∑ a : Fin m, ∑ b : Fin m, if a = b then 0 else Bmat θ (y a) (y b)) +
    (∑ a : Fin m, ∑ b : Fin m, if a = b then 0 else uNval c b * Bmat θ (y a) (eb b)) +
    (∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m, c b d *
      (if a = b ∨ a = d then Bmat θ (y a) (eb a)
       else Bmat θ (y a) (fun i => W i + (1 / 2) * (eb a i + eb b i + eb d i)))) +
    ((1 / 4) * ∑ a : Fin m, ∑ b : Fin m, uNval c a * uNval c b * Bmat θ (eb a) (eb b)) +
    ((1 / 2) * ∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m,
      if a = b ∨ a = d then 0 else
        uNval c a * c b d * Bmat θ (eb a) (fun i => W i + (1 / 2) * (eb b i + eb d i))) +
    ((1 / 4) * ∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
      c a b * c p q * spineK7 θ iW wp W_wing a b p q) =
    (∑ a : Fin m, Cdeg c a * spineHNorm θ iW wp W_wing XP c alpha a) +
    (∑ a : Fin m, -Bmat θ (Uvec iW wp W_wing c alpha a) (Uvec iW wp W_wing c alpha a)) +
    ((1 / 4) * sumC2 + (1 / 2) * Ctot c ^ 2 + (1 / 4) * sumc2) * Bmat θ W W
  have hT7' :
      (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        c a b * c p q * spineK7 θ iW wp W_wing a b p q) =
      ((1 / 2) * Ctot c ^ 2 - (1 / 2) * sumC2 + (1 / 4) * sumc2) * Bmat θ W W +
      Ctot c * sCeW - scCeW + (1 / 4) * Ctot c * sce + (1 / 4) * sCCe - (1 / 4) * sccbd := hT7
  have hC0_eq : spineConst0 θ iW wp W_wing XP c alpha =
      XP - (1 / 2) * Ctot c * Bmat θ W W + (1 / 2) * syea + (1 / 8) * sce := rfl
  rw [Finset.sum_neg_distrib, hT2, hT3, hT4, hT5, hT6, hT7', hCH, hUU, hC0_eq]
  ring

/-- **Theorem 3B (MAIN THEOREM — Wannerer Conjecture 1.8 for the Infinite All-Rank
    Irreducible Euclidean Matroid Family `Spine_{m+2}(k; 2, ..., 2)`, ∀ m ≥ 2, ∀ k ≥ 2):**
    For EVERY rank `r = m + 2 ≥ 4` (`2 ≤ m`), EVERY spine size `k ≥ 2` (`m + 2 ≤ n`),
    EVERY strictly increasing planar arrangement `θ : Fin n → ℝ` spanning `< π`,
    EVERY injective placement `iW : Fin m → Fin n` of the `m` wing intersection lines,
    and ALL positive weights `wp, W_wing > 0`:
    on the primitive subspace `P²(Spine_{m+2}(k; 2, ..., 2))` (parameterized by `(XP, c, alpha)`
    satisfying `hc_symm`, `hc_diag`, `hsum`, and `hH : ∀ a, spineHNorm ... a = 0`):
      1. `0 ≤ spineQuadNorm θ iW wp W_wing XP c alpha`, and
      2. `spineQuadNorm θ iW wp W_wing XP c alpha = 0 ↔
            XP = 0 ∧ (∀ a b, c a b = 0) ∧ (∀ a, uNval c a = 0) ∧
            (∀ i ∈ PsetM iW, ∀ a, alpha i a = 0)`. -/
theorem wannerer_spine_all_rank_irreducible_hodge_riemann
    {n m : ℕ} (hm : 2 ≤ m) (hn : m + 2 ≤ n) (θ : Fin n → ℝ)
    (hθ_lt : ∀ i j : Fin n, i < j → θ i < θ j)
    (hθ_span : θ (finLast (by omega : 3 ≤ n)) - θ (fin0 (by omega : 3 ≤ n)) < Real.pi)
    {iW : Fin m → Fin n} (hiW : Function.Injective iW)
    {wp : Fin n → ℝ} {W_wing : Fin m → ℝ}
    (hwp : ∀ i, 0 < wp i) (hW_wing : ∀ a, 0 < W_wing a)
    {XP : ℝ} {c : Fin m → Fin m → ℝ}
    (hc_symm : ∀ a b, c a b = c b a) (hc_diag : ∀ a, c a a = 0)
    {alpha : Fin n → Fin m → ℝ}
    (hsum : ∀ i ∈ PsetM iW, (∑ a : Fin m, alpha i a) + Ctot c = 0)
    (hH : ∀ a : Fin m, spineHNorm θ iW wp W_wing XP c alpha a = 0) :
    0 ≤ spineQuadNorm θ iW wp W_wing XP c alpha ∧
    (spineQuadNorm θ iW wp W_wing XP c alpha = 0 ↔
      XP = 0 ∧ (∀ a b, c a b = 0) ∧ (∀ a, uNval c a = 0) ∧
      (∀ i ∈ PsetM iW, ∀ a, alpha i a = 0)) := by
  have hm1 : 1 ≤ m := by omega
  have hn3 : 3 ≤ n := by omega
  have hW_pos : ∀ i : Fin n, 0 < WextM iW wp W_wing i := WextM_pos hiW hwp hW_wing
  have hWW_pos : 0 < bilinForm (S_mat θ) (WextM iW wp W_wing) (WextM iW wp W_wing) :=
    bilinForm_S_pos_all hn3 θ hθ_lt hθ_span hW_pos
  obtain ⟨hC0, hU_orth⟩ :=
    spine_primitive_orthogonal hm1 θ iW wp W_wing XP c hc_symm hc_diag alpha hsum hH
  have hU_neg : ∀ a : Fin m,
      bilinForm (S_mat θ) (Uvec iW wp W_wing c alpha a) (Uvec iW wp W_wing c alpha a) ≤ 0 ∧
      (bilinForm (S_mat θ) (Uvec iW wp W_wing c alpha a) (Uvec iW wp W_wing c alpha a) = 0 ↔
        Uvec iW wp W_wing c alpha a = 0) := fun a =>
    planar_S_orthogonal_neg_def hn3 θ hθ_lt hθ_span hW_pos
      (by exact (B_symm θ _ _).trans (hU_orth a))
  have hmaster := spine_master_quad_identity θ iW wp W_wing XP c hc_symm hc_diag alpha hsum
  have hCH0 : (∑ a : Fin m, Cdeg c a * spineHNorm θ iW wp W_wing XP c alpha a) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hH a, mul_zero]
  rw [hCH0, zero_add] at hmaster
  have hU_term_nn : ∀ a : Fin m,
      0 ≤ -bilinForm (S_mat θ) (Uvec iW wp W_wing c alpha a) (Uvec iW wp W_wing c alpha a) :=
    fun a => neg_nonneg.mpr (hU_neg a).1
  have hsumU_nn : 0 ≤ ∑ a : Fin m,
      -bilinForm (S_mat θ) (Uvec iW wp W_wing c alpha a) (Uvec iW wp W_wing c alpha a) :=
    Finset.sum_nonneg fun a _ => hU_term_nn a
  have hC2_nn : 0 ≤ ∑ a : Fin m, Cdeg c a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hc2_nn : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, c a b ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hcoef_nn : 0 ≤ (1 / 4) * (∑ a : Fin m, Cdeg c a ^ 2) + (1 / 2) * Ctot c ^ 2 +
      (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, c a b ^ 2) := by
    have := sq_nonneg (Ctot c); linarith
  have hQ_nn : 0 ≤ spineQuadNorm θ iW wp W_wing XP c alpha := by
    rw [hmaster]
    exact add_nonneg hsumU_nn (mul_nonneg hcoef_nn hWW_pos.le)
  refine ⟨hQ_nn, ⟨fun hQ0 => ?_, ?_⟩⟩
  · rw [hQ0] at hmaster
    have hWterm_nn : 0 ≤ ((1 / 4) * (∑ a : Fin m, Cdeg c a ^ 2) + (1 / 2) * Ctot c ^ 2 +
        (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, c a b ^ 2)) *
        bilinForm (S_mat θ) (WextM iW wp W_wing) (WextM iW wp W_wing) :=
      mul_nonneg hcoef_nn hWW_pos.le
    have hsumU_0 : (∑ a : Fin m,
        -bilinForm (S_mat θ) (Uvec iW wp W_wing c alpha a) (Uvec iW wp W_wing c alpha a)) = 0 := by
      linarith
    have hWterm_0 : ((1 / 4) * (∑ a : Fin m, Cdeg c a ^ 2) + (1 / 2) * Ctot c ^ 2 +
        (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, c a b ^ 2)) *
        bilinForm (S_mat θ) (WextM iW wp W_wing) (WextM iW wp W_wing) = 0 := by
      linarith
    have hcoef_0 : (1 / 4) * (∑ a : Fin m, Cdeg c a ^ 2) + (1 / 2) * Ctot c ^ 2 +
        (1 / 4) * (∑ a : Fin m, ∑ b : Fin m, c a b ^ 2) = 0 :=
      (mul_eq_zero.mp hWterm_0).resolve_right (ne_of_gt hWW_pos)
    have hc2_0 : (∑ a : Fin m, ∑ b : Fin m, c a b ^ 2) = 0 := by
      have := sq_nonneg (Ctot c); linarith
    have hc0 : ∀ a b : Fin m, c a b = 0 := by
      intro a b
      have ha0 : (∑ b' : Fin m, c a b' ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
          Finset.sum_nonneg fun b' _ => sq_nonneg _).mp hc2_0 a (Finset.mem_univ a)
      have hab0 : c a b ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => sq_nonneg _).mp ha0 b (Finset.mem_univ b)
      exact sq_eq_zero_iff.mp hab0
    have hCdeg0 : ∀ a : Fin m, Cdeg c a = 0 := fun a => by
      unfold Cdeg; exact Finset.sum_eq_zero fun b _ => hc0 a b
    have hCtot0 : Ctot c = 0 := by
      unfold Ctot; rw [Finset.sum_eq_zero fun a _ => hCdeg0 a, mul_zero]
    have huN0 : ∀ a : Fin m, uNval c a = 0 := fun a => by
      unfold uNval; rw [hCtot0, hCdeg0 a]; ring
    have hU0 : ∀ a : Fin m, Uvec iW wp W_wing c alpha a = 0 := fun a => by
      have ha_neg : -bilinForm (S_mat θ) (Uvec iW wp W_wing c alpha a) (Uvec iW wp W_wing c alpha a) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => hU_term_nn a').mp hsumU_0 a (Finset.mem_univ a)
      exact (hU_neg a).2.mp (neg_eq_zero.mp ha_neg)
    have halpha0 : ∀ i ∈ PsetM iW, ∀ a : Fin m, alpha i a = 0 := by
      intro i hi a
      have hUi := congrFun (hU0 a) i
      simp only [Uvec, yVec, hi, ↓reduceIte, hCdeg0 a, huN0 a, hc0, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Pi.zero_apply] at hUi
      exact (mul_eq_zero.mp hUi).resolve_left (ne_of_gt (hwp i))
    have hy0 : ∀ a : Fin m, yVec iW wp alpha a = 0 := fun a => by
      funext i
      unfold yVec
      by_cases hi : i ∈ PsetM iW
      · simp [hi, halpha0 i hi a]
      · simp [hi]
    have hXP0 : XP = 0 := by
      unfold spineConst0 at hC0
      have hB_y0 : (∑ b : Fin m, bilinForm (S_mat θ) (yVec iW wp alpha b) (wingVec iW W_wing b)) = 0 :=
        Finset.sum_eq_zero fun b _ => by rw [hy0 b]; unfold bilinForm; simp
      have hcB0 : (∑ b : Fin m, ∑ d : Fin m,
          c b d * bilinForm (S_mat θ) (wingVec iW W_wing b) (wingVec iW W_wing d)) = 0 :=
        Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => by rw [hc0 b d, zero_mul]
      rw [hCtot0, hB_y0, hcB0] at hC0
      linarith
    exact ⟨hXP0, hc0, huN0, halpha0⟩
  · rintro ⟨rfl, hc0, huN0, halpha0⟩
    have hCdeg0 : ∀ a : Fin m, Cdeg c a = 0 := fun a => by
      unfold Cdeg; exact Finset.sum_eq_zero fun b _ => hc0 a b
    have hCtot0 : Ctot c = 0 := by
      unfold Ctot; rw [Finset.sum_eq_zero fun a _ => hCdeg0 a, mul_zero]
    have hy0 : ∀ a : Fin m, yVec iW wp alpha a = 0 := fun a => by
      funext i
      unfold yVec
      by_cases hi : i ∈ PsetM iW
      · simp [hi, halpha0 i hi a]
      · simp [hi]
    have hU0 : ∀ a : Fin m, Uvec iW wp W_wing c alpha a = 0 := fun a => by
      funext i
      simp [Uvec, hy0 a, hCdeg0 a, huN0 a, hc0]
    rw [hmaster]
    have h1 : (∑ a : Fin m,
        -bilinForm (S_mat θ) (Uvec iW wp W_wing c alpha a) (Uvec iW wp W_wing c alpha a)) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hU0 a]; unfold bilinForm; simp
    have h2 : (∑ a : Fin m, Cdeg c a ^ 2) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hCdeg0 a]; ring
    have h3 : (∑ a : Fin m, ∑ b : Fin m, c a b ^ 2) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [hc0 a b]; ring
    rw [h1, h2, h3, hCtot0]; ring

end AllRankMasterIdentityAndMainTheorem

end WannererAllRankIrreducibleSpine

#print axioms WannererAllRankIrreducibleSpine.spine_nonH_unique_param_norm
#print axioms WannererAllRankIrreducibleSpine.spine_nonH_unique_param
#print axioms WannererAllRankIrreducibleSpine.spine_hyperplane_shift_const
#print axioms WannererAllRankIrreducibleSpine.spine_primitive_orthogonal
#print axioms WannererAllRankIrreducibleSpine.spine_master_quad_identity
#print axioms WannererAllRankIrreducibleSpine.wannerer_spine_all_rank_irreducible_hodge_riemann
