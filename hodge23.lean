/-
  hodge23.lean (WannererDoubleInfinite)

  Self-contained Lean 4 + Mathlib4 proof of Wannerer Conjecture 1.8 (arXiv:2504.16678)
  for the ENTIRE DOUBLE-INFINITE FAMILY of non-Boolean rank-4 Euclidean matroids
    U_{2,m₁} ⊕ U_{2,m₂}   (ALL m₁ ≥ 3, ALL m₂ ≥ 3, ALL ordered planar angles
                           θ₁, θ₂ spanning < π, ALL positive weights u ∈ ℝ_{>0}^{m₁},
                           z ∈ ℝ_{>0}^{m₂}),
  importing the cyclic Sturm–Liouville inverse T_m(θ) · S_m(θ) = I_m and Doob h-transform
  Lorentzian decomposition directly from `hodge16.lean`:

    1. Exact 1D Lagrange and 2D tensor-Lagrange 4-block explicit sum-of-squares
       identity (pure finite sums — zero eigenvalues, zero square roots).
    2. Direct cyclic symmetry `T_mᵀ = T_m`, right inverse `S_m · T_m = I_m`, and
       exact symmetric pullback `∑ Y S₁ Y S₂ = ∑ V (-T₁) V (-T₂)` for `V = S₁ Y S₂`.
    3. Exact 5-block positive SOS decomposition of
         `L₁(y₁)² L₂(y₂)² · Q(x_{P₁}, x_{P₂}, X)`
       on the `(m₁ - 1)(m₂ - 1) + 1`-dimensional primitive space `P²(U_{2,m₁} ⊕ U_{2,m₂})`.
    4. Strict Hodge–Riemann positivity `Q ≥ 0` with `Q = 0 ↔ x_{P₁} = 0 ∧ x_{P₂} = 0 ∧ X = 0`.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib
import hodge16

open scoped BigOperators
open WannererAllM

namespace WannererDoubleInfinite

/-! ============================================================================
    SECTION 1 — PURE FINITE-SUM 1D & 2D TENSOR-LAGRANGE SOS IDENTITIES
    ============================================================================ -/

section TensorLagrangeSOS

/-- Exact 1D weighted Lagrange identity over `Fin n`. -/
private lemma lagrange_1d {n : ℕ} (W c a : Fin n → ℝ) :
    (∑ p : Fin n, ∑ q : Fin n, W p * W q * (c p * a q - c q * a p) ^ 2) =
      2 * ((∑ p : Fin n, W p * c p ^ 2) * (∑ q : Fin n, W q * a q ^ 2) -
        (∑ p : Fin n, W p * c p * a p) ^ 2) := by
  have hexp : ∀ p q : Fin n,
      W p * W q * (c p * a q - c q * a p) ^ 2 =
        (W p * c p ^ 2) * (W q * a q ^ 2) + (W p * a p ^ 2) * (W q * c q ^ 2) -
          (2 * (W p * c p * a p)) * (W q * c q * a q) := fun p q => by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- **Exact 2D Tensor-Lagrange 4-Block Explicit Sum-of-Squares Identity:**
    For arbitrary weights `W₁, W₂`, vectors `c₁, c₂`, matrix `A`, and scalars `Q_u, Q_z`,
    `(Q_u + B₁)(Q_z + B₂) S_{A²} - (Q_z + B₂) S_{c₁A} - (Q_u + B₁) S_{c₂A} + S_{c₁c₂A}`
    splits identically into `T₁ + T₂ + T₃ + T₄` (four explicit weighted sums of squares). -/
theorem tensor_lagrange_sos {n1 n2 : ℕ}
    (W1 : Fin n1 → ℝ) (W2 : Fin n2 → ℝ)
    (c1 : Fin n1 → ℝ) (c2 : Fin n2 → ℝ)
    (A : Fin n1 → Fin n2 → ℝ) (Qu Qz : ℝ) :
    let B1 : ℝ := ∑ r : Fin n1, W1 r * c1 r ^ 2
    let B2 : ℝ := ∑ p : Fin n2, W2 p * c2 p ^ 2
    let S_A2 : ℝ := ∑ r : Fin n1, ∑ p : Fin n2, W1 r * W2 p * A r p ^ 2
    let S_c1A : ℝ := ∑ p : Fin n2, W2 p * (∑ r : Fin n1, W1 r * c1 r * A r p) ^ 2
    let S_c2A : ℝ := ∑ r : Fin n1, W1 r * (∑ p : Fin n2, W2 p * c2 p * A r p) ^ 2
    let S_c1c2A : ℝ := (∑ r : Fin n1, ∑ p : Fin n2, W1 r * W2 p * c1 r * c2 p * A r p) ^ 2
    let T1 : ℝ := Qu * Qz * S_A2
    let T2 : ℝ := (Qu / 2) * ∑ r : Fin n1, ∑ p : Fin n2, ∑ q : Fin n2,
      W1 r * W2 p * W2 q * (c2 p * A r q - c2 q * A r p) ^ 2
    let T3 : ℝ := (Qz / 2) * ∑ r : Fin n1, ∑ s : Fin n1, ∑ p : Fin n2,
      W1 r * W1 s * W2 p * (c1 r * A s p - c1 s * A r p) ^ 2
    let T4 : ℝ := (1 / 4 : ℝ) * ∑ r : Fin n1, ∑ s : Fin n1, ∑ p : Fin n2, ∑ q : Fin n2,
      W1 r * W1 s * W2 p * W2 q *
        (c1 r * c2 p * A s q - c1 r * c2 q * A s p - c1 s * c2 p * A r q + c1 s * c2 q * A r p) ^ 2
    (Qu + B1) * (Qz + B2) * S_A2 - (Qz + B2) * S_c1A - (Qu + B1) * S_c2A + S_c1c2A =
      T1 + T2 + T3 + T4 := by
  dsimp only
  set B1 : ℝ := ∑ r : Fin n1, W1 r * c1 r ^ 2
  set B2 : ℝ := ∑ p : Fin n2, W2 p * c2 p ^ 2
  set S_A2 : ℝ := ∑ r : Fin n1, ∑ p : Fin n2, W1 r * W2 p * A r p ^ 2
  set S_c1A : ℝ := ∑ p : Fin n2, W2 p * (∑ r : Fin n1, W1 r * c1 r * A r p) ^ 2
  set S_c2A : ℝ := ∑ r : Fin n1, W1 r * (∑ p : Fin n2, W2 p * c2 p * A r p) ^ 2
  set S_c1c2A : ℝ := (∑ r : Fin n1, ∑ p : Fin n2, W1 r * W2 p * c1 r * c2 p * A r p) ^ 2
  have hT2_sum :
      (∑ r : Fin n1, ∑ p : Fin n2, ∑ q : Fin n2,
        W1 r * W2 p * W2 q * (c2 p * A r q - c2 q * A r p) ^ 2) =
      2 * (B2 * S_A2 - S_c2A) := by
    have hinner : ∀ r : Fin n1,
        (∑ p : Fin n2, ∑ q : Fin n2, W1 r * W2 p * W2 q * (c2 p * A r q - c2 q * A r p) ^ 2) =
        2 * (B2 * (∑ q : Fin n2, W1 r * W2 q * A r q ^ 2) -
          W1 r * (∑ p : Fin n2, W2 p * c2 p * A r p) ^ 2) := by
      intro r
      have hpull :
          (∑ p : Fin n2, ∑ q : Fin n2, W1 r * W2 p * W2 q * (c2 p * A r q - c2 q * A r p) ^ 2) =
          W1 r * (∑ p : Fin n2, ∑ q : Fin n2, W2 p * W2 q * (c2 p * A r q - c2 q * A r p) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hpull, lagrange_1d W2 c2 (A r)]
      have hW1q : W1 r * (∑ q : Fin n2, W2 q * A r q ^ 2) = ∑ q : Fin n2, W1 r * W2 q * A r q ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      dsimp only [B2]
      rw [← hW1q]
      ring
    simp_rw [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  have hT3_sum :
      (∑ r : Fin n1, ∑ s : Fin n1, ∑ p : Fin n2,
        W1 r * W1 s * W2 p * (c1 r * A s p - c1 s * A r p) ^ 2) =
      2 * (B1 * S_A2 - S_c1A) := by
    have hcomm :
        (∑ r : Fin n1, ∑ s : Fin n1, ∑ p : Fin n2,
          W1 r * W1 s * W2 p * (c1 r * A s p - c1 s * A r p) ^ 2) =
        ∑ p : Fin n2, ∑ r : Fin n1, ∑ s : Fin n1,
          W1 r * W1 s * W2 p * (c1 r * A s p - c1 s * A r p) ^ 2 := by
      conv_lhs =>
        arg 2; ext r
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hcomm]
    have hinner : ∀ p : Fin n2,
        (∑ r : Fin n1, ∑ s : Fin n1, W1 r * W1 s * W2 p * (c1 r * A s p - c1 s * A r p) ^ 2) =
        2 * (B1 * (∑ s : Fin n1, W1 s * W2 p * A s p ^ 2) -
          W2 p * (∑ r : Fin n1, W1 r * c1 r * A r p) ^ 2) := by
      intro p
      have hpull :
          (∑ r : Fin n1, ∑ s : Fin n1, W1 r * W1 s * W2 p * (c1 r * A s p - c1 s * A r p) ^ 2) =
          W2 p * (∑ r : Fin n1, ∑ s : Fin n1, W1 r * W1 s * (c1 r * A s p - c1 s * A r p) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hpull, lagrange_1d W1 c1 (fun s => A s p)]
      have hW2s : W2 p * (∑ s : Fin n1, W1 s * A s p ^ 2) = ∑ s : Fin n1, W1 s * W2 p * A s p ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      dsimp only [B1]
      rw [← hW2s]
      ring
    simp_rw [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hSA2' : (∑ p : Fin n2, ∑ s : Fin n1, W1 s * W2 p * A s p ^ 2) = S_A2 := by
      rw [Finset.sum_comm]
    rw [hSA2']
  have hT4_sum :
      (∑ r : Fin n1, ∑ s : Fin n1, ∑ p : Fin n2, ∑ q : Fin n2,
        W1 r * W1 s * W2 p * W2 q *
          (c1 r * c2 p * A s q - c1 r * c2 q * A s p - c1 s * c2 p * A r q + c1 s * c2 q * A r p) ^ 2) =
      4 * (B1 * B2 * S_A2 - B1 * S_c2A - B2 * S_c1A + S_c1c2A) := by
    let b : Fin n2 → Fin n2 → Fin n1 → ℝ := fun p q r => c2 p * A r q - c2 q * A r p
    let g : Fin n2 → ℝ := fun p => ∑ r : Fin n1, W1 r * c1 r * A r p
    have hreord :
        (∑ r : Fin n1, ∑ s : Fin n1, ∑ p : Fin n2, ∑ q : Fin n2,
          W1 r * W1 s * W2 p * W2 q *
            (c1 r * c2 p * A s q - c1 r * c2 q * A s p - c1 s * c2 p * A r q + c1 s * c2 q * A r p) ^ 2) =
        ∑ p : Fin n2, ∑ q : Fin n2, W2 p * W2 q *
          (∑ r : Fin n1, ∑ s : Fin n1, W1 r * W1 s * (c1 r * b p q s - c1 s * b p q r) ^ 2) := by
      have hstep1 :
          (∑ r : Fin n1, ∑ s : Fin n1, ∑ p : Fin n2, ∑ q : Fin n2,
            W1 r * W1 s * W2 p * W2 q *
              (c1 r * c2 p * A s q - c1 r * c2 q * A s p - c1 s * c2 p * A r q + c1 s * c2 q * A r p) ^ 2) =
          ∑ p : Fin n2, ∑ q : Fin n2, ∑ r : Fin n1, ∑ s : Fin n1,
            W2 p * W2 q * (W1 r * W1 s * (c1 r * b p q s - c1 s * b p q r) ^ 2) := by
        have hpt : ∀ r s p q,
            W1 r * W1 s * W2 p * W2 q *
              (c1 r * c2 p * A s q - c1 r * c2 q * A s p - c1 s * c2 p * A r q + c1 s * c2 q * A r p) ^ 2 =
            W2 p * W2 q * (W1 r * W1 s * (c1 r * b p q s - c1 s * b p q r) ^ 2) := by
          intro r s p q; dsimp only [b]; ring
        simp_rw [hpt]
        conv_lhs =>
          arg 2; ext r
          rw [Finset.sum_comm]
          arg 2; ext p
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
      rw [hstep1]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
    rw [hreord]
    have hstep2 : ∀ p q : Fin n2,
        W2 p * W2 q *
          (∑ r : Fin n1, ∑ s : Fin n1, W1 r * W1 s * (c1 r * b p q s - c1 s * b p q r) ^ 2) =
        2 * B1 * (∑ r : Fin n1, W1 r * W2 p * W2 q * (c2 p * A r q - c2 q * A r p) ^ 2) -
          2 * (W2 p * W2 q * (c2 p * g q - c2 q * g p) ^ 2) := by
      intro p q
      rw [lagrange_1d W1 c1 (b p q)]
      have hgb : (∑ r : Fin n1, W1 r * c1 r * b p q r) = c2 p * g q - c2 q * g p := by
        dsimp only [b, g]
        have hpt : ∀ r : Fin n1,
            W1 r * c1 r * (c2 p * A r q - c2 q * A r p) =
            c2 p * (W1 r * c1 r * A r q) - c2 q * (W1 r * c1 r * A r p) := fun r => by ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hpull : W2 p * W2 q * (∑ r : Fin n1, W1 r * b p q r ^ 2) =
          ∑ r : Fin n1, W1 r * W2 p * W2 q * (c2 p * A r q - c2 q * A r p) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by dsimp only [b]; ring
      rw [hgb]
      dsimp only [B1]
      rw [← hpull]
      ring
    simp_rw [hstep2, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hfirst :
        (∑ p : Fin n2, ∑ q : Fin n2, ∑ r : Fin n1,
          W1 r * W2 p * W2 q * (c2 p * A r q - c2 q * A r p) ^ 2) =
        2 * (B2 * S_A2 - S_c2A) := by
      rw [← hT2_sum]
      conv_lhs =>
        arg 2; ext p
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    have hsecond :
        (∑ p : Fin n2, ∑ q : Fin n2, W2 p * W2 q * (c2 p * g q - c2 q * g p) ^ 2) =
        2 * (B2 * S_c1A - S_c1c2A) := by
      rw [lagrange_1d W2 c2 g]
      have hsc : (∑ p : Fin n2, W2 p * c2 p * g p) =
          ∑ r : Fin n1, ∑ p : Fin n2, W1 r * W2 p * c1 r * c2 p * A r p := by
        dsimp only [g]
        have hpt : ∀ p : Fin n2, W2 p * c2 p * (∑ r : Fin n1, W1 r * c1 r * A r p) =
            ∑ r : Fin n1, W1 r * W2 p * c1 r * c2 p * A r p := fun p => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        simp_rw [hpt]
        rw [Finset.sum_comm]
      rw [hsc]
    rw [hfirst, hsecond]
    ring
  rw [hT2_sum, hT3_sum, hT4_sum]
  ring

end TensorLagrangeSOS

/-! ============================================================================
    SECTION 2 — SYMMETRY, MATRIX-KERNEL DOOB FRAME & NON-DEGENERACY
                (BUILT DIRECTLY ON TOP OF `hodge16.lean`)
    ============================================================================ -/

section DoobKernelBridge

private lemma cycNext_cycPrev' {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycNext hm (cycPrev hm i) = i := by
  ext
  simp only [cycNext, cycPrev]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
        show m - 1 + 1 = m by omega, Nat.mod_self]
  · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.val - 1 < m),
        show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

private lemma cycPrev_cycNext' {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycPrev hm (cycNext hm i) = i := by
  ext
  simp only [cycNext, cycPrev]
  have hi := i.isLt
  by_cases h1 : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h1, show i.val + 1 + m - 1 = i.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hlast : i.val = m - 1 := by omega
    rw [hlast, show m - 1 + 1 = m by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : m - 1 < m)]

private lemma cycNext_ne_cycPrev' {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycNext hm i ≠ cycPrev hm i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycNext, cycPrev] at hv
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m),
        Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv; omega
  · by_cases h1 : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1, show i.val + m - 1 = (i.val - 1) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m)] at hv; omega
    · have hlast : i.val = m - 1 := by omega
      rw [hlast, show m - 1 + 1 = m by omega, Nat.mod_self,
          show m - 1 + m - 1 = (m - 2) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : m - 2 < m)] at hv; omega

private lemma S_symm {m : ℕ} (θ : Fin m → ℝ) (i j : Fin m) :
    S_mat θ i j = S_mat θ j i := by
  simp only [S_mat, Matrix.of_apply]
  rw [← neg_sub (θ j) (θ i), Real.sin_neg, abs_neg]

private lemma S_transpose {m : ℕ} (θ : Fin m → ℝ) :
    (S_mat θ).transpose = S_mat θ := by
  ext i j; exact S_symm θ j i

private lemma T_transpose {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) :
    (T_mat hm θ).transpose = T_mat hm θ := by
  ext i j
  simp only [Matrix.transpose_apply, T_mat, Matrix.of_apply]
  by_cases h1 : i = j
  · subst h1; simp
  · have h1' : j ≠ i := Ne.symm h1
    by_cases h2 : i = cycNext hm j
    · subst h2
      have hp : cycPrev hm (cycNext hm j) = j := cycPrev_cycNext' hm j
      have hne : j ≠ cycNext hm (cycNext hm j) := by
        intro h
        have h' := congrArg (cycPrev hm) h
        rw [cycPrev_cycNext' hm] at h'
        exact cycNext_ne_cycPrev' hm j h'.symm
      simp [h1, h1', hne, hp]
    · by_cases h3 : i = cycPrev hm j
      · subst h3
        have hn : cycNext hm (cycPrev hm j) = j := cycNext_cycPrev' hm j
        simp [h1, h1', h2, hn]
      · have h2' : j ≠ cycNext hm i := fun h => h3 (by rw [h, cycPrev_cycNext' hm])
        have h3' : j ≠ cycPrev hm i := fun h => h2 (by rw [h, cycNext_cycPrev' hm])
        simp [h1, h1', h2, h3, h2', h3']

private lemma S_mul_T_eq_one {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi) :
    S_mat θ * T_mat hm θ = 1 := by
  have h := congrArg Matrix.transpose (T_mul_S_eq_one hm θ hθ_lt hθ_span)
  rw [Matrix.transpose_mul, Matrix.transpose_one, S_transpose, T_transpose hm θ] at h
  exact h

private lemma θ_mono' {m : ℕ} (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j) {i j : Fin m} (hij : i ≤ j) :
    θ i ≤ θ j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hθ_lt i j hlt).le

private lemma sin_gap_pos' {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi) (k : Fin m) :
    0 < Real.sin (gap hm θ k) := by
  unfold gap
  split_ifs with h
  · have hlt : θ k < θ ⟨k.val + 1, h⟩ := hθ_lt k ⟨k.val + 1, h⟩ (by simp [Fin.lt_def])
    have h0 : θ (fin0 hm) ≤ θ k := θ_mono' θ hθ_lt (by simp [Fin.le_def, fin0])
    have h1 : θ ⟨k.val + 1, h⟩ ≤ θ (finLast hm) :=
      θ_mono' θ hθ_lt (by simp only [Fin.le_def, finLast]; omega)
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · have hk : k = finLast hm := by
      ext; simp only [finLast]; have := k.isLt; omega
    rw [hk]
    have hpos : θ (fin0 hm) < θ (finLast hm) :=
      hθ_lt (fin0 hm) (finLast hm) (by simp only [Fin.lt_def, fin0, finLast]; omega)
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma zGround_pos' {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    {k : Fin m} (hk : 0 < k.val) :
    0 < zGround hm θ k := by
  unfold zGround
  have h1 : θ (fin0 hm) < θ k := hθ_lt (fin0 hm) k (by simp [Fin.lt_def, fin0, hk])
  have h2 : θ k ≤ θ (finLast hm) :=
    θ_mono' θ hθ_lt (by simp only [Fin.le_def, finLast]; have := k.isLt; omega)
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma bilinForm_S_pos' {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    0 < bilinForm (S_mat θ) w w := by
  unfold bilinForm
  have hnn : ∀ i : Fin m, 0 ≤ ∑ j : Fin m, w i * S_mat θ i j * w j := fun i =>
    Finset.sum_nonneg fun j _ => by
      have hs : 0 ≤ S_mat θ i j := abs_nonneg _
      have hwi := hw i; have hwj := hw j; positivity
  have hterm : 0 < ∑ j : Fin m, w (fin0 hm) * S_mat θ (fin0 hm) j * w j := by
    have hnnj : ∀ j : Fin m, 0 ≤ w (fin0 hm) * S_mat θ (fin0 hm) j * w j := fun j => by
      have hs : 0 ≤ S_mat θ (fin0 hm) j := abs_nonneg _
      have hw0 := hw (fin0 hm); have hwj := hw j; positivity
    have h1pos : 0 < w (fin0 hm) * S_mat θ (fin0 hm) (fin1 hm) * w (fin1 hm) := by
      have hgap0 := sin_gap_pos' hm θ hθ_lt hθ_span (fin0 hm)
      have hg0 : gap hm θ (fin0 hm) = θ (fin1 hm) - θ (fin0 hm) := by
        unfold gap
        have hlt : (fin0 hm).val + 1 < m := by simp only [fin0]; omega
        simp only [hlt, ↓reduceDIte]
        have hidx : (⟨(fin0 hm).val + 1, hlt⟩ : Fin m) = fin1 hm := by ext; simp [fin0, fin1]
        rw [hidx]
      have hS01 : S_mat θ (fin0 hm) (fin1 hm) = Real.sin (gap hm θ (fin0 hm)) := by
        simp only [S_mat, Matrix.of_apply]
        rw [← neg_sub (θ (fin1 hm)) (θ (fin0 hm)), Real.sin_neg, abs_neg, ← hg0, abs_of_pos hgap0]
      rw [hS01]
      have hw0 := hw (fin0 hm); have hw1 := hw (fin1 hm); positivity
    exact lt_of_lt_of_le h1pos (Finset.single_le_sum (fun j _ => hnnj j) (Finset.mem_univ _))
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ _))

/-- Explicit `(m - 1)` positive weights `W_r > 0` of the Doob `h`-transform frame. -/
noncomputable def doobW {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) : Fin ((m - 2) + 1) → ℝ :=
  Fin.lastCases 1 fun j =>
    zGround hm θ (k1 hm j) * zGround hm θ (k2 hm j) / (2 * Real.sin (gap hm θ (k1 hm j)))

/-- Explicit `(m - 1) × m` linear-functional kernel `F_{r, a}` representing `B_pos`. -/
noncomputable def doobMat {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) :
    Fin ((m - 2) + 1) → Fin m → ℝ :=
  Fin.lastCases
    (fun a =>
      (if a = fin0 hm then (cotR (gap hm θ (fin0 hm)) + cotR (gap hm θ (finLast hm)) + 2) / 4 else 0) +
      (if a = fin1 hm then -(1 / 2 : ℝ) * (zGround hm θ (fin1 hm))⁻¹ else 0) +
      (if a = finLast hm then -(1 / 2 : ℝ) * (zGround hm θ (finLast hm))⁻¹ else 0))
    (fun j a =>
      (if a = k1 hm j then (zGround hm θ (k1 hm j))⁻¹ else 0) +
      (if a = k2 hm j then -(zGround hm θ (k2 hm j))⁻¹ else 0))

/-- Explicit `m`-vector `L_a` representing `L_neg`. -/
noncomputable def lNegVec {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) (a : Fin m) : ℝ :=
  (if a = fin0 hm then (cotR (gap hm θ (fin0 hm)) + cotR (gap hm θ (finLast hm)) - 2) / 4 else 0) +
  (if a = fin1 hm then -(1 / 2 : ℝ) * (zGround hm θ (fin1 hm))⁻¹ else 0) +
  (if a = finLast hm then -(1 / 2 : ℝ) * (zGround hm θ (finLast hm))⁻¹ else 0)

private lemma doobW_pos {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    (r : Fin ((m - 2) + 1)) : 0 < doobW hm θ r := by
  refine Fin.lastCases ?_ ?_ r
  · simp only [doobW, Fin.lastCases_last]; norm_num
  · intro j
    simp only [doobW, Fin.lastCases_castSucc]
    have hz1 := zGround_pos' hm θ hθ_lt hθ_span (k := k1 hm j) (by simp [k1])
    have hz2 := zGround_pos' hm θ hθ_lt hθ_span (k := k2 hm j) (by simp [k2])
    have hsg := sin_gap_pos' hm θ hθ_lt hθ_span (k1 hm j)
    positivity

private lemma lNegVec_dot {m : ℕ} (hm : 3 ≤ m) (θ v : Fin m → ℝ) :
    (∑ a : Fin m, lNegVec hm θ a * v a) = L_neg hm θ v := by
  unfold lNegVec L_neg
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, div_eq_mul_inv]
  ring

private lemma doobMat_dot_last {m : ℕ} (hm : 3 ≤ m) (θ v : Fin m → ℝ) :
    (∑ a : Fin m, doobMat hm θ (Fin.last (m - 2)) a * v a) =
      ((cotR (gap hm θ (fin0 hm)) + cotR (gap hm θ (finLast hm))) / 2 + 1) / 2 * v (fin0 hm) -
        (v (fin1 hm) / zGround hm θ (fin1 hm) + v (finLast hm) / zGround hm θ (finLast hm)) / 2 := by
  unfold doobMat
  simp only [Fin.lastCases_last, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, div_eq_mul_inv]
  ring

private lemma doobMat_dot_castSucc {m : ℕ} (hm : 3 ≤ m) (θ v : Fin m → ℝ) (j : Fin (m - 2)) :
    (∑ a : Fin m, doobMat hm θ j.castSucc a * v a) =
      v (k1 hm j) / zGround hm θ (k1 hm j) - v (k2 hm j) / zGround hm θ (k2 hm j) := by
  unfold doobMat
  simp only [Fin.lastCases_castSucc, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, div_eq_mul_inv]
  ring

private lemma B_pos_eq_doobSum {m : ℕ} (hm : 3 ≤ m) (θ y v : Fin m → ℝ) :
    B_pos hm θ y v =
      ∑ r : Fin ((m - 2) + 1),
        doobW hm θ r * (∑ a : Fin m, doobMat hm θ r a * y a) *
          (∑ a : Fin m, doobMat hm θ r a * v a) := by
  rw [Fin.sum_univ_castSucc]
  simp only [doobW, Fin.lastCases_last, Fin.lastCases_castSucc, one_mul,
    doobMat_dot_last, doobMat_dot_castSucc]
  unfold B_pos
  rfl

private lemma bilinForm_S_eq_doob {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    (x y : Fin m → ℝ) :
    bilinForm (S_mat θ) x y =
      L_neg hm θ ((S_mat θ).mulVec x) * L_neg hm θ ((S_mat θ).mulVec y) -
        B_pos hm θ ((S_mat θ).mulVec x) ((S_mat θ).mulVec y) := by
  let u := (S_mat θ).mulVec x
  let v := (S_mat θ).mulVec y
  have hTv : (T_mat hm θ).mulVec v = y := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, T_mul_S_eq_one hm θ hθ_lt hθ_span, Matrix.one_mulVec]
  have hpull : bilinForm (S_mat θ) x y = -bilinForm (-T_mat hm θ) u v := by
    have h1 : bilinForm (-T_mat hm θ) u v = -∑ i : Fin m, u i * y i := by
      unfold bilinForm
      have hinner : ∀ i : Fin m,
          (∑ j : Fin m, u i * (-T_mat hm θ) i j * v j) = -(u i * y i) := by
        intro i
        have hTv_i : (∑ j : Fin m, T_mat hm θ i j * v j) = y i := by
          simpa [Matrix.mulVec, dotProduct] using congrFun hTv i
        rw [← hTv_i, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp only [Matrix.neg_apply]; ring
      simp_rw [hinner, Finset.sum_neg_distrib]
    have h2 : (∑ i : Fin m, u i * y i) = bilinForm (S_mat θ) x y := by
      unfold bilinForm
      have hu : ∀ i : Fin m, u i * y i = ∑ j : Fin m, x j * S_mat θ j i * y i := by
        intro i
        dsimp only [u]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [S_symm θ i j]; ring
      simp_rw [hu]
      rw [Finset.sum_comm]
    rw [h1, h2, neg_neg]
  rw [hpull, neg_T_bilin_lorentzian_decomp hm θ hθ_lt hθ_span u v]
  ring

private lemma doob_frame_nondeg {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    {v : Fin m → ℝ}
    (hF : ∀ r : Fin ((m - 2) + 1), (∑ a : Fin m, doobMat hm θ r a * v a) = 0)
    (hL : L_neg hm θ v = 0) :
    v = 0 := by
  let u : Fin m → ℝ := fun k => v k / zGround hm θ k
  have hplus := hF (Fin.last (m - 2))
  rw [doobMat_dot_last] at hplus
  unfold L_neg at hL
  have hv0 : v (fin0 hm) = 0 := by linarith
  have hs0 : (u (fin1 hm) + u (finLast hm)) / 2 = 0 := by
    dsimp only [u]; rw [hv0, mul_zero, zero_sub] at hplus; linarith
  have hstep : ∀ j : Fin (m - 2), u (k1 hm j) = u (k2 hm j) := by
    intro j
    have hj := hF j.castSucc
    rw [doobMat_dot_castSucc] at hj
    exact sub_eq_zero.mp hj
  have hall_u : ∀ j : ℕ, (hj : j + 1 < m) → u ⟨j + 1, hj⟩ = u (fin1 hm) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hst := hstep ⟨r, by omega⟩
        have hk1_eq : k1 hm ⟨r, by omega⟩ = ⟨r + 1, by omega⟩ := rfl
        have hk2_eq : k2 hm ⟨r, by omega⟩ = ⟨r + 1 + 1, hr⟩ := rfl
        rw [hk1_eq, hk2_eq] at hst
        rw [← hst, hprev]
  have hum : u (finLast hm) = u (fin1 hm) := by
    have h1 := hall_u (m - 2) (by omega)
    have hidx : (⟨m - 2 + 1, by omega⟩ : Fin m) = finLast hm := by
      ext; simp only [finLast]; omega
    rwa [hidx] at h1
  have hu1 : u (fin1 hm) = 0 := by linarith
  funext k
  by_cases hk0 : k.val = 0
  · have hk : k = fin0 hm := Fin.ext hk0
    rw [hk, hv0]; rfl
  · have hkLt := k.isLt
    have hk1 : k = ⟨(k.val - 1) + 1, by omega⟩ := by ext; simp only; omega
    have hku : u k = 0 := by rw [hk1, hall_u (k.val - 1) (by omega), hu1]
    have hzk : zGround hm θ k ≠ 0 :=
      ne_of_gt (zGround_pos' hm θ hθ_lt hθ_span (k := k) (by omega))
    dsimp only [u] at hku
    exact (div_eq_zero_iff.mp hku).resolve_right hzk

end DoobKernelBridge

/-! ============================================================================
    SECTION 3 — MAIN THEOREM: WANNERER CONJECTURE 1.8 FOR THE ENTIRE
                DOUBLE-INFINITE FAMILY U_{2,m₁} ⊕ U_{2,m₂} (ALL m₁, m₂ ≥ 3)
    ============================================================================ -/

section DoubleInfiniteMainTheorem

/-- Full Hodge–Riemann quadratic form on `A²(U_{2,m₁} ⊕ U_{2,m₂})` (dimension `m₁ m₂ + 2`). -/
noncomputable def u2m1U2m2Quad {m1 m2 : ℕ} (θ1 : Fin m1 → ℝ) (θ2 : Fin m2 → ℝ)
    (xP1 xP2 : ℝ) (X : Fin m1 → Fin m2 → ℝ) : ℝ :=
  2 * xP1 * xP2 +
    ∑ i : Fin m1, ∑ i' : Fin m1, ∑ j : Fin m2, ∑ j' : Fin m2,
      X i j * S_mat θ1 i i' * X i' j' * S_mat θ2 j j'

/-- **Exact Double-Index Pullback `∑ Y S₁ Y S₂ = ∑ V (-T₁) V (-T₂)` for `V = S₁ Y S₂`.** -/
private lemma double_pullback_S_eq_neg_T
    {m1 m2 : ℕ} (hm1 : 3 ≤ m1) (hm2 : 3 ≤ m2)
    (θ1 : Fin m1 → ℝ) (θ2 : Fin m2 → ℝ)
    (hθ1_lt : ∀ i j : Fin m1, i < j → θ1 i < θ1 j)
    (hθ1_span : θ1 (finLast hm1) - θ1 (fin0 hm1) < Real.pi)
    (hθ2_lt : ∀ i j : Fin m2, i < j → θ2 i < θ2 j)
    (hθ2_span : θ2 (finLast hm2) - θ2 (fin0 hm2) < Real.pi)
    (Y : Fin m1 → Fin m2 → ℝ) :
    let V : Fin m1 → Fin m2 → ℝ := fun a b =>
      ∑ i : Fin m1, ∑ j : Fin m2, S_mat θ1 a i * Y i j * S_mat θ2 j b
    (∑ i : Fin m1, ∑ i' : Fin m1, ∑ j : Fin m2, ∑ j' : Fin m2,
      Y i j * S_mat θ1 i i' * Y i' j' * S_mat θ2 j j') =
    ∑ a : Fin m1, ∑ c : Fin m1, ∑ b : Fin m2, ∑ d : Fin m2,
      V a b * (-T_mat hm1 θ1) a c * V c d * (-T_mat hm2 θ2) b d := by
  dsimp only
  set V : Fin m1 → Fin m2 → ℝ := fun a b =>
    ∑ i : Fin m1, ∑ j : Fin m2, S_mat θ1 a i * Y i j * S_mat θ2 j b
  set U : Fin m1 → Fin m2 → ℝ := fun a j => ∑ i : Fin m1, S_mat θ1 a i * Y i j
  have hV_U : ∀ a b, V a b = ∑ j : Fin m2, U a j * S_mat θ2 j b := by
    intro a b
    dsimp only [V, U]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  have hVT2 : ∀ a d, (∑ b : Fin m2, V a b * T_mat hm2 θ2 b d) = U a d := by
    intro a d
    simp_rw [hV_U a, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hST := S_mul_T_eq_one hm2 θ2 hθ2_lt hθ2_span
    have hinner : ∀ j : Fin m2,
        (∑ b : Fin m2, U a j * S_mat θ2 j b * T_mat hm2 θ2 b d) =
        U a j * (1 : Matrix (Fin m2) (Fin m2) ℝ) j d := by
      intro j
      have hmul := congrFun (congrFun hST j) d
      rw [Matrix.mul_apply] at hmul
      rw [← hmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hinner]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hUT1 : ∀ c d, (∑ a : Fin m1, U a d * T_mat hm1 θ1 a c) = Y c d := by
    intro c d
    have hTt := T_transpose hm1 θ1
    have hTS := T_mul_S_eq_one hm1 θ1 hθ1_lt hθ1_span
    have hrw : ∀ a : Fin m1, U a d * T_mat hm1 θ1 a c =
        ∑ i : Fin m1, T_mat hm1 θ1 c a * S_mat θ1 a i * Y i d := by
      intro a
      have hsym : T_mat hm1 θ1 a c = T_mat hm1 θ1 c a := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hTt c) a
      dsimp only [U]
      rw [hsym, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hrw]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin m1,
        (∑ a : Fin m1, T_mat hm1 θ1 c a * S_mat θ1 a i * Y i d) =
        (1 : Matrix (Fin m1) (Fin m1) ℝ) c i * Y i d := by
      intro i
      have hmul := congrFun (congrFun hTS c) i
      rw [Matrix.mul_apply] at hmul
      rw [← hmul, Finset.sum_mul]
    simp_rw [hinner]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hRHS1 :
      (∑ a : Fin m1, ∑ c : Fin m1, ∑ b : Fin m2, ∑ d : Fin m2,
        V a b * (-T_mat hm1 θ1) a c * V c d * (-T_mat hm2 θ2) b d) =
      ∑ c : Fin m1, ∑ d : Fin m2, Y c d * V c d := by
    have hneg : ∀ a c b d,
        V a b * (-T_mat hm1 θ1) a c * V c d * (-T_mat hm2 θ2) b d =
        (V a b * T_mat hm2 θ2 b d) * (T_mat hm1 θ1 a c * V c d) := fun a c b d => by
      simp only [Matrix.neg_apply]; ring
    simp_rw [hneg]
    have hbd : ∀ a c,
        (∑ b : Fin m2, ∑ d : Fin m2, (V a b * T_mat hm2 θ2 b d) * (T_mat hm1 θ1 a c * V c d)) =
        ∑ d : Fin m2, (U a d * T_mat hm1 θ1 a c) * V c d := by
      intro a c
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_mul, hVT2 a d]
      ring
    simp_rw [hbd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_mul, hUT1 c d]
  rw [hRHS1]
  have hRHS2 :
      (∑ c : Fin m1, ∑ d : Fin m2, Y c d * V c d) =
      ∑ i : Fin m1, ∑ i' : Fin m1, ∑ j : Fin m2, ∑ j' : Fin m2,
        Y i j * S_mat θ1 i i' * Y i' j' * S_mat θ2 j j' := by
    have hpt : ∀ c d, Y c d * V c d =
        ∑ i' : Fin m1, ∑ j' : Fin m2, Y c d * S_mat θ1 c i' * Y i' j' * S_mat θ2 d j' := by
      intro c d
      dsimp only [V]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => by rw [S_symm θ2 d j']; ring
    simp_rw [hpt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  exact hRHS2.symm

/-- **Double-Doob Expansion of `∑ V (-T₁) V (-T₂)` into the 4 Canonical Bilinear Terms.** -/
private lemma double_doob_expansion
    {m1 m2 : ℕ} (hm1 : 3 ≤ m1) (hm2 : 3 ≤ m2)
    (θ1 : Fin m1 → ℝ) (θ2 : Fin m2 → ℝ)
    (hθ1_lt : ∀ i j : Fin m1, i < j → θ1 i < θ1 j)
    (hθ1_span : θ1 (finLast hm1) - θ1 (fin0 hm1) < Real.pi)
    (hθ2_lt : ∀ i j : Fin m2, i < j → θ2 i < θ2 j)
    (hθ2_span : θ2 (finLast hm2) - θ2 (fin0 hm2) < Real.pi)
    (V : Fin m1 → Fin m2 → ℝ) :
    let W1 := doobW hm1 θ1
    let W2 := doobW hm2 θ2
    let F1 := doobMat hm1 θ1
    let F2 := doobMat hm2 θ2
    let L1 := lNegVec hm1 θ1
    let L2 := lNegVec hm2 θ2
    let A : Fin ((m1 - 2) + 1) → Fin ((m2 - 2) + 1) → ℝ :=
      fun r p => ∑ a : Fin m1, ∑ b : Fin m2, F1 r a * V a b * F2 p b
    let F1_L2 : Fin ((m1 - 2) + 1) → ℝ :=
      fun r => ∑ a : Fin m1, ∑ b : Fin m2, F1 r a * V a b * L2 b
    let L1_F2 : Fin ((m2 - 2) + 1) → ℝ :=
      fun p => ∑ a : Fin m1, ∑ b : Fin m2, L1 a * V a b * F2 p b
    let L1_L2 : ℝ := ∑ a : Fin m1, ∑ b : Fin m2, L1 a * V a b * L2 b
    (∑ a : Fin m1, ∑ c : Fin m1, ∑ b : Fin m2, ∑ d : Fin m2,
      V a b * (-T_mat hm1 θ1) a c * V c d * (-T_mat hm2 θ2) b d) =
      (∑ r : Fin ((m1 - 2) + 1), ∑ p : Fin ((m2 - 2) + 1), W1 r * W2 p * A r p ^ 2) -
      (∑ r : Fin ((m1 - 2) + 1), W1 r * F1_L2 r ^ 2) -
      (∑ p : Fin ((m2 - 2) + 1), W2 p * L1_F2 p ^ 2) +
      L1_L2 ^ 2 := by
  dsimp only
  set W1 := doobW hm1 θ1; set W2 := doobW hm2 θ2
  set F1 := doobMat hm1 θ1; set F2 := doobMat hm2 θ2
  set L1 := lNegVec hm1 θ1; set L2 := lNegVec hm2 θ2
  let M1 : Fin ((m1 - 2) + 1) → Fin m2 → ℝ := fun r b => ∑ a : Fin m1, F1 r a * V a b
  let N1 : Fin m2 → ℝ := fun b => ∑ a : Fin m1, L1 a * V a b
  have hreord :
      (∑ a : Fin m1, ∑ c : Fin m1, ∑ b : Fin m2, ∑ d : Fin m2,
        V a b * (-T_mat hm1 θ1) a c * V c d * (-T_mat hm2 θ2) b d) =
      ∑ b : Fin m2, ∑ d : Fin m2,
        bilinForm (-T_mat hm1 θ1) (fun a => V a b) (fun c => V c d) * (-T_mat hm2 θ2) b d := by
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
      arg 2; ext b
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold bilinForm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
  rw [hreord]
  have hstep1 : ∀ b d : Fin m2,
      bilinForm (-T_mat hm1 θ1) (fun a => V a b) (fun c => V c d) * (-T_mat hm2 θ2) b d =
      (∑ r : Fin ((m1 - 2) + 1), W1 r * (M1 r b * (-T_mat hm2 θ2) b d * M1 r d)) -
        (N1 b * (-T_mat hm2 θ2) b d * N1 d) := by
    intro b d
    rw [neg_T_bilin_lorentzian_decomp hm1 θ1 hθ1_lt hθ1_span, B_pos_eq_doobSum,
      ← lNegVec_dot, ← lNegVec_dot]
    dsimp only [W1, M1, N1, F1, L1]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => by ring
    · ring
  simp_rw [hstep1, Finset.sum_sub_distrib]
  have hpart1 :
      (∑ b : Fin m2, ∑ d : Fin m2, ∑ r : Fin ((m1 - 2) + 1),
        W1 r * (M1 r b * (-T_mat hm2 θ2) b d * M1 r d)) =
      (∑ r : Fin ((m1 - 2) + 1), ∑ p : Fin ((m2 - 2) + 1),
        W1 r * W2 p * (∑ a : Fin m1, ∑ b : Fin m2, F1 r a * V a b * F2 p b) ^ 2) -
      (∑ r : Fin ((m1 - 2) + 1), W1 r * (∑ a : Fin m1, ∑ b : Fin m2, F1 r a * V a b * L2 b) ^ 2) := by
    conv_lhs =>
      arg 2; ext b
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin ((m1 - 2) + 1),
        (∑ b : Fin m2, ∑ d : Fin m2, W1 r * (M1 r b * (-T_mat hm2 θ2) b d * M1 r d)) =
        (∑ p : Fin ((m2 - 2) + 1),
          W1 r * W2 p * (∑ a : Fin m1, ∑ b : Fin m2, F1 r a * V a b * F2 p b) ^ 2) -
        W1 r * (∑ a : Fin m1, ∑ b : Fin m2, F1 r a * V a b * L2 b) ^ 2 := by
      intro r
      have hpull :
          (∑ b : Fin m2, ∑ d : Fin m2, W1 r * (M1 r b * (-T_mat hm2 θ2) b d * M1 r d)) =
          W1 r * bilinForm (-T_mat hm2 θ2) (M1 r) (M1 r) := by
        unfold bilinForm; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.mul_sum]
      rw [hpull, neg_T_bilin_lorentzian_decomp hm2 θ2 hθ2_lt hθ2_span, B_pos_eq_doobSum,
        ← lNegVec_dot]
      have hF2 : ∀ p : Fin ((m2 - 2) + 1),
          (∑ b : Fin m2, F2 p b * M1 r b) = ∑ a : Fin m1, ∑ b : Fin m2, F1 r a * V a b * F2 p b := by
        intro p
        dsimp only [M1]
        have hpt : ∀ b : Fin m2, F2 p b * (∑ a : Fin m1, F1 r a * V a b) =
            ∑ a : Fin m1, F1 r a * V a b * F2 p b := fun b => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        simp_rw [hpt]; rw [Finset.sum_comm]
      have hL2 : (∑ b : Fin m2, L2 b * M1 r b) = ∑ a : Fin m1, ∑ b : Fin m2, F1 r a * V a b * L2 b := by
        dsimp only [M1]
        have hpt : ∀ b : Fin m2, L2 b * (∑ a : Fin m1, F1 r a * V a b) =
            ∑ a : Fin m1, F1 r a * V a b * L2 b := fun b => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        simp_rw [hpt]; rw [Finset.sum_comm]
      dsimp only [W2, F2, L2] at hF2 hL2 ⊢
      simp_rw [hF2, hL2]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => by ring
      · ring
    simp_rw [hinner, Finset.sum_sub_distrib]
  have hpart2 :
      (∑ b : Fin m2, ∑ d : Fin m2, N1 b * (-T_mat hm2 θ2) b d * N1 d) =
      (∑ p : Fin ((m2 - 2) + 1), W2 p * (∑ a : Fin m1, ∑ b : Fin m2, L1 a * V a b * F2 p b) ^ 2) -
      (∑ a : Fin m1, ∑ b : Fin m2, L1 a * V a b * L2 b) ^ 2 := by
    change bilinForm (-T_mat hm2 θ2) N1 N1 = _
    rw [neg_T_bilin_lorentzian_decomp hm2 θ2 hθ2_lt hθ2_span, B_pos_eq_doobSum, ← lNegVec_dot]
    have hF2 : ∀ p : Fin ((m2 - 2) + 1),
        (∑ b : Fin m2, F2 p b * N1 b) = ∑ a : Fin m1, ∑ b : Fin m2, L1 a * V a b * F2 p b := by
      intro p
      dsimp only [N1]
      have hpt : ∀ b : Fin m2, F2 p b * (∑ a : Fin m1, L1 a * V a b) =
          ∑ a : Fin m1, L1 a * V a b * F2 p b := fun b => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      simp_rw [hpt]; rw [Finset.sum_comm]
    have hL2 : (∑ b : Fin m2, L2 b * N1 b) = ∑ a : Fin m1, ∑ b : Fin m2, L1 a * V a b * L2 b := by
      dsimp only [N1]
      have hpt : ∀ b : Fin m2, L2 b * (∑ a : Fin m1, L1 a * V a b) =
          ∑ a : Fin m1, L1 a * V a b * L2 b := fun b => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      simp_rw [hpt]; rw [Finset.sum_comm]
    dsimp only [W2, F2, L2] at hF2 hL2 ⊢
    simp_rw [hF2, hL2]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => by ring
    · ring
  rw [hpart1, hpart2]
  ring

/-- **MAIN THEOREM: Wannerer Conjecture 1.8 for the ENTIRE Double-Infinite Family
    `U_{2,m₁} ⊕ U_{2,m₂}` (`∀ m₁, m₂ ≥ 3`, ALL Ordered Planar Angles, ALL Positive Cone Weights):**
    On the `(m₁ - 1)(m₂ - 1) + 1`-dimensional primitive subspace `P²(U_{2,m₁} ⊕ U_{2,m₂})`:
      1. `u2m1U2m2Quad θ₁ θ₂ xP1 xP2 X ≥ 0`, and
      2. `u2m1U2m2Quad θ₁ θ₂ xP1 xP2 X = 0 ↔ xP1 = 0 ∧ xP2 = 0 ∧ X = 0`. -/
private lemma mul_sum_fin {n : ℕ} (k : ℝ) (f : Fin n → ℝ) :
    k * (∑ x : Fin n, f x) = ∑ x : Fin n, k * f x :=
  Finset.mul_sum Finset.univ f k

theorem wannerer_U2m1_U2m2_hodge_riemann
    {m1 m2 : ℕ} (hm1 : 3 ≤ m1) (hm2 : 3 ≤ m2)
    (θ1 : Fin m1 → ℝ) (θ2 : Fin m2 → ℝ)
    (hθ1_lt : ∀ i j : Fin m1, i < j → θ1 i < θ1 j)
    (hθ1_span : θ1 (finLast hm1) - θ1 (fin0 hm1) < Real.pi)
    (hθ2_lt : ∀ i j : Fin m2, i < j → θ2 i < θ2 j)
    (hθ2_span : θ2 (finLast hm2) - θ2 (fin0 hm2) < Real.pi)
    {u : Fin m1 → ℝ} {z : Fin m2 → ℝ}
    (hu : ∀ i, 0 < u i) (hz : ∀ j, 0 < z j)
    {xP1 xP2 : ℝ} {X : Fin m1 → Fin m2 → ℝ}
    (hH1 : ∀ j : Fin m2, z j * xP1 + ∑ i : Fin m1, (S_mat θ1).mulVec u i * X i j = 0)
    (hH2 : ∀ i : Fin m1, u i * xP2 + ∑ j : Fin m2, X i j * (S_mat θ2).mulVec z j = 0) :
    0 ≤ u2m1U2m2Quad θ1 θ2 xP1 xP2 X ∧
    (u2m1U2m2Quad θ1 θ2 xP1 xP2 X = 0 ↔ xP1 = 0 ∧ xP2 = 0 ∧ X = 0) := by
  set Qu : ℝ := bilinForm (S_mat θ1) u u
  set Qz : ℝ := bilinForm (S_mat θ2) z z
  have hQu : 0 < Qu := bilinForm_S_pos' hm1 θ1 hθ1_lt hθ1_span hu
  have hQz : 0 < Qz := bilinForm_S_pos' hm2 θ2 hθ2_lt hθ2_span hz
  have hQu_ne : Qu ≠ 0 := ne_of_gt hQu
  -- Step 1: Compatibility `Qz * xP1 = Qu * xP2` and orthogonal decomposition `X = α (u ⊗ z) + Y`
  have hS1u_dot : ∀ v : Fin m1 → ℝ, (∑ i : Fin m1, (S_mat θ1).mulVec u i * v i) = bilinForm (S_mat θ1) u v := by
    intro v; unfold bilinForm
    have hpt : ∀ i, (S_mat θ1).mulVec u i * v i = ∑ k, u k * S_mat θ1 k i * v i := fun i => by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by rw [S_symm θ1 i k]; ring
    simp_rw [hpt]; rw [Finset.sum_comm]
  have hS2z_dot : ∀ v : Fin m2 → ℝ, (∑ j : Fin m2, v j * (S_mat θ2).mulVec z j) = bilinForm (S_mat θ2) z v := by
    intro v; unfold bilinForm
    have hpt : ∀ j, v j * (S_mat θ2).mulVec z j = ∑ l, z l * S_mat θ2 l j * v j := fun j => by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by rw [S_symm θ2 j l]; ring
    simp_rw [hpt]; rw [Finset.sum_comm]
  have hcompat : Qz * xP1 = Qu * xP2 := by
    have h1 : (∑ j : Fin m2, (z j * xP1 + ∑ i : Fin m1, (S_mat θ1).mulVec u i * X i j) *
        (S_mat θ2).mulVec z j) = 0 := by simp [hH1]
    have h2 : (∑ i : Fin m1, (S_mat θ1).mulVec u i *
        (u i * xP2 + ∑ j : Fin m2, X i j * (S_mat θ2).mulVec z j)) = 0 := by simp [hH2]
    have h1' : Qz * xP1 + ∑ i : Fin m1, ∑ j : Fin m2,
        (S_mat θ1).mulVec u i * X i j * (S_mat θ2).mulVec z j = 0 := by
      have hrw : ∀ j : Fin m2,
          (z j * xP1 + ∑ i : Fin m1, (S_mat θ1).mulVec u i * X i j) * (S_mat θ2).mulVec z j =
          (z j * (S_mat θ2).mulVec z j) * xP1 +
            ∑ i : Fin m1, (S_mat θ1).mulVec u i * X i j * (S_mat θ2).mulVec z j := fun j => by
        rw [add_mul, Finset.sum_mul]; ring
      simp_rw [hrw] at h1
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hS2z_dot z, Finset.sum_comm] at h1
      exact h1
    have h2' : Qu * xP2 + ∑ i : Fin m1, ∑ j : Fin m2,
        (S_mat θ1).mulVec u i * X i j * (S_mat θ2).mulVec z j = 0 := by
      have hrw : ∀ i : Fin m1,
          (S_mat θ1).mulVec u i * (u i * xP2 + ∑ j : Fin m2, X i j * (S_mat θ2).mulVec z j) =
          ((S_mat θ1).mulVec u i * u i) * xP2 +
            ∑ j : Fin m2, (S_mat θ1).mulVec u i * X i j * (S_mat θ2).mulVec z j := fun i => by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hrw] at h2
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hS1u_dot u] at h2
      exact h2
    linarith
  set α : ℝ := -xP1 / Qu
  have hxP1 : xP1 = -α * Qu := by dsimp only [α]; field_simp [hQu_ne]
  have hxP2 : xP2 = -α * Qz := by
    have h : Qu * xP2 = Qu * (-α * Qz) := by rw [← hcompat, hxP1]; ring
    exact mul_left_cancel₀ hQu_ne h
  set Y : Fin m1 → Fin m2 → ℝ := fun i j => X i j - α * u i * z j
  have hX_eq : ∀ i j, X i j = α * u i * z j + Y i j := fun i j => by dsimp only [Y]; ring
  have hY_orth1 : ∀ j : Fin m2, bilinForm (S_mat θ1) u (fun i => Y i j) = 0 := by
    intro j
    rw [← hS1u_dot]
    have hpt : ∀ i : Fin m1, (S_mat θ1).mulVec u i * Y i j =
        (S_mat θ1).mulVec u i * X i j - α * z j * ((S_mat θ1).mulVec u i * u i) := fun i => by
      dsimp only [Y]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hS1u_dot u]
    have hj := hH1 j
    rw [hxP1] at hj
    linarith
  have hY_orth2 : ∀ i : Fin m1, bilinForm (S_mat θ2) z (fun j => Y i j) = 0 := by
    intro i
    rw [← hS2z_dot]
    have hpt : ∀ j : Fin m2, Y i j * (S_mat θ2).mulVec z j =
        X i j * (S_mat θ2).mulVec z j - α * u i * (z j * (S_mat θ2).mulVec z j) := fun j => by
      dsimp only [Y]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hS2z_dot z]
    have hi := hH2 i
    rw [hxP2] at hi
    linarith
  -- Step 2: Split `u2m1U2m2Quad = 3 α² Qu Qz + ∑ Y S₁ Y S₂`
  have hQ_split :
      u2m1U2m2Quad θ1 θ2 xP1 xP2 X =
        3 * α ^ 2 * Qu * Qz +
          ∑ i : Fin m1, ∑ i' : Fin m1, ∑ j : Fin m2, ∑ j' : Fin m2,
            Y i j * S_mat θ1 i i' * Y i' j' * S_mat θ2 j j' := by
    unfold u2m1U2m2Quad
    have hcross1 :
        (∑ i : Fin m1, ∑ i' : Fin m1, ∑ j : Fin m2, ∑ j' : Fin m2,
          (α * u i * z j) * S_mat θ1 i i' * Y i' j' * S_mat θ2 j j') = 0 := by
      have hre : ∀ i i' j j',
          (α * u i * z j) * S_mat θ1 i i' * Y i' j' * S_mat θ2 j j' =
          α * (u i * S_mat θ1 i i' * Y i' j') * (z j * S_mat θ2 j j') := fun _ _ _ _ => by ring
      simp_rw [hre]
      conv_lhs =>
        arg 2; ext i; arg 2; ext i'
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j' _ => ?_
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hpull :
          (∑ i : Fin m1, ∑ i' : Fin m1, α * (u i * S_mat θ1 i i' * Y i' j') * (z j * S_mat θ2 j j')) =
          α * (z j * S_mat θ2 j j') * bilinForm (S_mat θ1) u (fun i' => Y i' j') := by
        unfold bilinForm; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ => by ring
      rw [hpull, hY_orth1 j', mul_zero]
    have hcross2 :
        (∑ i : Fin m1, ∑ i' : Fin m1, ∑ j : Fin m2, ∑ j' : Fin m2,
          Y i j * S_mat θ1 i i' * (α * u i' * z j') * S_mat θ2 j j') = 0 := by
      rw [← hcross1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ => ?_
      rw [S_symm θ1 i i', S_symm θ2 j j']; ring
    have hdiag :
        (∑ i : Fin m1, ∑ i' : Fin m1, ∑ j : Fin m2, ∑ j' : Fin m2,
          (α * u i * z j) * S_mat θ1 i i' * (α * u i' * z j') * S_mat θ2 j j') =
        α ^ 2 * Qu * Qz := by
      have hpt : ∀ i i' j j',
          (α * u i * z j) * S_mat θ1 i i' * (α * u i' * z j') * S_mat θ2 j j' =
          (α ^ 2 * (u i * S_mat θ1 i i' * u i')) * (z j * S_mat θ2 j j' * z j') := fun _ _ _ _ => by ring
      simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      change α ^ 2 * Qu * Qz = α ^ 2 * Qu * Qz
      rfl
    have hexp : ∀ i i' j j',
        X i j * S_mat θ1 i i' * X i' j' * S_mat θ2 j j' =
        (α * u i * z j) * S_mat θ1 i i' * (α * u i' * z j') * S_mat θ2 j j' +
        (α * u i * z j) * S_mat θ1 i i' * Y i' j' * S_mat θ2 j j' +
        Y i j * S_mat θ1 i i' * (α * u i' * z j') * S_mat θ2 j j' +
        Y i j * S_mat θ1 i i' * Y i' j' * S_mat θ2 j j' := fun i i' j j' => by
      rw [hX_eq i j, hX_eq i' j']; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [hdiag, hcross1, hcross2, hxP1, hxP2]
    ring
  -- Step 3: Double Doob pullback + orthogonality + 4-block Tensor-Lagrange SOS
  set W1 := doobW hm1 θ1; set W2 := doobW hm2 θ2
  set F1 := doobMat hm1 θ1; set F2 := doobMat hm2 θ2
  set L1 := lNegVec hm1 θ1; set L2 := lNegVec hm2 θ2
  set y1 := (S_mat θ1).mulVec u; set y2 := (S_mat θ2).mulVec z
  set Ly1 : ℝ := L_neg hm1 θ1 y1; set Ly2 : ℝ := L_neg hm2 θ2 y2
  set c1 : Fin ((m1 - 2) + 1) → ℝ := fun r => ∑ a : Fin m1, F1 r a * y1 a
  set c2 : Fin ((m2 - 2) + 1) → ℝ := fun p => ∑ b : Fin m2, F2 p b * y2 b
  set B1 : ℝ := ∑ r : Fin ((m1 - 2) + 1), W1 r * c1 r ^ 2
  set B2 : ℝ := ∑ p : Fin ((m2 - 2) + 1), W2 p * c2 p ^ 2
  have hW1_pos : ∀ r, 0 < W1 r := doobW_pos hm1 θ1 hθ1_lt hθ1_span
  have hW2_pos : ∀ p, 0 < W2 p := doobW_pos hm2 θ2 hθ2_lt hθ2_span
  have hB1_nn : 0 ≤ B1 := Finset.sum_nonneg fun r _ => mul_nonneg (hW1_pos r).le (sq_nonneg _)
  have hB2_nn : 0 ≤ B2 := Finset.sum_nonneg fun p _ => mul_nonneg (hW2_pos p).le (sq_nonneg _)
  have hLy1_sq : Ly1 ^ 2 = Qu + B1 := by
    have h := bilinForm_S_eq_doob hm1 θ1 hθ1_lt hθ1_span u u
    rw [B_pos_eq_doobSum] at h
    have hB : (∑ r : Fin ((m1 - 2) + 1), W1 r * c1 r * c1 r) = B1 :=
      Finset.sum_congr rfl fun r _ => by ring
    dsimp only [Qu, Ly1, y1, B1, W1, c1, F1] at h hB ⊢
    linarith
  have hLy2_sq : Ly2 ^ 2 = Qz + B2 := by
    have h := bilinForm_S_eq_doob hm2 θ2 hθ2_lt hθ2_span z z
    rw [B_pos_eq_doobSum] at h
    have hB : (∑ p : Fin ((m2 - 2) + 1), W2 p * c2 p * c2 p) = B2 :=
      Finset.sum_congr rfl fun p _ => by ring
    dsimp only [Qz, Ly2, y2, B2, W2, c2, F2] at h hB ⊢
    linarith
  have hLy1_sq_pos : 0 < Ly1 ^ 2 := by linarith
  have hLy2_sq_pos : 0 < Ly2 ^ 2 := by linarith
  have hLy1_ne : Ly1 ≠ 0 := fun h => by rw [h, zero_pow (by norm_num)] at hLy1_sq_pos; linarith
  have hLy2_ne : Ly2 ≠ 0 := fun h => by rw [h, zero_pow (by norm_num)] at hLy2_sq_pos; linarith
  set V : Fin m1 → Fin m2 → ℝ := fun a b =>
    ∑ i : Fin m1, ∑ j : Fin m2, S_mat θ1 a i * Y i j * S_mat θ2 j b
  set A : Fin ((m1 - 2) + 1) → Fin ((m2 - 2) + 1) → ℝ :=
    fun r p => ∑ a : Fin m1, ∑ b : Fin m2, F1 r a * V a b * F2 p b
  set F1_L2 : Fin ((m1 - 2) + 1) → ℝ :=
    fun r => ∑ a : Fin m1, ∑ b : Fin m2, F1 r a * V a b * L2 b
  set L1_F2 : Fin ((m2 - 2) + 1) → ℝ :=
    fun p => ∑ a : Fin m1, ∑ b : Fin m2, L1 a * V a b * F2 p b
  set L1_L2 : ℝ := ∑ a : Fin m1, ∑ b : Fin m2, L1 a * V a b * L2 b
  -- Orthogonality of V against L1 (every column b) and L2 (every row a)
  have hV_L1 : ∀ b : Fin m2,
      Ly1 * (∑ a : Fin m1, L1 a * V a b) =
        ∑ r : Fin ((m1 - 2) + 1), W1 r * c1 r * (∑ a : Fin m1, F1 r a * V a b) := by
    intro b
    have hcol : ∀ j : Fin m2,
        Ly1 * (∑ a : Fin m1, L1 a * (S_mat θ1).mulVec (fun i => Y i j) a) =
        ∑ r : Fin ((m1 - 2) + 1), W1 r * c1 r *
          (∑ a : Fin m1, F1 r a * (S_mat θ1).mulVec (fun i => Y i j) a) := by
      intro j
      have h0 := hY_orth1 j
      rw [bilinForm_S_eq_doob hm1 θ1 hθ1_lt hθ1_span, B_pos_eq_doobSum,
        ← lNegVec_dot hm1 θ1 ((S_mat θ1).mulVec (fun i => Y i j))] at h0
      dsimp only [Ly1, y1, W1, c1, F1, L1] at h0 ⊢
      linarith
    have hV_col : ∀ a, V a b = ∑ j : Fin m2, (S_mat θ1).mulVec (fun i => Y i j) a * S_mat θ2 j b := by
      intro a; dsimp only [V]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    have hLHS : Ly1 * (∑ a : Fin m1, L1 a * V a b) =
        ∑ j : Fin m2, (Ly1 * (∑ a : Fin m1, L1 a * (S_mat θ1).mulVec (fun i => Y i j) a)) *
          S_mat θ2 j b := by
      simp_rw [hV_col]
      have h1 : ∀ a, L1 a * (∑ j : Fin m2, (S_mat θ1).mulVec (fun i => Y i j) a * S_mat θ2 j b) =
          ∑ j : Fin m2, (L1 a * (S_mat θ1).mulVec (fun i => Y i j) a) * S_mat θ2 j b := fun a => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      conv_lhs => rw [mul_sum_fin]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]; ring
    rw [hLHS]
    simp_rw [hcol, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [hV_col]
    have h2 : ∀ a, F1 r a * (∑ j : Fin m2, (S_mat θ1).mulVec (fun i => Y i j) a * S_mat θ2 j b) =
        ∑ j : Fin m2, (F1 r a * (S_mat θ1).mulVec (fun i => Y i j) a) * S_mat θ2 j b := fun a => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h2]; rw [Finset.sum_comm]
    conv_rhs => rw [mul_sum_fin]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]; ring
  have hV_L2 : ∀ a : Fin m1,
      Ly2 * (∑ b : Fin m2, L2 b * V a b) =
        ∑ p : Fin ((m2 - 2) + 1), W2 p * c2 p * (∑ b : Fin m2, F2 p b * V a b) := by
    intro a
    have hrow : ∀ i : Fin m1,
        Ly2 * (∑ b : Fin m2, L2 b * (S_mat θ2).mulVec (fun j => Y i j) b) =
        ∑ p : Fin ((m2 - 2) + 1), W2 p * c2 p *
          (∑ b : Fin m2, F2 p b * (S_mat θ2).mulVec (fun j => Y i j) b) := by
      intro i
      have h0 := hY_orth2 i
      rw [bilinForm_S_eq_doob hm2 θ2 hθ2_lt hθ2_span, B_pos_eq_doobSum,
        ← lNegVec_dot hm2 θ2 ((S_mat θ2).mulVec (fun j => Y i j))] at h0
      dsimp only [Ly2, y2, W2, c2, F2, L2] at h0 ⊢
      linarith
    have hV_row : ∀ b, V a b = ∑ i : Fin m1, S_mat θ1 a i * (S_mat θ2).mulVec (fun j => Y i j) b := by
      intro b; dsimp only [V]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [S_symm θ2 b j]; ring
    have hLHS : Ly2 * (∑ b : Fin m2, L2 b * V a b) =
        ∑ i : Fin m1, S_mat θ1 a i *
          (Ly2 * (∑ b : Fin m2, L2 b * (S_mat θ2).mulVec (fun j => Y i j) b)) := by
      simp_rw [hV_row]
      have h1 : ∀ b, L2 b * (∑ i : Fin m1, S_mat θ1 a i * (S_mat θ2).mulVec (fun j => Y i j) b) =
          ∑ i : Fin m1, S_mat θ1 a i * (L2 b * (S_mat θ2).mulVec (fun j => Y i j) b) := fun b => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      conv_lhs => rw [mul_sum_fin]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [hLHS]
    simp_rw [hrow]
    have hmulS : ∀ i : Fin m1,
        S_mat θ1 a i * (∑ p : Fin ((m2 - 2) + 1), W2 p * c2 p *
          (∑ b : Fin m2, F2 p b * (S_mat θ2).mulVec (fun j => Y i j) b)) =
        ∑ p : Fin ((m2 - 2) + 1), S_mat θ1 a i * (W2 p * c2 p *
          (∑ b : Fin m2, F2 p b * (S_mat θ2).mulVec (fun j => Y i j) b)) :=
      fun i => mul_sum_fin (S_mat θ1 a i) _
    simp_rw [hmulS]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [hV_row]
    have h2 : ∀ b, F2 p b * (∑ i : Fin m1, S_mat θ1 a i * (S_mat θ2).mulVec (fun j => Y i j) b) =
        ∑ i : Fin m1, S_mat θ1 a i * (F2 p b * (S_mat θ2).mulVec (fun j => Y i j) b) := fun b => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h2]; rw [Finset.sum_comm]
    conv_rhs => rw [mul_sum_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]; ring
  have hL1F2 : ∀ p, Ly1 * L1_F2 p = ∑ r : Fin ((m1 - 2) + 1), W1 r * c1 r * A r p := by
    intro p
    have h1 : Ly1 * L1_F2 p = ∑ b : Fin m2, (Ly1 * (∑ a : Fin m1, L1 a * V a b)) * F2 p b := by
      dsimp only [L1_F2]; rw [Finset.sum_comm]
      conv_lhs => rw [mul_sum_fin]
      refine Finset.sum_congr rfl fun b _ => ?_; rw [← Finset.sum_mul]; ring
    rw [h1]; simp_rw [hV_L1, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [A]; rw [Finset.sum_comm]
    conv_rhs => rw [mul_sum_fin]
    refine Finset.sum_congr rfl fun b _ => ?_; rw [← Finset.sum_mul]; ring
  have hF1L2 : ∀ r, Ly2 * F1_L2 r = ∑ p : Fin ((m2 - 2) + 1), W2 p * c2 p * A r p := by
    intro r
    have h1 : Ly2 * F1_L2 r = ∑ a : Fin m1, F1 r a * (Ly2 * (∑ b : Fin m2, L2 b * V a b)) := by
      dsimp only [F1_L2]
      conv_lhs => rw [mul_sum_fin]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hpt : ∀ b, F1 r a * V a b * L2 b = F1 r a * (L2 b * V a b) := fun b => by ring
      simp_rw [hpt, ← Finset.mul_sum]; ring
    rw [h1]
    simp_rw [hV_L2]
    have hmulA : ∀ a : Fin m1,
        F1 r a * (∑ p : Fin ((m2 - 2) + 1), W2 p * c2 p * (∑ b : Fin m2, F2 p b * V a b)) =
        ∑ p : Fin ((m2 - 2) + 1), F1 r a * (W2 p * c2 p * (∑ b : Fin m2, F2 p b * V a b)) :=
      fun a => mul_sum_fin (F1 r a) _
    simp_rw [hmulA]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [A]
    conv_rhs => rw [mul_sum_fin]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpt : ∀ b, F1 r a * V a b * F2 p b = F1 r a * (F2 p b * V a b) := fun b => by ring
    simp_rw [hpt, ← Finset.mul_sum]; ring
  have hL1L2 : Ly1 * Ly2 * L1_L2 =
      ∑ r : Fin ((m1 - 2) + 1), ∑ p : Fin ((m2 - 2) + 1), W1 r * W2 p * c1 r * c2 p * A r p := by
    have h1 : Ly1 * L1_L2 = ∑ r : Fin ((m1 - 2) + 1), W1 r * c1 r * F1_L2 r := by
      have ha : Ly1 * L1_L2 = ∑ b : Fin m2, (Ly1 * (∑ a : Fin m1, L1 a * V a b)) * L2 b := by
        dsimp only [L1_L2]; rw [Finset.sum_comm]
        conv_lhs => rw [mul_sum_fin]
        refine Finset.sum_congr rfl fun b _ => ?_; rw [← Finset.sum_mul]; ring
      rw [ha]; simp_rw [hV_L1, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [F1_L2]; rw [Finset.sum_comm]
      conv_rhs => rw [mul_sum_fin]
      refine Finset.sum_congr rfl fun b _ => ?_; rw [← Finset.sum_mul]; ring
    calc Ly1 * Ly2 * L1_L2 = Ly2 * (Ly1 * L1_L2) := by ring
      _ = ∑ r : Fin ((m1 - 2) + 1), W1 r * c1 r * (Ly2 * F1_L2 r) := by
          rw [h1]
          conv_lhs => rw [mul_sum_fin]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r : Fin ((m1 - 2) + 1), ∑ p : Fin ((m2 - 2) + 1), W1 r * W2 p * c1 r * c2 p * A r p := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hF1L2 r]
          conv_lhs => rw [mul_sum_fin]
          refine Finset.sum_congr rfl fun p _ => by ring
  -- Step 4: Assemble exact 5-block positive SOS for `Ly1² Ly2² Q`
  set S_A2 : ℝ := ∑ r : Fin ((m1 - 2) + 1), ∑ p : Fin ((m2 - 2) + 1), W1 r * W2 p * A r p ^ 2
  set T1 : ℝ := Qu * Qz * S_A2
  set T2 : ℝ := (Qu / 2) * ∑ r : Fin ((m1 - 2) + 1), ∑ p : Fin ((m2 - 2) + 1),
    ∑ q : Fin ((m2 - 2) + 1), W1 r * W2 p * W2 q * (c2 p * A r q - c2 q * A r p) ^ 2
  set T3 : ℝ := (Qz / 2) * ∑ r : Fin ((m1 - 2) + 1), ∑ s : Fin ((m1 - 2) + 1),
    ∑ p : Fin ((m2 - 2) + 1), W1 r * W1 s * W2 p * (c1 r * A s p - c1 s * A r p) ^ 2
  set T4 : ℝ := (1 / 4 : ℝ) * ∑ r : Fin ((m1 - 2) + 1), ∑ s : Fin ((m1 - 2) + 1),
    ∑ p : Fin ((m2 - 2) + 1), ∑ q : Fin ((m2 - 2) + 1), W1 r * W1 s * W2 p * W2 q *
      (c1 r * c2 p * A s q - c1 r * c2 q * A s p - c1 s * c2 p * A r q + c1 s * c2 q * A r p) ^ 2
  have hSOS_eq :
      Ly1 ^ 2 * Ly2 ^ 2 * u2m1U2m2Quad θ1 θ2 xP1 xP2 X =
        3 * Ly1 ^ 2 * Ly2 ^ 2 * α ^ 2 * Qu * Qz + T1 + T2 + T3 + T4 := by
    rw [hQ_split, double_pullback_S_eq_neg_T hm1 hm2 θ1 θ2 hθ1_lt hθ1_span hθ2_lt hθ2_span Y,
      double_doob_expansion hm1 hm2 θ1 θ2 hθ1_lt hθ1_span hθ2_lt hθ2_span V]
    have hY_part :
        Ly1 ^ 2 * Ly2 ^ 2 *
          ((∑ r : Fin ((m1 - 2) + 1), ∑ p : Fin ((m2 - 2) + 1), W1 r * W2 p * A r p ^ 2) -
           (∑ r : Fin ((m1 - 2) + 1), W1 r * F1_L2 r ^ 2) -
           (∑ p : Fin ((m2 - 2) + 1), W2 p * L1_F2 p ^ 2) +
           L1_L2 ^ 2) =
        T1 + T2 + T3 + T4 := by
      have hterm_r :
          Ly1 ^ 2 * Ly2 ^ 2 * (∑ r : Fin ((m1 - 2) + 1), W1 r * F1_L2 r ^ 2) =
          Ly1 ^ 2 * (∑ r : Fin ((m1 - 2) + 1), W1 r * (∑ p : Fin ((m2 - 2) + 1), W2 p * c2 p * A r p) ^ 2) := by
        rw [mul_assoc]
        congr 1
        conv_lhs => rw [mul_sum_fin]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← hF1L2 r]; ring
      have hterm_p :
          Ly1 ^ 2 * Ly2 ^ 2 * (∑ p : Fin ((m2 - 2) + 1), W2 p * L1_F2 p ^ 2) =
          Ly2 ^ 2 * (∑ p : Fin ((m2 - 2) + 1), W2 p * (∑ r : Fin ((m1 - 2) + 1), W1 r * c1 r * A r p) ^ 2) := by
        rw [mul_comm (Ly1 ^ 2) (Ly2 ^ 2), mul_assoc]
        congr 1
        conv_lhs => rw [mul_sum_fin]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← hL1F2 p]; ring
      have hterm_ll :
          Ly1 ^ 2 * Ly2 ^ 2 * L1_L2 ^ 2 =
          (∑ r : Fin ((m1 - 2) + 1), ∑ p : Fin ((m2 - 2) + 1), W1 r * W2 p * c1 r * c2 p * A r p) ^ 2 := by
        rw [← hL1L2]; ring
      calc Ly1 ^ 2 * Ly2 ^ 2 * (S_A2 - (∑ r, W1 r * F1_L2 r ^ 2) - (∑ p, W2 p * L1_F2 p ^ 2) + L1_L2 ^ 2)
          = Ly1 ^ 2 * Ly2 ^ 2 * S_A2 -
            Ly1 ^ 2 * Ly2 ^ 2 * (∑ r, W1 r * F1_L2 r ^ 2) -
            Ly1 ^ 2 * Ly2 ^ 2 * (∑ p, W2 p * L1_F2 p ^ 2) +
            Ly1 ^ 2 * Ly2 ^ 2 * L1_L2 ^ 2 := by ring
        _ = (Qu + B1) * (Qz + B2) * S_A2 -
            (Qu + B1) * (∑ r, W1 r * (∑ p, W2 p * c2 p * A r p) ^ 2) -
            (Qz + B2) * (∑ p, W2 p * (∑ r, W1 r * c1 r * A r p) ^ 2) +
            (∑ r, ∑ p, W1 r * W2 p * c1 r * c2 p * A r p) ^ 2 := by
            rw [hterm_r, hterm_p, hterm_ll, hLy1_sq, hLy2_sq]
        _ = T1 + T2 + T3 + T4 := by
            have h := tensor_lagrange_sos W1 W2 c1 c2 A Qu Qz
            dsimp only [T1, T2, T3, T4, S_A2, B1, B2] at h ⊢
            linarith
    calc Ly1 ^ 2 * Ly2 ^ 2 * (3 * α ^ 2 * Qu * Qz +
            (S_A2 - (∑ r, W1 r * F1_L2 r ^ 2) - (∑ p, W2 p * L1_F2 p ^ 2) + L1_L2 ^ 2))
        = 3 * Ly1 ^ 2 * Ly2 ^ 2 * α ^ 2 * Qu * Qz +
          Ly1 ^ 2 * Ly2 ^ 2 * (S_A2 - (∑ r, W1 r * F1_L2 r ^ 2) - (∑ p, W2 p * L1_F2 p ^ 2) + L1_L2 ^ 2) := by ring
      _ = 3 * Ly1 ^ 2 * Ly2 ^ 2 * α ^ 2 * Qu * Qz + T1 + T2 + T3 + T4 := by rw [hY_part]; ring
  have hT0_nn : 0 ≤ 3 * Ly1 ^ 2 * Ly2 ^ 2 * α ^ 2 * Qu * Qz := by positivity
  have hT1_nn : 0 ≤ T1 := mul_nonneg (mul_nonneg hQu.le hQz.le)
    (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun p _ => by
      have := hW1_pos r; have := hW2_pos p; positivity)
  have hT2_nn : 0 ≤ T2 := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => by
      have := hW1_pos r; have := hW2_pos p; have := hW2_pos q; positivity)
  have hT3_nn : 0 ≤ T3 := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun p _ => by
      have := hW1_pos r; have := hW1_pos s; have := hW2_pos p; positivity)
  have hT4_nn : 0 ≤ T4 := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => by
        have := hW1_pos r; have := hW1_pos s; have := hW2_pos p; have := hW2_pos q; positivity)
  have hLsq_pos : 0 < Ly1 ^ 2 * Ly2 ^ 2 := mul_pos hLy1_sq_pos hLy2_sq_pos
  have hnn : 0 ≤ u2m1U2m2Quad θ1 θ2 xP1 xP2 X :=
    nonneg_of_mul_nonneg_right (by rw [hSOS_eq]; linarith) hLsq_pos
  refine ⟨hnn, ⟨fun hQ0 => ?_, ?_⟩⟩
  · have hsum0 : 3 * Ly1 ^ 2 * Ly2 ^ 2 * α ^ 2 * Qu * Qz + T1 + T2 + T3 + T4 = 0 := by
      rw [← hSOS_eq, hQ0, mul_zero]
    have hα_term0 : 3 * Ly1 ^ 2 * Ly2 ^ 2 * α ^ 2 * Qu * Qz = 0 := by linarith
    have hT1_0 : T1 = 0 := by linarith
    have hα0 : α = 0 := by
      have hfac : 3 * Ly1 ^ 2 * Ly2 ^ 2 * Qu * Qz ≠ 0 := by positivity
      have hmul : (3 * Ly1 ^ 2 * Ly2 ^ 2 * Qu * Qz) * α ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hfac)
    have hxP1_0 : xP1 = 0 := by rw [hxP1, hα0]; ring
    have hxP2_0 : xP2 = 0 := by rw [hxP2, hα0]; ring
    have hSA2_0 : S_A2 = 0 :=
      (mul_eq_zero.mp hT1_0).resolve_left (ne_of_gt (mul_pos hQu hQz))
    have houter : ∀ r, (∑ p : Fin ((m2 - 2) + 1), W1 r * W2 p * A r p ^ 2) = 0 := fun r =>
      (Finset.sum_eq_zero_iff_of_nonneg fun r' _ =>
        Finset.sum_nonneg fun p _ => by
          have := hW1_pos r'; have := hW2_pos p; positivity).mp hSA2_0 r (Finset.mem_univ r)
    have hA0 : ∀ r p, A r p = 0 := fun r p => by
      have hinner : W1 r * W2 p * A r p ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun p' _ => by
          have := hW1_pos r; have := hW2_pos p'; positivity).mp (houter r) p (Finset.mem_univ p)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hinner).resolve_left (ne_of_gt (mul_pos (hW1_pos r) (hW2_pos p))))
    -- Non-degeneracy on factor 1: for every `p`, `wCol a = ∑ b, F2 p b * V a b = 0`
    have hwCol0 : ∀ p a, (∑ b : Fin m2, F2 p b * V a b) = 0 := by
      intro p
      let wCol : Fin m1 → ℝ := fun a => ∑ b : Fin m2, F2 p b * V a b
      have hF1_w : ∀ r, (∑ a : Fin m1, F1 r a * wCol a) = 0 := by
        intro r
        have heq : (∑ a : Fin m1, F1 r a * wCol a) = A r p := by
          dsimp only [wCol, A]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [heq, hA0 r p]
      have hL1_w : L_neg hm1 θ1 wCol = 0 := by
        rw [← lNegVec_dot]
        have heq : (∑ a : Fin m1, L1 a * wCol a) = L1_F2 p := by
          dsimp only [wCol, L1_F2]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [heq]
        have hmul := hL1F2 p
        simp only [hA0, mul_zero, Finset.sum_const_zero] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left hLy1_ne
      intro a
      exact congrFun (doob_frame_nondeg hm1 θ1 hθ1_lt hθ1_span hF1_w hL1_w) a
    -- Non-degeneracy on factor 2: for every `a`, `wRow b = V a b = 0`
    have hV0 : ∀ a b, V a b = 0 := by
      intro a
      let wRow : Fin m2 → ℝ := fun b => V a b
      have hF2_w : ∀ p, (∑ b : Fin m2, F2 p b * wRow b) = 0 := fun p => hwCol0 p a
      have hL2_w : L_neg hm2 θ2 wRow = 0 := by
        rw [← lNegVec_dot]
        have hmul := hV_L2 a
        simp only [hwCol0, mul_zero, Finset.sum_const_zero] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left hLy2_ne
      intro b
      exact congrFun (doob_frame_nondeg hm2 θ2 hθ2_lt hθ2_span hF2_w hL2_w) b
    -- Invert `V = S₁ Y S₂ = 0` via `T₁ V T₂ = Y`
    have hY0 : ∀ i0 j0, Y i0 j0 = 0 := by
      intro i0 j0
      have hTS1 := T_mul_S_eq_one hm1 θ1 hθ1_lt hθ1_span
      have hST2 := S_mul_T_eq_one hm2 θ2 hθ2_lt hθ2_span
      have hinv : (∑ a : Fin m1, ∑ b : Fin m2, T_mat hm1 θ1 i0 a * V a b * T_mat hm2 θ2 b j0) = Y i0 j0 := by
        have hpt : ∀ a b,
            T_mat hm1 θ1 i0 a * V a b * T_mat hm2 θ2 b j0 =
            ∑ i : Fin m1, ∑ j : Fin m2,
              (T_mat hm1 θ1 i0 a * S_mat θ1 a i) * Y i j * (S_mat θ2 j b * T_mat hm2 θ2 b j0) := by
          intro a b; dsimp only [V]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hpt]
        conv_lhs =>
          arg 2; ext a
          rw [Finset.sum_comm]
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        have hcol1 : ∀ i : Fin m1,
            (∑ a : Fin m1, ∑ j : Fin m2, ∑ b : Fin m2,
              (T_mat hm1 θ1 i0 a * S_mat θ1 a i) * Y i j * (S_mat θ2 j b * T_mat hm2 θ2 b j0)) =
            (1 : Matrix (Fin m1) (Fin m1) ℝ) i0 i * Y i j0 := by
          intro i
          rw [Finset.sum_comm]
          have hinner : ∀ j : Fin m2,
              (∑ a : Fin m1, ∑ b : Fin m2,
                (T_mat hm1 θ1 i0 a * S_mat θ1 a i) * Y i j * (S_mat θ2 j b * T_mat hm2 θ2 b j0)) =
              (1 : Matrix (Fin m1) (Fin m1) ℝ) i0 i * Y i j * (1 : Matrix (Fin m2) (Fin m2) ℝ) j j0 := by
            intro j
            have h1 := congrFun (congrFun hTS1 i0) i
            have h2 := congrFun (congrFun hST2 j) j0
            rw [Matrix.mul_apply] at h1 h2
            simp_rw [← Finset.mul_sum, h2, ← Finset.sum_mul, h1]
          simp_rw [hinner]
          simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [hcol1]
        simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hzero : (∑ a : Fin m1, ∑ b : Fin m2, T_mat hm1 θ1 i0 a * V a b * T_mat hm2 θ2 b j0) = 0 := by
        simp [hV0]
      linarith
    have hX0 : X = 0 := by
      funext i j
      rw [hX_eq i j, hα0, hY0 i j]
      simp
    exact ⟨hxP1_0, hxP2_0, hX0⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp [u2m1U2m2Quad]

end DoubleInfiniteMainTheorem

end WannererDoubleInfinite

#print axioms WannererDoubleInfinite.tensor_lagrange_sos
#print axioms WannererDoubleInfinite.wannerer_U2m1_U2m2_hodge_riemann
