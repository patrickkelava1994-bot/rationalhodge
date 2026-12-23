/-
  hodge16.lean (WannererAllM)

  Self-contained Lean 4 + Mathlib4 proof of Wannerer Conjecture 1.8 (arXiv:2504.16678)
  for the ENTIRE INFINITE FAMILY of non-Boolean rank-4 Euclidean matroids
    U_{2,m} ⊕ B₂   (ALL m ≥ 3, ALL Euclidean angles θ₀ < ... < θ_{m-1} spanning < π,
                    ALL positive cone weights (w₀..w_{m-1}, w₄, w₅) ∈ ℝ_{>0}^{m+2}):

    1. Exact cyclic-tridiagonal inverse T_m(θ) · S_m(θ) = I_m of the Euclidean sine
       matrix S_m(θ)_{ij} = |sin(θ_i - θ_j)| for ALL m ≥ 3 (discrete Sturm–Liouville
       Green's function on S¹).
    2. Exact edge-telescoping Doob h-transform splitting yᵀ(-T_m)v into (m - 1)
       positively weighted squares minus 1 negative square for ALL m ≥ 3 (proving
       exact Lorentzian signature (1, m - 1) of S_m).
    3. Unconditional Reverse Cauchy–Schwarz / Alexandrov–Fenchel inequality
       (wᵀ S_m w)(xᵀ S_m x) ≤ (wᵀ S_m x)² for ALL m ≥ 3 and ALL w ∈ ℝ_{>0}^m.
    4. Full primitive-subspace theorem on P²(U_{2,m} ⊕ B₂) = ker(· ℓ_w : A² → A³):
       strict Hodge–Riemann positivity Q(x) ≥ 0 with Q(x) = 0 ↔ x = 0 for ALL m ≥ 3.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib

open scoped BigOperators

namespace WannererAllM

/-! ============================================================================
    SECTION 1 — CYCLIC INDEXING, ANGULAR GAPS & TRIGONOMETRIC IDENTITIES
    ============================================================================ -/

section CyclicAngles

def fin0 {m : ℕ} (hm : 3 ≤ m) : Fin m := ⟨0, by omega⟩
def fin1 {m : ℕ} (hm : 3 ≤ m) : Fin m := ⟨1, by omega⟩
def finLast {m : ℕ} (hm : 3 ≤ m) : Fin m := ⟨m - 1, by omega⟩

def cycNext {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩

def cycPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩

private def cycNextEquiv {m : ℕ} (hm : 3 ≤ m) : Fin m ≃ Fin m where
  toFun := cycNext hm
  invFun := cycPrev hm
  left_inv i := by
    ext
    simp only [cycNext, cycPrev]
    have hiLt := i.isLt
    by_cases h : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + m - 1 = i.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hiLt]
    · have hi : i.val = m - 1 := by omega
      rw [hi, show m - 1 + 1 = m by omega, Nat.mod_self, zero_add,
          Nat.mod_eq_of_lt (by omega : m - 1 < m)]
  right_inv i := by
    ext
    simp only [cycNext, cycPrev]
    have hiLt := i.isLt
    by_cases h : i.val = 0
    · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
          show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i.val - 1 < m),
          show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hiLt]

private lemma cycNext_cycPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycNext hm (cycPrev hm i) = i :=
  (cycNextEquiv hm).right_inv i

private lemma cycNext_of_lt {m : ℕ} (hm : 3 ≤ m) {i : Fin m} (hlt : i.val + 1 < m) :
    cycNext hm i = ⟨i.val + 1, hlt⟩ := by
  ext; simp only [cycNext]; exact Nat.mod_eq_of_lt hlt

private lemma cycNext_of_not_lt {m : ℕ} (hm : 3 ≤ m) {i : Fin m} (hlt : ¬ i.val + 1 < m) :
    cycNext hm i = fin0 hm := by
  ext
  simp only [cycNext, fin0]
  have hiLt := i.isLt
  rw [show i.val + 1 = m by omega, Nat.mod_self]

private lemma cycPrev_of_zero {m : ℕ} (hm : 3 ≤ m) {i : Fin m} (h0 : i.val = 0) :
    cycPrev hm i = finLast hm := by
  ext
  simp only [cycPrev, finLast]
  rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]

private lemma cycPrev_of_ne_zero {m : ℕ} (hm : 3 ≤ m) {i : Fin m} (h0 : i.val ≠ 0) :
    cycPrev hm i = ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  ext
  simp only [cycPrev]
  have hiLt := i.isLt
  rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val - 1 < m)]

private lemma cycNext_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : cycNext hm i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycNext] at hv
  have hiLt := i.isLt
  by_cases h1 : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have hi : i.val = m - 1 := by omega
    rw [hi, show m - 1 + 1 = m by omega, Nat.mod_self] at hv; omega

private lemma cycPrev_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : cycPrev hm i ≠ i := by
  intro h
  have h1 : cycNext hm (cycPrev hm i) = cycNext hm i := congrArg (cycNext hm) h
  rw [cycNext_cycPrev hm i] at h1
  exact cycNext_ne_self hm i h1.symm

private lemma cycNext_ne_cycPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : cycNext hm i ≠ cycPrev hm i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycNext, cycPrev] at hv
  have hiLt := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m),
        Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv
    omega
  · by_cases h1 : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1, show i.val + m - 1 = (i.val - 1) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m)] at hv
      omega
    · have hi : i.val = m - 1 := by omega
      rw [hi, show m - 1 + 1 = m by omega, Nat.mod_self,
          show m - 1 + m - 1 = (m - 2) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : m - 2 < m)] at hv
      omega

/-- Cyclic angular gap `d_k = θ_{k+1} - θ_k` (`k < m - 1`) and `d_{m-1} = π - (θ_{m-1} - θ_0)`. -/
noncomputable def gap {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) (k : Fin m) : ℝ :=
  if h : k.val + 1 < m then θ ⟨k.val + 1, h⟩ - θ k
  else Real.pi - (θ k - θ (fin0 hm))

private lemma gap_of_lt {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) {k : Fin m} (hlt : k.val + 1 < m) :
    gap hm θ k = θ ⟨k.val + 1, hlt⟩ - θ k := by
  unfold gap; simp only [hlt, ↓reduceDIte]

private lemma gap_last {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) :
    gap hm θ (finLast hm) = Real.pi - (θ (finLast hm) - θ (fin0 hm)) := by
  unfold gap
  have hnot : ¬ ((finLast hm).val + 1 < m) := by simp only [finLast]; omega
  simp only [hnot, ↓reduceDIte]

/-- Cotangent `cos d / sin d`. -/
noncomputable def cotR (x : ℝ) : ℝ := Real.cos x / Real.sin x

/-- Euclidean sine matrix `S_m(θ)_{ij} = |sin(θ_i - θ_j)|`. -/
noncomputable def S_mat {m : ℕ} (θ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => |Real.sin (θ i - θ j)|

/-- Explicit cyclic-tridiagonal inverse matrix `T_m(θ)` of `S_m(θ)`. -/
noncomputable def T_mat {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    if j = i then -(cotR (gap hm θ (cycPrev hm i)) + cotR (gap hm θ i)) / 2
    else if j = cycNext hm i then 1 / (2 * Real.sin (gap hm θ i))
    else if j = cycPrev hm i then 1 / (2 * Real.sin (gap hm θ (cycPrev hm i)))
    else 0

/-- Bilinear form `xᵀ M y = ∑ i j, x_i M_{ij} y_j`. -/
def bilinForm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, x i * M i j * y j

private lemma S_mat_symm {m : ℕ} (θ : Fin m → ℝ) (i j : Fin m) :
    S_mat θ i j = S_mat θ j i := by
  simp only [S_mat, Matrix.of_apply]
  rw [← neg_sub (θ j) (θ i), Real.sin_neg, abs_neg]

private lemma S_mat_diag {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    S_mat θ i i = 0 := by
  simp [S_mat]

private lemma θ_mono {m : ℕ} (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j) {i j : Fin m} (hij : i ≤ j) :
    θ i ≤ θ j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hθ_lt i j hlt).le

private lemma gap_bounds {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi) (k : Fin m) :
    0 < gap hm θ k ∧ gap hm θ k < Real.pi := by
  unfold gap
  split_ifs with h
  · have hlt : θ k < θ ⟨k.val + 1, h⟩ := hθ_lt k ⟨k.val + 1, h⟩ (by simp [Fin.lt_def])
    have h0 : θ (fin0 hm) ≤ θ k := θ_mono θ hθ_lt (by simp [Fin.le_def, fin0])
    have h1 : θ ⟨k.val + 1, h⟩ ≤ θ (finLast hm) :=
      θ_mono θ hθ_lt (by simp only [Fin.le_def, finLast]; omega)
    exact ⟨by linarith, by linarith⟩
  · have hk : k = finLast hm := by
      ext; simp only [finLast]; have := k.isLt; omega
    rw [hk]
    have hpos : θ (fin0 hm) < θ (finLast hm) :=
      hθ_lt (fin0 hm) (finLast hm) (by simp only [Fin.lt_def, fin0, finLast]; omega)
    exact ⟨by linarith, by linarith⟩

private lemma sin_gap_pos {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi) (k : Fin m) :
    0 < Real.sin (gap hm θ k) := by
  obtain ⟨h1, h2⟩ := gap_bounds hm θ hθ_lt hθ_span k
  exact Real.sin_pos_of_pos_of_lt_pi h1 h2

private lemma sum_three_ite {m : ℕ} (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (va vb vc : ℝ) (f : Fin m → ℝ) :
    (∑ j : Fin m, (if j = a then va else if j = b then vb else if j = c then vc else 0) * f j) =
      va * f a + vb * f b + vc * f c := by
  have hpt : ∀ j : Fin m,
      (if j = a then va else if j = b then vb else if j = c then vc else 0) * f j =
      (if j = a then va * f j else 0) + (if j = b then vb * f j else 0) +
      (if j = c then vc * f j else 0) := by
    intro j
    by_cases hja : j = a
    · subst hja; simp [hab, hac]
    · by_cases hjb : j = b
      · subst hjb; simp [hja, hbc]
      · by_cases hjc : j = c
        · subst hjc; simp [hja, hjb]
        · simp [hja, hjb, hjc]
  simp_rw [hpt]
  simp [Finset.sum_add_distrib]

/-- Core 3-term Sturm–Liouville trigonometric cancellation identity. -/
private lemma trig_three_term_cancel {t d1 d2 : ℝ} (h1 : Real.sin d1 ≠ 0) (h2 : Real.sin d2 ≠ 0) :
    -(cotR d1 + cotR d2) / 2 * Real.sin t +
      1 / (2 * Real.sin d2) * Real.sin (t - d2) +
      1 / (2 * Real.sin d1) * Real.sin (t + d1) = 0 := by
  unfold cotR
  rw [Real.sin_sub, Real.sin_add]
  field_simp [h1, h2]
  ring

private lemma abs_sin_shift_pi (x : ℝ) :
    |Real.sin (x + Real.pi)| = |Real.sin x| ∧ |Real.sin (x - Real.pi)| = |Real.sin x| := by
  rw [Real.sin_add_pi, Real.sin_sub_pi, abs_neg]
  exact ⟨rfl, rfl⟩

/-- **Theorem 1: Exact Cyclic-Tridiagonal Inverse `T_m(θ) · S_m(θ) = I_m` (ALL `m ≥ 3`).** -/
theorem T_mul_S_eq_one {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi) :
    T_mat hm θ * S_mat θ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 : i ≠ cycNext hm i := (cycNext_ne_self hm i).symm
  have h2 : i ≠ cycPrev hm i := (cycPrev_ne_self hm i).symm
  have h3 : cycNext hm i ≠ cycPrev hm i := cycNext_ne_cycPrev hm i
  have hrow : (∑ k : Fin m, T_mat hm θ i k * S_mat θ k j) =
      -(cotR (gap hm θ (cycPrev hm i)) + cotR (gap hm θ i)) / 2 * S_mat θ i j +
      1 / (2 * Real.sin (gap hm θ i)) * S_mat θ (cycNext hm i) j +
      1 / (2 * Real.sin (gap hm θ (cycPrev hm i))) * S_mat θ (cycPrev hm i) j := by
    simpa only [T_mat, Matrix.of_apply] using
      sum_three_ite i (cycNext hm i) (cycPrev hm i) h1 h2 h3
        (-(cotR (gap hm θ (cycPrev hm i)) + cotR (gap hm θ i)) / 2)
        (1 / (2 * Real.sin (gap hm θ i)))
        (1 / (2 * Real.sin (gap hm θ (cycPrev hm i))))
        (fun k => S_mat θ k j)
  rw [hrow]
  have hd_prev_pos := sin_gap_pos hm θ hθ_lt hθ_span (cycPrev hm i)
  have hd_i_pos := sin_gap_pos hm θ hθ_lt hθ_span i
  have hd_prev_ne : Real.sin (gap hm θ (cycPrev hm i)) ≠ 0 := ne_of_gt hd_prev_pos
  have hd_i_ne : Real.sin (gap hm θ i) ≠ 0 := ne_of_gt hd_i_pos
  let α : ℝ := if i.val = 0 then θ (finLast hm) - Real.pi else θ (cycPrev hm i)
  let β : ℝ := θ i
  let γ : ℝ := if i.val + 1 < m then θ (cycNext hm i) else θ (fin0 hm) + Real.pi
  have hαβ : β - α = gap hm θ (cycPrev hm i) := by
    dsimp only [α, β]
    by_cases h0 : i.val = 0
    · have hi0 : i = fin0 hm := Fin.ext h0
      simp only [h0, ↓reduceIte]
      rw [cycPrev_of_zero hm h0, gap_last hm θ, hi0]
      ring
    · simp only [h0, ↓reduceIte]
      have hcp := cycPrev_of_ne_zero hm h0
      have hlt_cp : (cycPrev hm i).val + 1 < m := by
        rw [hcp]; simp only; have := i.isLt; omega
      rw [gap_of_lt hm θ hlt_cp]
      have hsucc : (⟨(cycPrev hm i).val + 1, hlt_cp⟩ : Fin m) = i := by
        apply Fin.ext
        have hv : (cycPrev hm i).val = i.val - 1 := congrArg Fin.val hcp
        change (cycPrev hm i).val + 1 = i.val
        omega
      rw [hsucc]
  have hβγ : γ - β = gap hm θ i := by
    dsimp only [γ, β]
    by_cases hlt : i.val + 1 < m
    · simp only [hlt, ↓reduceIte]
      rw [cycNext_of_lt hm hlt, gap_of_lt hm θ hlt]
    · simp only [hlt, ↓reduceIte]
      have hil : i = finLast hm := by ext; simp only [finLast]; have := i.isLt; omega
      rw [hil, gap_last hm θ]
      ring
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, S_mat_diag, mul_zero, zero_add]
    have hS_next : S_mat θ (cycNext hm i) i = Real.sin (gap hm θ i) := by
      simp only [S_mat, Matrix.of_apply]
      have hEq : |Real.sin (θ (cycNext hm i) - θ i)| = |Real.sin (γ - β)| := by
        dsimp only [γ, β]
        by_cases hlt : i.val + 1 < m
        · simp only [hlt, ↓reduceIte]
        · simp only [hlt, ↓reduceIte]
          rw [cycNext_of_not_lt hm hlt,
              show θ (fin0 hm) + Real.pi - θ i = (θ (fin0 hm) - θ i) + Real.pi by ring,
              (abs_sin_shift_pi _).1]
      rw [hEq, hβγ, abs_of_pos hd_i_pos]
    have hS_prev : S_mat θ (cycPrev hm i) i = Real.sin (gap hm θ (cycPrev hm i)) := by
      simp only [S_mat, Matrix.of_apply]
      have hEq : |Real.sin (θ (cycPrev hm i) - θ i)| = |Real.sin (β - α)| := by
        dsimp only [α, β]
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceIte]
          rw [cycPrev_of_zero hm h0,
              show θ i - (θ (finLast hm) - Real.pi) = -(θ (finLast hm) - θ i) + Real.pi by ring,
              (abs_sin_shift_pi _).1, Real.sin_neg, abs_neg]
        · simp only [h0, ↓reduceIte]
          rw [← neg_sub (θ i) (θ (cycPrev hm i)), Real.sin_neg, abs_neg]
      rw [hEq, hαβ, abs_of_pos hd_prev_pos]
    rw [hS_next, hS_prev]
    field_simp [hd_i_ne, hd_prev_ne]
    ring
  · simp only [hij, ↓reduceIte]
    let φ : ℝ := if i.val < j.val then θ j else θ j + Real.pi
    have hγ_le_φ : γ ≤ φ := by
      dsimp only [γ, φ]
      by_cases hlt : i.val + 1 < m
      · rw [cycNext_of_lt hm hlt]
        simp only [hlt, ↓reduceIte]
        by_cases hij_lt : i.val < j.val
        · simp only [hij_lt, ↓reduceIte]
          exact θ_mono θ hθ_lt (by simp only [Fin.le_def]; omega)
        · simp only [hij_lt, ↓reduceIte]
          have h1' : θ ⟨i.val + 1, hlt⟩ ≤ θ (finLast hm) :=
            θ_mono θ hθ_lt (by simp only [Fin.le_def, finLast]; omega)
          have h2' : θ (fin0 hm) ≤ θ j := θ_mono θ hθ_lt (by simp [Fin.le_def, fin0])
          linarith
      · have hiLt := i.isLt
        have hjLt := j.isLt
        have hnot : ¬ (i.val < j.val) := by omega
        simp only [hlt, hnot, ↓reduceIte]
        have h0j : θ (fin0 hm) ≤ θ j := θ_mono θ hθ_lt (by simp [Fin.le_def, fin0])
        linarith
    have hφ_le_αpi : φ ≤ α + Real.pi := by
      dsimp only [α, φ]
      by_cases h0 : i.val = 0
      · have hj_pos : 0 < j.val := by
          have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
          omega
        simp only [h0, hj_pos, ↓reduceIte]
        have hj_le : θ j ≤ θ (finLast hm) :=
          θ_mono θ hθ_lt (by simp only [Fin.le_def, finLast]; have := j.isLt; omega)
        linarith
      · rw [cycPrev_of_ne_zero hm h0]
        simp only [h0, ↓reduceIte]
        by_cases hij_lt : i.val < j.val
        · simp only [hij_lt, ↓reduceIte]
          have h1' : θ j ≤ θ (finLast hm) :=
            θ_mono θ hθ_lt (by simp only [Fin.le_def, finLast]; have := j.isLt; omega)
          have h2' : θ (fin0 hm) ≤ θ ⟨i.val - 1, by have := i.isLt; omega⟩ :=
            θ_mono θ hθ_lt (by simp [Fin.le_def, fin0])
          linarith
        · simp only [hij_lt, ↓reduceIte]
          have hj_lt : j.val < i.val := by
            have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
            omega
          have hj_le : θ j ≤ θ ⟨i.val - 1, by have := i.isLt; omega⟩ :=
            θ_mono θ hθ_lt (by simp only [Fin.le_def]; omega)
          linarith
    have hd_prev_lt := (gap_bounds hm θ hθ_lt hθ_span (cycPrev hm i)).1
    have hd_i_lt := (gap_bounds hm θ hθ_lt hθ_span i).1
    have hα_lt_β : α < β := by linarith
    have hβ_lt_γ : β < γ := by linarith
    have hSi : S_mat θ i j = Real.sin (φ - β) := by
      simp only [S_mat, Matrix.of_apply]
      have habs : |Real.sin (θ i - θ j)| = |Real.sin (φ - β)| := by
        dsimp only [φ, β]
        by_cases hij_lt : i.val < j.val
        · simp only [hij_lt, ↓reduceIte]
          rw [← neg_sub (θ j) (θ i), Real.sin_neg, abs_neg]
        · simp only [hij_lt, ↓reduceIte]
          rw [show θ j + Real.pi - θ i = (θ j - θ i) + Real.pi by ring,
              (abs_sin_shift_pi _).1, ← neg_sub (θ j) (θ i), Real.sin_neg, abs_neg]
      rw [habs, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    have hSn : S_mat θ (cycNext hm i) j = Real.sin ((φ - β) - gap hm θ i) := by
      simp only [S_mat, Matrix.of_apply]
      have harg : (φ - β) - gap hm θ i = φ - γ := by linarith
      rw [harg]
      have habs : |Real.sin (θ (cycNext hm i) - θ j)| = |Real.sin (φ - γ)| := by
        dsimp only [φ, γ]
        by_cases hlt : i.val + 1 < m
        · by_cases hij_lt : i.val < j.val
          · simp only [hij_lt, hlt, ↓reduceIte]
            rw [← neg_sub (θ j) (θ (cycNext hm i)), Real.sin_neg, abs_neg]
          · simp only [hij_lt, hlt, ↓reduceIte]
            rw [show θ j + Real.pi - θ (cycNext hm i) = (θ j - θ (cycNext hm i)) + Real.pi by ring,
                (abs_sin_shift_pi _).1, ← neg_sub (θ j) (θ (cycNext hm i)), Real.sin_neg, abs_neg]
        · have hnot : ¬ (i.val < j.val) := by have := i.isLt; have := j.isLt; omega
          simp only [hnot, hlt, ↓reduceIte]
          rw [cycNext_of_not_lt hm hlt,
              show θ j + Real.pi - (θ (fin0 hm) + Real.pi) = -(θ (fin0 hm) - θ j) by ring,
              Real.sin_neg, abs_neg]
      rw [habs, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    have hSp : S_mat θ (cycPrev hm i) j = Real.sin ((φ - β) + gap hm θ (cycPrev hm i)) := by
      simp only [S_mat, Matrix.of_apply]
      have harg : (φ - β) + gap hm θ (cycPrev hm i) = φ - α := by linarith
      rw [harg]
      have habs : |Real.sin (θ (cycPrev hm i) - θ j)| = |Real.sin (φ - α)| := by
        dsimp only [φ, α]
        by_cases h0 : i.val = 0
        · have hj_pos : 0 < j.val := by
            have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
            omega
          simp only [h0, hj_pos, ↓reduceIte]
          rw [cycPrev_of_zero hm h0,
              show θ j - (θ (finLast hm) - Real.pi) = (θ j - θ (finLast hm)) + Real.pi by ring,
              (abs_sin_shift_pi _).1, ← neg_sub (θ j) (θ (finLast hm)), Real.sin_neg, abs_neg]
        · by_cases hij_lt : i.val < j.val
          · simp only [hij_lt, h0, ↓reduceIte]
            rw [← neg_sub (θ j) (θ (cycPrev hm i)), Real.sin_neg, abs_neg]
          · simp only [hij_lt, h0, ↓reduceIte]
            rw [show θ j + Real.pi - θ (cycPrev hm i) = (θ j - θ (cycPrev hm i)) + Real.pi by ring,
                (abs_sin_shift_pi _).1, ← neg_sub (θ j) (θ (cycPrev hm i)), Real.sin_neg, abs_neg]
      rw [habs, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    rw [hSi, hSn, hSp]
    exact trig_three_term_cancel hd_prev_ne hd_i_ne

end CyclicAngles

/-! ============================================================================
    SECTION 2 — EDGE-TELESCOPING DOOB h-TRANSFORM: LORENTZIAN (m - 1, 1)
                BILINEAR DECOMPOSITION OF -T_m(θ) FOR ALL m ≥ 3
    ============================================================================ -/

section DoobTransform

/-- Interior indices `j + 1` and `j + 2` for `j : Fin (m - 2)`. -/
def k1 {m : ℕ} (hm : 3 ≤ m) (j : Fin (m - 2)) : Fin m :=
  ⟨j.val + 1, by have := j.isLt; omega⟩

def k2 {m : ℕ} (hm : 3 ≤ m) (j : Fin (m - 2)) : Fin m :=
  ⟨j.val + 2, by have := j.isLt; omega⟩

/-- Single cycle-edge contribution to `yᵀ (-T_m) v`. -/
noncomputable def edgeTerm {m : ℕ} (hm : 3 ≤ m) (θ y v : Fin m → ℝ) (k : Fin m) : ℝ :=
  (cotR (gap hm θ k) * (y k * v k + y (cycNext hm k) * v (cycNext hm k)) -
    (y k * v (cycNext hm k) + y (cycNext hm k) * v k) / Real.sin (gap hm θ k)) / 2

/-- Discrete ground-state eigenfunction `z_k = sin(θ_k - θ_0)` (positive for `1 ≤ k ≤ m - 1`). -/
noncomputable def zGround {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) (k : Fin m) : ℝ :=
  Real.sin (θ k - θ (fin0 hm))

private lemma zGround_pos {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    {k : Fin m} (hk : 0 < k.val) :
    0 < zGround hm θ k := by
  unfold zGround
  have h1 : θ (fin0 hm) < θ k := hθ_lt (fin0 hm) k (by simp [Fin.lt_def, fin0, hk])
  have h2 : θ k ≤ θ (finLast hm) :=
    θ_mono θ hθ_lt (by simp only [Fin.le_def, finLast]; have := k.isLt; omega)
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- Positive-semidefinite `(m - 1)`-square bilinear form `B_pos(y, v)` in the Doob decomposition of `-T_m`. -/
noncomputable def B_pos {m : ℕ} (hm : 3 ≤ m) (θ y v : Fin m → ℝ) : ℝ :=
  let c0 := (cotR (gap hm θ (fin0 hm)) + cotR (gap hm θ (finLast hm))) / 2
  let u1 := y (fin1 hm) / zGround hm θ (fin1 hm)
  let um := y (finLast hm) / zGround hm θ (finLast hm)
  let q1 := v (fin1 hm) / zGround hm θ (fin1 hm)
  let qm := v (finLast hm) / zGround hm θ (finLast hm)
  (∑ j : Fin (m - 2),
    (zGround hm θ (k1 hm j) * zGround hm θ (k2 hm j) / (2 * Real.sin (gap hm θ (k1 hm j)))) *
      (y (k1 hm j) / zGround hm θ (k1 hm j) - y (k2 hm j) / zGround hm θ (k2 hm j)) *
      (v (k1 hm j) / zGround hm θ (k1 hm j) - v (k2 hm j) / zGround hm θ (k2 hm j))) +
  ((c0 + 1) / 2 * y (fin0 hm) - (u1 + um) / 2) *
  ((c0 + 1) / 2 * v (fin0 hm) - (q1 + qm) / 2)

/-- Single negative linear functional `L_neg(y)` in the Doob decomposition of `-T_m`. -/
noncomputable def L_neg {m : ℕ} (hm : 3 ≤ m) (θ y : Fin m → ℝ) : ℝ :=
  let c0 := (cotR (gap hm θ (fin0 hm)) + cotR (gap hm θ (finLast hm))) / 2
  let u1 := y (fin1 hm) / zGround hm θ (fin1 hm)
  let um := y (finLast hm) / zGround hm θ (finLast hm)
  (c0 - 1) / 2 * y (fin0 hm) - (u1 + um) / 2

private lemma bilinForm_neg_T_eq_edgeSum {m : ℕ} (hm : 3 ≤ m) (θ y v : Fin m → ℝ) :
    bilinForm (-T_mat hm θ) y v = ∑ k : Fin m, edgeTerm hm θ y v k := by
  unfold bilinForm
  have hrow : ∀ i : Fin m,
      (∑ j : Fin m, y i * (-T_mat hm θ) i j * v j) =
      (cotR (gap hm θ (cycPrev hm i)) + cotR (gap hm θ i)) / 2 * (y i * v i) -
      1 / (2 * Real.sin (gap hm θ i)) * (y i * v (cycNext hm i)) -
      1 / (2 * Real.sin (gap hm θ (cycPrev hm i))) * (y i * v (cycPrev hm i)) := by
    intro i
    have h1 : i ≠ cycNext hm i := (cycNext_ne_self hm i).symm
    have h2 : i ≠ cycPrev hm i := (cycPrev_ne_self hm i).symm
    have h3 : cycNext hm i ≠ cycPrev hm i := cycNext_ne_cycPrev hm i
    have hrw : ∀ j : Fin m, y i * (-T_mat hm θ) i j * v j =
        -(T_mat hm θ i j) * (y i * v j) := fun j => by
      simp only [Matrix.neg_apply]; ring
    simp_rw [hrw]
    have hneg : ∀ j : Fin m, -T_mat hm θ i j =
        if j = i then (cotR (gap hm θ (cycPrev hm i)) + cotR (gap hm θ i)) / 2
        else if j = cycNext hm i then -(1 / (2 * Real.sin (gap hm θ i)))
        else if j = cycPrev hm i then -(1 / (2 * Real.sin (gap hm θ (cycPrev hm i))))
        else 0 := by
      intro j
      simp only [T_mat, Matrix.of_apply]
      split_ifs <;> ring
    simp_rw [hneg]
    rw [sum_three_ite i (cycNext hm i) (cycPrev hm i) h1 h2 h3 _ _ _ (fun j => y i * v j)]
    ring
  simp_rw [hrow]
  have hsplit :
      (∑ i : Fin m,
        ((cotR (gap hm θ (cycPrev hm i)) + cotR (gap hm θ i)) / 2 * (y i * v i) -
         1 / (2 * Real.sin (gap hm θ i)) * (y i * v (cycNext hm i)) -
         1 / (2 * Real.sin (gap hm θ (cycPrev hm i))) * (y i * v (cycPrev hm i)))) =
      (∑ i : Fin m, (cotR (gap hm θ i) * (y i * v i) -
        y i * v (cycNext hm i) / Real.sin (gap hm θ i)) / 2) +
      (∑ i : Fin m, (cotR (gap hm θ (cycPrev hm i)) * (y i * v i) -
        y i * v (cycPrev hm i) / Real.sin (gap hm θ (cycPrev hm i))) / 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  have hshift :
      (∑ i : Fin m, (cotR (gap hm θ (cycPrev hm i)) * (y i * v i) -
        y i * v (cycPrev hm i) / Real.sin (gap hm θ (cycPrev hm i))) / 2) =
      (∑ k : Fin m, (cotR (gap hm θ k) * (y (cycNext hm k) * v (cycNext hm k)) -
        y (cycNext hm k) * v k / Real.sin (gap hm θ k)) / 2) := by
    refine Fintype.sum_equiv (cycNextEquiv hm).symm _ _ fun i => ?_
    have hsym : (cycNextEquiv hm).symm i = cycPrev hm i := rfl
    rw [hsym, cycNext_cycPrev hm i]
  rw [hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by unfold edgeTerm; ring

private lemma sum_fin_split {m : ℕ} (hm : 3 ≤ m) (g : Fin m → ℝ) :
    (∑ k : Fin m, g k) =
      g (fin0 hm) + (∑ j : Fin (m - 2), g (k1 hm j)) + g (finLast hm) := by
  have heq : m = (m - 2) + 1 + 1 := by omega
  let e : Fin m ≃ Fin ((m - 2) + 1 + 1) := finCongr heq
  have h1 : (∑ k : Fin m, g k) = ∑ r : Fin ((m - 2) + 1 + 1), g (e.symm r) :=
    Fintype.sum_equiv e _ _ fun k => by simp [e]
  rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h0 : e.symm (0 : Fin ((m - 2) + 1)).castSucc = fin0 hm := by ext; simp [e, fin0]
  have hlast : e.symm (Fin.last ((m - 2) + 1)) = finLast hm := by
    ext; simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last, finLast]; omega
  have hmid : ∀ j : Fin (m - 2), e.symm j.succ.castSucc = k1 hm j := fun j => by
    ext; simp [e, k1]
  rw [h0, hlast]
  simp_rw [hmid]

private lemma sum_fin_telescope {n : ℕ} (F : Fin (n + 1) → ℝ) :
    (∑ j : Fin n, (F j.succ - F j.castSucc)) = F (Fin.last n) - F 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have ih' := ih (fun r => F r.castSucc)
      have hshift :
          (∑ j : Fin k, (F j.castSucc.succ - F j.castSucc.castSucc)) =
          ∑ j : Fin k, (F j.succ.castSucc - F j.castSucc.castSucc) := by
        refine Finset.sum_congr rfl fun j _ => by rw [Fin.succ_castSucc]
      rw [hshift, ih']
      have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
      have hl : (Fin.last k).succ = Fin.last (k + 1) := rfl
      rw [h0, hl]
      ring

/-- Core interior-edge telescoping identity: `edgeTerm_k - doobTerm_k = F(k+1) - F(k)`. -/
private lemma interior_edge_telescope {t1 t2 y1 y2 v1 v2 : ℝ}
    (hs1 : Real.sin t1 ≠ 0) (hs2 : Real.sin t2 ≠ 0) (hsd : Real.sin (t2 - t1) ≠ 0) :
    (cotR (t2 - t1) * (y1 * v1 + y2 * v2) - (y1 * v2 + y2 * v1) / Real.sin (t2 - t1)) / 2 -
    (Real.sin t1 * Real.sin t2 / (2 * Real.sin (t2 - t1))) *
      (y1 / Real.sin t1 - y2 / Real.sin t2) * (v1 / Real.sin t1 - v2 / Real.sin t2) =
    cotR t2 * y2 * v2 / 2 - cotR t1 * y1 * v1 / 2 := by
  have hsin_d : Real.sin (t2 - t1) = Real.sin t2 * Real.cos t1 - Real.cos t2 * Real.sin t1 :=
    Real.sin_sub t2 t1
  have hcos_d : Real.cos (t2 - t1) = Real.cos t2 * Real.cos t1 + Real.sin t2 * Real.sin t1 :=
    Real.cos_sub t2 t1
  have h1 : cotR (t2 - t1) - Real.sin t2 / (Real.sin t1 * Real.sin (t2 - t1)) = -cotR t1 := by
    unfold cotR
    field_simp [hs1, hsd]
    rw [hcos_d, hsin_d]
    have hpy1 : Real.cos t1 ^ 2 + Real.sin t1 ^ 2 = 1 := Real.cos_sq_add_sin_sq t1
    linear_combination Real.sin t2 * hpy1
  have h2 : cotR (t2 - t1) - Real.sin t1 / (Real.sin t2 * Real.sin (t2 - t1)) = cotR t2 := by
    unfold cotR
    field_simp [hs2, hsd]
    rw [hcos_d, hsin_d]
    have hpy2 : Real.cos t2 ^ 2 + Real.sin t2 ^ 2 = 1 := Real.cos_sq_add_sin_sq t2
    linear_combination Real.sin t1 * hpy2
  have hexp :
      (Real.sin t1 * Real.sin t2 / (2 * Real.sin (t2 - t1))) *
        (y1 / Real.sin t1 - y2 / Real.sin t2) * (v1 / Real.sin t1 - v2 / Real.sin t2) =
      (Real.sin t2 / (Real.sin t1 * Real.sin (t2 - t1))) * (y1 * v1) / 2 +
      (Real.sin t1 / (Real.sin t2 * Real.sin (t2 - t1))) * (y2 * v2) / 2 -
      (y1 * v2 + y2 * v1) / (2 * Real.sin (t2 - t1)) := by
    field_simp [hs1, hs2, hsd]
    ring
  rw [hexp]
  linear_combination (y1 * v1 / 2) * h1 + (y2 * v2 / 2) * h2

/-- **Theorem 2: Exact Lorentzian `(m - 1, 1)` Doob Bilinear Decomposition of `-T_m(θ)` (ALL `m ≥ 3`):**
    For every `m ≥ 3`, ordered Euclidean angles `θ`, and vectors `y, v : Fin m → ℝ`:
      `yᵀ (-T_m(θ)) v = B_pos(y, v) - L_neg(y) · L_neg(v)`. -/
theorem neg_T_bilin_lorentzian_decomp {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    (y v : Fin m → ℝ) :
    bilinForm (-T_mat hm θ) y v = B_pos hm θ y v - L_neg hm θ y * L_neg hm θ v := by
  rw [bilinForm_neg_T_eq_edgeSum hm θ y v, sum_fin_split hm]
  let idx : Fin ((m - 2) + 1) → Fin m := fun r => ⟨r.val + 1, by have := r.isLt; omega⟩
  let F : Fin ((m - 2) + 1) → ℝ := fun r =>
    cotR (θ (idx r) - θ (fin0 hm)) * y (idx r) * v (idx r) / 2
  have hmid :
      (∑ j : Fin (m - 2), edgeTerm hm θ y v (k1 hm j)) -
      (∑ j : Fin (m - 2),
        (zGround hm θ (k1 hm j) * zGround hm θ (k2 hm j) / (2 * Real.sin (gap hm θ (k1 hm j)))) *
          (y (k1 hm j) / zGround hm θ (k1 hm j) - y (k2 hm j) / zGround hm θ (k2 hm j)) *
          (v (k1 hm j) / zGround hm θ (k1 hm j) - v (k2 hm j) / zGround hm θ (k2 hm j))) =
      F (Fin.last (m - 2)) - F 0 := by
    rw [← Finset.sum_sub_distrib, ← sum_fin_telescope F]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk1_lt : (k1 hm j).val + 1 < m := by simp only [k1]; have := j.isLt; omega
    have hcn : cycNext hm (k1 hm j) = k2 hm j := by
      rw [cycNext_of_lt hm hk1_lt]; ext; simp [k1, k2]
    have hgap : gap hm θ (k1 hm j) =
        (θ (k2 hm j) - θ (fin0 hm)) - (θ (k1 hm j) - θ (fin0 hm)) := by
      rw [gap_of_lt hm θ hk1_lt]
      have hidx : (⟨(k1 hm j).val + 1, hk1_lt⟩ : Fin m) = k2 hm j := by ext; simp [k1, k2]
      rw [hidx]; ring
    have hs1 : Real.sin (θ (k1 hm j) - θ (fin0 hm)) ≠ 0 :=
      ne_of_gt (zGround_pos hm θ hθ_lt hθ_span (k := k1 hm j) (by simp [k1]))
    have hs2 : Real.sin (θ (k2 hm j) - θ (fin0 hm)) ≠ 0 :=
      ne_of_gt (zGround_pos hm θ hθ_lt hθ_span (k := k2 hm j) (by simp [k2]))
    have hsd : Real.sin ((θ (k2 hm j) - θ (fin0 hm)) - (θ (k1 hm j) - θ (fin0 hm))) ≠ 0 := by
      rw [← hgap]; exact ne_of_gt (sin_gap_pos hm θ hθ_lt hθ_span (k1 hm j))
    have htel := interior_edge_telescope
      (y1 := y (k1 hm j)) (y2 := y (k2 hm j))
      (v1 := v (k1 hm j)) (v2 := v (k2 hm j)) hs1 hs2 hsd
    have hidx1 : idx j.castSucc = k1 hm j := by ext; simp [idx, k1]
    have hidx2 : idx j.succ = k2 hm j := by ext; simp [idx, k2]
    dsimp only [edgeTerm, F, zGround]
    rw [hcn, hgap, hidx1, hidx2]
    exact htel
  have hmid' :
      (∑ j : Fin (m - 2), edgeTerm hm θ y v (k1 hm j)) =
      (∑ j : Fin (m - 2),
        (zGround hm θ (k1 hm j) * zGround hm θ (k2 hm j) / (2 * Real.sin (gap hm θ (k1 hm j)))) *
          (y (k1 hm j) / zGround hm θ (k1 hm j) - y (k2 hm j) / zGround hm θ (k2 hm j)) *
          (v (k1 hm j) / zGround hm θ (k1 hm j) - v (k2 hm j) / zGround hm θ (k2 hm j))) +
      F (Fin.last (m - 2)) - F 0 := by
    linarith
  have hcn0 : cycNext hm (fin0 hm) = fin1 hm := by
    rw [cycNext_of_lt hm (by simp only [fin0]; omega)]; ext; simp [fin0, fin1]
  have hcnm : cycNext hm (finLast hm) = fin0 hm :=
    cycNext_of_not_lt hm (by simp only [finLast]; omega)
  have hg0 : gap hm θ (fin0 hm) = θ (fin1 hm) - θ (fin0 hm) := by
    rw [gap_of_lt hm θ (by simp only [fin0]; omega)]
    have hidx : (⟨(fin0 hm).val + 1, by simp only [fin0]; omega⟩ : Fin m) = fin1 hm := by
      ext; simp [fin0, fin1]
    rw [hidx]
  have hgm := gap_last hm θ
  have hz1 : zGround hm θ (fin1 hm) = Real.sin (gap hm θ (fin0 hm)) := by
    unfold zGround; rw [hg0]
  have hzm : zGround hm θ (finLast hm) = Real.sin (gap hm θ (finLast hm)) := by
    unfold zGround; rw [hgm, Real.sin_pi_sub]
  have hidx0 : idx 0 = fin1 hm := by ext; simp [idx, fin1]
  have hidxl : idx (Fin.last (m - 2)) = finLast hm := by
    ext; simp only [idx, Fin.val_last, finLast]; omega
  have hF0 : F 0 = cotR (gap hm θ (fin0 hm)) * y (fin1 hm) * v (fin1 hm) / 2 := by
    dsimp only [F]; rw [hidx0, hg0]
  have hFm : F (Fin.last (m - 2)) =
      -cotR (gap hm θ (finLast hm)) * y (finLast hm) * v (finLast hm) / 2 := by
    dsimp only [F]
    rw [hidxl]
    have hcot : cotR (θ (finLast hm) - θ (fin0 hm)) = -cotR (gap hm θ (finLast hm)) := by
      unfold cotR
      rw [hgm, Real.cos_pi_sub, Real.sin_pi_sub, neg_div, neg_neg]
    rw [hcot]
  rw [hmid', hF0, hFm]
  unfold edgeTerm B_pos L_neg
  rw [hcn0, hcnm, hz1, hzm]
  ring

end DoobTransform

/-! ============================================================================
    SECTION 3 — WEIGHTED CAUCHY–SCHWARZ, ALL-m REVERSE CAUCHY–SCHWARZ,
                AND FULL WANNERER CONJECTURE 1.8 ON U_{2,m} ⊕ B₂ (ALL m ≥ 3)
    ============================================================================ -/

section WannererAllMTheorem

private lemma weighted_sum_cs {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i * b i) ^ 2 ≤
      (∑ i ∈ s, w i * a i ^ 2) * (∑ i ∈ s, w i * b i ^ 2) := by
  set A : ℝ := ∑ i ∈ s, w i * a i ^ 2
  set B : ℝ := ∑ i ∈ s, w i * b i ^ 2
  set C : ℝ := ∑ i ∈ s, w i * a i * b i
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * C * t + B := by
    intro t
    have hnn : 0 ≤ ∑ i ∈ s, w i * (t * a i + b i) ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
    have hexp : (∑ i ∈ s, w i * (t * a i + b i) ^ 2) = A * t ^ 2 + 2 * C * t + B := by
      have hterm : ∀ i, w i * (t * a i + b i) ^ 2 =
          (w i * a i ^ 2) * t ^ 2 + 2 * (w i * a i * b i) * t + w i * b i ^ 2 := fun i => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      dsimp only [A, B, C]
    linarith
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  by_cases hA0 : A = 0
  · have hC0 : C = 0 := by
      by_contra hne
      have h1 := hquad (-(B + 1) / (2 * C))
      rw [hA0, zero_mul, zero_add] at h1
      have h2C : 2 * C ≠ 0 := mul_ne_zero (by norm_num) hne
      have hsimp : 2 * C * (-(B + 1) / (2 * C)) + B = -1 := by field_simp [h2C]; ring
      linarith
    rw [hC0, hA0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
    have h1 := hquad (-C / A)
    have hsimp : A * (-C / A) ^ 2 + 2 * C * (-C / A) + B = (A * B - C ^ 2) / A := by
      field_simp [hA0]; ring
    rw [hsimp] at h1
    have hnum : 0 ≤ A * B - C ^ 2 := by
      have := mul_nonneg h1 hApos.le
      rwa [div_mul_cancel₀ _ hA0] at this
    linarith

private lemma B_pos_cs {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    (y v : Fin m → ℝ) :
    0 ≤ B_pos hm θ y y ∧
    0 ≤ B_pos hm θ v v ∧
    B_pos hm θ y v ^ 2 ≤ B_pos hm θ y y * B_pos hm θ v v := by
  let c0 := (cotR (gap hm θ (fin0 hm)) + cotR (gap hm θ (finLast hm))) / 2
  let W : Fin ((m - 2) + 1) → ℝ :=
    Fin.lastCases 1 fun j =>
      zGround hm θ (k1 hm j) * zGround hm θ (k2 hm j) / (2 * Real.sin (gap hm θ (k1 hm j)))
  let lin : (Fin m → ℝ) → Fin ((m - 2) + 1) → ℝ := fun z =>
    Fin.lastCases
      ((c0 + 1) / 2 * z (fin0 hm) -
        (z (fin1 hm) / zGround hm θ (fin1 hm) + z (finLast hm) / zGround hm θ (finLast hm)) / 2)
      (fun j => z (k1 hm j) / zGround hm θ (k1 hm j) - z (k2 hm j) / zGround hm θ (k2 hm j))
  have hW : ∀ r ∈ (Finset.univ : Finset (Fin ((m - 2) + 1))), 0 ≤ W r := by
    intro r _
    refine Fin.lastCases ?_ ?_ r
    · simp only [W, Fin.lastCases_last]; norm_num
    · intro j
      simp only [W, Fin.lastCases_castSucc]
      have hz1 := zGround_pos hm θ hθ_lt hθ_span (k := k1 hm j) (by simp [k1])
      have hz2 := zGround_pos hm θ hθ_lt hθ_span (k := k2 hm j) (by simp [k2])
      have hsg := sin_gap_pos hm θ hθ_lt hθ_span (k1 hm j)
      positivity
  have hB_eq : ∀ z1 z2 : Fin m → ℝ,
      (∑ r : Fin ((m - 2) + 1), W r * lin z1 r * lin z2 r) = B_pos hm θ z1 z2 := by
    intro z1 z2
    rw [Fin.sum_univ_castSucc]
    simp only [W, lin, Fin.lastCases_last, Fin.lastCases_castSucc, one_mul]
    rfl
  have hByv := hB_eq y v
  have hByy : (∑ r : Fin ((m - 2) + 1), W r * lin y r ^ 2) = B_pos hm θ y y := by
    have hsq : ∀ r, W r * lin y r ^ 2 = W r * lin y r * lin y r := fun r => by ring
    simp_rw [hsq]
    exact hB_eq y y
  have hBvv : (∑ r : Fin ((m - 2) + 1), W r * lin v r ^ 2) = B_pos hm θ v v := by
    have hsq : ∀ r, W r * lin v r ^ 2 = W r * lin v r * lin v r := fun r => by ring
    simp_rw [hsq]
    exact hB_eq v v
  have hcs := weighted_sum_cs Finset.univ W (lin y) (lin v) hW
  rw [hByv, hByy, hBvv] at hcs
  refine ⟨?_, ?_, hcs⟩
  · rw [← hByy]; exact Finset.sum_nonneg fun r hr => mul_nonneg (hW r hr) (sq_nonneg _)
  · rw [← hBvv]; exact Finset.sum_nonneg fun r hr => mul_nonneg (hW r hr) (sq_nonneg _)

/-- Non-degeneracy of the Doob `(m - 1, 1)` frame: `B_pos(v, v) = 0 ∧ L_neg(v) = 0 → v = 0`. -/
private lemma doob_frame_nondegenerate {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    {v : Fin m → ℝ} (hB0 : B_pos hm θ v v = 0) (hL0 : L_neg hm θ v = 0) :
    v = 0 := by
  let c0 := (cotR (gap hm θ (fin0 hm)) + cotR (gap hm θ (finLast hm))) / 2
  let u : Fin m → ℝ := fun k => v k / zGround hm θ k
  let s := (u (fin1 hm) + u (finLast hm)) / 2
  let edgeW : Fin (m - 2) → ℝ := fun j =>
    zGround hm θ (k1 hm j) * zGround hm θ (k2 hm j) / (2 * Real.sin (gap hm θ (k1 hm j)))
  have hedgeW_pos : ∀ j : Fin (m - 2), 0 < edgeW j := fun j => by
    have hz1 := zGround_pos hm θ hθ_lt hθ_span (k := k1 hm j) (by simp [k1])
    have hz2 := zGround_pos hm θ hθ_lt hθ_span (k := k2 hm j) (by simp [k2])
    have hsg := sin_gap_pos hm θ hθ_lt hθ_span (k1 hm j)
    dsimp only [edgeW]; positivity
  have hsum_nn : 0 ≤ ∑ j : Fin (m - 2), edgeW j * (u (k1 hm j) - u (k2 hm j)) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hedgeW_pos j).le (sq_nonneg _)
  have hB0' :
      (∑ j : Fin (m - 2), edgeW j * (u (k1 hm j) - u (k2 hm j)) ^ 2) +
      ((c0 + 1) / 2 * v (fin0 hm) - s) ^ 2 = 0 := by
    have hrew : ∀ j : Fin (m - 2),
        edgeW j * (u (k1 hm j) - u (k2 hm j)) ^ 2 =
        edgeW j * (u (k1 hm j) - u (k2 hm j)) * (u (k1 hm j) - u (k2 hm j)) := fun j => by ring
    unfold B_pos at hB0
    have hsq : ((c0 + 1) / 2 * v (fin0 hm) - s) ^ 2 =
        ((c0 + 1) / 2 * v (fin0 hm) - s) * ((c0 + 1) / 2 * v (fin0 hm) - s) := sq _
    rw [hsq]
    simpa only [edgeW, c0, s, u, ← hrew] using hB0
  have hlast_sq : ((c0 + 1) / 2 * v (fin0 hm) - s) ^ 2 = 0 := by
    linarith [sq_nonneg ((c0 + 1) / 2 * v (fin0 hm) - s)]
  have hsum_zero : (∑ j : Fin (m - 2), edgeW j * (u (k1 hm j) - u (k2 hm j)) ^ 2) = 0 := by
    linarith
  have hplus : (c0 + 1) / 2 * v (fin0 hm) - s = 0 := sq_eq_zero_iff.mp hlast_sq
  have hminus : (c0 - 1) / 2 * v (fin0 hm) - s = 0 := hL0
  have hv0 : v (fin0 hm) = 0 := by linarith
  have hs0 : s = 0 := by rw [hv0, mul_zero, zero_sub] at hplus; linarith
  have hstep : ∀ j : Fin (m - 2), u (k1 hm j) = u (k2 hm j) := by
    intro j
    have hterm0 : edgeW j * (u (k1 hm j) - u (k2 hm j)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
        mul_nonneg (hedgeW_pos r).le (sq_nonneg _))).mp hsum_zero j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hedgeW_pos j))))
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
  have hu1 : u (fin1 hm) = 0 := by dsimp only [s] at hs0; linarith
  funext k
  by_cases hk0 : k.val = 0
  · have hk : k = fin0 hm := Fin.ext hk0
    rw [hk, hv0]; rfl
  · have hkLt := k.isLt
    have hk1 : k = ⟨(k.val - 1) + 1, by omega⟩ := by ext; simp only; omega
    have hku : u k = 0 := by
      rw [hk1, hall_u (k.val - 1) (by omega), hu1]
    have hzk : zGround hm θ k ≠ 0 :=
      ne_of_gt (zGround_pos hm θ hθ_lt hθ_span (k := k) (by omega))
    dsimp only [u] at hku
    exact (div_eq_zero_iff.mp hku).resolve_right hzk

/-- Atomic Lorentzian Reverse Cauchy–Schwarz & Hodge–Riemann helper (allowing `A = 0` or `0 < A`). -/
private lemma lorentzian_all_m_rcs_and_hr
    {Lw Lx A B C Qw Qx Bwx : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hQw : 0 < Qw)
    (hCS : C ^ 2 ≤ A * B)
    (h1 : Qw = Lw ^ 2 - A)
    (h2 : Qx = Lx ^ 2 - B)
    (h3 : Bwx = Lw * Lx - C) :
    Qw * Qx ≤ Bwx ^ 2 ∧
    0 ≤ 2 * Bwx ^ 2 - (1 / 2 : ℝ) * Qw * Qx ∧
    (((C = 0 ∧ Lx ≠ 0) ∨ 0 < B) → 0 < 2 * Bwx ^ 2 - (1 / 2 : ℝ) * Qw * Qx) := by
  by_cases hA0 : A = 0
  · have hC0 : C = 0 := sq_eq_zero_iff.mp (le_antisymm (by rw [hA0, zero_mul] at hCS; exact hCS) (sq_nonneg C))
    have hQw' : Qw = Lw ^ 2 := by linarith
    have hBwx' : Bwx = Lw * Lx := by linarith
    have hLw_ne : Lw ≠ 0 := by intro h; rw [h, zero_pow (by norm_num)] at hQw'; linarith
    have hLw2_pos : 0 < Lw ^ 2 := sq_pos_of_ne_zero hLw_ne
    have hdiff : Bwx ^ 2 - Qw * Qx = Lw ^ 2 * B := by rw [hBwx', hQw', h2]; ring
    have hHR : 2 * (2 * Bwx ^ 2 - (1 / 2 : ℝ) * Qw * Qx) = Lw ^ 2 * B + 3 * (Lw * Lx) ^ 2 := by
      rw [hBwx', hQw', h2]; ring
    refine ⟨by nlinarith [mul_nonneg hLw2_pos.le hB],
      by linarith [mul_nonneg hLw2_pos.le hB, sq_nonneg (Lw * Lx)], fun hstrict => ?_⟩
    rcases hstrict with ⟨_, hLx_ne⟩ | hB_pos
    · have : 0 < (Lw * Lx) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hLw_ne hLx_ne)
      linarith [mul_nonneg hLw2_pos.le hB]
    · have : 0 < Lw ^ 2 * B := mul_pos hLw2_pos hB_pos
      linarith [sq_nonneg (Lw * Lx)]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hLwA : 0 < Lw ^ 2 - A := by linarith
    have hRCS_alg :
        A * ((Lw * Lx - C) ^ 2 - (Lw ^ 2 - A) * (Lx ^ 2 - B)) =
          (A * Lx - Lw * C) ^ 2 + (Lw ^ 2 - A) * (A * B - C ^ 2) := by ring
    have hsq_id : Bwx ^ 2 - Qw * Qx = (Lw * Lx - C) ^ 2 - (Lw ^ 2 - A) * (Lx ^ 2 - B) := by
      rw [h3, h1, h2]
    have hRHS_nn : 0 ≤ (A * Lx - Lw * C) ^ 2 + (Lw ^ 2 - A) * (A * B - C ^ 2) :=
      add_nonneg (sq_nonneg _) (mul_nonneg hLwA.le (sub_nonneg.mpr hCS))
    have hRCS_diff : 0 ≤ Bwx ^ 2 - Qw * Qx := by
      rw [hsq_id]; exact nonneg_of_mul_nonneg_right (by linarith) hApos
    have hHR_id : 2 * (2 * Bwx ^ 2 - (1 / 2 : ℝ) * Qw * Qx) = (Bwx ^ 2 - Qw * Qx) + 3 * Bwx ^ 2 := by
      ring
    refine ⟨by linarith, by linarith [sq_nonneg Bwx], fun hstrict => ?_⟩
    by_cases hB0 : Bwx = 0
    · have hLxC : Lw * Lx = C := by linarith
      have hRHS_pos : 0 < (A * Lx - Lw * C) ^ 2 + (Lw ^ 2 - A) * (A * B - C ^ 2) := by
        rcases hstrict with ⟨hC0, hLx_ne⟩ | hB_pos
        · have hsq_pos : 0 < (A * Lx - Lw * C) ^ 2 := by
            rw [hC0, mul_zero, sub_zero]
            exact sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hApos) hLx_ne)
          linarith [mul_nonneg hLwA.le (sub_nonneg.mpr hCS)]
        · by_cases hC_eq : C ^ 2 = A * B
          · have hne0 : A * Lx - Lw * C ≠ 0 := by
              intro hzero
              have hEq : A * Lx = Lw * C := sub_eq_zero.mp hzero
              have h1' : (Lw ^ 2 - A) * C = 0 := by
                calc (Lw ^ 2 - A) * C = Lw * (Lw * C) - A * C := by ring
                  _ = Lw * (A * Lx) - A * (Lw * Lx) := by rw [← hEq, ← hLxC]
                  _ = 0 := by ring
              have hC0 : C = 0 := (mul_eq_zero.mp h1').resolve_left (ne_of_gt hLwA)
              have hAB0 : A * B = 0 := by rw [← hC_eq, hC0]; norm_num
              exact ne_of_gt (mul_pos hApos hB_pos) hAB0
            linarith [sq_pos_of_ne_zero hne0, mul_nonneg hLwA.le (sub_nonneg.mpr hCS)]
          · have hCS_strict : 0 < A * B - C ^ 2 :=
              lt_of_le_of_ne (sub_nonneg.mpr hCS) (fun h => hC_eq (by linarith))
            linarith [sq_nonneg (A * Lx - Lw * C), mul_pos hLwA hCS_strict]
      have hRCS_pos : 0 < Bwx ^ 2 - Qw * Qx := by
        rw [hsq_id]; exact pos_of_mul_pos_right (by linarith) hApos.le
      linarith [sq_nonneg Bwx]
    · have hB_sq_pos : 0 < Bwx ^ 2 := sq_pos_of_ne_zero hB0
      linarith

private lemma mulVec_T_S {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    (x : Fin m → ℝ) :
    (T_mat hm θ).mulVec ((S_mat θ).mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, T_mul_S_eq_one hm θ hθ_lt hθ_span, Matrix.one_mulVec]

private lemma bilinForm_S_eq_neg_T_pullback {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    (x y : Fin m → ℝ) :
    bilinForm (S_mat θ) x y =
      -bilinForm (-T_mat hm θ) ((S_mat θ).mulVec x) ((S_mat θ).mulVec y) := by
  let u := (S_mat θ).mulVec x
  let v := (S_mat θ).mulVec y
  have hTv : (T_mat hm θ).mulVec v = y := mulVec_T_S hm θ hθ_lt hθ_span y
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
      refine Finset.sum_congr rfl fun j _ => by rw [S_mat_symm θ i j]; ring
    simp_rw [hu]
    rw [Finset.sum_comm]
  rw [h1, h2, neg_neg]

private lemma bilinForm_S_pos_of_pos {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    0 < bilinForm (S_mat θ) w w := by
  unfold bilinForm
  have hnn : ∀ i : Fin m, 0 ≤ ∑ j : Fin m, w i * S_mat θ i j * w j := fun i =>
    Finset.sum_nonneg fun j _ => by
      have hs : 0 ≤ S_mat θ i j := abs_nonneg _
      have hwi := hw i; have hwj := hw j
      positivity
  have hterm : 0 < ∑ j : Fin m, w (fin0 hm) * S_mat θ (fin0 hm) j * w j := by
    have hnnj : ∀ j : Fin m, 0 ≤ w (fin0 hm) * S_mat θ (fin0 hm) j * w j := fun j => by
      have hs : 0 ≤ S_mat θ (fin0 hm) j := abs_nonneg _
      have hw0 := hw (fin0 hm); have hwj := hw j
      positivity
    have h1pos : 0 < w (fin0 hm) * S_mat θ (fin0 hm) (fin1 hm) * w (fin1 hm) := by
      have hgap0 := sin_gap_pos hm θ hθ_lt hθ_span (fin0 hm)
      have hg0 : gap hm θ (fin0 hm) = θ (fin1 hm) - θ (fin0 hm) := by
        rw [gap_of_lt hm θ (by simp only [fin0]; omega)]
        have hidx : (⟨(fin0 hm).val + 1, by simp only [fin0]; omega⟩ : Fin m) = fin1 hm := by
          ext; simp [fin0, fin1]
        rw [hidx]
      have hS01 : S_mat θ (fin0 hm) (fin1 hm) = Real.sin (gap hm θ (fin0 hm)) := by
        simp only [S_mat, Matrix.of_apply]
        rw [← neg_sub (θ (fin1 hm)) (θ (fin0 hm)), Real.sin_neg, abs_neg, ← hg0, abs_of_pos hgap0]
      rw [hS01]
      have hw0 := hw (fin0 hm); have hw1 := hw (fin1 hm)
      positivity
    exact lt_of_lt_of_le h1pos (Finset.single_le_sum (fun j _ => hnnj j) (Finset.mem_univ _))
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ _))

/-- **Theorem 3: All-`m` (`m ≥ 3`) Reverse Cauchy–Schwarz & Reduced Hodge–Riemann Positivity:**
    For EVERY `m ≥ 3`, EVERY ordered Euclidean lines `θ₀ < ... < θ_{m-1}` spanning `< π`,
    EVERY positive weight vector `w ∈ ℝ_{>0}^m`, and EVERY `x ∈ ℝ^m`:
      1. `(wᵀ S_m w)(xᵀ S_m x) ≤ (wᵀ S_m x)²` (Alexandrov–Fenchel / Reverse Cauchy–Schwarz);
      2. `2(wᵀ S_m x)² - (1/2)(wᵀ S_m w)(xᵀ S_m x) ≥ 0`, with equality iff `x = 0`. -/
theorem wannerer_all_m_rcs_and_hr {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (x : Fin m → ℝ) :
    let Qw := bilinForm (S_mat θ) w w
    let Qx := bilinForm (S_mat θ) x x
    let Bwx := bilinForm (S_mat θ) w x
    Qw * Qx ≤ Bwx ^ 2 ∧
    0 ≤ 2 * Bwx ^ 2 - (1 / 2 : ℝ) * Qw * Qx ∧
    (2 * Bwx ^ 2 - (1 / 2 : ℝ) * Qw * Qx = 0 ↔ x = 0) := by
  set y : Fin m → ℝ := (S_mat θ).mulVec w
  set v : Fin m → ℝ := (S_mat θ).mulVec x
  set Qw : ℝ := bilinForm (S_mat θ) w w
  set Qx : ℝ := bilinForm (S_mat θ) x x
  set Bwx : ℝ := bilinForm (S_mat θ) w x
  have hQw : 0 < Qw := bilinForm_S_pos_of_pos hm θ hθ_lt hθ_span hw
  obtain ⟨hA, hB, hCS⟩ := B_pos_cs hm θ hθ_lt hθ_span y v
  have h1 : Qw = L_neg hm θ y ^ 2 - B_pos hm θ y y := by
    have hp := bilinForm_S_eq_neg_T_pullback hm θ hθ_lt hθ_span w w
    have hd := neg_T_bilin_lorentzian_decomp hm θ hθ_lt hθ_span y y
    dsimp only [Qw, y] at hp ⊢
    rw [hp, hd]; ring
  have h2 : Qx = L_neg hm θ v ^ 2 - B_pos hm θ v v := by
    have hp := bilinForm_S_eq_neg_T_pullback hm θ hθ_lt hθ_span x x
    have hd := neg_T_bilin_lorentzian_decomp hm θ hθ_lt hθ_span v v
    dsimp only [Qx, v] at hp ⊢
    rw [hp, hd]; ring
  have h3 : Bwx = L_neg hm θ y * L_neg hm θ v - B_pos hm θ y v := by
    have hp := bilinForm_S_eq_neg_T_pullback hm θ hθ_lt hθ_span w x
    have hd := neg_T_bilin_lorentzian_decomp hm θ hθ_lt hθ_span y v
    dsimp only [Bwx, y, v] at hp ⊢
    rw [hp, hd]; ring
  have hcore := lorentzian_all_m_rcs_and_hr hA hB hQw hCS h1 h2 h3
  refine ⟨hcore.1, hcore.2.1, ⟨fun h0 => ?_, fun hx0 => ?_⟩⟩
  · by_contra hx_ne
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hx0 : x = 0 := by
        rw [← mulVec_T_S hm θ hθ_lt hθ_span x]
        change (T_mat hm θ).mulVec v = 0
        rw [hv0, Matrix.mulVec_zero]
      exact hx_ne hx0
    have hpos : 0 < 2 * Bwx ^ 2 - (1 / 2 : ℝ) * Qw * Qx := by
      apply hcore.2.2
      by_cases hBpos : 0 < B_pos hm θ v v
      · exact Or.inr hBpos
      · have hB0 : B_pos hm θ v v = 0 := le_antisymm (not_lt.mp hBpos) hB
        have hC0 : B_pos hm θ y v = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by rw [hB0, mul_zero] at hCS; exact hCS) (sq_nonneg _))
        have hL_ne : L_neg hm θ v ≠ 0 := fun hL0 =>
          hv_ne (doob_frame_nondegenerate hm θ hθ_lt hθ_span hB0 hL0)
        exact Or.inl ⟨hC0, hL_ne⟩
    exact ne_of_gt hpos h0
  · subst hx0
    have hQx0 : Qx = 0 := by simp [Qx, bilinForm]
    have hBwx0 : Bwx = 0 := by simp [Bwx, bilinForm]
    rw [hQx0, hBwx0]; ring

/-- Full Hodge–Riemann quadratic form on `A²(U_{2,m} ⊕ B₂)` (dimension `2m + 2`). -/
noncomputable def u2mB2Quad {m : ℕ} (θ : Fin m → ℝ) (xP : ℝ) (x4 x5 : Fin m → ℝ) (xQ : ℝ) : ℝ :=
  2 * (xP * xQ + bilinForm (S_mat θ) x4 x5)

/-- **Theorem 4 (MAIN THEOREM): Wannerer Conjecture 1.8 for the ENTIRE Infinite Family
    `U_{2,m} ⊕ B₂` (`∀ m ≥ 3`, ALL Ordered Euclidean Angles, ALL Positive Cone Weights):**
    On the `m`-dimensional primitive subspace `P²(U_{2,m} ⊕ B₂) = ker(· ℓ_w : A² → A³)`:
      1. `u2mB2Quad θ xP x4 x5 xQ ≥ 0`, and
      2. `u2mB2Quad θ xP x4 x5 xQ = 0 ↔ xP = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ xQ = 0`. -/
theorem wannerer_U2m_B2_hodge_riemann {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    {w : Fin m → ℝ} {w4 w5 : ℝ}
    (hw : ∀ i, 0 < w i) (hw4 : 0 < w4) (hw5 : 0 < w5)
    {xP : ℝ} {x4 x5 : Fin m → ℝ} {xQ : ℝ}
    (hP4 : w4 * xP + ∑ i : Fin m, (S_mat θ).mulVec w i * x4 i = 0)
    (hP5 : w5 * xP + ∑ i : Fin m, (S_mat θ).mulVec w i * x5 i = 0)
    (h45 : ∀ i : Fin m, w5 * x4 i + w4 * x5 i + w i * xQ = 0) :
    0 ≤ u2mB2Quad θ xP x4 x5 xQ ∧
    (u2mB2Quad θ xP x4 x5 xQ = 0 ↔ xP = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ xQ = 0) := by
  set Qw : ℝ := bilinForm (S_mat θ) w w
  set Qx : ℝ := bilinForm (S_mat θ) x4 x4
  set Bwx : ℝ := bilinForm (S_mat θ) w x4
  have hQw : 0 < Qw := bilinForm_S_pos_of_pos hm θ hθ_lt hθ_span hw
  have hAx : ∀ z : Fin m → ℝ, (∑ i : Fin m, (S_mat θ).mulVec w i * z i) = bilinForm (S_mat θ) w z := by
    intro z
    unfold bilinForm
    have hpt : ∀ i : Fin m, (S_mat θ).mulVec w i * z i = ∑ j : Fin m, w j * S_mat θ j i * z i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [S_mat_symm θ i j]; ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
  have hxP : w4 * xP = -Bwx := by
    rw [hAx x4] at hP4; linarith
  have hx5 : ∀ i : Fin m, w4 * x5 i = -(w5 * x4 i + w i * xQ) := fun i => by
    linarith [h45 i]
  have hQwQ : Qw * xQ = -2 * w5 * Bwx := by
    have h1 : w4 * (w5 * xP + ∑ i : Fin m, (S_mat θ).mulVec w i * x5 i) = 0 := by rw [hP5, mul_zero]
    rw [mul_add, Finset.mul_sum] at h1
    have hsum : (∑ i : Fin m, w4 * ((S_mat θ).mulVec w i * x5 i)) =
        -(w5 * Bwx + Qw * xQ) := by
      have hpt : ∀ i : Fin m, w4 * ((S_mat θ).mulVec w i * x5 i) =
          -(w5 * ((S_mat θ).mulVec w i * x4 i) + ((S_mat θ).mulVec w i * w i) * xQ) := by
        intro i
        have := hx5 i
        calc w4 * ((S_mat θ).mulVec w i * x5 i) = (S_mat θ).mulVec w i * (w4 * x5 i) := by ring
          _ = (S_mat θ).mulVec w i * (-(w5 * x4 i + w i * xQ)) := by rw [this]
          _ = -(w5 * ((S_mat θ).mulVec w i * x4 i) + ((S_mat θ).mulVec w i * w i) * xQ) := by ring
      simp_rw [hpt, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hAx x4, hAx w]
      rfl
    rw [hsum] at h1
    have hw4xP : w4 * (w5 * xP) = -w5 * Bwx := by
      calc w4 * (w5 * xP) = w5 * (w4 * xP) := by ring
        _ = w5 * (-Bwx) := by rw [hxP]
        _ = -w5 * Bwx := by ring
    linarith
  have hw4_bilin : w4 * bilinForm (S_mat θ) x4 x5 = -(w5 * Qx + Bwx * xQ) := by
    unfold bilinForm
    rw [Finset.mul_sum]
    have houter : ∀ i : Fin m,
        w4 * (∑ j : Fin m, x4 i * S_mat θ i j * x5 j) =
        -(w5 * (∑ j : Fin m, x4 i * S_mat θ i j * x4 j) +
          (∑ j : Fin m, w j * S_mat θ j i * x4 i) * xQ) := by
      intro i
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := hx5 j
      rw [S_mat_symm θ j i]
      calc w4 * (x4 i * S_mat θ i j * x5 j) = x4 i * S_mat θ i j * (w4 * x5 j) := by ring
        _ = x4 i * S_mat θ i j * (-(w5 * x4 j + w j * xQ)) := by rw [hj]
        _ = -(w5 * (x4 i * S_mat θ i j * x4 j) + w j * S_mat θ i j * x4 i * xQ) := by ring
    simp_rw [houter]
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hcomm : (∑ i : Fin m, ∑ j : Fin m, w j * S_mat θ j i * x4 i) = Bwx := by
      rw [Finset.sum_comm]; rfl
    rw [hcomm]
    rfl
  have hmain : w4 * Qw * u2mB2Quad θ xP x4 x5 xQ =
      4 * w5 * (2 * Bwx ^ 2 - (1 / 2 : ℝ) * Qw * Qx) := by
    unfold u2mB2Quad
    calc w4 * Qw * (2 * (xP * xQ + bilinForm (S_mat θ) x4 x5))
        = 2 * Qw * ((w4 * xP) * xQ + w4 * bilinForm (S_mat θ) x4 x5) := by ring
      _ = 2 * Qw * ((-Bwx) * xQ + -(w5 * Qx + Bwx * xQ)) := by rw [hxP, hw4_bilin]
      _ = -4 * Bwx * (Qw * xQ) - 2 * w5 * Qw * Qx := by ring
      _ = -4 * Bwx * (-2 * w5 * Bwx) - 2 * w5 * Qw * Qx := by rw [hQwQ]
      _ = 4 * w5 * (2 * Bwx ^ 2 - (1 / 2 : ℝ) * Qw * Qx) := by ring
  obtain ⟨_, hHR_nn, hHR_eq0⟩ := wannerer_all_m_rcs_and_hr hm θ hθ_lt hθ_span hw x4
  have hw4Qw : 0 < w4 * Qw := mul_pos hw4 hQw
  have h4w5 : 0 < 4 * w5 := by positivity
  have hnn : 0 ≤ u2mB2Quad θ xP x4 x5 xQ :=
    nonneg_of_mul_nonneg_right (by rw [hmain]; exact mul_nonneg h4w5.le hHR_nn) hw4Qw
  refine ⟨hnn, ⟨fun h0 => ?_, ?_⟩⟩
  · have hmul0 : 4 * w5 * (2 * Bwx ^ 2 - (1 / 2 : ℝ) * Qw * Qx) = 0 := by
      rw [← hmain, h0, mul_zero]
    have hred0 : 2 * Bwx ^ 2 - (1 / 2 : ℝ) * Qw * Qx = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt h4w5)
    have hx4_0 : x4 = 0 := hHR_eq0.mp hred0
    have hBwx0 : Bwx = 0 := by simp [Bwx, hx4_0, bilinForm]
    rw [hBwx0, neg_zero] at hxP
    rw [hBwx0, mul_zero] at hQwQ
    have hxP0 : xP = 0 := (mul_eq_zero.mp hxP).resolve_left (ne_of_gt hw4)
    have hxQ0 : xQ = 0 := (mul_eq_zero.mp hQwQ).resolve_left (ne_of_gt hQw)
    have hx5_0 : x5 = 0 := by
      funext i
      have hi := hx5 i
      rw [hx4_0, hxQ0] at hi
      simp only [Pi.zero_apply, mul_zero, add_zero, neg_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt hw4)
    exact ⟨hxP0, hx4_0, hx5_0, hxQ0⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp [u2mB2Quad, bilinForm]

end WannererAllMTheorem

end WannererAllM

#print axioms WannererAllM.T_mul_S_eq_one
#print axioms WannererAllM.neg_T_bilin_lorentzian_decomp
#print axioms WannererAllM.wannerer_all_m_rcs_and_hr
#print axioms WannererAllM.wannerer_U2m_B2_hodge_riemann
