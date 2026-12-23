/-
  hodge30.lean (WannererIrreducibleMk22)

  Self-contained Lean 4 + Mathlib4 proof of Wannerer Conjecture 1.8 (arXiv:2504.16678)
  for the FIRST INFINITE FAMILY OF IRREDUCIBLE (CONNECTED, ZERO-COLOOP, NON-DIRECT-SUM)
  RANK-4 EUCLIDEAN MATROIDS:
    M(k; 2, 2)   (ALL k ≥ 2: two 3-planes H₁, H₂ ⊂ ℝ⁴ intersecting in a 2-plane P
                  with k lines p₁..p_k ∈ P, two oblique lines u₀, u₁ ∈ H₁ \ P, and
                  two oblique lines z₀, z₁ ∈ H₂ \ P; 4k + 7 rank-2 flats, 4k + 6
                  rank-3 flats, dim P²(M(k; 2, 2)) = k),
  importing the cyclic Sturm–Liouville inverse T_m · S_m = I_m and Doob h-transform
  Lorentzian decomposition directly from `hodge16.lean`:

    1. Direct planar orthogonality-to-negativity theorem (`planar_S_orthogonal_neg_def`)
       for ALL m ≥ 3 via `hodge16.lean`: if W ∈ ℝ_{>0}^m and Wᵀ S_m(θ) Y = 0, then
       Yᵀ S_m(θ) Y ≤ 0 with equality iff Y = 0.
    2. Exact universal solution of ALL 4k + 4 non-hyperplane primitive equations
       (PUZ_{i,a,b}, UUZ_b, UZZ_a) over any field of char ≠ 2 (`Mk22_nonH_unique_param`).
    3. Exact master reduction identity on the (k + 2)-vector planar arrangement
       {p₁..p_k, v_U, v_Z} ⊂ P ≅ ℝ²:
         (H₁/A_U - H₂/A_Z) / 2 = W_extᵀ S_{k+2} Y_ext = 0,
         Q(x) = 2 A_U A_Z · (-Y_extᵀ S_{k+2} Y_ext + (3/4) c² · W_extᵀ S_{k+2} W_ext).
    4. Main Theorem (`wannerer_Mk22_irreducible_hodge_riemann`): strict Hodge–Riemann
       positivity Q ≥ 0 with Q = 0 ↔ all 4k + 7 flat coordinates vanish identically.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib
import hodge16

open scoped BigOperators
open WannererAllM

namespace WannererIrreducibleMk22

/-! ============================================================================
    SECTION 1 — PLANAR S_m(θ) STRICT NEGATIVITY ON Wᵀ S_m Y = 0 (VIA `hodge16`)
    ============================================================================ -/

section PlanarOrthogonalNegDef

private lemma S_symm' {m : ℕ} (θ : Fin m → ℝ) (i j : Fin m) :
    S_mat θ i j = S_mat θ j i := by
  simp only [S_mat, Matrix.of_apply]
  rw [← neg_sub (θ j) (θ i), Real.sin_neg, abs_neg]

private lemma S_diag_zero {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    S_mat θ i i = 0 := by
  simp [S_mat]

private lemma θ_mono'' {m : ℕ} (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j) {i j : Fin m} (hij : i ≤ j) :
    θ i ≤ θ j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hθ_lt i j hlt).le

private lemma sin_gap_pos'' {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi) (k : Fin m) :
    0 < Real.sin (gap hm θ k) := by
  unfold gap
  split_ifs with h
  · have hlt : θ k < θ ⟨k.val + 1, h⟩ := hθ_lt k ⟨k.val + 1, h⟩ (by simp [Fin.lt_def])
    have h0 : θ (fin0 hm) ≤ θ k := θ_mono'' θ hθ_lt (by simp [Fin.le_def, fin0])
    have h1 : θ ⟨k.val + 1, h⟩ ≤ θ (finLast hm) :=
      θ_mono'' θ hθ_lt (by simp only [Fin.le_def, finLast]; omega)
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · have hk : k = finLast hm := by ext; simp only [finLast]; have := k.isLt; omega
    rw [hk]
    have hpos : θ (fin0 hm) < θ (finLast hm) :=
      hθ_lt (fin0 hm) (finLast hm) (by simp only [Fin.lt_def, fin0, finLast]; omega)
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma zGround_pos'' {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    {k : Fin m} (hk : 0 < k.val) :
    0 < zGround hm θ k := by
  unfold zGround
  have h1 : θ (fin0 hm) < θ k := hθ_lt (fin0 hm) k (by simp [Fin.lt_def, fin0, hk])
  have h2 : θ k ≤ θ (finLast hm) :=
    θ_mono'' θ hθ_lt (by simp only [Fin.le_def, finLast]; have := k.isLt; omega)
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

lemma bilinForm_S_pos_all {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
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
      have hgap0 := sin_gap_pos'' hm θ hθ_lt hθ_span (fin0 hm)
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

private noncomputable def doobW' {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) : Fin ((m - 2) + 1) → ℝ :=
  Fin.lastCases 1 fun j =>
    zGround hm θ (k1 hm j) * zGround hm θ (k2 hm j) / (2 * Real.sin (gap hm θ (k1 hm j)))

private noncomputable def doobF' {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (v : Fin m → ℝ) : Fin ((m - 2) + 1) → ℝ :=
  Fin.lastCases
    (((cotR (gap hm θ (fin0 hm)) + cotR (gap hm θ (finLast hm))) / 2 + 1) / 2 * v (fin0 hm) -
      (v (fin1 hm) / zGround hm θ (fin1 hm) + v (finLast hm) / zGround hm θ (finLast hm)) / 2)
    (fun j => v (k1 hm j) / zGround hm θ (k1 hm j) - v (k2 hm j) / zGround hm θ (k2 hm j))

private lemma doobW'_pos {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    (r : Fin ((m - 2) + 1)) : 0 < doobW' hm θ r := by
  refine Fin.lastCases ?_ ?_ r
  · simp only [doobW', Fin.lastCases_last]; norm_num
  · intro j
    simp only [doobW', Fin.lastCases_castSucc]
    have hz1 := zGround_pos'' hm θ hθ_lt hθ_span (k := k1 hm j) (by simp [k1])
    have hz2 := zGround_pos'' hm θ hθ_lt hθ_span (k := k2 hm j) (by simp [k2])
    have hsg := sin_gap_pos'' hm θ hθ_lt hθ_span (k1 hm j)
    positivity

private lemma B_pos_eq_sum' {m : ℕ} (hm : 3 ≤ m) (θ u v : Fin m → ℝ) :
    B_pos hm θ u v =
      ∑ r : Fin ((m - 2) + 1), doobW' hm θ r * doobF' hm θ u r * doobF' hm θ v r := by
  rw [Fin.sum_univ_castSucc]
  simp only [doobW', doobF', Fin.lastCases_last, Fin.lastCases_castSucc, one_mul]
  rfl

private lemma B_pos_nonneg' {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi) (v : Fin m → ℝ) :
    0 ≤ B_pos hm θ v v := by
  rw [B_pos_eq_sum']
  refine Finset.sum_nonneg fun r _ => ?_
  have hW := (doobW'_pos hm θ hθ_lt hθ_span r).le
  have hsq : doobW' hm θ r * doobF' hm θ v r * doobF' hm θ v r =
      doobW' hm θ r * (doobF' hm θ v r) ^ 2 := by ring
  rw [hsq]; positivity

private lemma B_pos_cs' {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi) (u v : Fin m → ℝ) :
    B_pos hm θ u v ^ 2 ≤ B_pos hm θ u u * B_pos hm θ v v := by
  set W := doobW' hm θ
  set a := doobF' hm θ u
  set b := doobF' hm θ v
  have hlag :
      (∑ r : Fin ((m - 2) + 1), ∑ s : Fin ((m - 2) + 1), W r * W s * (a r * b s - a s * b r) ^ 2) =
      2 * ((∑ r, W r * a r * a r) * (∑ s, W s * b s * b s) - (∑ r, W r * a r * b r) ^ 2) := by
    have hexp : ∀ r s : Fin ((m - 2) + 1),
        W r * W s * (a r * b s - a s * b r) ^ 2 =
        (W r * a r * a r) * (W s * b s * b s) + (W r * b r * b r) * (W s * a s * a s) -
          (2 * (W r * a r * b r)) * (W s * a s * b s) := fun r s => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hnn : 0 ≤ ∑ r : Fin ((m - 2) + 1), ∑ s : Fin ((m - 2) + 1),
      W r * W s * (a r * b s - a s * b r) ^ 2 :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => by
      have hr := (doobW'_pos hm θ hθ_lt hθ_span r).le
      have hs := (doobW'_pos hm θ hθ_lt hθ_span s).le
      positivity
  rw [B_pos_eq_sum', B_pos_eq_sum', B_pos_eq_sum']
  dsimp only [W, a, b] at hlag hnn
  linarith

private lemma bilinForm_S_eq_doob' {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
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
      have hinner : ∀ i : Fin m, (∑ j : Fin m, u i * (-T_mat hm θ) i j * v j) = -(u i * y i) := by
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
        refine Finset.sum_congr rfl fun j _ => by rw [S_symm' θ i j]; ring
      simp_rw [hu]; rw [Finset.sum_comm]
    rw [h1, h2, neg_neg]
  rw [hpull, neg_T_bilin_lorentzian_decomp hm θ hθ_lt hθ_span u v]
  ring

private lemma doobF'_nondeg {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    {v : Fin m → ℝ}
    (hF : ∀ r : Fin ((m - 2) + 1), doobF' hm θ v r = 0)
    (hL : L_neg hm θ v = 0) :
    v = 0 := by
  let u : Fin m → ℝ := fun k => v k / zGround hm θ k
  have hplus := hF (Fin.last (m - 2))
  simp only [doobF', Fin.lastCases_last] at hplus
  unfold L_neg at hL
  have hv0 : v (fin0 hm) = 0 := by linarith
  have hs0 : (u (fin1 hm) + u (finLast hm)) / 2 = 0 := by
    dsimp only [u]; rw [hv0, mul_zero, zero_sub] at hplus; linarith
  have hstep : ∀ j : Fin (m - 2), u (k1 hm j) = u (k2 hm j) := by
    intro j
    have hj := hF j.castSucc
    simp only [doobF', Fin.lastCases_castSucc] at hj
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
    have hidx : (⟨m - 2 + 1, by omega⟩ : Fin m) = finLast hm := by ext; simp only [finLast]; omega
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
      ne_of_gt (zGround_pos'' hm θ hθ_lt hθ_span (k := k) (by omega))
    dsimp only [u] at hku
    exact (div_eq_zero_iff.mp hku).resolve_right hzk

/-- **Theorem 1 (All-`m` Planar `S_m(θ)` Strict Negativity on `Wᵀ S_m Y = 0`):**
    For ALL `m ≥ 3`, ordered planar angles `θ` spanning `< π`, strictly positive
    weights `W : Fin m → ℝ`, and `Y : Fin m → ℝ` with `Wᵀ S_m(θ) Y = 0`:
    `Yᵀ S_m(θ) Y ≤ 0`, with `Yᵀ S_m(θ) Y = 0 ↔ Y = 0`. -/
theorem planar_S_orthogonal_neg_def {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ)
    (hθ_lt : ∀ i j : Fin m, i < j → θ i < θ j)
    (hθ_span : θ (finLast hm) - θ (fin0 hm) < Real.pi)
    {W Y : Fin m → ℝ} (hW : ∀ i, 0 < W i)
    (horth : bilinForm (S_mat θ) W Y = 0) :
    bilinForm (S_mat θ) Y Y ≤ 0 ∧ (bilinForm (S_mat θ) Y Y = 0 ↔ Y = 0) := by
  set u := (S_mat θ).mulVec W
  set v := (S_mat θ).mulVec Y
  have hQW : 0 < bilinForm (S_mat θ) W W := bilinForm_S_pos_all hm θ hθ_lt hθ_span hW
  have h1 : bilinForm (S_mat θ) W W = L_neg hm θ u * L_neg hm θ u - B_pos hm θ u u :=
    bilinForm_S_eq_doob' hm θ hθ_lt hθ_span W W
  have h2 : bilinForm (S_mat θ) Y Y = L_neg hm θ v * L_neg hm θ v - B_pos hm θ v v :=
    bilinForm_S_eq_doob' hm θ hθ_lt hθ_span Y Y
  have h3 : bilinForm (S_mat θ) W Y = L_neg hm θ u * L_neg hm θ v - B_pos hm θ u v :=
    bilinForm_S_eq_doob' hm θ hθ_lt hθ_span W Y
  have hBuu : 0 ≤ B_pos hm θ u u := B_pos_nonneg' hm θ hθ_lt hθ_span u
  have hBvv : 0 ≤ B_pos hm θ v v := B_pos_nonneg' hm θ hθ_lt hθ_span v
  have hCS : B_pos hm θ u v ^ 2 ≤ B_pos hm θ u u * B_pos hm θ v v :=
    B_pos_cs' hm θ hθ_lt hθ_span u v
  have hLu2 : 0 < L_neg hm θ u ^ 2 := by
    have hsq : L_neg hm θ u ^ 2 = L_neg hm θ u * L_neg hm θ u := sq _
    linarith
  have hLuv : L_neg hm θ u * L_neg hm θ v = B_pos hm θ u v := by linarith
  have hkey : L_neg hm θ u ^ 2 * bilinForm (S_mat θ) Y Y ≤ -bilinForm (S_mat θ) W W * B_pos hm θ v v := by
    have hmul : L_neg hm θ u ^ 2 * bilinForm (S_mat θ) Y Y =
        B_pos hm θ u v ^ 2 - L_neg hm θ u ^ 2 * B_pos hm θ v v := by
      calc L_neg hm θ u ^ 2 * bilinForm (S_mat θ) Y Y
          = L_neg hm θ u ^ 2 * (L_neg hm θ v * L_neg hm θ v - B_pos hm θ v v) := by rw [h2]
        _ = (L_neg hm θ u * L_neg hm θ v) ^ 2 - L_neg hm θ u ^ 2 * B_pos hm θ v v := by ring
        _ = B_pos hm θ u v ^ 2 - L_neg hm θ u ^ 2 * B_pos hm θ v v := by rw [hLuv]
    have hdiff : B_pos hm θ u u - L_neg hm θ u ^ 2 = -bilinForm (S_mat θ) W W := by
      have hsq : L_neg hm θ u ^ 2 = L_neg hm θ u * L_neg hm θ u := sq _
      linarith
    calc L_neg hm θ u ^ 2 * bilinForm (S_mat θ) Y Y
        = B_pos hm θ u v ^ 2 - L_neg hm θ u ^ 2 * B_pos hm θ v v := hmul
      _ ≤ B_pos hm θ u u * B_pos hm θ v v - L_neg hm θ u ^ 2 * B_pos hm θ v v := by linarith
      _ = (B_pos hm θ u u - L_neg hm θ u ^ 2) * B_pos hm θ v v := by ring
      _ = -bilinForm (S_mat θ) W W * B_pos hm θ v v := by rw [hdiff]
  have hQY_le : bilinForm (S_mat θ) Y Y ≤ 0 :=
    nonpos_of_mul_nonpos_right (le_trans hkey (by nlinarith)) hLu2
  refine ⟨hQY_le, ⟨fun hQY0 => ?_, ?_⟩⟩
  · have hBvv0 : B_pos hm θ v v = 0 := by
      rw [hQY0, mul_zero] at hkey
      have : bilinForm (S_mat θ) W W * B_pos hm θ v v ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right this hQW) hBvv
    have hLv0 : L_neg hm θ v = 0 := by
      have hsq : L_neg hm θ v ^ 2 = 0 := by
        have : L_neg hm θ v ^ 2 = L_neg hm θ v * L_neg hm θ v := sq _
        linarith
      exact sq_eq_zero_iff.mp hsq
    have hF0 : ∀ r : Fin ((m - 2) + 1), doobF' hm θ v r = 0 := by
      rw [B_pos_eq_sum'] at hBvv0
      have hterm0 : ∀ r : Fin ((m - 2) + 1), doobW' hm θ r * doobF' hm θ v r * doobF' hm θ v r = 0 := by
        intro r
        have hsum_zero := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => by
          have hWs := (doobW'_pos hm θ hθ_lt hθ_span s).le
          have : doobW' hm θ s * doobF' hm θ v s * doobF' hm θ v s =
              doobW' hm θ s * (doobF' hm θ v s) ^ 2 := by ring
          rw [this]; positivity).mp hBvv0
        exact hsum_zero r (Finset.mem_univ r)
      intro r
      have hr := hterm0 r
      have hsq : doobW' hm θ r * (doobF' hm θ v r) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (ne_of_gt (doobW'_pos hm θ hθ_lt hθ_span r)))
    have hv0 : v = 0 := doobF'_nondeg hm θ hθ_lt hθ_span hF0 hLv0
    have hY0 : (T_mat hm θ).mulVec v = Y := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, T_mul_S_eq_one hm θ hθ_lt hθ_span, Matrix.one_mulVec]
    rw [hv0, Matrix.mulVec_zero] at hY0
    exact hY0.symm
  · rintro rfl
    unfold bilinForm; simp

end PlanarOrthogonalNegDef

/-! ============================================================================
    SECTION 2 — EXACT UNIVERSAL COLLAPSE OF ALL 4k + 4 NON-HYPERPLANE EQUATIONS
                OF THE IRREDUCIBLE RANK-4 MATROID M(k; 2, 2)
    ============================================================================ -/

section NonHyperplaneCollapse

/-- **Theorem 2 (Exact Collapse of All `4k + 4` Non-Hyperplane Equations of `M(k; 2, 2)`):**
    Over ANY field `K` (`2 ≠ 0`) and nonempty index type `ι`, solving the volume-cleared
    `PUZ_{i,a,b}`, `UUZ_b`, `UZZ_a` constraints forces all 4 transverse normalized
    coordinates equal (`γ_{a,b} = c`), `X_U = -2 c w_{u0} w_{u1}`, `X_Z = -2 c w_{z0} w_{z1}`,
    and for every `i`, `X_{PU_{i,a}} = (s_i - c/2) w_{p_i} w_{u_a}`,
    `X_{PZ_{i,b}} = (-s_i - c/2) w_{p_i} w_{z_b}`. -/
theorem Mk22_nonH_unique_param {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {ι : Type*}
    (hι : Nonempty ι)
    {wp : ι → K} {wu wz : Fin 2 → K}
    (hwp : ∀ i, wp i ≠ 0) (hwu : ∀ a, wu a ≠ 0) (hwz : ∀ b, wz b ≠ 0)
    {XU XZ : K} {XUZ : Fin 2 → Fin 2 → K}
    {XPU XPZ : ι → Fin 2 → K}
    (hPUZ : ∀ i a b, wz b * XPU i a + wu a * XPZ i b + wp i * XUZ a b = 0)
    (hUUZ : ∀ b, wz b * XU + wu 1 * XUZ 0 b + wu 0 * XUZ 1 b = 0)
    (hUZZ : ∀ a, wu a * XZ + wz 1 * XUZ a 0 + wz 0 * XUZ a 1 = 0) :
    ∃ (c : K) (s : ι → K),
      (∀ a b, XUZ a b = c * wu a * wz b) ∧
      XU = -2 * c * wu 0 * wu 1 ∧
      XZ = -2 * c * wz 0 * wz 1 ∧
      (∀ i a, XPU i a = (s i - c / 2) * wp i * wu a) ∧
      (∀ i b, XPZ i b = (-s i - c / 2) * wp i * wz b) := by
  rcases hι with ⟨i0⟩
  let α : ι → Fin 2 → K := fun i a => XPU i a / (wp i * wu a)
  let β : ι → Fin 2 → K := fun i b => XPZ i b / (wp i * wz b)
  let γ : Fin 2 → Fin 2 → K := fun a b => XUZ a b / (wu a * wz b)
  let uN : K := XU / (wu 0 * wu 1)
  let zN : K := XZ / (wz 0 * wz 1)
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
  have h2u : ∀ b, uN + γ 0 b + γ 1 b = 0 := by
    intro b
    have h0 := hUUZ b
    have hden : wu 0 * wu 1 * wz b ≠ 0 := mul_ne_zero (mul_ne_zero (hwu 0) (hwu 1)) (hwz b)
    dsimp only [uN, γ]
    have hmul : (wu 0 * wu 1 * wz b) *
        (XU / (wu 0 * wu 1) + XUZ 0 b / (wu 0 * wz b) + XUZ 1 b / (wu 1 * wz b)) = 0 := by
      have : (wu 0 * wu 1 * wz b) *
          (XU / (wu 0 * wu 1) + XUZ 0 b / (wu 0 * wz b) + XUZ 1 b / (wu 1 * wz b)) =
          wz b * XU + wu 1 * XUZ 0 b + wu 0 * XUZ 1 b := by
        field_simp [hwu 0, hwu 1, hwz b]
      rw [this, h0]
    exact (mul_eq_zero.mp hmul).resolve_left hden
  have h2z : ∀ a, zN + γ a 0 + γ a 1 = 0 := by
    intro a
    have h0 := hUZZ a
    have hden : wu a * wz 0 * wz 1 ≠ 0 := mul_ne_zero (mul_ne_zero (hwu a) (hwz 0)) (hwz 1)
    dsimp only [zN, γ]
    have hmul : (wu a * wz 0 * wz 1) *
        (XZ / (wz 0 * wz 1) + XUZ a 0 / (wu a * wz 0) + XUZ a 1 / (wu a * wz 1)) = 0 := by
      have : (wu a * wz 0 * wz 1) *
          (XZ / (wz 0 * wz 1) + XUZ a 0 / (wu a * wz 0) + XUZ a 1 / (wu a * wz 1)) =
          wu a * XZ + wz 1 * XUZ a 0 + wz 0 * XUZ a 1 := by
        field_simp [hwu a, hwz 0, hwz 1]
      rw [this, h0]
    exact (mul_eq_zero.mp hmul).resolve_left hden
  have hadd : γ 0 0 + γ 1 1 = γ 0 1 + γ 1 0 := by
    have e00 := h1 i0 0 0; have e01 := h1 i0 0 1
    have e10 := h1 i0 1 0; have e11 := h1 i0 1 1
    linear_combination e00 + e11 - e01 - e10
  have hu0 := h2u 0; have hu1 := h2u 1
  have hz0 := h2z 0; have hz1 := h2z 1
  have hg01 : γ 0 0 = γ 0 1 := by
    have h2eq : 2 * (γ 0 0 - γ 0 1) = 0 := by linear_combination (hu0 - hu1) + hadd
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2eq).resolve_left h2)
  have hg10 : γ 1 0 = γ 0 0 := by
    have h2eq : 2 * (γ 1 0 - γ 0 0) = 0 := by linear_combination (hz1 - hz0) - hadd
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2eq).resolve_left h2)
  have hg11 : γ 1 1 = γ 0 0 := by linear_combination hadd - hg01 + hg10
  set c : K := γ 0 0
  have hγ_all : ∀ a b : Fin 2, γ a b = c := fun a b => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact hg01.symm
    · exact hg10
    · exact hg11
  refine ⟨c, fun i => α i 0 + c / 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    have hab := hγ_all a b
    dsimp only [γ] at hab
    rw [div_eq_iff (mul_ne_zero (hwu a) (hwz b))] at hab
    linear_combination hab
  · have hu0' := h2u 0
    rw [hγ_all 0 0, hγ_all 1 0] at hu0'
    dsimp only [uN] at hu0'
    have hmul : XU / (wu 0 * wu 1) = -2 * c := by linear_combination hu0'
    rw [div_eq_iff (mul_ne_zero (hwu 0) (hwu 1))] at hmul
    linear_combination hmul
  · have hz0' := h2z 0
    rw [hγ_all 0 0, hγ_all 0 1] at hz0'
    dsimp only [zN] at hz0'
    have hmul : XZ / (wz 0 * wz 1) = -2 * c := by linear_combination hz0'
    rw [div_eq_iff (mul_ne_zero (hwz 0) (hwz 1))] at hmul
    linear_combination hmul
  · intro i a
    have ha_eq : α i a = α i 0 := by
      have e1 := h1 i a 0; have e2 := h1 i 0 0
      rw [hγ_all a 0] at e1
      rw [hγ_all 0 0] at e2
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

end NonHyperplaneCollapse

/-! ============================================================================
    SECTION 3 — EXACT MASTER PLANAR REDUCTION & MAIN THEOREM FOR M(k; 2, 2)
    ============================================================================ -/

section IrreducibleMk22MainTheorem

/-- The `k`-element subset of `Fin (k + 2)` indexing the `k` lines `p₁..p_k ∈ P = H₁ ∩ H₂`. -/
def PsetOf {n : ℕ} (iU iZ : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i ≠ iU ∧ i ≠ iZ)

private lemma sum_split_two {n : ℕ} {iU iZ : Fin n} (hUZ : iU ≠ iZ) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) = f iU + f iZ + ∑ i ∈ PsetOf iU iZ, f i := by
  have hU_not : iU ∉ insert iZ (PsetOf iU iZ) := by simp [PsetOf, hUZ]
  have hZ_not : iZ ∉ PsetOf iU iZ := by simp [PsetOf]
  have huniv : (Finset.univ : Finset (Fin n)) = insert iU (insert iZ (PsetOf iU iZ)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, PsetOf, Finset.mem_filter, true_and, true_iff]
    by_cases h1 : i = iU
    · exact Or.inl h1
    · by_cases h2 : i = iZ
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  rw [huniv, Finset.sum_insert hU_not, Finset.sum_insert hZ_not]
  ring

private lemma bilin_split_two {n : ℕ} (θ : Fin n → ℝ) {iU iZ : Fin n} (hUZ : iU ≠ iZ)
    (A B : Fin n → ℝ) :
    bilinForm (S_mat θ) A B =
      (A iU * B iZ + A iZ * B iU) * S_mat θ iU iZ +
      (∑ i ∈ PsetOf iU iZ, (A i * B iU + A iU * B i) * S_mat θ i iU) +
      (∑ i ∈ PsetOf iU iZ, (A i * B iZ + A iZ * B i) * S_mat θ i iZ) +
      (∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ, A i * S_mat θ i j * B j) := by
  unfold bilinForm
  rw [sum_split_two hUZ]
  simp_rw [sum_split_two hUZ]
  have hSUU : S_mat θ iU iU = 0 := S_diag_zero θ iU
  have hSZZ : S_mat θ iZ iZ = 0 := S_diag_zero θ iZ
  have hSZU : S_mat θ iZ iU = S_mat θ iU iZ := S_symm' θ iZ iU
  have hUi : ∀ j ∈ PsetOf iU iZ, A iU * S_mat θ iU j * B j = A iU * B j * S_mat θ j iU := fun j _ => by
    rw [S_symm' θ iU j]; ring
  have hZi : ∀ j ∈ PsetOf iU iZ, A iZ * S_mat θ iZ j * B j = A iZ * B j * S_mat θ j iZ := fun j _ => by
    rw [S_symm' θ iZ j]; ring
  rw [Finset.sum_congr rfl hUi, Finset.sum_congr rfl hZi]
  simp only [hSUU, hSZZ, hSZU, mul_zero, zero_mul, zero_add, add_zero]
  simp only [Finset.sum_add_distrib]
  have hcombineU :
      (∑ i ∈ PsetOf iU iZ, A i * S_mat θ i iU * B iU) +
      (∑ i ∈ PsetOf iU iZ, A iU * B i * S_mat θ i iU) =
      ∑ i ∈ PsetOf iU iZ, (A i * B iU + A iU * B i) * S_mat θ i iU := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
  have hcombineZ :
      (∑ i ∈ PsetOf iU iZ, A i * S_mat θ i iZ * B iZ) +
      (∑ i ∈ PsetOf iU iZ, A iZ * B i * S_mat θ i iZ) =
      ∑ i ∈ PsetOf iU iZ, (A i * B iZ + A iZ * B i) * S_mat θ i iZ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- Full unnormalized-bivector Hodge–Riemann quadratic form on the `4k + 7` rank-2 flats
    of the irreducible rank-4 Euclidean matroid `M(k; 2, 2)` (`n = k + 2`, with `iU ≠ iZ`
    marking the two intersection lines `v_U, v_Z ∈ P ≅ ℝ²` inside the sorted `n`-line
    planar arrangement `θ : Fin n → ℝ`). -/
noncomputable def Mk22Quad {n : ℕ} (θ : Fin n → ℝ) (iU iZ : Fin n)
    (rU rZ : ℝ) (h g : Fin 2 → ℝ)
    (XP XU XZ : ℝ) (XUZ : Fin 2 → Fin 2 → ℝ)
    (XPU XPZ : Fin n → Fin 2 → ℝ) : ℝ :=
  2 * XP * (∑ a : Fin 2, ∑ b : Fin 2, XUZ a b * h a * g b) +
  2 * XU * XZ * (rU * rZ * S_mat θ iU iZ) +
  2 * (XUZ 0 0 * XUZ 1 1 + XUZ 0 1 * XUZ 1 0) * (rU * rZ * S_mat θ iU iZ) +
  2 * XU * (∑ i ∈ PsetOf iU iZ, ∑ b : Fin 2, XPZ i b * g b * (rU * S_mat θ i iU)) +
  2 * XZ * (∑ i ∈ PsetOf iU iZ, ∑ a : Fin 2, XPU i a * h a * (rZ * S_mat θ i iZ)) +
  2 * (∑ i ∈ PsetOf iU iZ, ∑ a : Fin 2, ∑ b : Fin 2,
        XUZ a b * XPU i (1 - a) * g b * (rU * S_mat θ i iU)) +
  2 * (∑ i ∈ PsetOf iU iZ, ∑ a : Fin 2, ∑ b : Fin 2,
        XUZ a b * XPZ i (1 - b) * h a * (rZ * S_mat θ i iZ)) +
  2 * (∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ, ∑ a : Fin 2, ∑ b : Fin 2,
        XPU i a * XPZ j b * h a * g b * S_mat θ i j)

/-- Exact hyperplane-`H₁` primitive equation of `M(k; 2, 2)`. -/
noncomputable def Mk22H1 {n : ℕ} (θ : Fin n → ℝ) (iU iZ : Fin n)
    (rU : ℝ) (h : Fin 2 → ℝ) (wp : Fin n → ℝ) (wu : Fin 2 → ℝ)
    (XP XU : ℝ) (XPU : Fin n → Fin 2 → ℝ) : ℝ :=
  XP * (wu 0 * h 0 + wu 1 * h 1) +
  XU * (∑ i ∈ PsetOf iU iZ, wp i * (rU * S_mat θ i iU)) +
  ∑ i ∈ PsetOf iU iZ, ∑ a : Fin 2,
    XPU i a * (wu (1 - a) * (rU * S_mat θ i iU) + h a * (∑ j ∈ PsetOf iU iZ, wp j * S_mat θ i j))

/-- Exact hyperplane-`H₂` primitive equation of `M(k; 2, 2)`. -/
noncomputable def Mk22H2 {n : ℕ} (θ : Fin n → ℝ) (iU iZ : Fin n)
    (rZ : ℝ) (g : Fin 2 → ℝ) (wp : Fin n → ℝ) (wz : Fin 2 → ℝ)
    (XP XZ : ℝ) (XPZ : Fin n → Fin 2 → ℝ) : ℝ :=
  XP * (wz 0 * g 0 + wz 1 * g 1) +
  XZ * (∑ i ∈ PsetOf iU iZ, wp i * (rZ * S_mat θ i iZ)) +
  ∑ i ∈ PsetOf iU iZ, ∑ b : Fin 2,
    XPZ i b * (wz (1 - b) * (rZ * S_mat θ i iZ) + g b * (∑ j ∈ PsetOf iU iZ, wp j * S_mat θ i j))

/-- **Theorem 3 (MAIN THEOREM — Wannerer Conjecture 1.8 for the ENTIRE Infinite Irreducible
    Rank-4 Euclidean Family `M(k; 2, 2)`, ALL `k ≥ 2`):**
    Let `n = k + 2 ≥ 4`, `θ : Fin n → ℝ` strictly increasing spanning `< π`, `iU ≠ iZ`,
    `rU, rZ > 0`, heights `h, g > 0`, weights `wp, wu, wz > 0`.
    For EVERY primitive class `(XP, XU, XZ, XUZ, XPU, XPZ) ∈ P²(M(k; 2, 2))` satisfying all
    `4k + 6` rank-3 flat equations (`PUZ`, `UUZ`, `UZZ`, `H₁`, `H₂`):
      1. `Mk22Quad ≥ 0` (via exact reduction to `hodge16.lean`'s `S_{k+2}(θ)`), and
      2. `Mk22Quad = 0` if and only if EVERY ONE of the `4k + 7` flat coordinates vanishes! -/
theorem wannerer_Mk22_irreducible_hodge_riemann
    {n : ℕ} (hn : 4 ≤ n) (θ : Fin n → ℝ)
    (hθ_lt : ∀ i j : Fin n, i < j → θ i < θ j)
    (hθ_span : θ (finLast (by omega : 3 ≤ n)) - θ (fin0 (by omega : 3 ≤ n)) < Real.pi)
    {iU iZ : Fin n} (hUZ : iU ≠ iZ)
    {rU rZ : ℝ} (hrU : 0 < rU) (hrZ : 0 < rZ)
    {h g : Fin 2 → ℝ} (hh : ∀ a, 0 < h a) (hg : ∀ b, 0 < g b)
    {wp : Fin n → ℝ} {wu wz : Fin 2 → ℝ}
    (hwp : ∀ i, 0 < wp i) (hwu : ∀ a, 0 < wu a) (hwz : ∀ b, 0 < wz b)
    {XP XU XZ : ℝ} {XUZ : Fin 2 → Fin 2 → ℝ} {XPU XPZ : Fin n → Fin 2 → ℝ}
    (hPUZ : ∀ i, i ≠ iU → i ≠ iZ → ∀ a b, wz b * XPU i a + wu a * XPZ i b + wp i * XUZ a b = 0)
    (hUUZ : ∀ b, wz b * XU + wu 1 * XUZ 0 b + wu 0 * XUZ 1 b = 0)
    (hUZZ : ∀ a, wu a * XZ + wz 1 * XUZ a 0 + wz 0 * XUZ a 1 = 0)
    (hH1 : Mk22H1 θ iU iZ rU h wp wu XP XU XPU = 0)
    (hH2 : Mk22H2 θ iU iZ rZ g wp wz XP XZ XPZ = 0) :
    0 ≤ Mk22Quad θ iU iZ rU rZ h g XP XU XZ XUZ XPU XPZ ∧
    (Mk22Quad θ iU iZ rU rZ h g XP XU XZ XUZ XPU XPZ = 0 ↔
      XP = 0 ∧ XU = 0 ∧ XZ = 0 ∧ (∀ a b, XUZ a b = 0) ∧
      (∀ i, i ≠ iU → i ≠ iZ → ∀ a, XPU i a = 0) ∧
      (∀ i, i ≠ iU → i ≠ iZ → ∀ b, XPZ i b = 0)) := by
  have hP_card : 2 ≤ (PsetOf iU iZ).card := by
    have htot : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
    have huniv : (Finset.univ : Finset (Fin n)) = insert iU (insert iZ (PsetOf iU iZ)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, PsetOf, Finset.mem_filter, true_and, true_iff]
      by_cases h1 : i = iU
      · exact Or.inl h1
      · by_cases h2 : i = iZ
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
    have hU_not : iU ∉ insert iZ (PsetOf iU iZ) := by simp [PsetOf, hUZ]
    have hZ_not : iZ ∉ PsetOf iU iZ := by simp [PsetOf]
    rw [huniv, Finset.card_insert_of_notMem hU_not, Finset.card_insert_of_notMem hZ_not] at htot
    omega
  have hP_nonempty : Nonempty { i : Fin n // i ≠ iU ∧ i ≠ iZ } := by
    obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < (PsetOf iU iZ).card)
    simp only [PsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi0
    exact ⟨⟨i0, hi0⟩⟩
  -- Step 1: Collapse all 4k + 4 non-hyperplane equations via Theorem 2
  have hparam := Mk22_nonH_unique_param (K := ℝ) (by norm_num) hP_nonempty
    (wp := fun i => wp i.1) (wu := wu) (wz := wz)
    (fun i => ne_of_gt (hwp i.1)) (fun a => ne_of_gt (hwu a)) (fun b => ne_of_gt (hwz b))
    (XU := XU) (XZ := XZ) (XUZ := XUZ)
    (XPU := fun i a => XPU i.1 a) (XPZ := fun i b => XPZ i.1 b)
    (fun i a b => hPUZ i.1 i.2.1 i.2.2 a b) hUUZ hUZZ
  rcases hparam with ⟨c, sSub, hXUZ, hXU, hXZ, hXPU_sub, hXPZ_sub⟩
  let s : Fin n → ℝ := fun i => if hi : i ≠ iU ∧ i ≠ iZ then sSub ⟨i, hi⟩ else 0
  have hs_eq : ∀ i (hi : i ≠ iU ∧ i ≠ iZ), s i = sSub ⟨i, hi⟩ := fun i hi => by
    dsimp only [s]
    split_ifs
    rfl
  have hXPU : ∀ i ∈ PsetOf iU iZ, ∀ a, XPU i a = (s i - c / 2) * wp i * wu a := by
    intro i hi a
    simp only [PsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hs_eq i hi]
    exact hXPU_sub ⟨i, hi⟩ a
  have hXPZ : ∀ i ∈ PsetOf iU iZ, ∀ b, XPZ i b = (-s i - c / 2) * wp i * wz b := by
    intro i hi b
    simp only [PsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hs_eq i hi]
    exact hXPZ_sub ⟨i, hi⟩ b
  -- Step 2: Define effective planar weights & vectors in ℝ^n
  set Au : ℝ := wu 0 * h 0 + wu 1 * h 1
  set Az : ℝ := wz 0 * g 0 + wz 1 * g 1
  have hAu : 0 < Au := by
    have := hwu 0; have := hwu 1; have := hh 0; have := hh 1; dsimp only [Au]; positivity
  have hAz : 0 < Az := by
    have := hwz 0; have := hwz 1; have := hg 0; have := hg 1; dsimp only [Az]; positivity
  have hAu_ne : Au ≠ 0 := ne_of_gt hAu
  have hAz_ne : Az ≠ 0 := ne_of_gt hAz
  set WU : ℝ := rU * (2 * wu 0 * wu 1 / Au)
  set WZ : ℝ := rZ * (2 * wz 0 * wz 1 / Az)
  have hWU : 0 < WU := by
    have := hwu 0; have := hwu 1; dsimp only [WU]; positivity
  have hWZ : 0 < WZ := by
    have := hwz 0; have := hwz 1; dsimp only [WZ]; positivity
  have hAuWU : Au * WU = 2 * wu 0 * wu 1 * rU := by
    calc Au * WU = rU * (Au * (2 * wu 0 * wu 1 / Au)) := by dsimp only [WU]; ring
      _ = rU * (2 * wu 0 * wu 1) := by rw [mul_div_cancel₀ _ hAu_ne]
      _ = 2 * wu 0 * wu 1 * rU := by ring
  have hAzWZ : Az * WZ = 2 * wz 0 * wz 1 * rZ := by
    calc Az * WZ = rZ * (Az * (2 * wz 0 * wz 1 / Az)) := by dsimp only [WZ]; ring
      _ = rZ * (2 * wz 0 * wz 1) := by rw [mul_div_cancel₀ _ hAz_ne]
      _ = 2 * wz 0 * wz 1 * rZ := by ring
  set y : Fin n → ℝ := fun i => wp i * s i
  set W_ext : Fin n → ℝ := fun i => if i = iU then (1 / 2) * WU else if i = iZ then (1 / 2) * WZ else wp i
  set Y_ext : Fin n → ℝ := fun i => if i = iU then -(3 / 4) * c * WU else if i = iZ then (3 / 4) * c * WZ else y i
  have hW_pos : ∀ i : Fin n, 0 < W_ext i := fun i => by
    dsimp only [W_ext]
    split_ifs
    · positivity
    · positivity
    · exact hwp i
  set Swp : ℝ := ∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ, wp i * S_mat θ i j * wp j
  set ySwp : ℝ := ∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ, y i * S_mat θ i j * wp j
  set ySy : ℝ := ∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ, y i * S_mat θ i j * y j
  set aU : ℝ := WU * ∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iU
  set aZ : ℝ := WZ * ∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iZ
  set LU : ℝ := WU * ∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iU
  set LZ : ℝ := WZ * ∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iZ
  -- Step 3: Reduce H₁/Au and H₂/Az
  have hH1_red : XP + ySwp - (1 / 2) * c * Swp + LU - (3 / 2) * c * aU = 0 := by
    have hmul : Au * (XP + ySwp - (1 / 2) * c * Swp + LU - (3 / 2) * c * aU) = 0 := by
      rw [← hH1]
      unfold Mk22H1
      rw [hXU]
      have hsum_PU :
          (∑ i ∈ PsetOf iU iZ, ∑ a : Fin 2,
            XPU i a * (wu (1 - a) * (rU * S_mat θ i iU) + h a * (∑ j ∈ PsetOf iU iZ, wp j * S_mat θ i j))) =
          2 * wu 0 * wu 1 * rU * (∑ i ∈ PsetOf iU iZ, (y i - (c / 2) * wp i) * S_mat θ i iU) +
          Au * (ySwp - (c / 2) * Swp) := by
        have hinner : ∀ i ∈ PsetOf iU iZ,
            (∑ a : Fin 2, XPU i a * (wu (1 - a) * (rU * S_mat θ i iU) + h a * (∑ j ∈ PsetOf iU iZ, wp j * S_mat θ i j))) =
            2 * wu 0 * wu 1 * rU * ((y i - (c / 2) * wp i) * S_mat θ i iU) +
            Au * ((y i - (c / 2) * wp i) * (∑ j ∈ PsetOf iU iZ, wp j * S_mat θ i j)) := by
          intro i hi
          rw [Fin.sum_univ_two, hXPU i hi 0, hXPU i hi 1]
          dsimp only [Au, y]
          have h01 : (1 - 0 : Fin 2) = 1 := by decide
          have h11 : (1 - 1 : Fin 2) = 0 := by decide
          rw [h01, h11]; ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        have hSw :
            (∑ i ∈ PsetOf iU iZ, (y i - (c / 2) * wp i) * (∑ j ∈ PsetOf iU iZ, wp j * S_mat θ i j)) =
            ySwp - (c / 2) * Swp := by
          have hpt : ∀ i ∈ PsetOf iU iZ,
              (y i - (c / 2) * wp i) * (∑ j ∈ PsetOf iU iZ, wp j * S_mat θ i j) =
              (∑ j ∈ PsetOf iU iZ, y i * S_mat θ i j * wp j) -
                (c / 2) * (∑ j ∈ PsetOf iU iZ, wp i * S_mat θ i j * wp j) := by
            intro i _
            rw [sub_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun j _ => by ring
            · refine Finset.sum_congr rfl fun j _ => by ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
        exact hSw
      rw [hsum_PU]
      have hU_split :
          (∑ i ∈ PsetOf iU iZ, (y i - (c / 2) * wp i) * S_mat θ i iU) =
          (∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iU) - (c / 2) * (∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iU) := by
        have hpt : ∀ i ∈ PsetOf iU iZ, (y i - (c / 2) * wp i) * S_mat θ i iU =
            y i * S_mat θ i iU - (c / 2) * (wp i * S_mat θ i iU) := fun i _ => by ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hXU_pull :
          (∑ i ∈ PsetOf iU iZ, wp i * (rU * S_mat θ i iU)) = rU * ∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iU := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hU_split, hXU_pull]
      dsimp only [aU, LU]
      calc Au * (XP + ySwp - 1 / 2 * c * Swp + WU * ∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iU -
                  3 / 2 * c * (WU * ∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iU))
          = Au * XP + Au * (ySwp - c / 2 * Swp) + (Au * WU) * (∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iU) -
            (3 / 2) * c * (Au * WU) * (∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iU) := by ring
        _ = Au * XP + Au * (ySwp - c / 2 * Swp) + (2 * wu 0 * wu 1 * rU) * (∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iU) -
            (3 / 2) * c * (2 * wu 0 * wu 1 * rU) * (∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iU) := by rw [hAuWU]
        _ = XP * Au + -2 * c * wu 0 * wu 1 * (rU * ∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iU) +
            (2 * wu 0 * wu 1 * rU * ((∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iU) - c / 2 * ∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iU) +
             Au * (ySwp - c / 2 * Swp)) := by ring
    exact (mul_eq_zero.mp hmul).resolve_left hAu_ne
  have hH2_red : XP - ySwp - (1 / 2) * c * Swp - LZ - (3 / 2) * c * aZ = 0 := by
    have hmul : Az * (XP - ySwp - (1 / 2) * c * Swp - LZ - (3 / 2) * c * aZ) = 0 := by
      rw [← hH2]
      unfold Mk22H2
      rw [hXZ]
      have hsum_PZ :
          (∑ i ∈ PsetOf iU iZ, ∑ b : Fin 2,
            XPZ i b * (wz (1 - b) * (rZ * S_mat θ i iZ) + g b * (∑ j ∈ PsetOf iU iZ, wp j * S_mat θ i j))) =
          2 * wz 0 * wz 1 * rZ * (∑ i ∈ PsetOf iU iZ, (-y i - (c / 2) * wp i) * S_mat θ i iZ) +
          Az * (-ySwp - (c / 2) * Swp) := by
        have hinner : ∀ i ∈ PsetOf iU iZ,
            (∑ b : Fin 2, XPZ i b * (wz (1 - b) * (rZ * S_mat θ i iZ) + g b * (∑ j ∈ PsetOf iU iZ, wp j * S_mat θ i j))) =
            2 * wz 0 * wz 1 * rZ * ((-y i - (c / 2) * wp i) * S_mat θ i iZ) +
            Az * ((-y i - (c / 2) * wp i) * (∑ j ∈ PsetOf iU iZ, wp j * S_mat θ i j)) := by
          intro i hi
          rw [Fin.sum_univ_two, hXPZ i hi 0, hXPZ i hi 1]
          dsimp only [Az, y]
          have h01 : (1 - 0 : Fin 2) = 1 := by decide
          have h11 : (1 - 1 : Fin 2) = 0 := by decide
          rw [h01, h11]; ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        have hSw :
            (∑ i ∈ PsetOf iU iZ, (-y i - (c / 2) * wp i) * (∑ j ∈ PsetOf iU iZ, wp j * S_mat θ i j)) =
            -ySwp - (c / 2) * Swp := by
          have hpt : ∀ i ∈ PsetOf iU iZ,
              (-y i - (c / 2) * wp i) * (∑ j ∈ PsetOf iU iZ, wp j * S_mat θ i j) =
              -(∑ j ∈ PsetOf iU iZ, y i * S_mat θ i j * wp j) -
                (c / 2) * (∑ j ∈ PsetOf iU iZ, wp i * S_mat θ i j * wp j) := by
            intro i _
            rw [sub_mul, neg_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            congr 1
            · congr 1; refine Finset.sum_congr rfl fun j _ => by ring
            · refine Finset.sum_congr rfl fun j _ => by ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        exact hSw
      rw [hsum_PZ]
      have hZ_split :
          (∑ i ∈ PsetOf iU iZ, (-y i - (c / 2) * wp i) * S_mat θ i iZ) =
          -(∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iZ) - (c / 2) * (∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iZ) := by
        have hpt : ∀ i ∈ PsetOf iU iZ, (-y i - (c / 2) * wp i) * S_mat θ i iZ =
            -(y i * S_mat θ i iZ) - (c / 2) * (wp i * S_mat θ i iZ) := fun i _ => by ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hXZ_pull :
          (∑ i ∈ PsetOf iU iZ, wp i * (rZ * S_mat θ i iZ)) = rZ * ∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iZ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hZ_split, hXZ_pull]
      dsimp only [aZ, LZ]
      calc Az * (XP - ySwp - 1 / 2 * c * Swp - WZ * ∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iZ -
                  3 / 2 * c * (WZ * ∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iZ))
          = Az * XP + Az * (-ySwp - c / 2 * Swp) - (Az * WZ) * (∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iZ) -
            (3 / 2) * c * (Az * WZ) * (∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iZ) := by ring
        _ = Az * XP + Az * (-ySwp - c / 2 * Swp) - (2 * wz 0 * wz 1 * rZ) * (∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iZ) -
            (3 / 2) * c * (2 * wz 0 * wz 1 * rZ) * (∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iZ) := by rw [hAzWZ]
        _ = XP * Az + -2 * c * wz 0 * wz 1 * (rZ * ∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iZ) +
            (2 * wz 0 * wz 1 * rZ * (-(∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iZ) - c / 2 * ∑ i ∈ PsetOf iU iZ, wp i * S_mat θ i iZ) +
             Az * (-ySwp - c / 2 * Swp)) := by ring
    exact (mul_eq_zero.mp hmul).resolve_left hAz_ne
  -- Step 4: Evaluate the 3 extended planar bilinear forms on (W_ext, Y_ext)
  have hWY_val : bilinForm (S_mat θ) W_ext Y_ext =
      ySwp + (1 / 2) * (LU + LZ) - (3 / 4) * c * (aU - aZ) := by
    rw [bilin_split_two θ hUZ W_ext Y_ext]
    have hWU_eq : W_ext iU = (1 / 2) * WU := by simp [W_ext]
    have hWZ_eq : W_ext iZ = (1 / 2) * WZ := by simp [W_ext, hUZ.symm]
    have hYU_eq : Y_ext iU = -(3 / 4) * c * WU := by simp [Y_ext]
    have hYZ_eq : Y_ext iZ = (3 / 4) * c * WZ := by simp [Y_ext, hUZ.symm]
    have hW_P : ∀ i ∈ PsetOf iU iZ, W_ext i = wp i := fun i hi => by
      simp only [PsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [W_ext, hi.1, hi.2]
    have hY_P : ∀ i ∈ PsetOf iU iZ, Y_ext i = y i := fun i hi => by
      simp only [PsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [Y_ext, hi.1, hi.2]
    have hsumU : (∑ i ∈ PsetOf iU iZ, (W_ext i * Y_ext iU + W_ext iU * Y_ext i) * S_mat θ i iU) =
        -(3 / 4) * c * aU + (1 / 2) * LU := by
      have hpt : ∀ i ∈ PsetOf iU iZ, (W_ext i * Y_ext iU + W_ext iU * Y_ext i) * S_mat θ i iU =
          (-(3 / 4) * c * WU) * (wp i * S_mat θ i iU) + ((1 / 2) * WU) * (y i * S_mat θ i iU) := by
        intro i hi; rw [hW_P i hi, hY_P i hi, hWU_eq, hYU_eq]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [aU, LU]; ring
    have hsumZ : (∑ i ∈ PsetOf iU iZ, (W_ext i * Y_ext iZ + W_ext iZ * Y_ext i) * S_mat θ i iZ) =
        (3 / 4) * c * aZ + (1 / 2) * LZ := by
      have hpt : ∀ i ∈ PsetOf iU iZ, (W_ext i * Y_ext iZ + W_ext iZ * Y_ext i) * S_mat θ i iZ =
          ((3 / 4) * c * WZ) * (wp i * S_mat θ i iZ) + ((1 / 2) * WZ) * (y i * S_mat θ i iZ) := by
        intro i hi; rw [hW_P i hi, hY_P i hi, hWZ_eq, hYZ_eq]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [aZ, LZ]; ring
    have hsumPP : (∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ, W_ext i * S_mat θ i j * Y_ext j) = ySwp := by
      have hpt : ∀ i ∈ PsetOf iU iZ, (∑ j ∈ PsetOf iU iZ, W_ext i * S_mat θ i j * Y_ext j) =
          ∑ j ∈ PsetOf iU iZ, wp i * S_mat θ i j * y j := fun i hi =>
        Finset.sum_congr rfl fun j hj => by rw [hW_P i hi, hY_P j hj]
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        rw [S_symm' θ i j]; ring
    rw [hsumU, hsumZ, hsumPP, hWU_eq, hWZ_eq, hYU_eq, hYZ_eq]; ring
  have hWY0 : bilinForm (S_mat θ) W_ext Y_ext = 0 := by rw [hWY_val]; linarith
  have hYY_val : bilinForm (S_mat θ) Y_ext Y_ext =
      ySy - (3 / 2) * c * (LU - LZ) - (9 / 8) * c ^ 2 * WU * WZ * S_mat θ iU iZ := by
    rw [bilin_split_two θ hUZ Y_ext Y_ext]
    have hYU_eq : Y_ext iU = -(3 / 4) * c * WU := by simp [Y_ext]
    have hYZ_eq : Y_ext iZ = (3 / 4) * c * WZ := by simp [Y_ext, hUZ.symm]
    have hY_P : ∀ i ∈ PsetOf iU iZ, Y_ext i = y i := fun i hi => by
      simp only [PsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [Y_ext, hi.1, hi.2]
    have hsumU : (∑ i ∈ PsetOf iU iZ, (Y_ext i * Y_ext iU + Y_ext iU * Y_ext i) * S_mat θ i iU) =
        -(3 / 2) * c * LU := by
      have hpt : ∀ i ∈ PsetOf iU iZ, (Y_ext i * Y_ext iU + Y_ext iU * Y_ext i) * S_mat θ i iU =
          (-(3 / 2) * c * WU) * (y i * S_mat θ i iU) := by
        intro i hi; rw [hY_P i hi, hYU_eq]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]; dsimp only [LU]; ring
    have hsumZ : (∑ i ∈ PsetOf iU iZ, (Y_ext i * Y_ext iZ + Y_ext iZ * Y_ext i) * S_mat θ i iZ) =
        (3 / 2) * c * LZ := by
      have hpt : ∀ i ∈ PsetOf iU iZ, (Y_ext i * Y_ext iZ + Y_ext iZ * Y_ext i) * S_mat θ i iZ =
          ((3 / 2) * c * WZ) * (y i * S_mat θ i iZ) := by
        intro i hi; rw [hY_P i hi, hYZ_eq]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]; dsimp only [LZ]; ring
    have hsumPP : (∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ, Y_ext i * S_mat θ i j * Y_ext j) = ySy :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [hY_P i hi, hY_P j hj]
    rw [hsumU, hsumZ, hsumPP, hYU_eq, hYZ_eq]; ring
  have hWW_val : bilinForm (S_mat θ) W_ext W_ext =
      Swp + aU + aZ + (1 / 2) * WU * WZ * S_mat θ iU iZ := by
    rw [bilin_split_two θ hUZ W_ext W_ext]
    have hWU_eq : W_ext iU = (1 / 2) * WU := by simp [W_ext]
    have hWZ_eq : W_ext iZ = (1 / 2) * WZ := by simp [W_ext, hUZ.symm]
    have hW_P : ∀ i ∈ PsetOf iU iZ, W_ext i = wp i := fun i hi => by
      simp only [PsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [W_ext, hi.1, hi.2]
    have hsumU : (∑ i ∈ PsetOf iU iZ, (W_ext i * W_ext iU + W_ext iU * W_ext i) * S_mat θ i iU) = aU := by
      have hpt : ∀ i ∈ PsetOf iU iZ, (W_ext i * W_ext iU + W_ext iU * W_ext i) * S_mat θ i iU =
          WU * (wp i * S_mat θ i iU) := by intro i hi; rw [hW_P i hi, hWU_eq]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    have hsumZ : (∑ i ∈ PsetOf iU iZ, (W_ext i * W_ext iZ + W_ext iZ * W_ext i) * S_mat θ i iZ) = aZ := by
      have hpt : ∀ i ∈ PsetOf iU iZ, (W_ext i * W_ext iZ + W_ext iZ * W_ext i) * S_mat θ i iZ =
          WZ * (wp i * S_mat θ i iZ) := by intro i hi; rw [hW_P i hi, hWZ_eq]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    have hsumPP : (∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ, W_ext i * S_mat θ i j * W_ext j) = Swp :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [hW_P i hi, hW_P j hj]
    rw [hsumU, hsumZ, hsumPP, hWU_eq, hWZ_eq]; ring
  -- Step 5: Exact Master Identity Q = 2 Au Az * (-Y_extᵀ S Y_ext + (3/4) c² W_extᵀ S W_ext)
  have hQ_master :
      Mk22Quad θ iU iZ rU rZ h g XP XU XZ XUZ XPU XPZ =
        2 * Au * Az * (-bilinForm (S_mat θ) Y_ext Y_ext +
          (3 / 4) * c ^ 2 * bilinForm (S_mat θ) W_ext W_ext) := by
    have hXP_eq : XP = (1 / 2) * c * Swp + (3 / 4) * c * (aU + aZ) - (1 / 2) * (LU - LZ) := by
      linarith [hH1_red, hH2_red]
    have hb1 : (∑ a : Fin 2, ∑ b : Fin 2, XUZ a b * h a * g b) = c * Au * Az := by
      simp only [Fin.sum_univ_two, hXUZ]; dsimp only [Au, Az]; ring
    have hb2 : 2 * XU * XZ * (rU * rZ * S_mat θ iU iZ) +
        2 * (XUZ 0 0 * XUZ 1 1 + XUZ 0 1 * XUZ 1 0) * (rU * rZ * S_mat θ iU iZ) =
        3 * Au * Az * (c ^ 2 * WU * WZ * S_mat θ iU iZ) := by
      rw [hXU, hXZ, hXUZ 0 0, hXUZ 1 1, hXUZ 0 1, hXUZ 1 0]
      calc 2 * (-2 * c * wu 0 * wu 1) * (-2 * c * wz 0 * wz 1) * (rU * rZ * S_mat θ iU iZ) +
            2 * (c * wu 0 * wz 0 * (c * wu 1 * wz 1) + c * wu 0 * wz 1 * (c * wu 1 * wz 0)) *
              (rU * rZ * S_mat θ iU iZ)
          = 3 * c ^ 2 * (2 * wu 0 * wu 1 * rU) * (2 * wz 0 * wz 1 * rZ) * S_mat θ iU iZ := by ring
        _ = 3 * c ^ 2 * (Au * WU) * (Az * WZ) * S_mat θ iU iZ := by rw [← hAuWU, ← hAzWZ]
        _ = 3 * Au * Az * (c ^ 2 * WU * WZ * S_mat θ iU iZ) := by ring
    have hb3 :
        2 * XU * (∑ i ∈ PsetOf iU iZ, ∑ b : Fin 2, XPZ i b * g b * (rU * S_mat θ i iU)) +
        2 * (∑ i ∈ PsetOf iU iZ, ∑ a : Fin 2, ∑ b : Fin 2, XUZ a b * XPU i (1 - a) * g b * (rU * S_mat θ i iU)) =
        4 * Au * Az * (c * LU) := by
      have hpartA : (∑ i ∈ PsetOf iU iZ, ∑ b : Fin 2, XPZ i b * g b * (rU * S_mat θ i iU)) =
          Az * rU * (∑ i ∈ PsetOf iU iZ, (-y i - (c / 2) * wp i) * S_mat θ i iU) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Fin.sum_univ_two, hXPZ i hi 0, hXPZ i hi 1]; dsimp only [Az, y]; ring
      have hpartB :
          (∑ i ∈ PsetOf iU iZ, ∑ a : Fin 2, ∑ b : Fin 2, XUZ a b * XPU i (1 - a) * g b * (rU * S_mat θ i iU)) =
          2 * c * wu 0 * wu 1 * Az * rU * (∑ i ∈ PsetOf iU iZ, (y i - (c / 2) * wp i) * S_mat θ i iU) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have h01 : (1 - 0 : Fin 2) = 1 := by decide
        have h11 : (1 - 1 : Fin 2) = 0 := by decide
        simp only [Fin.sum_univ_two, h01, h11, hXUZ, hXPU i hi 0, hXPU i hi 1]
        dsimp only [Az, y]; ring
      rw [hpartA, hpartB, hXU]
      have hcomb :
          2 * (-2 * c * wu 0 * wu 1) * (Az * rU * ∑ i ∈ PsetOf iU iZ, (-y i - c / 2 * wp i) * S_mat θ i iU) +
          2 * (2 * c * wu 0 * wu 1 * Az * rU * ∑ i ∈ PsetOf iU iZ, (y i - c / 2 * wp i) * S_mat θ i iU) =
          4 * c * Az * (2 * wu 0 * wu 1 * rU) * ∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iU := by
        have hsum_sub :
            (∑ i ∈ PsetOf iU iZ, (y i - c / 2 * wp i) * S_mat θ i iU) -
            (∑ i ∈ PsetOf iU iZ, (-y i - c / 2 * wp i) * S_mat θ i iU) =
            2 * ∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iU := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        linear_combination (4 * c * wu 0 * wu 1 * Az * rU) * hsum_sub
      rw [hcomb, ← hAuWU]; dsimp only [LU]; ring
    have hb4 :
        2 * XZ * (∑ i ∈ PsetOf iU iZ, ∑ a : Fin 2, XPU i a * h a * (rZ * S_mat θ i iZ)) +
        2 * (∑ i ∈ PsetOf iU iZ, ∑ a : Fin 2, ∑ b : Fin 2, XUZ a b * XPZ i (1 - b) * h a * (rZ * S_mat θ i iZ)) =
        -4 * Au * Az * (c * LZ) := by
      have hpartA : (∑ i ∈ PsetOf iU iZ, ∑ a : Fin 2, XPU i a * h a * (rZ * S_mat θ i iZ)) =
          Au * rZ * (∑ i ∈ PsetOf iU iZ, (y i - (c / 2) * wp i) * S_mat θ i iZ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Fin.sum_univ_two, hXPU i hi 0, hXPU i hi 1]; dsimp only [Au, y]; ring
      have hpartB :
          (∑ i ∈ PsetOf iU iZ, ∑ a : Fin 2, ∑ b : Fin 2, XUZ a b * XPZ i (1 - b) * h a * (rZ * S_mat θ i iZ)) =
          2 * c * wz 0 * wz 1 * Au * rZ * (∑ i ∈ PsetOf iU iZ, (-y i - (c / 2) * wp i) * S_mat θ i iZ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have h01 : (1 - 0 : Fin 2) = 1 := by decide
        have h11 : (1 - 1 : Fin 2) = 0 := by decide
        simp only [Fin.sum_univ_two, h01, h11, hXUZ, hXPZ i hi 0, hXPZ i hi 1]
        dsimp only [Au, y]; ring
      rw [hpartA, hpartB, hXZ]
      have hcomb :
          2 * (-2 * c * wz 0 * wz 1) * (Au * rZ * ∑ i ∈ PsetOf iU iZ, (y i - c / 2 * wp i) * S_mat θ i iZ) +
          2 * (2 * c * wz 0 * wz 1 * Au * rZ * ∑ i ∈ PsetOf iU iZ, (-y i - c / 2 * wp i) * S_mat θ i iZ) =
          -4 * c * Au * (2 * wz 0 * wz 1 * rZ) * ∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iZ := by
        have hsum_sub :
            (∑ i ∈ PsetOf iU iZ, (-y i - c / 2 * wp i) * S_mat θ i iZ) -
            (∑ i ∈ PsetOf iU iZ, (y i - c / 2 * wp i) * S_mat θ i iZ) =
            -2 * ∑ i ∈ PsetOf iU iZ, y i * S_mat θ i iZ := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        linear_combination (4 * c * wz 0 * wz 1 * Au * rZ) * hsum_sub
      rw [hcomb, ← hAzWZ]; dsimp only [LZ]; ring
    have hb5 :
        2 * (∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ, ∑ a : Fin 2, ∑ b : Fin 2,
              XPU i a * XPZ j b * h a * g b * S_mat θ i j) =
        2 * Au * Az * (-ySy + (1 / 4) * c ^ 2 * Swp) := by
      have hinner : ∀ i ∈ PsetOf iU iZ, ∀ j ∈ PsetOf iU iZ,
          (∑ a : Fin 2, ∑ b : Fin 2, XPU i a * XPZ j b * h a * g b * S_mat θ i j) =
          Au * Az * (-(y i * S_mat θ i j * y j) + (1 / 4) * c ^ 2 * (wp i * S_mat θ i j * wp j) +
            (c / 2) * (wp i * S_mat θ i j * y j - y i * S_mat θ i j * wp j)) := by
        intro i hi j hj
        simp only [Fin.sum_univ_two, hXPU i hi 0, hXPU i hi 1, hXPZ j hj 0, hXPZ j hj 1]
        dsimp only [Au, Az, y]; ring
      have hcross : (∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ,
          (wp i * S_mat θ i j * y j - y i * S_mat θ i j * wp j)) = 0 := by
        simp only [Finset.sum_sub_distrib]
        have hswap : (∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ, wp i * S_mat θ i j * y j) =
            ∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ, y i * S_mat θ i j * wp j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
            rw [S_symm' θ i j]; ring
        linarith
      have hsum_all :
          (∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ, ∑ a : Fin 2, ∑ b : Fin 2,
            XPU i a * XPZ j b * h a * g b * S_mat θ i j) =
          Au * Az * (-ySy + (1 / 4) * c ^ 2 * Swp) := by
        have hcongr :
            (∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ, ∑ a : Fin 2, ∑ b : Fin 2,
              XPU i a * XPZ j b * h a * g b * S_mat θ i j) =
            Au * Az * ∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ,
              (-(y i * S_mat θ i j * y j) + (1 / 4) * c ^ 2 * (wp i * S_mat θ i j * wp j) +
                (c / 2) * (wp i * S_mat θ i j * y j - y i * S_mat θ i j * wp j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j hj => hinner i hi j hj
        rw [hcongr]
        congr 1
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        rw [hcross]
        dsimp only [ySy, Swp]; ring
      rw [hsum_all]; ring
    unfold Mk22Quad
    rw [hb1, hb5, hYY_val, hWW_val]
    linear_combination hb2 + hb3 + hb4 + 2 * c * Au * Az * hXP_eq
  -- Step 6: Apply Theorem 1 (`planar_S_orthogonal_neg_def` via `hodge16.lean`)
  have hm3 : 3 ≤ n := by omega
  have hWW_pos : 0 < bilinForm (S_mat θ) W_ext W_ext :=
    bilinForm_S_pos_all hm3 θ hθ_lt hθ_span hW_pos
  obtain ⟨hYY_le, hYY_iff⟩ :=
    planar_S_orthogonal_neg_def hm3 θ hθ_lt hθ_span hW_pos hWY0
  have hterm1_nn : 0 ≤ -bilinForm (S_mat θ) Y_ext Y_ext := by linarith
  have hterm2_nn : 0 ≤ (3 / 4) * c ^ 2 * bilinForm (S_mat θ) W_ext W_ext := by positivity
  have hQ_nn : 0 ≤ Mk22Quad θ iU iZ rU rZ h g XP XU XZ XUZ XPU XPZ := by
    rw [hQ_master]
    have hfac : 0 < 2 * Au * Az := by positivity
    nlinarith
  refine ⟨hQ_nn, ⟨fun hQ0 => ?_, ?_⟩⟩
  · have hsum0 : -bilinForm (S_mat θ) Y_ext Y_ext + (3 / 4) * c ^ 2 * bilinForm (S_mat θ) W_ext W_ext = 0 := by
      rw [hQ_master] at hQ0
      exact (mul_eq_zero.mp hQ0).resolve_left (by positivity)
    have hYY0 : bilinForm (S_mat θ) Y_ext Y_ext = 0 := by linarith
    have hc2_0 : (3 / 4) * c ^ 2 * bilinForm (S_mat θ) W_ext W_ext = 0 := by linarith
    have hc0 : c = 0 := by
      have h1 : (3 / 4) * c ^ 2 = 0 := (mul_eq_zero.mp hc2_0).resolve_right (ne_of_gt hWW_pos)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))
    have hYext0 : Y_ext = 0 := hYY_iff.mp hYY0
    have hy_zero : ∀ i ∈ PsetOf iU iZ, y i = 0 := by
      intro i hi
      simp only [PsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have h0 := congrFun hYext0 i
      simpa [Y_ext, hi.1, hi.2] using h0
    have hs_zero : ∀ i ∈ PsetOf iU iZ, s i = 0 := by
      intro i hi
      have hyi := hy_zero i hi
      dsimp only [y] at hyi
      exact (mul_eq_zero.mp hyi).resolve_left (ne_of_gt (hwp i))
    have hXU0 : XU = 0 := by rw [hXU, hc0]; ring
    have hXZ0 : XZ = 0 := by rw [hXZ, hc0]; ring
    have hXUZ0 : ∀ a b, XUZ a b = 0 := fun a b => by rw [hXUZ a b, hc0]; ring
    have hXPU0 : ∀ i, i ≠ iU → i ≠ iZ → ∀ a, XPU i a = 0 := by
      intro i hiU hiZ a
      have hi : i ∈ PsetOf iU iZ := by simp [PsetOf, hiU, hiZ]
      rw [hXPU i hi a, hs_zero i hi, hc0]; ring
    have hXPZ0 : ∀ i, i ≠ iU → i ≠ iZ → ∀ b, XPZ i b = 0 := by
      intro i hiU hiZ b
      have hi : i ∈ PsetOf iU iZ := by simp [PsetOf, hiU, hiZ]
      rw [hXPZ i hi b, hs_zero i hi, hc0]; ring
    have hXP0 : XP = 0 := by
      have hySwp0 : ySwp = 0 := Finset.sum_eq_zero fun i hi =>
        Finset.sum_eq_zero fun j _ => by rw [hy_zero i hi]; ring
      have hLU0 : LU = 0 := by
        dsimp only [LU]
        rw [Finset.sum_eq_zero fun i hi => by rw [hy_zero i hi]; ring, mul_zero]
      rw [hySwp0, hLU0, hc0] at hH1_red
      linarith
    exact ⟨hXP0, hXU0, hXZ0, hXUZ0, hXPU0, hXPZ0⟩
  · rintro ⟨rfl, rfl, rfl, hXUZ0, hXPU0, hXPZ0⟩
    unfold Mk22Quad
    have hPU_zero : ∀ i ∈ PsetOf iU iZ, ∀ a, XPU i a = 0 := fun i hi a => by
      simp only [PsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hXPU0 i hi.1 hi.2 a
    have hPZ_zero : ∀ i ∈ PsetOf iU iZ, ∀ b, XPZ i b = 0 := fun i hi b => by
      simp only [PsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hXPZ0 i hi.1 hi.2 b
    have hs1 : (∑ i ∈ PsetOf iU iZ, ∑ a : Fin 2, ∑ b : Fin 2,
        XUZ a b * XPU i (1 - a) * g b * (rU * S_mat θ i iU)) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        rw [hPU_zero i hi (1 - a)]; ring
    have hs2 : (∑ i ∈ PsetOf iU iZ, ∑ a : Fin 2, ∑ b : Fin 2,
        XUZ a b * XPZ i (1 - b) * h a * (rZ * S_mat θ i iZ)) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        rw [hPZ_zero i hi (1 - b)]; ring
    have hs3 : (∑ i ∈ PsetOf iU iZ, ∑ j ∈ PsetOf iU iZ, ∑ a : Fin 2, ∑ b : Fin 2,
        XPU i a * XPZ j b * h a * g b * S_mat θ i j) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun b _ => by rw [hPU_zero i hi a]; ring
    rw [hs1, hs2, hs3]
    simp [hXUZ0]

end IrreducibleMk22MainTheorem

end WannererIrreducibleMk22

#print axioms WannererIrreducibleMk22.planar_S_orthogonal_neg_def
#print axioms WannererIrreducibleMk22.Mk22_nonH_unique_param
#print axioms WannererIrreducibleMk22.wannerer_Mk22_irreducible_hodge_riemann
