import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R2
import Mathlib

-- Proof of step wp-hodge-conjecture.R2.H3.R3.H1.R2.H1

/-!
# Rational top-degree orientation of the complex projective line `ℙ¹(ℂ)`

Proves `OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1.H1` directly against the
upstream OMA definitions (`HSpace`, `projPt`, `BarySimplex`, `Simplex`, `Chain`,
`boundary`, `ChainIn`, `IsCycle`), with zero `sorry`, zero `native_decide`, and
no new axioms.

The proof splits into two explicit obligations:
1. **Obligation 1 (`fundamental_cycle_not_boundary`):** Construct the 8-octant
   Bloch-sphere 2-cycle `z_oct` in `D = ℙ¹(ℂ) ⊆ HSpace 1`, prove `ChainIn D z_oct`
   and `IsCycle z_oct`, and prove `z_oct` is not `boundary 2 b` for any `ChainIn D b`
   via the Bargmann–Pancharatnam 2-cocycle `arg(Tr(P₀ P₁ P₂))` and iterated
   barycentric subdivision in dimensions `1, 2, 3`.
2. **Obligation 2 (`rational_separation_from_nonboundary`):** Apply rational
   linear separation (`LinearMap.exists_extend`) on `Chain 2 (HSpace 1) ⧸ B₂(D)`
   to obtain `α : Chain 2 (HSpace 1) →ₗ[ℚ] ℚ` annihilating all boundaries in `D`
   with `α z_oct = 1 ≠ 0`.
-/


namespace WP.P1Orientation

open OMA.S_wp_hodge_conjecture
open Set Module Submodule
open scoped Classical BigOperators

/-- The complex projective line embedded in `HSpace 1`. -/
private def D : Set (HSpace 1) :=
  {x | ∃ z : Fin 2 → ℂ, z ≠ 0 ∧ projPt z = x}

/-! ## Section 1. The Bargmann–Pancharatnam 2-cocycle on `D ⊆ HSpace 1` -/

section BargmannCocycle

private def ip (u v : Fin 2 → ℂ) : ℂ :=
  ∑ i : Fin 2, u i * star (v i)

private def ns (u : Fin 2 → ℂ) : ℂ :=
  ip u u

private def nsR (u : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (u 0) + Complex.normSq (u 1)

private theorem ns_eq_ofReal_nsR (u : Fin 2 → ℂ) : ns u = (nsR u : ℂ) := by
  simp only [ns, ip, nsR, Fin.sum_univ_two, Complex.star_def, Complex.mul_conj, Complex.ofReal_add]

private theorem nsR_pos {u : Fin 2 → ℂ} (hu : u ≠ 0) : 0 < nsR u := by
  have hex : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  unfold nsR
  rcases hex with h0 | h1
  · linarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (u 1)]
  · linarith [Complex.normSq_nonneg (u 0), Complex.normSq_pos.mpr h1]

private theorem ns_ne_zero {u : Fin 2 → ℂ} (hu : u ≠ 0) : ns u ≠ 0 := by
  rw [ns_eq_ofReal_nsR]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (nsR_pos hu))

private theorem ip_conj (u v : Fin 2 → ℂ) : star (ip u v) = ip v u := by
  simp only [ip, Fin.sum_univ_two, star_add, star_mul', star_star, mul_comm]

/-- The Bargmann triple trace `Tr(P₀ P₁ P₂)` on `HSpace 1`. -/
private def bargmannT (P₀ P₁ P₂ : HSpace 1) : ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, P₀ (i, j) * P₁ (j, k) * P₂ (k, i)

/-- The Bargmann–Pancharatnam phase `arg(Tr(P₀ P₁ P₂)) ∈ (-π, π]`. -/
private noncomputable def bargmannPhase (P₀ P₁ P₂ : HSpace 1) : ℝ :=
  Complex.arg (bargmannT P₀ P₁ P₂)

private theorem bargmannT_projPt {z₀ z₁ z₂ : Fin 2 → ℂ}
    (_h₀ : z₀ ≠ 0) (_h₁ : z₁ ≠ 0) (_h₂ : z₂ ≠ 0) :
    bargmannT (projPt z₀) (projPt z₁) (projPt z₂) =
      (ip z₁ z₀ * ip z₂ z₁ * ip z₀ z₂) / (ns z₀ * ns z₁ * ns z₂) := by
  unfold bargmannT projPt
  change (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      ((z₀ i * star (z₀ j)) / ns z₀) * ((z₁ j * star (z₁ k)) / ns z₁) *
        ((z₂ k * star (z₂ i)) / ns z₂)) =
    (ip z₁ z₀ * ip z₂ z₁ * ip z₀ z₂) / (ns z₀ * ns z₁ * ns z₂)
  simp_rw [div_mul_div_comm, ← Finset.sum_div]
  congr 1
  simp only [ip, Fin.sum_univ_two]
  ring

private theorem bargmannT_self {P : HSpace 1} (hP : P ∈ D) :
    bargmannT P P P = 1 := by
  obtain ⟨z, hz, rfl⟩ := hP
  rw [bargmannT_projPt hz hz hz]
  have hne : ns z ≠ 0 := ns_ne_zero hz
  change (ns z * ns z * ns z) / (ns z * ns z * ns z) = 1
  exact div_self (mul_ne_zero (mul_ne_zero hne hne) hne)

private theorem norm_entry_le_one {P : HSpace 1} (hP : P ∈ D) (ij : Fin 2 × Fin 2) :
    ‖P ij‖ ≤ 1 := by
  obtain ⟨z, hz, rfl⟩ := hP
  have hpos : 0 < nsR z := nsR_pos hz
  have hden : ∑ j : Fin 2, z j * star (z j) = (nsR z : ℂ) := ns_eq_ofReal_nsR z
  simp only [projPt, hden, norm_div, norm_mul, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt hpos)]
  rw [div_le_one hpos]
  have hsq : ∀ r : Fin 2, ‖z r‖ ^ 2 ≤ nsR z := by
    intro r
    rw [← Complex.normSq_eq_norm_sq]
    unfold nsR
    fin_cases r
    · dsimp; linarith [Complex.normSq_nonneg (z 1)]
    · dsimp; linarith [Complex.normSq_nonneg (z 0)]
  have hmul : (‖z ij.1‖ * ‖z ij.2‖) ^ 2 ≤ (nsR z) ^ 2 := by
    rw [mul_pow, sq (nsR z)]
    exact mul_le_mul (hsq ij.1) (hsq ij.2) (sq_nonneg _) (le_of_lt hpos)
  nlinarith [norm_nonneg (z ij.1), norm_nonneg (z ij.2)]

private theorem bargmannT_re_pos_of_small {P₀ P₁ P₂ : HSpace 1}
    (h₀ : P₀ ∈ D) (_h₁ : P₁ ∈ D) (h₂ : P₂ ∈ D)
    (hd₁ : dist P₁ P₀ < (1 : ℝ) / 32) (hd₂ : dist P₂ P₀ < (1 : ℝ) / 32) :
    0 < (bargmannT P₀ P₁ P₂).re := by
  have h1 : ∀ ij : Fin 2 × Fin 2, ‖P₁ ij - P₀ ij‖ ≤ (1 : ℝ) / 32 := fun ij => by
    have := dist_le_pi_dist P₁ P₀ ij
    rw [dist_eq_norm] at this
    linarith
  have h2 : ∀ ij : Fin 2 × Fin 2, ‖P₂ ij - P₀ ij‖ ≤ (1 : ℝ) / 32 := fun ij => by
    have := dist_le_pi_dist P₂ P₀ ij
    rw [dist_eq_norm] at this
    linarith
  have hdiff :
      bargmannT P₀ P₁ P₂ - 1 =
        (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, P₀ (i, j) * (P₁ (j, k) - P₀ (j, k)) * P₂ (k, i)) +
        (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, P₀ (i, j) * P₀ (j, k) * (P₂ (k, i) - P₀ (k, i))) := by
    rw [← bargmannT_self h₀]
    unfold bargmannT
    simp only [Fin.sum_univ_two]
    ring
  have hterm1 :
      ‖∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, P₀ (i, j) * (P₁ (j, k) - P₀ (j, k)) * P₂ (k, i)‖ ≤
        (1 : ℝ) / 4 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ i : Fin 2, ‖∑ j : Fin 2, ∑ k : Fin 2, P₀ (i, j) * (P₁ (j, k) - P₀ (j, k)) * P₂ (k, i)‖)
          ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ‖P₀ (i, j) * (P₁ (j, k) - P₀ (j, k)) * P₂ (k, i)‖ := by
            refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
            exact Finset.sum_le_sum fun j _ => norm_sum_le _ _
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, ∑ _k : Fin 2, ((1 : ℝ) / 32) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_mul]
            have ha := norm_entry_le_one h₀ (i, j)
            have hb := h1 (j, k)
            have hc := norm_entry_le_one h₂ (k, i)
            calc
              ‖P₀ (i, j)‖ * ‖P₁ (j, k) - P₀ (j, k)‖ * ‖P₂ (k, i)‖
                  ≤ (1 * ((1 : ℝ) / 32)) * 1 :=
                    mul_le_mul (mul_le_mul ha hb (norm_nonneg _) zero_le_one) hc
                      (norm_nonneg _) (by norm_num)
              _ = (1 : ℝ) / 32 := by norm_num
      _ = (1 : ℝ) / 4 := by norm_num
  have hterm2 :
      ‖∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, P₀ (i, j) * P₀ (j, k) * (P₂ (k, i) - P₀ (k, i))‖ ≤
        (1 : ℝ) / 4 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ i : Fin 2, ‖∑ j : Fin 2, ∑ k : Fin 2, P₀ (i, j) * P₀ (j, k) * (P₂ (k, i) - P₀ (k, i))‖)
          ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ‖P₀ (i, j) * P₀ (j, k) * (P₂ (k, i) - P₀ (k, i))‖ := by
            refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
            exact Finset.sum_le_sum fun j _ => norm_sum_le _ _
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, ∑ _k : Fin 2, ((1 : ℝ) / 32) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_mul]
            have ha := norm_entry_le_one h₀ (i, j)
            have hb := norm_entry_le_one h₀ (j, k)
            have hc := h2 (k, i)
            calc
              ‖P₀ (i, j)‖ * ‖P₀ (j, k)‖ * ‖P₂ (k, i) - P₀ (k, i)‖
                  ≤ (1 * 1) * ((1 : ℝ) / 32) :=
                    mul_le_mul (mul_le_mul ha hb (norm_nonneg _) zero_le_one) hc
                      (norm_nonneg _) (by norm_num)
              _ = (1 : ℝ) / 32 := by norm_num
      _ = (1 : ℝ) / 4 := by norm_num
  have hnorm : ‖bargmannT P₀ P₁ P₂ - 1‖ ≤ (1 : ℝ) / 2 := by
    rw [hdiff]
    exact (norm_add_le _ _).trans (by linarith)
  have hre : |(bargmannT P₀ P₁ P₂ - 1).re| ≤ ‖bargmannT P₀ P₁ P₂ - 1‖ :=
    Complex.abs_re_le_norm _
  have hsub : (bargmannT P₀ P₁ P₂ - 1).re = (bargmannT P₀ P₁ P₂).re - 1 := by simp
  rw [hsub] at hre
  linarith [(abs_le.mp hre).1]

private theorem polar_form_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    w ≠ 0 ∧ 0 < ‖w‖ ∧ (-Real.pi / 2 < w.arg ∧ w.arg < Real.pi / 2) ∧
    w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) ∧
    star w = (‖w‖ : ℂ) * Complex.exp (((-w.arg : ℝ) : ℂ) * Complex.I) := by
  have hne : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hw; linarith
  have hnpos : 0 < ‖w‖ := norm_pos_iff.mpr hne
  have hcos : Real.cos w.arg = w.re / ‖w‖ := Complex.cos_arg hne
  have hsin : Real.sin w.arg = w.im / ‖w‖ := Complex.sin_arg w
  have hcos_pos : 0 < Real.cos w.arg := by rw [hcos]; exact div_pos hw hnpos
  have hmem := Complex.arg_mem_Ioc w
  have hlt : w.arg < Real.pi / 2 := by
    by_contra h
    push Not at h
    have hle := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hmem.2])
    linarith
  have hgt : -Real.pi / 2 < w.arg := by
    by_contra h
    push Not at h
    have hle := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -w.arg) (by linarith) (by linarith [hmem.1])
    rw [Real.cos_neg] at hle
    linarith
  have hpol : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.exp_mul_I]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, zero_mul, add_zero, hcos]
      field_simp [ne_of_gt hnpos]
    · rw [Complex.exp_mul_I]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add, hsin]
      field_simp [ne_of_gt hnpos]
  have hconj : star w = (‖w‖ : ℂ) * Complex.exp (((-w.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hpol]
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    simp [Complex.ofReal_neg]
  exact ⟨hne, hnpos, ⟨hgt, hlt⟩, hpol, hconj⟩

/-- **Exact 4-point Bargmann cocycle identity:**
    Whenever all four faces of a tetrahedron `(P₀, P₁, P₂, P₃)` in `D` have
    `Re(Tr(P_a P_b P_c)) > 0`, their alternating Bargmann phase sum is identically zero. -/
theorem bargmann_cocycle {P₀ P₁ P₂ P₃ : HSpace 1}
    (h₀ : P₀ ∈ D) (h₁ : P₁ ∈ D) (h₂ : P₂ ∈ D) (h₃ : P₃ ∈ D)
    (hr₀ : 0 < (bargmannT P₁ P₂ P₃).re)
    (hr₁ : 0 < (bargmannT P₀ P₂ P₃).re)
    (hr₂ : 0 < (bargmannT P₀ P₁ P₃).re)
    (hr₃ : 0 < (bargmannT P₀ P₁ P₂).re) :
    bargmannPhase P₁ P₂ P₃ - bargmannPhase P₀ P₂ P₃ +
      bargmannPhase P₀ P₁ P₃ - bargmannPhase P₀ P₁ P₂ = 0 := by
  obtain ⟨z₀, hz₀, rfl⟩ := h₀
  obtain ⟨z₁, hz₁, rfl⟩ := h₁
  obtain ⟨z₂, hz₂, rfl⟩ := h₂
  obtain ⟨z₃, hz₃, rfl⟩ := h₃
  set T₀ := bargmannT (projPt z₁) (projPt z₂) (projPt z₃)
  set T₁ := bargmannT (projPt z₀) (projPt z₂) (projPt z₃)
  set T₂ := bargmannT (projPt z₀) (projPt z₁) (projPt z₃)
  set T₃ := bargmannT (projPt z₀) (projPt z₁) (projPt z₂)
  obtain ⟨hT₀_ne, hN₀, hA₀, hP₀, _⟩ := polar_form_of_re_pos hr₀
  obtain ⟨hT₁_ne, hN₁, hA₁, _, hC₁⟩ := polar_form_of_re_pos hr₁
  obtain ⟨hT₂_ne, hN₂, hA₂, hP₂, _⟩ := polar_form_of_re_pos hr₂
  obtain ⟨hT₃_ne, hN₃, hA₃, _, hC₃⟩ := polar_form_of_re_pos hr₃
  set Q : ℂ := T₀ * star T₁ * T₂ * star T₃
  have hQ_ne : Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hT₀_ne (star_ne_zero.mpr hT₁_ne)) hT₂_ne)
      (star_ne_zero.mpr hT₃_ne)
  let r : ℝ :=
    (Complex.normSq (ip z₀ z₁) * Complex.normSq (ip z₀ z₂) * Complex.normSq (ip z₀ z₃) *
     Complex.normSq (ip z₁ z₂) * Complex.normSq (ip z₁ z₃) * Complex.normSq (ip z₂ z₃)) /
    (nsR z₀ ^ 3 * nsR z₁ ^ 3 * nsR z₂ ^ 3 * nsR z₃ ^ 3)
  have hr_nonneg : 0 ≤ r := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _))
        (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
    · exact le_of_lt (mul_pos (mul_pos (mul_pos (pow_pos (nsR_pos hz₀) 3) (pow_pos (nsR_pos hz₁) 3))
        (pow_pos (nsR_pos hz₂) 3)) (pow_pos (nsR_pos hz₃) 3))
  have hQ_real : Q = (r : ℂ) := by
    have hns0 : ns z₀ = (nsR z₀ : ℂ) := ns_eq_ofReal_nsR z₀
    have hns1 : ns z₁ = (nsR z₁ : ℂ) := ns_eq_ofReal_nsR z₁
    have hns2 : ns z₂ = (nsR z₂ : ℂ) := ns_eq_ofReal_nsR z₂
    have hns3 : ns z₃ = (nsR z₃ : ℂ) := ns_eq_ofReal_nsR z₃
    have hstar_ns : ∀ u : Fin 2 → ℂ, star (ns u) = ns u := fun u => by
      rw [ns_eq_ofReal_nsR, Complex.star_def, Complex.conj_ofReal]
    have hpair : ∀ u v : Fin 2 → ℂ, ip u v * ip v u = (Complex.normSq (ip u v) : ℂ) := fun u v => by
      rw [← ip_conj u v, Complex.star_def, Complex.mul_conj]
    have hT0' : T₀ = (ip z₂ z₁ * ip z₃ z₂ * ip z₁ z₃) / (ns z₁ * ns z₂ * ns z₃) :=
      bargmannT_projPt hz₁ hz₂ hz₃
    have hT1' : star T₁ = (ip z₀ z₂ * ip z₂ z₃ * ip z₃ z₀) / (ns z₀ * ns z₂ * ns z₃) := by
      rw [show T₁ = (ip z₂ z₀ * ip z₃ z₂ * ip z₀ z₃) / (ns z₀ * ns z₂ * ns z₃) from
        bargmannT_projPt hz₀ hz₂ hz₃]
      rw [star_div₀, star_mul', star_mul', star_mul', star_mul',
        ip_conj, ip_conj, ip_conj, hstar_ns, hstar_ns, hstar_ns]
      try ring
    have hT2' : T₂ = (ip z₁ z₀ * ip z₃ z₁ * ip z₀ z₃) / (ns z₀ * ns z₁ * ns z₃) :=
      bargmannT_projPt hz₀ hz₁ hz₃
    have hT3' : star T₃ = (ip z₀ z₁ * ip z₁ z₂ * ip z₂ z₀) / (ns z₀ * ns z₁ * ns z₂) := by
      rw [show T₃ = (ip z₁ z₀ * ip z₂ z₁ * ip z₀ z₂) / (ns z₀ * ns z₁ * ns z₂) from
        bargmannT_projPt hz₀ hz₁ hz₂]
      rw [star_div₀, star_mul', star_mul', star_mul', star_mul',
        ip_conj, ip_conj, ip_conj, hstar_ns, hstar_ns, hstar_ns]
      try ring
    change T₀ * star T₁ * T₂ * star T₃ = (r : ℂ)
    rw [hT0', hT1', hT2', hT3', hns0, hns1, hns2, hns3]
    simp only [r, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [← hpair z₀ z₁, ← hpair z₀ z₂, ← hpair z₀ z₃, ← hpair z₁ z₂, ← hpair z₁ z₃, ← hpair z₂ z₃]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
    congr 1 <;> ring
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (fun h0 => hQ_ne (by rw [hQ_real, ← h0]; simp))
  set M : ℝ := ‖T₀‖ * ‖T₁‖ * ‖T₂‖ * ‖T₃‖
  set S : ℝ := T₀.arg - T₁.arg + T₂.arg - T₃.arg
  have hM_pos : 0 < M := mul_pos (mul_pos (mul_pos hN₀ hN₁) hN₂) hN₃
  have hQ_pol : Q = (M : ℂ) * Complex.exp ((S : ℂ) * Complex.I) := by
    change T₀ * star T₁ * T₂ * star T₃ = (M : ℂ) * Complex.exp ((S : ℂ) * Complex.I)
    conv_lhs => rw [hP₀, hC₁, hP₂, hC₃]
    simp only [M, S, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg]
    calc
      ((‖T₀‖ : ℂ) * Complex.exp ((T₀.arg : ℂ) * Complex.I)) *
          ((‖T₁‖ : ℂ) * Complex.exp (-(T₁.arg : ℂ) * Complex.I)) *
          ((‖T₂‖ : ℂ) * Complex.exp ((T₂.arg : ℂ) * Complex.I)) *
          ((‖T₃‖ : ℂ) * Complex.exp (-(T₃.arg : ℂ) * Complex.I))
          = ((‖T₀‖ : ℂ) * (‖T₁‖ : ℂ) * (‖T₂‖ : ℂ) * (‖T₃‖ : ℂ)) *
              (Complex.exp ((T₀.arg : ℂ) * Complex.I) *
               Complex.exp (-(T₁.arg : ℂ) * Complex.I) *
               Complex.exp ((T₂.arg : ℂ) * Complex.I) *
               Complex.exp (-(T₃.arg : ℂ) * Complex.I)) := by ring
      _ = ((‖T₀‖ : ℂ) * (‖T₁‖ : ℂ) * (‖T₂‖ : ℂ) * (‖T₃‖ : ℂ)) *
              Complex.exp (((T₀.arg : ℂ) - (T₁.arg : ℂ) + (T₂.arg : ℂ) - (T₃.arg : ℂ)) * Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 2; ring
  have hQ_eq : (M : ℂ) * Complex.exp ((S : ℂ) * Complex.I) = (r : ℂ) :=
    hQ_pol.symm.trans hQ_real
  have hre_eq : M * Real.cos S = r := by
    have := congrArg Complex.re hQ_eq
    rw [Complex.exp_mul_I] at this
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re] using this
  have him_eq : M * Real.sin S = 0 := by
    have := congrArg Complex.im hQ_eq
    rw [Complex.exp_mul_I] at this
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im] using this
  have hsin0 : Real.sin S = 0 := (mul_eq_zero.mp him_eq).resolve_left (ne_of_gt hM_pos)
  have hcos_pos : 0 < Real.cos S := by nlinarith
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
  have hS_lo : -2 * Real.pi < S := by linarith [hA₀.1, hA₁.2, hA₂.1, hA₃.2]
  have hS_hi : S < 2 * Real.pi := by linarith [hA₀.2, hA₁.1, hA₂.2, hA₃.1]
  have hk_lo : (-2 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_hi : (k : ℝ) < (2 : ℝ) := by nlinarith [Real.pi_pos]
  have hk_lo_int : (-2 : ℤ) < k := by exact_mod_cast hk_lo
  have hk_hi_int : k < (2 : ℤ) := by exact_mod_cast hk_hi
  have hk0 : k = 0 := by
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · have : Real.cos S = -1 := by rw [← hk]; simp [Real.cos_neg, Real.cos_pi]
      linarith
    · rfl
    · have : Real.cos S = -1 := by rw [← hk]; simp [Real.cos_pi]
      linarith
  have hS0 : S = 0 := by rw [← hk, hk0]; simp
  exact hS0

private noncomputable def baryVertex (k : ℕ) (i : Fin (k + 1)) : BarySimplex k :=
  ⟨Pi.single i (1 : ℝ), by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    · simp⟩

/-- Real-valued 2-cochain on `Chain 2 (HSpace 1)` evaluating `bargmannPhase` on the 3 vertices. -/
private noncomputable def omegaChain : Chain 2 (HSpace 1) →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ fun s : Simplex 2 (HSpace 1) =>
    bargmannPhase (s (baryVertex 2 0)) (s (baryVertex 2 1)) (s (baryVertex 2 2))

private theorem omegaChain_single (s : Simplex 2 (HSpace 1)) (q : ℚ) :
    omegaChain (Finsupp.single s q) =
      (q : ℝ) * bargmannPhase (s (baryVertex 2 0)) (s (baryVertex 2 1)) (s (baryVertex 2 2)) := by
  simp [omegaChain, Finsupp.linearCombination_single, Rat.smul_def]

private theorem simplexFace_vertex {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (i : Fin (k + 2)) (j : Fin (k + 1)) :
    simplexFace s i (baryVertex k j) = s (baryVertex (k + 1) (i.succAbove j)) := by
  change s (_root_.stdSimplex.map i.succAbove (baryVertex k j)) =
    s (baryVertex (k + 1) (i.succAbove j))
  congr 1
  apply Subtype.ext
  funext r
  simp only [baryVertex, _root_.stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  change (∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) => i.succAbove a = r),
    (Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ) a) =
    (Pi.single (i.succAbove j) (1 : ℝ) : Fin (k + 2) → ℝ) r
  by_cases h : r = i.succAbove j
  · subst h
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ haj; simp [haj]
    · intro hj; exfalso; exact hj (by simp)
  · rw [Pi.single_eq_of_ne h]
    apply Finset.sum_eq_zero
    intro a ha
    have har : i.succAbove a = r := (Finset.mem_filter.mp ha).2
    have haj : a ≠ j := fun heq => h (by rw [← har, heq])
    simp [haj]

private theorem omegaChain_boundary_single_eq_zero {τ : Simplex 3 (HSpace 1)}
    (hD : ∀ i : Fin 4, τ (baryVertex 3 i) ∈ D)
    (hr₀ : 0 < (bargmannT (τ (baryVertex 3 1)) (τ (baryVertex 3 2)) (τ (baryVertex 3 3))).re)
    (hr₁ : 0 < (bargmannT (τ (baryVertex 3 0)) (τ (baryVertex 3 2)) (τ (baryVertex 3 3))).re)
    (hr₂ : 0 < (bargmannT (τ (baryVertex 3 0)) (τ (baryVertex 3 1)) (τ (baryVertex 3 3))).re)
    (hr₃ : 0 < (bargmannT (τ (baryVertex 3 0)) (τ (baryVertex 3 1)) (τ (baryVertex 3 2))).re) :
    omegaChain (boundary 2 (Finsupp.single τ 1)) = 0 := by
  simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum, omegaChain_single,
    simplexFace_vertex]
  rw [Fin.sum_univ_four]
  have h0 : Fin.succAbove (0 : Fin 4) 0 = 1 ∧ Fin.succAbove (0 : Fin 4) 1 = 2 ∧
      Fin.succAbove (0 : Fin 4) 2 = 3 := by decide
  have h1 : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have h2 : Fin.succAbove (2 : Fin 4) 0 = 0 ∧ Fin.succAbove (2 : Fin 4) 1 = 1 ∧
      Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
  have h3 : Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  have hv3 : (3 : Fin 4).val = 3 := rfl
  dsimp only [Nat.reduceAdd]
  rw [h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
  have hcoc := bargmann_cocycle (hD 0) (hD 1) (hD 2) (hD 3) hr₀ hr₁ hr₂ hr₃
  norm_num
  linarith

end BargmannCocycle

/-! ## Section 2. Finite Affine Barycentric Subdivision in Dimensions 1, 2, 3 -/

section BarycentricSubdivision

private theorem mem_support_linearCombination {α β : Type*}
    (F : α → β →₀ ℚ) (c : α →₀ ℚ) (y : β)
    (hy : y ∈ (Finsupp.linearCombination ℚ F c).support) :
    ∃ x ∈ c.support, y ∈ (F x).support := by
  by_contra h
  push Not at h
  have hy0 : (Finsupp.linearCombination ℚ F c) y = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_apply]
    apply Finset.sum_eq_zero
    intro x hx
    simp [Finsupp.notMem_support_iff.mp (h x hx)]
  exact Finsupp.mem_support_iff.mp hy hy0

private def affFun {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (t : BarySimplex k) :
    BarySimplex m :=
  ⟨fun r => ∑ j : Fin (k + 1), t.val j * (v j).val r, by
    refine ⟨fun r => Finset.sum_nonneg fun j _ => mul_nonneg (t.2.1 j) ((v j).2.1 r), ?_⟩
    rw [Finset.sum_comm]
    calc
      (∑ j : Fin (k + 1), ∑ r : Fin (m + 1), t.val j * (v j).val r)
          = ∑ j : Fin (k + 1), t.val j * ∑ r : Fin (m + 1), (v j).val r := by
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ j : Fin (k + 1), t.val j := by
            refine Finset.sum_congr rfl fun j _ => by rw [(v j).2.2, mul_one]
      _ = 1 := t.2.2⟩

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private def affMap {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    C(BarySimplex k, BarySimplex m) :=
  ⟨affFun v, Continuous.subtype_mk (continuous_pi fun r =>
    continuous_finset_sum_real Finset.univ (fun j (t : BarySimplex k) => t.val j * (v j).val r)
      fun j _ => ((continuous_apply j).comp continuous_subtype_val).mul continuous_const) _⟩

private theorem affMap_id (k : ℕ) : affMap (baryVertex k) = ContinuousMap.id (BarySimplex k) := by
  ext t r
  change (∑ j : Fin (k + 1), t.val j * (Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ) r) = t.val r
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

private theorem affMap_comp {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m)
    (w : Fin (k + 1) → BarySimplex l) :
    (affMap v).comp (affMap w) = affMap (fun j => affMap v (w j)) := by
  ext t r
  change (∑ i : Fin (l + 1), (∑ j : Fin (k + 1), t.val j * (w j).val i) * (v i).val r) =
    ∑ j : Fin (k + 1), t.val j * ∑ i : Fin (l + 1), (w j).val i * (v i).val r
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem affMap_baryVertex {k m : ℕ} (w : Fin (k + 1) → BarySimplex m) (a : Fin (k + 1)) :
    affMap w (baryVertex k a) = w a := by
  apply Subtype.ext
  funext r
  change (∑ j : Fin (k + 1), (Pi.single a (1 : ℝ) : Fin (k + 1) → ℝ) j * (w j).val r) = (w a).val r
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hja; simp [Pi.single_eq_of_ne hja]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private theorem affMap_face {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affMap v) i = affMap (v ∘ i.succAbove) := by
  ext t r
  change (affFun v (_root_.stdSimplex.map i.succAbove t)).val r =
    (affFun (v ∘ i.succAbove) t).val r
  simp only [affFun, _root_.stdSimplex.map, FunOnFinite.linearMap_apply_apply, Function.comp_apply]
  simp_rw [Finset.sum_mul]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a ha => ?_).trans
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _)
  rw [(Finset.mem_filter.mp ha).2]
  rfl

private abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

private noncomputable def toChain {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (affMap v) (1 : ℚ))

private noncomputable def pushChain {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) : Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (φ.comp s) (1 : ℚ))

private theorem pushChain_single {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) (s : Simplex k E) (q : ℚ) :
    pushChain φ (Finsupp.single s q) = Finsupp.single (φ.comp s) q := by
  simp [pushChain, Finsupp.linearCombination_single]

private theorem pushChain_boundary {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) (c : Chain (k + 1) E) :
    pushChain φ (boundary k c) = boundary k (pushChain φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [boundary, pushChain_single, Finsupp.linearCombination_single, map_smul, map_sum]
    rfl

private noncomputable def affBoundary (k m : ℕ) : AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)

private theorem toChain_boundary {k m : ℕ} (c : AffChain (k + 1) m) :
    boundary k (toChain c) = toChain (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    rw [toChain, Finsupp.linearCombination_single, map_smul, boundary,
      Finsupp.linearCombination_single, one_smul, affBoundary, Finsupp.linearCombination_single,
      map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toChain, Finsupp.linearCombination_single]
    simp [affMap_face, Finsupp.smul_single]

private noncomputable def affCone {k m : ℕ} (p : BarySimplex m) :
    AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.linearCombination ℚ fun v => Finsupp.single (Fin.cons p v) (1 : ℚ)

private theorem succ_succAbove_zero {n : ℕ} (j : Fin (n + 1)) :
    j.succ.succAbove (0 : Fin (n + 1)) = 0 := by
  apply Fin.ext
  simp [Fin.succAbove]

private theorem succ_succAbove_succ {n : ℕ} (j : Fin (n + 1)) (a : Fin n) :
    j.succ.succAbove a.succ = (j.succAbove a).succ := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp_all

private theorem affBoundary_cone {k m : ℕ} (p : BarySimplex m) (c : AffChain (k + 1) m) :
    affBoundary (k + 1) m (affCone p c) = c - affCone p (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single v q =>
    have hsq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hsq, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    have hL : affCone p (Finsupp.single v 1) = Finsupp.single (Fin.cons p v) 1 := by
      rw [affCone, Finsupp.linearCombination_single, one_smul]
    rw [hL, affBoundary, Finsupp.linearCombination_single, one_smul,
      affBoundary, Finsupp.linearCombination_single, one_smul, map_sum, Fin.sum_univ_succ]
    simp only [pow_zero, Fin.val_zero, Fin.val_succ, pow_succ']
    have h0 : (Fin.cons p v ∘ Fin.succAbove (0 : Fin (k + 3))) = v := by
      funext j; simp [Fin.succAbove_zero]
    have hs : ∀ j : Fin (k + 2),
        (Fin.cons p v ∘ Fin.succAbove j.succ) = Fin.cons p (v ∘ j.succAbove) := by
      intro j
      funext r
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨a, rfl⟩
      · dsimp; rw [succ_succAbove_zero]; rfl
      · dsimp; rw [succ_succAbove_succ]; rfl
    rw [h0]
    conv_lhs =>
      arg 2
      arg 2
      ext j
      rw [hs j]
    have hcone_sum :
        (∑ j : Fin (k + 2),
            (affCone p) (Finsupp.single (v ∘ j.succAbove) ((-1 : ℚ) ^ (j : ℕ)))) =
          ∑ j : Fin (k + 2),
            Finsupp.single (Fin.cons p (v ∘ j.succAbove)) ((-1 : ℚ) ^ (j : ℕ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [affCone, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hcone_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by simp [Finsupp.single_neg]

private theorem affBoundary_cone_zero {m : ℕ} (p : BarySimplex m)
    (v₀ v₁ : BarySimplex m) :
    affBoundary 1 m (affCone p (Finsupp.single ![v₀, v₁] 1)) =
      Finsupp.single ![v₀, v₁] 1 -
        (Finsupp.single ![p, v₁] 1 - Finsupp.single ![p, v₀] 1) := by
  rw [affCone, Finsupp.linearCombination_single, one_smul, affBoundary,
    Finsupp.linearCombination_single, one_smul, Fin.sum_univ_three]
  have hf0 : (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (0 : Fin 3)) = ![v₀, v₁] := by
    funext i; fin_cases i <;> rfl
  have hf1 : (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (1 : Fin 3)) = ![p, v₁] := by
    funext i; fin_cases i <;> rfl
  have hf2 : (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (2 : Fin 3)) = ![p, v₀] := by
    funext i; fin_cases i <;> rfl
  change Finsupp.single (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (0 : Fin 3)) ((-1 : ℚ) ^ (0 : ℕ)) +
      Finsupp.single (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (1 : Fin 3)) ((-1 : ℚ) ^ (1 : ℕ)) +
      Finsupp.single (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (2 : Fin 3)) ((-1 : ℚ) ^ (2 : ℕ)) =
    Finsupp.single ![v₀, v₁] 1 - (Finsupp.single ![p, v₁] 1 - Finsupp.single ![p, v₀] 1)
  rw [hf0, hf1, hf2]
  norm_num
  abel

private noncomputable def pushAff {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m) :
    AffChain k l →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ fun w => Finsupp.single (fun i => affMap v (w i)) (1 : ℚ)

private theorem pushAff_boundary {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m)
    (c : AffChain (k + 1) l) :
    pushAff v (affBoundary k l c) = affBoundary k m (pushAff v c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w q =>
    have h1 : affBoundary k l (Finsupp.single w q) =
        q • ∑ i : Fin (k + 2), Finsupp.single (w ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
      rw [affBoundary, Finsupp.linearCombination_single]
    have h2 : pushAff v (Finsupp.single w q) =
        q • Finsupp.single (fun j => affMap v (w j)) 1 := by
      rw [pushAff, Finsupp.linearCombination_single]
    rw [h1, h2, map_smul, map_sum, map_smul,
      affBoundary, Finsupp.linearCombination_single, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pushAff, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

private theorem toChain_pushAff {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m)
    (c : AffChain k l) :
    toChain (pushAff v c) = pushChain (affMap v) (toChain c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w q =>
    simp only [toChain, pushAff, pushChain, Finsupp.linearCombination_single, map_smul,
      affMap_comp]

private theorem affBoundary_affBoundary {k m : ℕ} (c : AffChain (k + 2) m) :
    affBoundary k m (affBoundary (k + 1) m c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    have h1 : affBoundary (k + 1) m (Finsupp.single v q) =
        q • ∑ x : Fin (k + 3), Finsupp.single (v ∘ x.succAbove) ((-1 : ℚ) ^ x.val) := by
      rw [affBoundary, Finsupp.linearCombination_single]
    rw [h1, map_smul, map_sum]
    suffices (∑ i : Fin (k + 3), ∑ j : Fin (k + 2),
        Finsupp.single ((v ∘ i.succAbove) ∘ j.succAbove)
          ((-1 : ℚ) ^ i.val * (-1 : ℚ) ^ j.val)) = 0 by
      have hinner :
          (∑ x : Fin (k + 3),
              affBoundary k m (Finsupp.single (v ∘ x.succAbove) ((-1 : ℚ) ^ (x : ℕ)))) =
            ∑ i : Fin (k + 3), ∑ j : Fin (k + 2),
              Finsupp.single ((v ∘ i.succAbove) ∘ j.succAbove)
                ((-1 : ℚ) ^ i.val * (-1 : ℚ) ^ j.val) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [affBoundary, Finsupp.linearCombination_single, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Finsupp.smul_single]
      rw [hinner, this, smul_zero]
    let term : Fin (k + 3) × Fin (k + 2) → AffChain k m := fun p =>
      Finsupp.single ((v ∘ p.1.succAbove) ∘ p.2.succAbove)
        ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val)
    rw [← Fintype.sum_prod_type']
    let A : Finset (Fin (k + 3) × Fin (k + 2)) :=
      Finset.univ.filter fun p => p.1.val ≤ p.2.val
    let B : Finset (Fin (k + 3) × Fin (k + 2)) :=
      Finset.univ.filter fun p => p.2.val < p.1.val
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      have h1 := (Finset.mem_filter.mp hpA).2
      have h2 := (Finset.mem_filter.mp hpB).2
      omega
    have hunion : A ∪ B = Finset.univ := by
      ext p
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt _ _
    rw [← hunion, Finset.sum_union hdisj]
    have hbij : ∑ p ∈ A, term p = ∑ p ∈ B, (-term p) := by
      refine Finset.sum_bij (fun p hp =>
        (p.2.succ, ⟨p.1.val, by
          have := (Finset.mem_filter.mp hp).2
          have := p.2.isLt
          omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        have hle := (Finset.mem_filter.mp hp).2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
        omega
      · intro p₁ _ p₂ _ h
        have h1 : p₁.2 = p₂.2 := Fin.succ_injective _ (Prod.mk.inj h).1
        have hval : p₁.1.val = p₂.1.val := congrArg (@Fin.val (k + 2)) (Prod.mk.inj h).2
        exact Prod.ext (Fin.ext hval) h1
      · intro q hq
        have hlt := (Finset.mem_filter.mp hq).2
        have hq2 := q.2.isLt
        have hq1 := q.1.isLt
        let p : Fin (k + 3) × Fin (k + 2) := (q.2.castSucc, ⟨q.1.val - 1, by omega⟩)
        refine ⟨p, ?_, ?_⟩
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, p, Fin.val_castSucc]; omega
        · apply Prod.ext
          · apply Fin.ext; simp [p]; omega
          · apply Fin.ext; simp [p]
      · intro p hp
        have hle : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
        have hp2 := p.2.isLt
        let i' : Fin (k + 3) := p.2.succ
        let j' : Fin (k + 2) := ⟨p.1.val, by omega⟩
        have hcomp : ((v ∘ p.1.succAbove) ∘ p.2.succAbove) = ((v ∘ i'.succAbove) ∘ j'.succAbove) := by
          funext r
          simp only [Function.comp_apply]
          congr 1
          apply Fin.ext
          simp only [Fin.succAbove, i', j', Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          split_ifs at * <;> simp_all <;> omega
        simp only [term, hcomp, i', j', Fin.val_succ, pow_succ', ← Finsupp.single_neg]
        congr 1; ring
    rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

private noncomputable def barycenter (k : ℕ) : BarySimplex k :=
  ⟨fun _ => (1 : ℝ) / (k + 1 : ℝ), by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]
    push_cast
    ring⟩

private noncomputable def sd1Aff : AffChain 1 1 :=
  Finsupp.single ![barycenter 1, baryVertex 1 1] 1 -
    Finsupp.single ![barycenter 1, baryVertex 1 0] 1

private noncomputable def H1Aff : AffChain 2 1 :=
  -affCone (barycenter 1) (Finsupp.single (baryVertex 1) 1)

private noncomputable def sd1Op (m : ℕ) : AffChain 1 m →ₗ[ℚ] AffChain 1 m :=
  Finsupp.linearCombination ℚ fun v => pushAff v sd1Aff

private noncomputable def H1Op (m : ℕ) : AffChain 1 m →ₗ[ℚ] AffChain 2 m :=
  Finsupp.linearCombination ℚ fun v => pushAff v H1Aff

private theorem affBoundary_H1Aff :
    affBoundary 1 1 H1Aff = sd1Aff - Finsupp.single (baryVertex 1) 1 := by
  have hid : baryVertex 1 = ![baryVertex 1 0, baryVertex 1 1] := by
    funext i; fin_cases i <;> rfl
  rw [H1Aff, map_neg, hid, affBoundary_cone_zero, sd1Aff]
  abel

private theorem affBoundary_H1Op {m : ℕ} (c : AffChain 1 m) :
    affBoundary 1 m (H1Op m c) = sd1Op m c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]; abel
  | single v q =>
    simp only [H1Op, sd1Op, Finsupp.linearCombination_single, map_smul, ← pushAff_boundary,
      affBoundary_H1Aff, map_sub]
    have hpush_id : pushAff v (Finsupp.single (baryVertex 1) 1) = Finsupp.single v 1 := by
      rw [pushAff, Finsupp.linearCombination_single, one_smul]
      apply congrArg (fun f => Finsupp.single f (1 : ℚ))
      funext i
      exact affMap_baryVertex v i
    rw [hpush_id, smul_sub]
    simp [Finsupp.smul_single]

private theorem affBoundary_sd1Op {m : ℕ} (c : AffChain 1 m) :
    affBoundary 0 m (sd1Op m c) = affBoundary 0 m c := by
  have h0 : affBoundary 0 m (affBoundary 1 m (H1Op m c)) = 0 := affBoundary_affBoundary _
  rw [affBoundary_H1Op, map_sub] at h0
  exact sub_eq_zero.mp h0

private noncomputable def sd2Aff : AffChain 2 2 :=
  affCone (barycenter 2) (sd1Op 2 (affBoundary 1 2 (Finsupp.single (baryVertex 2) 1)))

private noncomputable def H2Aff : AffChain 3 2 :=
  -affCone (barycenter 2)
    (Finsupp.single (baryVertex 2) 1 + H1Op 2 (affBoundary 1 2 (Finsupp.single (baryVertex 2) 1)))

private noncomputable def sd2Op (m : ℕ) : AffChain 2 m →ₗ[ℚ] AffChain 2 m :=
  Finsupp.linearCombination ℚ fun v => pushAff v sd2Aff

private noncomputable def sd3Aff : AffChain 3 3 :=
  affCone (barycenter 3) (sd2Op 3 (affBoundary 2 3 (Finsupp.single (baryVertex 3) 1)))

private theorem affBoundary_sd2Aff :
    affBoundary 1 2 sd2Aff = sd1Op 2 (affBoundary 1 2 (Finsupp.single (baryVertex 2) 1)) := by
  rw [sd2Aff, affBoundary_cone, affBoundary_sd1Op, affBoundary_affBoundary, map_zero, sub_zero]

private theorem affBoundary_H2Aff :
    affBoundary 2 2 H2Aff =
      sd2Aff - Finsupp.single (baryVertex 2) 1 -
        H1Op 2 (affBoundary 1 2 (Finsupp.single (baryVertex 2) 1)) := by
  rw [H2Aff, map_neg, affBoundary_cone, map_add, affBoundary_H1Op, map_add, map_sub]
  simp only [sd2Aff]
  abel

private theorem affBoundary_sd2Op {m : ℕ} (c : AffChain 2 m) :
    affBoundary 1 m (sd2Op m c) = sd1Op m (affBoundary 1 m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    simp only [sd2Op, Finsupp.linearCombination_single, map_smul, ← pushAff_boundary,
      affBoundary_sd2Aff]
    have hnat : ∀ d : AffChain 1 2, pushAff v (sd1Op 2 d) = sd1Op m (pushAff v d) := by
      intro d
      induction d using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | single w r =>
        have hpush_comp : ∀ c : AffChain 1 1,
            pushAff v (pushAff w c) = pushAff (fun i => affMap v (w i)) c := by
          intro c
          induction c using Finsupp.induction_linear with
          | zero => simp
          | add a b ha hb => simp [map_add, ha, hb]
          | single u c' =>
            have hu1 : pushAff w (Finsupp.single u c') =
                c' • Finsupp.single (fun j => affMap w (u j)) 1 := by
              rw [pushAff, Finsupp.linearCombination_single]
            have hu2 : pushAff (fun i => affMap v (w i)) (Finsupp.single u c') =
                c' • Finsupp.single (fun j => affMap (fun i => affMap v (w i)) (u j)) 1 := by
              rw [pushAff, Finsupp.linearCombination_single]
            rw [hu1, hu2, map_smul, pushAff, Finsupp.linearCombination_single, one_smul]
            congr 1
            apply congrArg (fun f => Finsupp.single f (1 : ℚ))
            funext j
            exact DFunLike.congr_fun (affMap_comp v w) (u j)
        have h1 : sd1Op 2 (Finsupp.single w r) = r • pushAff w sd1Aff := by
          rw [sd1Op, Finsupp.linearCombination_single]
        have h2 : pushAff v (Finsupp.single w r) =
            r • Finsupp.single (fun i => affMap v (w i)) 1 := by
          rw [pushAff, Finsupp.linearCombination_single]
        rw [h1, h2, map_smul, map_smul, sd1Op, Finsupp.linearCombination_single,
          one_smul, hpush_comp]
    rw [hnat, pushAff_boundary]
    have hpush_id : pushAff v (Finsupp.single (baryVertex 2) 1) = Finsupp.single v 1 := by
      rw [pushAff, Finsupp.linearCombination_single, one_smul]
      apply congrArg (fun f => Finsupp.single f (1 : ℚ))
      funext i
      exact affMap_baryVertex v i
    rw [hpush_id, ← map_smul, ← map_smul]
    simp [Finsupp.smul_single]

private theorem affBoundary_sd3Aff :
    affBoundary 2 3 sd3Aff = sd2Op 3 (affBoundary 2 3 (Finsupp.single (baryVertex 3) 1)) := by
  rw [sd3Aff, affBoundary_cone, affBoundary_sd2Op, affBoundary_affBoundary, map_zero, map_zero, sub_zero]

private noncomputable def sd1Chain {E : Type*} [TopologicalSpace E] : Chain 1 E →ₗ[ℚ] Chain 1 E :=
  Finsupp.linearCombination ℚ fun s => pushChain s (toChain sd1Aff)

private noncomputable def H1Chain {E : Type*} [TopologicalSpace E] : Chain 1 E →ₗ[ℚ] Chain 2 E :=
  Finsupp.linearCombination ℚ fun s => pushChain s (toChain H1Aff)

private noncomputable def sd2Chain {E : Type*} [TopologicalSpace E] : Chain 2 E →ₗ[ℚ] Chain 2 E :=
  Finsupp.linearCombination ℚ fun s => pushChain s (toChain sd2Aff)

private noncomputable def H2Chain {E : Type*} [TopologicalSpace E] : Chain 2 E →ₗ[ℚ] Chain 3 E :=
  Finsupp.linearCombination ℚ fun s => pushChain s (toChain H2Aff)

private noncomputable def sd3Chain {E : Type*} [TopologicalSpace E] : Chain 3 E →ₗ[ℚ] Chain 3 E :=
  Finsupp.linearCombination ℚ fun s => pushChain s (toChain sd3Aff)

private theorem pushChain_comp_simp {k : ℕ} {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    (ψ : C(F, G)) (φ : C(E, F)) (c : Chain k E) :
    pushChain ψ (pushChain φ c) = pushChain (ψ.comp φ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q => simp [pushChain_single]

private theorem pushChain_toChain_op {k l m : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex m E) (c : AffChain l m) (std : AffChain k l) :
    pushChain s (toChain (Finsupp.linearCombination ℚ (fun v => pushAff v std) c)) =
      Finsupp.linearCombination ℚ (fun t : Simplex l E => pushChain t (toChain std))
        (pushChain s (toChain c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    have h1 : toChain (Finsupp.single v q) = q • Finsupp.single (affMap v) 1 := by
      rw [toChain, Finsupp.linearCombination_single]
    rw [Finsupp.linearCombination_single, map_smul, map_smul, toChain_pushAff,
      pushChain_comp_simp, h1, map_smul, pushChain_single, map_smul,
      Finsupp.linearCombination_single, one_smul]

private theorem sd2Chain_boundary {E : Type*} [TopologicalSpace E] (c : Chain 2 E) :
    boundary 1 (sd2Chain c) = sd1Chain (boundary 1 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [sd2Chain, Finsupp.linearCombination_single, map_smul, ← pushChain_boundary,
      toChain_boundary, affBoundary_sd2Aff, sd1Op]
    rw [pushChain_toChain_op s (affBoundary 1 2 (Finsupp.single (baryVertex 2) 1)) sd1Aff]
    rw [← toChain_boundary, pushChain_boundary]
    have hto : pushChain s (toChain (Finsupp.single (baryVertex 2) 1)) = Finsupp.single s 1 := by
      simp only [toChain, Finsupp.linearCombination_single, one_smul, pushChain_single, affMap_id]
      rfl
    rw [hto, ← map_smul, ← map_smul]
    simp [sd1Chain, Finsupp.smul_single]

private theorem H2Chain_boundary {E : Type*} [TopologicalSpace E] (c : Chain 2 E) :
    boundary 2 (H2Chain c) = sd2Chain c - c - H1Chain (boundary 1 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]; abel
  | single s q =>
    have hsq : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hsq, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub, ← smul_sub]
    congr 1
    simp only [H2Chain, Finsupp.linearCombination_single, one_smul, ← pushChain_boundary,
      toChain_boundary, affBoundary_H2Aff, H1Op, map_sub]
    rw [pushChain_toChain_op s (affBoundary 1 2 (Finsupp.single (baryVertex 2) 1)) H1Aff]
    rw [← toChain_boundary, pushChain_boundary]
    have hto : pushChain s (toChain (Finsupp.single (baryVertex 2) 1)) = Finsupp.single s 1 := by
      simp only [toChain, Finsupp.linearCombination_single, one_smul, pushChain_single, affMap_id]
      rfl
    rw [hto]
    simp only [sd2Chain, H1Chain, Finsupp.linearCombination_single, one_smul]

private theorem sd3Chain_boundary {E : Type*} [TopologicalSpace E] (b : Chain 3 E) :
    boundary 2 (sd3Chain b) = sd2Chain (boundary 2 b) := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [sd3Chain, Finsupp.linearCombination_single, map_smul, ← pushChain_boundary,
      toChain_boundary, affBoundary_sd3Aff, sd2Op]
    rw [pushChain_toChain_op s (affBoundary 2 3 (Finsupp.single (baryVertex 3) 1)) sd2Aff]
    rw [← toChain_boundary, pushChain_boundary]
    have hto : pushChain s (toChain (Finsupp.single (baryVertex 3) 1)) = Finsupp.single s 1 := by
      simp only [toChain, Finsupp.linearCombination_single, one_smul, pushChain_single, affMap_id]
      rfl
    rw [hto, ← map_smul, ← map_smul]
    simp [sd2Chain, Finsupp.smul_single]

private theorem sd3Chain_boundary_iter {E : Type*} [TopologicalSpace E] (m : ℕ) (b : Chain 3 E) :
    boundary 2 (sd3Chain^[m] b) = sd2Chain^[m] (boundary 2 b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sd3Chain_boundary, ih]

private theorem sd2Chain_isCycle {E : Type*} [TopologicalSpace E] {c : Chain 2 E}
    (hc : IsCycle c) : IsCycle (sd2Chain c) := by
  change boundary 1 (sd2Chain c) = 0
  rw [sd2Chain_boundary, hc, map_zero]

private theorem sd2Chain_isCycle_iter {E : Type*} [TopologicalSpace E] (m : ℕ)
    {c : Chain 2 E} (hc : IsCycle c) : IsCycle (sd2Chain^[m] c) := by
  induction m with
  | zero => exact hc
  | succ m ih => rw [Function.iterate_succ_apply']; exact sd2Chain_isCycle ih

/-! ### Support preservation and diameter contraction of `sd3Chain` -/

private theorem mem_support_pushChain_toChain {k m : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex m E) (c : AffChain k m) (t : Simplex k E)
    (ht : t ∈ (pushChain s (toChain c)).support) :
    ∃ v ∈ c.support, t = s.comp (affMap v) := by
  obtain ⟨u, hu, hut⟩ := mem_support_linearCombination _ (toChain c) t ht
  obtain ⟨v, hv, huv⟩ := mem_support_linearCombination _ c u hu
  have h1 : u = affMap v := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp huv (Finsupp.single_eq_of_ne hne)
  have h2 : t = s.comp u := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hut (Finsupp.single_eq_of_ne hne)
  exact ⟨v, hv, by rw [h2, h1]⟩

private theorem sd2Chain_support_subset {E : Type*} [TopologicalSpace E]
    (c : Chain 2 E) (t : Simplex 2 E) (ht : t ∈ (sd2Chain c).support) :
    ∃ s ∈ c.support, ∃ v : Fin 3 → BarySimplex 2, t = s.comp (affMap v) := by
  obtain ⟨s, hs, hst⟩ := mem_support_linearCombination _ c t ht
  obtain ⟨v, _, rfl⟩ := mem_support_pushChain_toChain s sd2Aff t hst
  exact ⟨s, hs, v, rfl⟩

private theorem H2Chain_support_subset {E : Type*} [TopologicalSpace E]
    (c : Chain 2 E) (t : Simplex 3 E) (ht : t ∈ (H2Chain c).support) :
    ∃ s ∈ c.support, ∃ v : Fin 4 → BarySimplex 2, t = s.comp (affMap v) := by
  obtain ⟨s, hs, hst⟩ := mem_support_linearCombination _ c t ht
  obtain ⟨v, _, rfl⟩ := mem_support_pushChain_toChain s H2Aff t hst
  exact ⟨s, hs, v, rfl⟩

private theorem dist_affMap_le {k m : ℕ} (w : Fin (k + 1) → BarySimplex m) {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ a b : Fin (k + 1), dist (w a) (w b) ≤ D)
    (t₁ t₂ : BarySimplex k) :
    dist (affMap w t₁) (affMap w t₂) ≤ D := by
  change dist (affFun w t₁).val (affFun w t₂).val ≤ D
  rw [dist_pi_le_iff hD]
  intro r
  rw [Real.dist_eq]
  have hdiff : (affFun w t₁).val r - (affFun w t₂).val r =
      ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * ((w a).val r - (w b).val r) := by
    have h1 : (affFun w t₁).val r =
        ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * (w a).val r := by
      change (∑ a : Fin (k + 1), t₁.val a * (w a).val r) = _
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul]
      have : (∑ b : Fin (k + 1), t₁.val a * t₂.val b) = t₁.val a := by
        rw [← Finset.mul_sum, t₂.2.2, mul_one]
      rw [this]
    have h2 : (affFun w t₂).val r =
        ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * (w b).val r := by
      change (∑ b : Fin (k + 1), t₂.val b * (w b).val r) = _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul]
      have : (∑ a : Fin (k + 1), t₁.val a * t₂.val b) = t₂.val b := by
        rw [← Finset.sum_mul, t₁.2.2, one_mul]
      rw [this]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hdiff]
  calc
    |∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * ((w a).val r - (w b).val r)|
        ≤ ∑ a : Fin (k + 1), |∑ b : Fin (k + 1), t₁.val a * t₂.val b * ((w a).val r - (w b).val r)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), |t₁.val a * t₂.val b * ((w a).val r - (w b).val r)| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * D := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (t₁.2.1 a), abs_of_nonneg (t₂.2.1 b)]
          have hab : |(w a).val r - (w b).val r| ≤ D := by
            rw [← Real.dist_eq]
            exact (dist_le_pi_dist (w a).val (w b).val r).trans (hw a b)
          exact mul_le_mul_of_nonneg_left hab (mul_nonneg (t₁.2.1 a) (t₂.2.1 b))
    _ = D := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, t₂.2.2, mul_one, t₁.2.2, one_mul]

private theorem dist_nested_avg_le {w : Fin 4 → BarySimplex 3} {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ a b : Fin 4, dist (w a) (w b) ≤ D)
    (S T : Finset (Fin 4)) (hS : S.Nonempty) (hST : S ⊆ T)
    (p q : BarySimplex 3)
    (hp : ∀ r, p.val r = (∑ i ∈ S, (w i).val r) / (S.card : ℝ))
    (hq : ∀ r, q.val r = (∑ j ∈ T, (w j).val r) / (T.card : ℝ)) :
    dist p q ≤ (3 / 4 : ℝ) * D := by
  change dist p.val q.val ≤ (3 / 4 : ℝ) * D
  rw [dist_pi_le_iff (by positivity)]
  intro r
  rw [Real.dist_eq, hp r, hq r]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hS.card_pos (Finset.card_le_card hST))
  have hTle4 : T.card ≤ 4 := le_trans (Finset.card_le_univ T) (by decide)
  have hSleT : S.card ≤ T.card := Finset.card_le_card hST
  have hSge1 : 1 ≤ S.card := hS.card_pos
  have hsplit : (∑ j ∈ T, (w j).val r) = (∑ j ∈ T \ S, (w j).val r) + (∑ i ∈ S, (w i).val r) := by
    rw [Finset.sum_sdiff hST]
  have hcard_sdiff : ((T \ S).card : ℝ) = (T.card : ℝ) - (S.card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hST, Nat.cast_sub hSleT]
  have hrewrite :
      (∑ i ∈ S, (w i).val r) / (S.card : ℝ) - (∑ j ∈ T, (w j).val r) / (T.card : ℝ) =
        (∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)) / ((S.card : ℝ) * (T.card : ℝ)) := by
    rw [hsplit]
    have hsum_expand :
        (∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)) =
          ((T \ S).card : ℝ) * (∑ i ∈ S, (w i).val r) -
          (S.card : ℝ) * (∑ j ∈ T \ S, (w j).val r) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hsum_expand, hcard_sdiff]
    field_simp [ne_of_gt hSpos, ne_of_gt hTpos]
    ring
  rw [hrewrite, abs_div, abs_of_pos (mul_pos hSpos hTpos)]
  have hnum : |∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)| ≤
      ((T \ S).card : ℝ) * (S.card : ℝ) * D := by
    calc
      |∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)|
          ≤ ∑ j ∈ T \ S, |∑ i ∈ S, ((w i).val r - (w j).val r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ T \ S, ∑ i ∈ S, |(w i).val r - (w j).val r| :=
            Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ T \ S, ∑ _i ∈ S, D := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
            rw [← Real.dist_eq]
            exact (dist_le_pi_dist (w i).val (w j).val r).trans (hw i j)
      _ = ((T \ S).card : ℝ) * (S.card : ℝ) * D := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hfrac : ((T \ S).card : ℝ) / (T.card : ℝ) ≤ (3 / 4 : ℝ) := by
    rw [hcard_sdiff, div_le_iff₀ hTpos]
    have hT_r : (T.card : ℝ) ≤ 4 := by exact_mod_cast hTle4
    have hS_r : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSge1
    linarith
  calc
    |∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)| / ((S.card : ℝ) * (T.card : ℝ))
        ≤ (((T \ S).card : ℝ) * (S.card : ℝ) * D) / ((S.card : ℝ) * (T.card : ℝ)) :=
          div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hSpos hTpos))
    _ = (((T \ S).card : ℝ) / (T.card : ℝ)) * D := by field_simp [ne_of_gt hSpos, ne_of_gt hTpos]
    _ ≤ (3 / 4 : ℝ) * D := mul_le_mul_of_nonneg_right hfrac hD

private theorem sd3Aff_support_nested :
    ∀ u ∈ sd3Aff.support,
      ∃ S : Fin 4 → Finset (Fin 4),
        (∀ a, (S a).Nonempty) ∧
        (∀ a b : Fin 4, a ≤ b → S b ⊆ S a) ∧
        ∀ (a : Fin 4) (r : Fin 4),
          (u a).val r = (∑ i ∈ S a, (baryVertex 3 i).val r) / ((S a).card : ℝ) := by
  have hsingle_eq : ∀ {α : Type} {x y : α} {q : ℚ},
      y ∈ (Finsupp.single x q).support → y = x := fun hy => by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hy (Finsupp.single_eq_of_ne hne)
  have hcone_supp : ∀ {k m : ℕ} (p : BarySimplex m) (c : AffChain k m)
      (u : Fin (k + 2) → BarySimplex m),
      u ∈ (affCone p c).support → ∃ w ∈ c.support, u = Fin.cons p w := by
    intro k m p c u hu
    obtain ⟨w, hw, hwu⟩ := mem_support_linearCombination _ c u hu
    exact ⟨w, hw, hsingle_eq hwu⟩
  have hpush_supp : ∀ {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m) (c : AffChain k l)
      (u : Fin (k + 1) → BarySimplex m),
      u ∈ (pushAff v c).support → ∃ w ∈ c.support, u = fun j => affMap v (w j) := by
    intro k l m v c u hu
    obtain ⟨w, hw, hwu⟩ := mem_support_linearCombination _ c u hu
    exact ⟨w, hw, hsingle_eq hwu⟩
  have hbd_supp : ∀ {k m : ℕ} (v : Fin (k + 2) → BarySimplex m)
      (u : Fin (k + 1) → BarySimplex m),
      u ∈ (affBoundary k m (Finsupp.single v 1)).support → ∃ i : Fin (k + 2), u = v ∘ i.succAbove := by
    intro k m v u hu
    rw [affBoundary, Finsupp.linearCombination_single, one_smul] at hu
    by_contra h
    push Not at h
    have h0 : (∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)) u = 0 := by
      rw [Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro i _
      exact Finsupp.single_eq_of_ne (h i)
    exact Finsupp.mem_support_iff.mp hu h0
  have hpush_avg : ∀ {k l m : ℕ} (f : Fin (l + 1) → Fin (m + 1)) (hf : Function.Injective f)
      (u : Fin (k + 1) → BarySimplex l) (S : Fin (k + 1) → Finset (Fin (l + 1)))
      (havg : ∀ a r, (u a).val r = (∑ i ∈ S a, (baryVertex l i).val r) / ((S a).card : ℝ))
      (a : Fin (k + 1)) (r : Fin (m + 1)),
      (affMap (baryVertex m ∘ f) (u a)).val r =
        (∑ i ∈ (S a).image f, (baryVertex m i).val r) / (((S a).image f).card : ℝ) := by
    intro k l m f hf u S havg a r
    rw [Finset.card_image_of_injective _ hf, Finset.sum_image (fun _ _ _ _ h => hf h)]
    change (∑ j : Fin (l + 1), (u a).val j * (baryVertex m (f j)).val r) = _
    simp_rw [havg, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    calc
      (∑ j : Fin (l + 1), (∑ i ∈ S a, (baryVertex l i).val j) * (baryVertex m (f j)).val r)
          = ∑ j : Fin (l + 1), ∑ i ∈ S a, (baryVertex l i).val j * (baryVertex m (f j)).val r := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      _ = ∑ i ∈ S a, ∑ j : Fin (l + 1), (baryVertex l i).val j * (baryVertex m (f j)).val r :=
            Finset.sum_comm
      _ = ∑ i ∈ S a, (baryVertex m (f i)).val r := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp [baryVertex]
            · intro j _ hji; simp [baryVertex, Pi.single_eq_of_ne hji]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hsd1 : ∀ u ∈ sd1Aff.support,
      ∃ S : Fin 2 → Finset (Fin 2),
        (∀ a, (S a).Nonempty) ∧ (∀ a b : Fin 2, a ≤ b → S b ⊆ S a) ∧
        ∀ a r, (u a).val r = (∑ i ∈ S a, (baryVertex 1 i).val r) / ((S a).card : ℝ) := by
    intro u hu
    have hmem : u = ![barycenter 1, baryVertex 1 1] ∨ u = ![barycenter 1, baryVertex 1 0] := by
      have := Finsupp.support_sub hu
      rcases Finset.mem_union.mp this with h1 | h2
      · exact Or.inl (hsingle_eq h1)
      · exact Or.inr (hsingle_eq h2)
    rcases hmem with rfl | rfl
    · refine ⟨![Finset.univ, {1}], fun a => by fin_cases a <;> simp, fun a b => ?_, fun a r => ?_⟩
      · fin_cases a <;> fin_cases b <;> intro hab <;> simp at hab ⊢
      · fin_cases a
        · simp [barycenter, baryVertex]; fin_cases r <;> norm_num
        · fin_cases r <;> simp [baryVertex]
    · refine ⟨![Finset.univ, {0}], fun a => by fin_cases a <;> simp, fun a b => ?_, fun a r => ?_⟩
      · fin_cases a <;> fin_cases b <;> intro hab <;> simp at hab ⊢
      · fin_cases a
        · simp [barycenter, baryVertex]; fin_cases r <;> norm_num
        · fin_cases r <;> simp [baryVertex]
  have hsd2 : ∀ u ∈ sd2Aff.support,
      ∃ S : Fin 3 → Finset (Fin 3),
        (∀ a, (S a).Nonempty) ∧ (∀ a b : Fin 3, a ≤ b → S b ⊆ S a) ∧
        ∀ a r, (u a).val r = (∑ i ∈ S a, (baryVertex 2 i).val r) / ((S a).card : ℝ) := by
    intro u hu
    obtain ⟨w₁, hw₁, rfl⟩ := hcone_supp _ _ u hu
    obtain ⟨v₁, hv₁, hw₁'⟩ := mem_support_linearCombination _ _ w₁ hw₁
    obtain ⟨i₁, rfl⟩ := hbd_supp (baryVertex 2) v₁ hv₁
    obtain ⟨u₁, hu₁, rfl⟩ := hpush_supp _ _ w₁ hw₁'
    obtain ⟨S₁, hne₁, hmono₁, havg₁⟩ := hsd1 u₁ hu₁
    refine ⟨Fin.cons Finset.univ (fun a => (S₁ a).image i₁.succAbove), ?_, ?_, ?_⟩
    · intro a; refine Fin.cases (by simp) (fun j => (hne₁ j).image _) a
    · intro a b hab
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · simp only [Fin.cons_zero]; exact Finset.subset_univ _
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · exfalso; change a'.succ.val ≤ (0 : Fin 3).val at hab; simp at hab
        · simp only [Fin.cons_succ]
          exact Finset.image_subset_image (hmono₁ a' b' (Fin.succ_le_succ_iff.mp hab))
    · intro a r
      refine Fin.cases ?_ (fun j => ?_) a
      · simp only [Fin.cons_zero, barycenter, Finset.card_univ, Fintype.card_fin]
        congr 1
        · rw [Finset.sum_eq_single r]
          · simp [baryVertex]
          · intro j _ hj; simp [baryVertex, Pi.single_eq_of_ne (Ne.symm hj)]
          · intro hr; exact (hr (Finset.mem_univ r)).elim
        · norm_num
      · simpa only [Fin.cons_succ] using hpush_avg i₁.succAbove (Fin.succAbove_right_injective) u₁ S₁ havg₁ j r
  intro u hu
  obtain ⟨w₂, hw₂, rfl⟩ := hcone_supp _ _ u hu
  obtain ⟨v₂, hv₂, hw₂'⟩ := mem_support_linearCombination _ _ w₂ hw₂
  obtain ⟨i₂, rfl⟩ := hbd_supp (baryVertex 3) v₂ hv₂
  obtain ⟨u₂, hu₂, rfl⟩ := hpush_supp _ _ w₂ hw₂'
  obtain ⟨S₂, hne₂, hmono₂, havg₂⟩ := hsd2 u₂ hu₂
  refine ⟨Fin.cons Finset.univ (fun a => (S₂ a).image i₂.succAbove), ?_, ?_, ?_⟩
  · intro a; refine Fin.cases (by simp) (fun j => (hne₂ j).image _) a
  · intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · simp only [Fin.cons_zero]; exact Finset.subset_univ _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exfalso; change a'.succ.val ≤ (0 : Fin 4).val at hab; simp at hab
      · simp only [Fin.cons_succ]
        exact Finset.image_subset_image (hmono₂ a' b' (Fin.succ_le_succ_iff.mp hab))
  · intro a r
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Fin.cons_zero, barycenter, Finset.card_univ, Fintype.card_fin]
      congr 1
      · rw [Finset.sum_eq_single r]
        · simp [baryVertex]
        · intro j _ hj; simp [baryVertex, Pi.single_eq_of_ne (Ne.symm hj)]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      · norm_num
    · simpa only [Fin.cons_succ] using hpush_avg i₂.succAbove (Fin.succAbove_right_injective) u₂ S₂ havg₂ j r

private theorem sd3_contracts {E : Type*} [TopologicalSpace E]
    (s₀ : Simplex 3 E) (m : ℕ) (τ : Simplex 3 E)
    (hτ : τ ∈ (sd3Chain^[m] (Finsupp.single s₀ 1)).support) :
    ∃ w : Fin 4 → BarySimplex 3,
      τ = s₀.comp (affMap w) ∧ ∀ a b : Fin 4, dist (w a) (w b) ≤ (3 / 4 : ℝ) ^ m := by
  induction m generalizing τ with
  | zero =>
    have hτ' : τ = s₀ := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hτ (Finsupp.single_eq_of_ne hne)
    subst hτ'
    refine ⟨baryVertex 3, ?_, fun a b => ?_⟩
    · rw [affMap_id]; rfl
    · rw [pow_zero]
      change dist (baryVertex 3 a).val (baryVertex 3 b).val ≤ 1
      rw [dist_pi_le_iff zero_le_one]
      intro r
      rw [Real.dist_eq]
      have ha := (baryVertex 3 a).2.1 r
      have hb := (baryVertex 3 b).2.1 r
      have ha1 : (baryVertex 3 a).val r ≤ 1 := by
        calc (baryVertex 3 a).val r ≤ ∑ j : Fin 4, (baryVertex 3 a).val j :=
              Finset.single_le_sum (fun j _ => (baryVertex 3 a).2.1 j) (Finset.mem_univ r)
          _ = 1 := (baryVertex 3 a).2.2
      have hb1 : (baryVertex 3 b).val r ≤ 1 := by
        calc (baryVertex 3 b).val r ≤ ∑ j : Fin 4, (baryVertex 3 b).val j :=
              Finset.single_le_sum (fun j _ => (baryVertex 3 b).2.1 j) (Finset.mem_univ r)
          _ = 1 := (baryVertex 3 b).2.2
      rw [abs_le]; constructor <;> linarith
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at hτ
    obtain ⟨σ, hσ, hστ⟩ := mem_support_linearCombination _ _ τ hτ
    obtain ⟨u, hu, rfl⟩ := mem_support_pushChain_toChain σ sd3Aff τ hστ
    obtain ⟨w, rfl, hw⟩ := ih σ hσ
    obtain ⟨S, hne, hmono, havg⟩ := sd3Aff_support_nested u hu
    let w' : Fin 4 → BarySimplex 3 := fun a => affMap w (u a)
    refine ⟨w', ?_, ?_⟩
    · change (s₀.comp (affMap w)).comp (affMap u) = s₀.comp (affMap w')
      rw [ContinuousMap.comp_assoc, affMap_comp]
    · have hw'_avg : ∀ a r, (w' a).val r = (∑ i ∈ S a, (w i).val r) / ((S a).card : ℝ) := by
        intro a r
        change (∑ j : Fin 4, (u a).val j * (w j).val r) = _
        simp_rw [havg a, div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1
        calc
          (∑ j : Fin 4, (∑ i ∈ S a, (baryVertex 3 i).val j) * (w j).val r)
              = ∑ j : Fin 4, ∑ i ∈ S a, (baryVertex 3 i).val j * (w j).val r := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
          _ = ∑ i ∈ S a, ∑ j : Fin 4, (baryVertex 3 i).val j * (w j).val r := Finset.sum_comm
          _ = ∑ i ∈ S a, (w i).val r := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_eq_single i]
                · simp [baryVertex]
                · intro j _ hji; simp [baryVertex, Pi.single_eq_of_ne hji]
                · intro hi; exact (hi (Finset.mem_univ i)).elim
      intro a b
      rw [pow_succ']
      rcases le_total a b with hab | hba
      · rw [dist_comm]
        exact dist_nested_avg_le (by positivity) hw (S b) (S a) (hne b) (hmono a b hab)
          (w' b) (w' a) (hw'_avg b) (hw'_avg a)
      · exact dist_nested_avg_le (by positivity) hw (S a) (S b) (hne a) (hmono b a hba)
          (w' a) (w' b) (hw'_avg a) (hw'_avg b)

end BarycentricSubdivision

/-! ## Section 3. Obligation 1 — The Bloch Octahedron 2-Cycle Is Not a Boundary -/

section Obligation1

/-- Bloch sphere embedding `S² → HSpace 1`. -/
private noncomputable def bloch (v : Fin 3 → ℝ) : HSpace 1 := fun ij =>
  if ij.1 = 0 then
    if ij.2 = 0 then (((1 + v 2) / 2 : ℝ) : ℂ)
    else ((v 0 / 2 : ℝ) : ℂ) + ((v 1 / 2 : ℝ) : ℂ) * Complex.I
  else
    if ij.2 = 0 then ((v 0 / 2 : ℝ) : ℂ) - ((v 1 / 2 : ℝ) : ℂ) * Complex.I
    else (((1 - v 2) / 2 : ℝ) : ℂ)

private theorem bloch_continuous : Continuous bloch := by
  rw [continuous_pi_iff]
  intro ij
  fin_cases ij
  · dsimp [bloch]
    exact Complex.continuous_ofReal.comp ((continuous_const.add (continuous_apply 2)).div_const 2)
  · dsimp [bloch]
    exact (Complex.continuous_ofReal.comp ((continuous_apply 0).div_const 2)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply 1).div_const 2)).mul continuous_const)
  · dsimp [bloch]
    exact (Complex.continuous_ofReal.comp ((continuous_apply 0).div_const 2)).sub
      ((Complex.continuous_ofReal.comp ((continuous_apply 1).div_const 2)).mul continuous_const)
  · dsimp [bloch]
    exact Complex.continuous_ofReal.comp ((continuous_const.sub (continuous_apply 2)).div_const 2)

private theorem bloch_mem_D {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    bloch v ∈ D := by
  by_cases h2 : v 2 = -1
  · have h01 : v 0 = 0 ∧ v 1 = 0 := by
      have : v 0 ^ 2 + v 1 ^ 2 = 0 := by nlinarith
      exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]),
             sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])⟩
    refine ⟨![0, 1], fun h => by simpa using congrFun h 1, ?_⟩
    funext ij; fin_cases ij <;> simp [projPt, bloch, Fin.sum_univ_two, h2, h01.1, h01.2]
  · have hpos : 0 < 1 + v 2 := by
      have : v 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hge : -1 ≤ v 2 := by nlinarith
      exact lt_of_le_of_ne (by linarith) (fun h => h2 (by linarith))
    let z : Fin 2 → ℂ := ![(1 + v 2 : ℝ), ⟨v 0, -v 1⟩]
    have hz_ne : z ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp only [z, Matrix.cons_val_zero, Pi.zero_apply, Complex.ofReal_eq_zero] at this
      linarith
    refine ⟨z, hz_ne, ?_⟩
    have hden : (∑ j : Fin 2, z j * star (z j)) = ((2 * (1 + v 2) : ℝ) : ℂ) := by
      change ns z = _
      rw [ns_eq_ofReal_nsR]
      congr 1
      simp only [nsR, z, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_ofReal,
        Complex.normSq_mk]
      nlinarith
    have hne : (1 + v 2 : ℝ) ≠ 0 := ne_of_gt hpos
    have hneC : ((1 + v 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    have hden' : (∑ j : Fin (1 + 1), z j * star (z j)) = (2 : ℂ) * ((1 + v 2 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_mul] using hden
    funext ij
    unfold projPt
    rw [hden']
    fin_cases ij
    · change ((1 + v 2 : ℝ) : ℂ) * star ((1 + v 2 : ℝ) : ℂ) / (2 * ((1 + v 2 : ℝ) : ℂ)) =
        (((1 + v 2) / 2 : ℝ) : ℂ)
      rw [Complex.star_def, Complex.conj_ofReal]
      have : ((1 + v 2 : ℝ) : ℂ) * ((1 + v 2 : ℝ) : ℂ) / (2 * ((1 + v 2 : ℝ) : ℂ)) =
          ((1 + v 2 : ℝ) : ℂ) / 2 := by
        field_simp [hneC]
      rw [this]
      apply Complex.ext <;> simp
    · change ((1 + v 2 : ℝ) : ℂ) * star ({ re := v 0, im := -v 1 } : ℂ) /
          (2 * ((1 + v 2 : ℝ) : ℂ)) =
        ((v 0 / 2 : ℝ) : ℂ) + ((v 1 / 2 : ℝ) : ℂ) * Complex.I
      have : ((1 + v 2 : ℝ) : ℂ) * star ({ re := v 0, im := -v 1 } : ℂ) /
          (2 * ((1 + v 2 : ℝ) : ℂ)) =
          star ({ re := v 0, im := -v 1 } : ℂ) / 2 := by
        field_simp [hneC]
      rw [this]
      apply Complex.ext <;> simp
    · change ({ re := v 0, im := -v 1 } : ℂ) * star ((1 + v 2 : ℝ) : ℂ) /
          (2 * ((1 + v 2 : ℝ) : ℂ)) =
        ((v 0 / 2 : ℝ) : ℂ) - ((v 1 / 2 : ℝ) : ℂ) * Complex.I
      rw [Complex.star_def, Complex.conj_ofReal]
      have : ({ re := v 0, im := -v 1 } : ℂ) * ((1 + v 2 : ℝ) : ℂ) /
          (2 * ((1 + v 2 : ℝ) : ℂ)) =
          ({ re := v 0, im := -v 1 } : ℂ) / 2 := by
        field_simp [hneC]
      rw [this]
      (apply Complex.ext <;> simp); ring
    · change ({ re := v 0, im := -v 1 } : ℂ) * star ({ re := v 0, im := -v 1 } : ℂ) /
          (2 * ((1 + v 2 : ℝ) : ℂ)) =
        (((1 - v 2) / 2 : ℝ) : ℂ)
      have hmul : ({ re := v 0, im := -v 1 } : ℂ) * star ({ re := v 0, im := -v 1 } : ℂ) =
          (((1 - v 2) * (1 + v 2) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_mk]
        congr 1
        nlinarith
      rw [hmul, Complex.ofReal_mul]
      have : ((1 - v 2 : ℝ) : ℂ) * ((1 + v 2 : ℝ) : ℂ) / (2 * ((1 + v 2 : ℝ) : ℂ)) =
          ((1 - v 2 : ℝ) : ℂ) / 2 := by
        field_simp [hneC]
      rw [this]
      apply Complex.ext <;> simp

private theorem bargmannT_bloch_re (v₀ v₁ v₂ : Fin 3 → ℝ) :
    (bargmannT (bloch v₀) (bloch v₁) (bloch v₂)).re =
      (1 + (v₀ 0 * v₁ 0 + v₀ 1 * v₁ 1 + v₀ 2 * v₁ 2) +
           (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1 + v₁ 2 * v₂ 2) +
           (v₂ 0 * v₀ 0 + v₂ 1 * v₀ 1 + v₂ 2 * v₀ 2)) / 4 := by
  unfold bargmannT bloch
  simp only [Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem bargmannT_bloch_im (v₀ v₁ v₂ : Fin 3 → ℝ) :
    (bargmannT (bloch v₀) (bloch v₁) (bloch v₂)).im =
      -(v₀ 0 * (v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1) -
        v₀ 1 * (v₁ 0 * v₂ 2 - v₁ 2 * v₂ 0) +
        v₀ 2 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)) / 4 := by
  unfold bargmannT bloch
  simp only [Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private def sgnR (b : Bool) : ℝ := if b then 1 else -1
private def sgnQ (b : Bool) : ℚ := if b then 1 else -1

/-- Closed octant `(s₀, s₁, s₂)` on the Bloch sphere inside `D`. -/
private def octantSet (s₀ s₁ s₂ : Bool) : Set (HSpace 1) :=
  {P | ∃ v : Fin 3 → ℝ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧
    0 ≤ sgnR s₀ * v 0 ∧ 0 ≤ sgnR s₁ * v 1 ∧ 0 ≤ sgnR s₂ * v 2 ∧ P = bloch v}

private theorem octantSet_re_pos {s₀ s₁ s₂ : Bool} {P₀ P₁ P₂ : HSpace 1}
    (h₀ : P₀ ∈ octantSet s₀ s₁ s₂) (h₁ : P₁ ∈ octantSet s₀ s₁ s₂)
    (h₂ : P₂ ∈ octantSet s₀ s₁ s₂) :
    0 < (bargmannT P₀ P₁ P₂).re := by
  rcases h₀ with ⟨v₀, _, ha₀, hb₀, hc₀, rfl⟩
  rcases h₁ with ⟨v₁, _, ha₁, hb₁, hc₁, rfl⟩
  rcases h₂ with ⟨v₂, _, ha₂, hb₂, hc₂, rfl⟩
  rw [bargmannT_bloch_re]
  have hsq : ∀ b : Bool, sgnR b * sgnR b = 1 := fun b => by cases b <;> norm_num [sgnR]
  have hdot : ∀ u w : Fin 3 → ℝ,
      0 ≤ sgnR s₀ * u 0 → 0 ≤ sgnR s₁ * u 1 → 0 ≤ sgnR s₂ * u 2 →
      0 ≤ sgnR s₀ * w 0 → 0 ≤ sgnR s₁ * w 1 → 0 ≤ sgnR s₂ * w 2 →
      0 ≤ u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
    intro u w hu0 hu1 hu2 hw0 hw1 hw2
    have h0 : 0 ≤ u 0 * w 0 := by
      have := mul_nonneg hu0 hw0
      nlinarith [hsq s₀]
    have h1 : 0 ≤ u 1 * w 1 := by
      have := mul_nonneg hu1 hw1
      nlinarith [hsq s₁]
    have h2 : 0 ≤ u 2 * w 2 := by
      have := mul_nonneg hu2 hw2
      nlinarith [hsq s₂]
    linarith
  linarith [hdot v₀ v₁ ha₀ hb₀ hc₀ ha₁ hb₁ hc₁,
            hdot v₁ v₂ ha₁ hb₁ hc₁ ha₂ hb₂ hc₂,
            hdot v₂ v₀ ha₂ hb₂ hc₂ ha₀ hb₀ hc₀]

private theorem octantSet_subset_D {s₀ s₁ s₂ : Bool} : octantSet s₀ s₁ s₂ ⊆ D := by
  rintro P ⟨v, hv, _, _, _, rfl⟩
  exact bloch_mem_D hv

private noncomputable def octVec (s₀ s₁ s₂ : Bool) (t : BarySimplex 2) : Fin 3 → ℝ :=
  let r := Real.sqrt (t.val 0 ^ 2 + t.val 1 ^ 2 + t.val 2 ^ 2)
  ![sgnR s₀ * t.val 0 / r, sgnR s₁ * t.val 1 / r, sgnR s₂ * t.val 2 / r]

private theorem barySimplex2_sq_pos (t : BarySimplex 2) :
    0 < t.val 0 ^ 2 + t.val 1 ^ 2 + t.val 2 ^ 2 := by
  have hsum : t.val 0 + t.val 1 + t.val 2 = 1 := by
    simpa [Fin.sum_univ_three] using t.2.2
  have hpos : t.val 0 ≠ 0 ∨ t.val 1 ≠ 0 ∨ t.val 2 ≠ 0 := by
    by_contra h; push Not at h; linarith
  rcases hpos with h0 | h1 | h2
  · linarith [sq_pos_of_ne_zero h0, sq_nonneg (t.val 1), sq_nonneg (t.val 2)]
  · linarith [sq_nonneg (t.val 0), sq_pos_of_ne_zero h1, sq_nonneg (t.val 2)]
  · linarith [sq_nonneg (t.val 0), sq_nonneg (t.val 1), sq_pos_of_ne_zero h2]

private noncomputable def octSimplex (s₀ s₁ s₂ : Bool) : Simplex 2 (HSpace 1) :=
  ⟨fun t => bloch (octVec s₀ s₁ s₂ t), by
    refine bloch_continuous.comp ?_
    rw [continuous_pi_iff]
    intro i
    have hsq0 : Continuous (fun t : BarySimplex 2 => t.val 0 ^ 2) :=
      Continuous.pow ((continuous_apply (0 : Fin 3)).comp continuous_subtype_val) 2
    have hsq1 : Continuous (fun t : BarySimplex 2 => t.val 1 ^ 2) :=
      Continuous.pow ((continuous_apply (1 : Fin 3)).comp continuous_subtype_val) 2
    have hsq2 : Continuous (fun t : BarySimplex 2 => t.val 2 ^ 2) :=
      Continuous.pow ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val) 2
    have hrad : Continuous (fun t : BarySimplex 2 =>
        Real.sqrt (t.val 0 ^ 2 + t.val 1 ^ 2 + t.val 2 ^ 2)) :=
      Real.continuous_sqrt.comp ((hsq0.add hsq1).add hsq2)
    have hne : ∀ t : BarySimplex 2,
        Real.sqrt (t.val 0 ^ 2 + t.val 1 ^ 2 + t.val 2 ^ 2) ≠ 0 :=
      fun t => ne_of_gt (Real.sqrt_pos.mpr (barySimplex2_sq_pos t))
    fin_cases i
    · exact (continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)).div hrad hne
    · exact (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)).div hrad hne
    · exact (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val)).div hrad hne⟩

private theorem octSimplex_mem_octant (s₀ s₁ s₂ : Bool) (t : BarySimplex 2) :
    octSimplex s₀ s₁ s₂ t ∈ octantSet s₀ s₁ s₂ := by
  refine ⟨octVec s₀ s₁ s₂ t, ?_, ?_, ?_, ?_, rfl⟩
  · have hpos := barySimplex2_sq_pos t
    have hsq : Real.sqrt (t.val 0 ^ 2 + t.val 1 ^ 2 + t.val 2 ^ 2) ^ 2 =
        t.val 0 ^ 2 + t.val 1 ^ 2 + t.val 2 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    have hs : ∀ b : Bool, sgnR b ^ 2 = 1 := fun b => by cases b <;> norm_num [sgnR]
    dsimp [octVec]
    simp only [div_pow, mul_pow, hs, one_mul, hsq]
    field_simp [ne_of_gt hpos]
  · have hs : sgnR s₀ * sgnR s₀ = 1 := by cases s₀ <;> norm_num [sgnR]
    dsimp [octVec]
    rw [← mul_div_assoc, ← mul_assoc, hs, one_mul]
    exact div_nonneg (t.2.1 0) (Real.sqrt_nonneg _)
  · have hs : sgnR s₁ * sgnR s₁ = 1 := by cases s₁ <;> norm_num [sgnR]
    dsimp [octVec]
    rw [← mul_div_assoc, ← mul_assoc, hs, one_mul]
    exact div_nonneg (t.2.1 1) (Real.sqrt_nonneg _)
  · have hs : sgnR s₂ * sgnR s₂ = 1 := by cases s₂ <;> norm_num [sgnR]
    dsimp [octVec]
    rw [← mul_div_assoc, ← mul_assoc, hs, one_mul]
    exact div_nonneg (t.2.1 2) (Real.sqrt_nonneg _)

/-- The explicit 8-octant fundamental 2-cycle of `ℙ¹(ℂ)` in `HSpace 1`. -/
private noncomputable def z_oct : Chain 2 (HSpace 1) :=
  ∑ s₀ : Bool, ∑ s₁ : Bool, ∑ s₂ : Bool,
    Finsupp.single (octSimplex s₀ s₁ s₂) (sgnQ s₀ * sgnQ s₁ * sgnQ s₂)

theorem z_oct_chainIn : ChainIn D z_oct := by
  intro s hs t
  have hmem : ∃ s₀ s₁ s₂ : Bool, s = octSimplex s₀ s₁ s₂ := by
    by_contra h
    push Not at h
    apply hs
    simp only [z_oct, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun s₀ _ => Finset.sum_eq_zero fun s₁ _ =>
      Finset.sum_eq_zero fun s₂ _ => Finsupp.single_eq_of_ne (h s₀ s₁ s₂)
  obtain ⟨s₀, s₁, s₂, rfl⟩ := hmem
  exact octantSet_subset_D (octSimplex_mem_octant s₀ s₁ s₂ t)

theorem z_oct_isCycle : IsCycle z_oct := by
  change boundary 1 z_oct = 0
  have hface0 : ∀ s₀ s₀' s₁ s₂ : Bool,
      simplexFace (octSimplex s₀ s₁ s₂) 0 = simplexFace (octSimplex s₀' s₁ s₂) 0 := by
    intro s₀ s₀' s₁ s₂
    ext t ij
    let u : BarySimplex 2 := _root_.stdSimplex.map (Fin.succAbove (0 : Fin 3)) t
    have ht0 : u.val 0 = 0 := by
      simp only [u, _root_.stdSimplex.map, FunOnFinite.linearMap_apply_apply]
      apply Finset.sum_eq_zero
      intro a ha
      have := (Finset.mem_filter.mp ha).2
      exact absurd this (Fin.succAbove_ne 0 a)
    change bloch (octVec s₀ s₁ s₂ u) ij = bloch (octVec s₀' s₁ s₂ u) ij
    congr 1; funext r
    fin_cases r
    · change sgnR s₀ * u.val 0 / _ = sgnR s₀' * u.val 0 / _
      rw [ht0, mul_zero, mul_zero]
    · rfl
    · rfl
  have hface1 : ∀ s₀ s₁ s₁' s₂ : Bool,
      simplexFace (octSimplex s₀ s₁ s₂) 1 = simplexFace (octSimplex s₀ s₁' s₂) 1 := by
    intro s₀ s₁ s₁' s₂
    ext t ij
    let u : BarySimplex 2 := _root_.stdSimplex.map (Fin.succAbove (1 : Fin 3)) t
    have ht1 : u.val 1 = 0 := by
      simp only [u, _root_.stdSimplex.map, FunOnFinite.linearMap_apply_apply]
      apply Finset.sum_eq_zero
      intro a ha
      have := (Finset.mem_filter.mp ha).2
      exact absurd this (Fin.succAbove_ne 1 a)
    change bloch (octVec s₀ s₁ s₂ u) ij = bloch (octVec s₀ s₁' s₂ u) ij
    congr 1; funext r
    fin_cases r
    · rfl
    · change sgnR s₁ * u.val 1 / _ = sgnR s₁' * u.val 1 / _
      rw [ht1, mul_zero, mul_zero]
    · rfl
  have hface2 : ∀ s₀ s₁ s₂ s₂' : Bool,
      simplexFace (octSimplex s₀ s₁ s₂) 2 = simplexFace (octSimplex s₀ s₁ s₂') 2 := by
    intro s₀ s₁ s₂ s₂'
    ext t ij
    let u : BarySimplex 2 := _root_.stdSimplex.map (Fin.succAbove (2 : Fin 3)) t
    have ht2 : u.val 2 = 0 := by
      simp only [u, _root_.stdSimplex.map, FunOnFinite.linearMap_apply_apply]
      apply Finset.sum_eq_zero
      intro a ha
      have := (Finset.mem_filter.mp ha).2
      exact absurd this (Fin.succAbove_ne 2 a)
    change bloch (octVec s₀ s₁ s₂ u) ij = bloch (octVec s₀ s₁ s₂' u) ij
    congr 1; funext r
    fin_cases r
    · rfl
    · rfl
    · change sgnR s₂ * u.val 2 / _ = sgnR s₂' * u.val 2 / _
      rw [ht2, mul_zero, mul_zero]
  have hbd1 : ∀ (s : Simplex 2 (HSpace 1)) (q : ℚ),
      boundary 1 (Finsupp.single s q) =
        Finsupp.single (simplexFace s 0) q - Finsupp.single (simplexFace s 1) q +
          Finsupp.single (simplexFace s 2) q := by
    intro s q
    rw [boundary, Finsupp.linearCombination_single]
    change q • (∑ i : Fin 3, Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) = _
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, smul_add, Finsupp.smul_single, smul_eq_mul]
    norm_num
    abel
  simp only [z_oct, Fintype.sum_bool, map_add, hbd1, sgnQ, ↓reduceIte, Bool.false_eq_true]
  norm_num
  simp_rw [hface0 false true, hface1 _ false true, hface2 _ _ false true]
  abel

private theorem omegaChain_z_oct : omegaChain z_oct = -(2 * Real.pi) := by
  simp only [z_oct, map_sum, omegaChain_single]
  have hterm : ∀ s₀ s₁ s₂ : Bool,
      (sgnQ s₀ * sgnQ s₁ * sgnQ s₂ : ℚ) *
        bargmannPhase (octSimplex s₀ s₁ s₂ (baryVertex 2 0))
                      (octSimplex s₀ s₁ s₂ (baryVertex 2 1))
                      (octSimplex s₀ s₁ s₂ (baryVertex 2 2)) = -(Real.pi / 4) := by
    intro s₀ s₁ s₂
    have hv0 : octVec s₀ s₁ s₂ (baryVertex 2 0) = ![sgnR s₀, 0, 0] := by
      funext r; fin_cases r <;> simp [octVec, baryVertex]
    have hv1 : octVec s₀ s₁ s₂ (baryVertex 2 1) = ![0, sgnR s₁, 0] := by
      funext r; fin_cases r <;> simp [octVec, baryVertex]
    have hv2 : octVec s₀ s₁ s₂ (baryVertex 2 2) = ![0, 0, sgnR s₂] := by
      funext r; fin_cases r <;> simp [octVec, baryVertex]
    have hre : (bargmannT (octSimplex s₀ s₁ s₂ (baryVertex 2 0))
                          (octSimplex s₀ s₁ s₂ (baryVertex 2 1))
                          (octSimplex s₀ s₁ s₂ (baryVertex 2 2))).re = 1 / 4 := by
      change (bargmannT (bloch (octVec s₀ s₁ s₂ (baryVertex 2 0)))
                        (bloch (octVec s₀ s₁ s₂ (baryVertex 2 1)))
                        (bloch (octVec s₀ s₁ s₂ (baryVertex 2 2)))).re = 1 / 4
      rw [hv0, hv1, hv2, bargmannT_bloch_re]; simp
    have him : (bargmannT (octSimplex s₀ s₁ s₂ (baryVertex 2 0))
                          (octSimplex s₀ s₁ s₂ (baryVertex 2 1))
                          (octSimplex s₀ s₁ s₂ (baryVertex 2 2))).im =
        -(sgnR s₀ * sgnR s₁ * sgnR s₂) / 4 := by
      change (bargmannT (bloch (octVec s₀ s₁ s₂ (baryVertex 2 0)))
                        (bloch (octVec s₀ s₁ s₂ (baryVertex 2 1)))
                        (bloch (octVec s₀ s₁ s₂ (baryVertex 2 2)))).im = _
      rw [hv0, hv1, hv2, bargmannT_bloch_im]; simp; ring
    have harg_val : ∀ (a : ℝ), (a = 1 ∨ a = -1) →
        Complex.arg (⟨1 / 4, -a / 4⟩ : ℂ) = -a * (Real.pi / 4) := by
      intro a ha
      have hre_pos : (0 : ℝ) < (⟨1 / 4, -a / 4⟩ : ℂ).re := by norm_num
      have hnorm : ‖(⟨1 / 4, -a / 4⟩ : ℂ)‖ = Real.sqrt 2 / 4 := by
        have hnsq : Complex.normSq (⟨1 / 4, -a / 4⟩ : ℂ) = (Real.sqrt 2 / 4) ^ 2 := by
          rw [Complex.normSq_mk, div_pow, Real.sq_sqrt (by norm_num)]
          rcases ha with rfl | rfl <;> norm_num
        rw [Complex.norm_def, hnsq, Real.sqrt_sq (by positivity)]
      have hmem := (polar_form_of_re_pos hre_pos).2.2.1
      have hsin : Real.sin (Complex.arg (⟨1 / 4, -a / 4⟩ : ℂ)) = Real.sin (-a * (Real.pi / 4)) := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        rw [Complex.sin_arg, hnorm]
        dsimp only
        rcases ha with rfl | rfl
        · rw [show (-1 : ℝ) * (Real.pi / 4) = -(Real.pi / 4) by ring,
            Real.sin_neg, Real.sin_pi_div_four]
          field_simp [hne2]; linarith
        · rw [show -(-1 : ℝ) * (Real.pi / 4) = Real.pi / 4 by ring, Real.sin_pi_div_four]
          field_simp [hne2]; linarith
      exact Real.injOn_sin ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        ⟨by rcases ha with rfl | rfl <;> linarith [Real.pi_pos],
         by rcases ha with rfl | rfl <;> linarith [Real.pi_pos]⟩ hsin
    have hT_eq : bargmannT (octSimplex s₀ s₁ s₂ (baryVertex 2 0))
                           (octSimplex s₀ s₁ s₂ (baryVertex 2 1))
                           (octSimplex s₀ s₁ s₂ (baryVertex 2 2)) =
        ⟨1 / 4, -(sgnR s₀ * sgnR s₁ * sgnR s₂) / 4⟩ := Complex.ext hre him
    have hpm : sgnR s₀ * sgnR s₁ * sgnR s₂ = 1 ∨ sgnR s₀ * sgnR s₁ * sgnR s₂ = -1 := by
      cases s₀ <;> cases s₁ <;> cases s₂ <;> norm_num [sgnR]
    unfold bargmannPhase
    rw [hT_eq, harg_val _ hpm]
    cases s₀ <;> cases s₁ <;> cases s₂ <;> norm_num [sgnQ, sgnR]
  simp_rw [hterm]
  simp only [Fintype.sum_bool]
  ring

private theorem omegaChain_sd2_z_oct (m : ℕ) :
    omegaChain (sd2Chain^[m] z_oct) = -(2 * Real.pi) := by
  have hoct : ∀ k : ℕ, ∀ s ∈ (sd2Chain^[k] z_oct).support,
      ∃ s₀ s₁ s₂ : Bool, ∀ t : BarySimplex 2, s t ∈ octantSet s₀ s₁ s₂ := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hmem : ∃ s₀ s₁ s₂ : Bool, s = octSimplex s₀ s₁ s₂ := by
        by_contra h; push Not at h
        apply Finsupp.mem_support_iff.mp hs
        simp only [Function.iterate_zero, id_eq, z_oct, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun s₀ _ => Finset.sum_eq_zero fun s₁ _ =>
          Finset.sum_eq_zero fun s₂ _ => Finsupp.single_eq_of_ne (h s₀ s₁ s₂)
      obtain ⟨s₀, s₁, s₂, rfl⟩ := hmem
      exact ⟨s₀, s₁, s₂, octSimplex_mem_octant s₀ s₁ s₂⟩
    | succ k ih =>
      intro s hs
      rw [Function.iterate_succ_apply'] at hs
      obtain ⟨s', hs', v, rfl⟩ := sd2Chain_support_subset _ s hs
      obtain ⟨s₀, s₁, s₂, hmem⟩ := ih s' hs'
      exact ⟨s₀, s₁, s₂, fun t => hmem (affMap v t)⟩
  induction m with
  | zero => exact omegaChain_z_oct
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hcyc : boundary 1 (sd2Chain^[m] z_oct) = 0 := sd2Chain_isCycle_iter m z_oct_isCycle
    have hstep := H2Chain_boundary (sd2Chain^[m] z_oct)
    rw [hcyc, map_zero, sub_zero] at hstep
    have hvan : omegaChain (boundary 2 (H2Chain (sd2Chain^[m] z_oct))) = 0 := by
      have hsum : H2Chain (sd2Chain^[m] z_oct) =
          ∑ τ ∈ (H2Chain (sd2Chain^[m] z_oct)).support,
            Finsupp.single τ ((H2Chain (sd2Chain^[m] z_oct)) τ) :=
        (Finsupp.sum_single _).symm
      rw [hsum, map_sum, map_sum]
      apply Finset.sum_eq_zero
      intro τ hτ
      obtain ⟨s, hs, v, rfl⟩ := H2Chain_support_subset _ τ hτ
      obtain ⟨s₀, s₁, s₂, hmem⟩ := hoct m s hs
      have hτ_oct : ∀ i : Fin 4, (s.comp (affMap v)) (baryVertex 3 i) ∈ octantSet s₀ s₁ s₂ :=
        fun i => hmem (affMap v (baryVertex 3 i))
      have hq : Finsupp.single (s.comp (affMap v))
            ((H2Chain (sd2Chain^[m] z_oct)) (s.comp (affMap v))) =
          ((H2Chain (sd2Chain^[m] z_oct)) (s.comp (affMap v))) •
            Finsupp.single (s.comp (affMap v)) 1 := by
        simp [Finsupp.smul_single]
      rw [hq, map_smul, map_smul, omegaChain_boundary_single_eq_zero
        (fun i => octantSet_subset_D (hτ_oct i))
        (octantSet_re_pos (hτ_oct 1) (hτ_oct 2) (hτ_oct 3))
        (octantSet_re_pos (hτ_oct 0) (hτ_oct 2) (hτ_oct 3))
        (octantSet_re_pos (hτ_oct 0) (hτ_oct 1) (hτ_oct 3))
        (octantSet_re_pos (hτ_oct 0) (hτ_oct 1) (hτ_oct 2)), smul_zero]
    rw [hstep, map_sub, sub_eq_zero] at hvan
    exact hvan.trans ih

private theorem compactSpace_barySimplex3 : CompactSpace (BarySimplex 3) := by
  have hsub : (_root_.stdSimplex ℝ (Fin 4) : Set (Fin 4 → ℝ)) ⊆
      Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    calc x i ≤ ∑ j : Fin 4, x j :=
          Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
      _ = 1 := hx.2
  have hclosed : IsClosed (_root_.stdSimplex ℝ (Fin 4) : Set (Fin 4 → ℝ)) := by
    have h1 : IsClosed {x : Fin 4 → ℝ | ∀ i : Fin 4, 0 ≤ x i} := by
      have heq : {x : Fin 4 → ℝ | ∀ i : Fin 4, 0 ≤ x i} =
          ⋂ i : Fin 4, {x : Fin 4 → ℝ | 0 ≤ x i} := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin 4 → ℝ | ∑ i : Fin 4, x i = 1} :=
      isClosed_eq (continuous_finset_sum_real Finset.univ (fun i (x : Fin 4 → ℝ) => x i)
        fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hcomp : IsCompact (_root_.stdSimplex ℝ (Fin 4) : Set (Fin 4 → ℝ)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  exact isCompact_iff_compactSpace.mp hcomp

private theorem exists_iter_sd3_small (s₀ : Simplex 3 (HSpace 1)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ τ ∈ (sd3Chain^[m] (Finsupp.single s₀ 1)).support,
      ∀ a b : Fin 4, dist (τ (baryVertex 3 a)) (τ (baryVertex 3 b)) < (1 : ℝ) / 32 := by
  have : CompactSpace (BarySimplex 3) := compactSpace_barySimplex3
  have huc : UniformContinuous s₀ := CompactSpace.uniformContinuous_of_continuous s₀.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ((1 : ℝ) / 32) (by norm_num)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (3 / 4 : ℝ) < 1)
  refine ⟨M, fun m hm τ hτ a b => ?_⟩
  obtain ⟨w, rfl, hw⟩ := sd3_contracts s₀ m τ hτ
  have hpow : (3 / 4 : ℝ) ^ m ≤ (3 / 4 : ℝ) ^ M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hdist : dist (w a) (w b) < δ := lt_of_le_of_lt ((hw a b).trans hpow) hM
  simpa [ContinuousMap.comp_apply, affMap_baryVertex] using hδ hdist

private theorem sd3Chain_iter_zero {E : Type*} [TopologicalSpace E] (m : ℕ) :
    sd3Chain^[m] (0 : Chain 3 E) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

private theorem sd3Chain_iter_add {E : Type*} [TopologicalSpace E] (m : ℕ) (x y : Chain 3 E) :
    sd3Chain^[m] (x + y) = sd3Chain^[m] x + sd3Chain^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem sd3Chain_iter_smul {E : Type*} [TopologicalSpace E] (m : ℕ)
    (q : ℚ) (x : Chain 3 E) :
    sd3Chain^[m] (q • x) = q • sd3Chain^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

private theorem sd3Chain_iter_sum {E : Type*} [TopologicalSpace E] {ι : Type*}
    (m : ℕ) (s : Finset ι) (f : ι → Chain 3 E) :
    sd3Chain^[m] (∑ i ∈ s, f i) = ∑ i ∈ s, sd3Chain^[m] (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, sd3Chain_iter_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sd3Chain_iter_add, ih]

private theorem exists_iter_sd3_omega_eq_zero (b : Chain 3 (HSpace 1)) (hb : ChainIn D b) :
    ∃ M : ℕ, omegaChain (boundary 2 (sd3Chain^[M] b)) = 0 := by
  let f : Simplex 3 (HSpace 1) → ℕ := fun s₀ => Classical.choose (exists_iter_sd3_small s₀)
  let M : ℕ := b.support.sup f
  refine ⟨M, ?_⟩
  have hb_sum : b = ∑ s₀ ∈ b.support, (b s₀) • Finsupp.single s₀ (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single b]
    change ∑ s₀ ∈ b.support, Finsupp.single s₀ (b s₀) = _
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    simp [Finsupp.smul_single]
  rw [hb_sum, sd3Chain_iter_sum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro s₀ hs₀
  rw [sd3Chain_iter_smul, map_smul, map_smul]
  have hsingle_van : omegaChain (boundary 2 (sd3Chain^[M] (Finsupp.single s₀ 1))) = 0 := by
    set c : Chain 3 (HSpace 1) := sd3Chain^[M] (Finsupp.single s₀ 1)
    have hc_sum : c = ∑ τ ∈ c.support, (c τ) • Finsupp.single τ (1 : ℚ) := by
      conv_lhs => rw [← Finsupp.sum_single c]
      change ∑ τ ∈ c.support, Finsupp.single τ (c τ) = _
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp [Finsupp.smul_single]
    rw [hc_sum, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro τ hτ
    rw [map_smul, map_smul]
    obtain ⟨w, hτ_eq, _⟩ := sd3_contracts s₀ M τ hτ
    have hD : ∀ i : Fin 4, τ (baryVertex 3 i) ∈ D := fun i => by
      rw [hτ_eq]
      exact hb s₀ (Finsupp.mem_support_iff.mp hs₀) (affMap w (baryVertex 3 i))
    have hle : f s₀ ≤ M := Finset.le_sup (f := f) hs₀
    have hsmall : ∀ a b : Fin 4,
        dist (τ (baryVertex 3 a)) (τ (baryVertex 3 b)) < (1 : ℝ) / 32 :=
      Classical.choose_spec (exists_iter_sd3_small s₀) M hle τ hτ
    rw [omegaChain_boundary_single_eq_zero hD
      (bargmannT_re_pos_of_small (hD 1) (hD 2) (hD 3) (hsmall 2 1) (hsmall 3 1))
      (bargmannT_re_pos_of_small (hD 0) (hD 2) (hD 3) (hsmall 2 0) (hsmall 3 0))
      (bargmannT_re_pos_of_small (hD 0) (hD 1) (hD 3) (hsmall 1 0) (hsmall 3 0))
      (bargmannT_re_pos_of_small (hD 0) (hD 1) (hD 2) (hsmall 1 0) (hsmall 2 0)), smul_zero]
  rw [hsingle_van, smul_zero]

/-- **Obligation 1:** The 8-octant Bloch-sphere 2-cycle `z_oct` is not a boundary in `D`. -/
theorem fundamental_cycle_not_boundary :
    ∀ b : Chain 3 (HSpace 1), ChainIn D b → boundary 2 b ≠ z_oct := by
  intro b hb hbd
  obtain ⟨M, hM⟩ := exists_iter_sd3_omega_eq_zero b hb
  have h1 : omegaChain (sd2Chain^[M] z_oct) = 0 := by
    rw [← hbd, ← sd3Chain_boundary_iter, hM]
  rw [omegaChain_sd2_z_oct M] at h1
  linarith [Real.pi_pos]

private theorem sd2Chain_iter_zero {E : Type*} [TopologicalSpace E] (m : ℕ) :
    sd2Chain^[m] (0 : Chain 2 E) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

private theorem sd2Chain_iter_add {E : Type*} [TopologicalSpace E]
    (m : ℕ) (x y : Chain 2 E) :
    sd2Chain^[m] (x + y) = sd2Chain^[m] x + sd2Chain^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem sd2Chain_iter_smul {E : Type*} [TopologicalSpace E]
    (m : ℕ) (q : ℚ) (x : Chain 2 E) :
    sd2Chain^[m] (q • x) = q • sd2Chain^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

private theorem omegaChain_sd2_deg_oct_eq_zero
    (s₀ s₁ s₂ : Bool) (p : Fin 3 → Fin 3) (hp : ∀ i : Fin 3, p i ≠ 2) (M : ℕ) :
    omegaChain (sd2Chain^[M] (Finsupp.single
      ((octSimplex s₀ s₁ s₂).comp ⟨_root_.stdSimplex.map p,
        _root_.stdSimplex.continuous_map p⟩) 1)) = 0 := by
  let s_deg : Simplex 2 (HSpace 1) :=
    (octSimplex s₀ s₁ s₂).comp ⟨_root_.stdSimplex.map p, _root_.stdSimplex.continuous_map p⟩
  let eqOct : Set (HSpace 1) :=
    {P | ∃ v : Fin 3 → ℝ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧
      0 ≤ sgnR s₀ * v 0 ∧ 0 ≤ sgnR s₁ * v 1 ∧ 0 ≤ sgnR s₂ * v 2 ∧
      v 2 = 0 ∧ P = bloch v}
  have hs_deg_mem : ∀ t : BarySimplex 2, s_deg t ∈ eqOct := by
    intro t
    let u : BarySimplex 2 := _root_.stdSimplex.map p t
    have hu2 : u.val 2 = 0 := by
      simp only [u, _root_.stdSimplex.map, FunOnFinite.linearMap_apply_apply]
      apply Finset.sum_eq_zero
      intro a ha
      exact absurd (Finset.mem_filter.mp ha).2 (hp a)
    have hv2 : octVec s₀ s₁ s₂ u 2 = 0 := by
      change sgnR s₂ * u.val 2 / _ = 0
      rw [hu2, mul_zero, zero_div]
    have hpos := barySimplex2_sq_pos u
    have hsq : Real.sqrt (u.val 0 ^ 2 + u.val 1 ^ 2 + u.val 2 ^ 2) ^ 2 =
        u.val 0 ^ 2 + u.val 1 ^ 2 + u.val 2 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    have hs : ∀ b : Bool, sgnR b ^ 2 = 1 := fun b => by cases b <;> norm_num [sgnR]
    have hs0 : sgnR s₀ * sgnR s₀ = 1 := by cases s₀ <;> norm_num [sgnR]
    have hs1 : sgnR s₁ * sgnR s₁ = 1 := by cases s₁ <;> norm_num [sgnR]
    have hs2 : sgnR s₂ * sgnR s₂ = 1 := by cases s₂ <;> norm_num [sgnR]
    refine ⟨octVec s₀ s₁ s₂ u, ?_, ?_, ?_, ?_, hv2, rfl⟩
    · dsimp [octVec]; simp only [div_pow, mul_pow, hs, one_mul, hsq]; field_simp [ne_of_gt hpos]
    · dsimp [octVec]; rw [← mul_div_assoc, ← mul_assoc, hs0, one_mul]
      exact div_nonneg (u.2.1 0) (Real.sqrt_nonneg _)
    · dsimp [octVec]; rw [← mul_div_assoc, ← mul_assoc, hs1, one_mul]
      exact div_nonneg (u.2.1 1) (Real.sqrt_nonneg _)
    · dsimp [octVec]; rw [← mul_div_assoc, ← mul_assoc, hs2, one_mul]
      exact div_nonneg (u.2.1 2) (Real.sqrt_nonneg _)
  have hsupp : ∀ k : ℕ, ∀ σ ∈ (sd2Chain^[k] (Finsupp.single s_deg 1)).support,
      ∀ t : BarySimplex 2, σ t ∈ eqOct := by
    intro k
    induction k with
    | zero =>
      intro σ hσ t
      have hσ_eq : σ = s_deg := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hσ (Finsupp.single_eq_of_ne hne)
      subst hσ_eq
      exact hs_deg_mem t
    | succ k ih =>
      intro σ hσ t
      rw [Function.iterate_succ_apply'] at hσ
      obtain ⟨σ', hσ', v, rfl⟩ := sd2Chain_support_subset _ σ hσ
      exact ih σ' hσ' (affMap v t)
  have hphase0 : ∀ {P₀ P₁ P₂ : HSpace 1},
      P₀ ∈ eqOct → P₁ ∈ eqOct → P₂ ∈ eqOct → bargmannPhase P₀ P₁ P₂ = 0 := by
    rintro P₀ P₁ P₂ ⟨v₀, hn₀, ha₀, hb₀, hc₀, hz₀, rfl⟩
      ⟨v₁, hn₁, ha₁, hb₁, hc₁, hz₁, rfl⟩ ⟨v₂, hn₂, ha₂, hb₂, hc₂, hz₂, rfl⟩
    have hre : 0 < (bargmannT (bloch v₀) (bloch v₁) (bloch v₂)).re :=
      octantSet_re_pos ⟨v₀, hn₀, ha₀, hb₀, hc₀, rfl⟩
        ⟨v₁, hn₁, ha₁, hb₁, hc₁, rfl⟩ ⟨v₂, hn₂, ha₂, hb₂, hc₂, rfl⟩
    have him : (bargmannT (bloch v₀) (bloch v₁) (bloch v₂)).im = 0 := by
      rw [bargmannT_bloch_im, hz₀, hz₁, hz₂]; ring
    have heq : bargmannT (bloch v₀) (bloch v₁) (bloch v₂) =
        ((bargmannT (bloch v₀) (bloch v₁) (bloch v₂)).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him]
    unfold bargmannPhase
    rw [heq]
    exact Complex.arg_ofReal_of_nonneg (le_of_lt hre)
  set c : Chain 2 (HSpace 1) := sd2Chain^[M] (Finsupp.single s_deg 1)
  have hc_sum : c = ∑ σ ∈ c.support, Finsupp.single σ (c σ) := (Finsupp.sum_single c).symm
  rw [hc_sum, map_sum]
  apply Finset.sum_eq_zero
  intro σ hσ
  rw [omegaChain_single, hphase0 (hsupp M σ hσ (baryVertex 2 0))
    (hsupp M σ hσ (baryVertex 2 1)) (hsupp M σ hσ (baryVertex 2 2)), mul_zero]

end Obligation1

/-! ## Section 4. Obligation 2 — Rational Separation on `Chain 2 (HSpace 1) ⧸ (B₂(D) ⊔ DegAnn)` -/

section Obligation2

/-- The `ℚ`-submodule of 2-boundaries of 3-chains supported in `D`. -/
private def B2_D : Submodule ℚ (Chain 2 (HSpace 1)) where
  carrier := {c | ∃ b : Chain 3 (HSpace 1), ChainIn D b ∧ boundary 2 b = c}
  add_mem' := by
    rintro c₁ c₂ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
    refine ⟨b₁ + b₂, ?_, map_add _ _ _⟩
    intro s hs t
    have hne : b₁ s ≠ 0 ∨ b₂ s ≠ 0 := by
      by_contra h; push Not at h
      exact hs (by simp [h.1, h.2])
    rcases hne with h1 | h2
    · exact hb₁ s h1 t
    · exact hb₂ s h2 t
  zero_mem' := ⟨0, fun s hs => by simp at hs, map_zero _⟩
  smul_mem' := by
    rintro q c ⟨b, hb, rfl⟩
    refine ⟨q • b, ?_, map_smul _ _ _⟩
    intro s hs t
    have hne : b s ≠ 0 := fun h0 => hs (by simp [h0])
    exact hb s hne t

/-- Submodule of 2-chains annihilated by `omegaChain ∘ sd2Chain^[M]` for all `M : ℕ`. -/
private noncomputable def DegAnn : Submodule ℚ (Chain 2 (HSpace 1)) where
  carrier := {d | ∀ M : ℕ, omegaChain (sd2Chain^[M] d) = 0}
  add_mem' := fun {x y} hx hy M => by
    rw [sd2Chain_iter_add, map_add, hx M, hy M, add_zero]
  zero_mem' := fun M => by
    rw [sd2Chain_iter_zero, map_zero]
  smul_mem' := fun q {x} hx M => by
    rw [sd2Chain_iter_smul, map_smul, hx M, smul_zero]

private noncomputable def K2_D : Submodule ℚ (Chain 2 (HSpace 1)) :=
  B2_D ⊔ DegAnn

theorem p1_normalized_rational_orientation :
    ∃ z : Chain 2 (HSpace 1), ChainIn D z ∧ IsCycle z ∧
      ∃ α : Chain 2 (HSpace 1) →ₗ[ℚ] ℚ,
        (∀ b : Chain 3 (HSpace 1), ChainIn D b → α (boundary 2 b) = 0) ∧
        (∀ s : Simplex 2 (HSpace 1), z s ≠ 0 →
          ∀ m : Fin 3 → Fin 3, (∀ i : Fin 3, m i ≠ 2) →
            α (Finsupp.single (s.comp ⟨_root_.stdSimplex.map m,
              _root_.stdSimplex.continuous_map m⟩) 1) = 0) ∧
        α z ≠ 0 := by
  have hz_not : z_oct ∉ K2_D := by
    intro hmem
    obtain ⟨b_ch, hb_ch, d_ch, hd_ch, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨b, hb_in, rfl⟩ := hb_ch
    obtain ⟨M, hM⟩ := exists_iter_sd3_omega_eq_zero b hb_in
    have h1 : omegaChain (sd2Chain^[M] z_oct) = 0 := by
      rw [← hsum, sd2Chain_iter_add, map_add, ← sd3Chain_boundary_iter, hM, hd_ch M, add_zero]
    rw [omegaChain_sd2_z_oct M] at h1
    linarith [Real.pi_pos]
  let q : Chain 2 (HSpace 1) →ₗ[ℚ] (Chain 2 (HSpace 1) ⧸ K2_D) := Submodule.mkQ K2_D
  let x : Chain 2 (HSpace 1) ⧸ K2_D := q z_oct
  have hx : x ≠ 0 := fun h0 => hz_not ((Submodule.Quotient.mk_eq_zero K2_D).mp h0)
  let φ : ℚ →ₗ[ℚ] (Chain 2 (HSpace 1) ⧸ K2_D) := LinearMap.toSpanSingleton ℚ _ x
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hsub : (a - b) • x = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hab
    rcases smul_eq_zero.mp hsub with h0 | hx0
    · exact sub_eq_zero.mp h0
    · exact absurd hx0 hx
  let e : ℚ ≃ₗ[ℚ] LinearMap.range φ := LinearEquiv.ofInjective φ hφ_inj
  obtain ⟨g, hg⟩ := LinearMap.exists_extend e.symm.toLinearMap
  refine ⟨z_oct, z_oct_chainIn, z_oct_isCycle, g.comp q, ?_, ?_, ?_⟩
  · intro b hb
    have hmem : boundary 2 b ∈ K2_D := Submodule.mem_sup_left ⟨b, hb, rfl⟩
    have hq0 : q (boundary 2 b) = 0 := (Submodule.Quotient.mk_eq_zero K2_D).mpr hmem
    simp [hq0]
  · intro s hs m hm
    have hoct : ∃ s₀ s₁ s₂ : Bool, s = octSimplex s₀ s₁ s₂ := by
      by_contra h
      push Not at h
      apply hs
      simp only [z_oct, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s₀ _ => Finset.sum_eq_zero fun s₁ _ =>
        Finset.sum_eq_zero fun s₂ _ => Finsupp.single_eq_of_ne (h s₀ s₁ s₂)
    obtain ⟨s₀, s₁, s₂, rfl⟩ := hoct
    have hdeg_mem : Finsupp.single
        ((octSimplex s₀ s₁ s₂).comp ⟨_root_.stdSimplex.map m,
          _root_.stdSimplex.continuous_map m⟩) 1 ∈ K2_D :=
      Submodule.mem_sup_right (omegaChain_sd2_deg_oct_eq_zero s₀ s₁ s₂ m hm)
    have hq0 : q (Finsupp.single
        ((octSimplex s₀ s₁ s₂).comp ⟨_root_.stdSimplex.map m,
          _root_.stdSimplex.continuous_map m⟩) 1) = 0 :=
      (Submodule.Quotient.mk_eq_zero K2_D).mpr hdeg_mem
    simp [hq0]
  · have h1 : (g.comp q) z_oct = 1 := by
      have hx_eq : x = (LinearMap.range φ).subtype (e 1) := by
        change x = φ 1
        simp [φ]
      change g x = 1
      rw [hx_eq]
      have hcomp := LinearMap.congr_fun hg (e 1)
      simpa [LinearMap.comp_apply] using hcomp
    rw [h1]
    exact one_ne_zero

end Obligation2

end WP.P1Orientation

/-! ## Section 5. Proof of `OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.H1` -/

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.H1 :=
  WP.P1Orientation.p1_normalized_rational_orientation
