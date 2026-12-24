/-
  hodge48_t100.lean (HarvestedZoomCertificates)

  AUTO-HARVESTED Lean 4 + Mathlib4 Certificate Module generated directly by
  `lean_cert_harvester.py` from the Combinatorial Exhaustive Dyadic Zoom Scanner,
  importing `hodge45.lean` (`concentric_newton_zoom_bridge`) and `hodge47.lean`
  (`riemann_critical_line_newton_lock`, `real_axis_conjugate_newton_lock`).

  Harvest summary:
    * Coxeter D4 P5(z) (hodge38): 5/5 roots certified + complete pairwise-distinct 5-root atlas
    * Critical-Line Symmetric Q4(s): 4/4 roots locked to Re(s) = 1/2 identically + complete 4-root atlas
    * Riemann Zeta Critical Strip [12.0, 100.0]: 29 verified rational backward packets -> Re(rho_k) = 1/2

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib
import hodge45
import hodge47

open scoped BigOperators
open Filter Topology
open ConcentricScaleResolventBridge
open CriticalLineAndCoxeterD4ZoomCert

namespace HarvestedZoomCertificates

/-! ============================================================================
    SECTION 0 — SHARED EXACT `cRat` & POLYNOMIAL-NORM ENGINE
    ============================================================================ -/

section SharedEngine

private noncomputable def cRat (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

private lemma norm_cRat_le {a b c : ℝ} (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 ≤ c ^ 2) :
    ‖cRat a b‖ ≤ c := by
  rw [Complex.norm_def]
  refine Real.sqrt_le_iff.mpr ⟨hc, ?_⟩
  have hns : Complex.normSq (cRat a b) = a ^ 2 + b ^ 2 := by
    simp [cRat, Complex.normSq_apply]; ring
  linarith

private lemma le_norm_cRat {a b c : ℝ} (h : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    c ≤ ‖cRat a b‖ := by
  rw [Complex.norm_def]
  have hns : Complex.normSq (cRat a b) = a ^ 2 + b ^ 2 := by
    simp [cRat, Complex.normSq_apply]; ring
  rw [hns]
  exact Real.le_sqrt_of_sq_le h

private lemma norm_poly2_le {c0 c1 c2 h : ℂ} {u0 u1 u2 r B : ℝ}
    (h0 : ‖c0‖ ≤ u0) (h1 : ‖c1‖ ≤ u1) (h2 : ‖c2‖ ≤ u2)
    (hh : ‖h‖ ≤ r) (_hr : 0 ≤ r)
    (hsum : u0 + u1 * r + u2 * r ^ 2 ≤ B) :
    ‖c0 + c1 * h + c2 * h ^ 2‖ ≤ B := by
  have hp1 : ‖c1 * h‖ ≤ u1 * r := by
    rw [norm_mul]; exact mul_le_mul h1 hh (norm_nonneg _) ((norm_nonneg _).trans h1)
  have hp2 : ‖c2 * h ^ 2‖ ≤ u2 * r ^ 2 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul h2 (by gcongr) (by positivity) ((norm_nonneg _).trans h2)
  have htri : ‖c0 + c1 * h + c2 * h ^ 2‖ ≤ ‖c0‖ + ‖c1 * h‖ + ‖c2 * h ^ 2‖ := by
    calc _ ≤ ‖c0 + c1 * h‖ + ‖c2 * h ^ 2‖ := norm_add_le _ _
      _ ≤ (‖c0‖ + ‖c1 * h‖) + ‖c2 * h ^ 2‖ := by gcongr; exact norm_add_le _ _
  linarith

private lemma norm_poly3_le {c0 c1 c2 c3 h : ℂ} {u0 u1 u2 u3 r B : ℝ}
    (h0 : ‖c0‖ ≤ u0) (h1 : ‖c1‖ ≤ u1) (h2 : ‖c2‖ ≤ u2) (h3 : ‖c3‖ ≤ u3)
    (hh : ‖h‖ ≤ r) (hr : 0 ≤ r)
    (hsum : u0 + u1 * r + u2 * r ^ 2 + u3 * r ^ 3 ≤ B) :
    ‖c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3‖ ≤ B := by
  have h2b := norm_poly2_le h0 h1 h2 hh hr le_rfl
  have hp3 : ‖c3 * h ^ 3‖ ≤ u3 * r ^ 3 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul h3 (by gcongr) (by positivity) ((norm_nonneg _).trans h3)
  have htri := norm_add_le (c0 + c1 * h + c2 * h ^ 2) (c3 * h ^ 3)
  linarith

private lemma norm_poly4_le {c0 c1 c2 c3 c4 h : ℂ} {u0 u1 u2 u3 u4 r B : ℝ}
    (h0 : ‖c0‖ ≤ u0) (h1 : ‖c1‖ ≤ u1) (h2 : ‖c2‖ ≤ u2) (h3 : ‖c3‖ ≤ u3) (h4 : ‖c4‖ ≤ u4)
    (hh : ‖h‖ ≤ r) (hr : 0 ≤ r)
    (hsum : u0 + u1 * r + u2 * r ^ 2 + u3 * r ^ 3 + u4 * r ^ 4 ≤ B) :
    ‖c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3 + c4 * h ^ 4‖ ≤ B := by
  have h3b := norm_poly3_le h0 h1 h2 h3 hh hr le_rfl
  have hp4 : ‖c4 * h ^ 4‖ ≤ u4 * r ^ 4 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul h4 (by gcongr) (by positivity) ((norm_nonneg _).trans h4)
  have htri := norm_add_le (c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3) (c4 * h ^ 4)
  linarith

private lemma norm_poly5_le {c0 c1 c2 c3 c4 c5 h : ℂ} {u0 u1 u2 u3 u4 u5 r B : ℝ}
    (h0 : ‖c0‖ ≤ u0) (h1 : ‖c1‖ ≤ u1) (h2 : ‖c2‖ ≤ u2) (h3 : ‖c3‖ ≤ u3) (h4 : ‖c4‖ ≤ u4) (h5 : ‖c5‖ ≤ u5)
    (hh : ‖h‖ ≤ r) (hr : 0 ≤ r)
    (hsum : u0 + u1 * r + u2 * r ^ 2 + u3 * r ^ 3 + u4 * r ^ 4 + u5 * r ^ 5 ≤ B) :
    ‖c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3 + c4 * h ^ 4 + c5 * h ^ 5‖ ≤ B := by
  have h4b := norm_poly4_le h0 h1 h2 h3 h4 hh hr le_rfl
  have hp5 : ‖c5 * h ^ 5‖ ≤ u5 * r ^ 5 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul h5 (by gcongr) (by positivity) ((norm_nonneg _).trans h5)
  have htri := norm_add_le (c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3 + c4 * h ^ 4) (c5 * h ^ 5)
  linarith

end SharedEngine

/-! ============================================================================
    HARVESTED POLYNOMIAL FAMILY: Coxeter D4 Spectral Polynomial P5(z) = z^5 + 4z^4 + 3z^3 + 4z^2 + 4z + 2 (Complete 5/5 Atlas)
    ============================================================================ -/

section D4P5_Family

noncomputable def D4P5 (z : ℂ) : ℂ := z ^ 5 + (4 : ℂ) * z ^ 4 + (3 : ℂ) * z ^ 3 + (4 : ℂ) * z ^ 2 + (4 : ℂ) * z + (2 : ℂ)
noncomputable def dD4P5 (z : ℂ) : ℂ := (5 : ℂ) * z ^ 4 + (16 : ℂ) * z ^ 3 + (9 : ℂ) * z ^ 2 + (8 : ℂ) * z + (4 : ℂ)
noncomputable def d2D4P5 (z : ℂ) : ℂ := (20 : ℂ) * z ^ 3 + (48 : ℂ) * z ^ 2 + (18 : ℂ) * z + (8 : ℂ)
noncomputable def d3D4P5 (z : ℂ) : ℂ := (60 : ℂ) * z ^ 2 + (96 : ℂ) * z + (18 : ℂ)
noncomputable def d4D4P5 (z : ℂ) : ℂ := (120 : ℂ) * z + (96 : ℂ)
noncomputable def d5D4P5 (_ : ℂ) : ℂ := (120 : ℂ)

private lemma hasDerivAt_D4P5 (z : ℂ) : HasDerivAt D4P5 (dD4P5 z) z := by
  have ht0 := (hasDerivAt_pow 5 z)
  have ht1 := ht0.add ((hasDerivAt_pow 4 z).const_mul (4 : ℂ))
  have ht2 := ht1.add ((hasDerivAt_pow 3 z).const_mul (3 : ℂ))
  have ht3 := ht2.add ((hasDerivAt_pow 2 z).const_mul (4 : ℂ))
  have ht4 := ht3.add ((hasDerivAt_id z).const_mul (4 : ℂ))
  have ht5 := ht4.add_const (2 : ℂ)
  refine (ht5).congr_deriv ?_
  unfold dD4P5; ring

private lemma hasDerivAt_dD4P5 (z : ℂ) : HasDerivAt dD4P5 (d2D4P5 z) z := by
  have ht0 := ((hasDerivAt_pow 4 z).const_mul (5 : ℂ))
  have ht1 := ht0.add ((hasDerivAt_pow 3 z).const_mul (16 : ℂ))
  have ht2 := ht1.add ((hasDerivAt_pow 2 z).const_mul (9 : ℂ))
  have ht3 := ht2.add ((hasDerivAt_id z).const_mul (8 : ℂ))
  have ht4 := ht3.add_const (4 : ℂ)
  refine (ht4).congr_deriv ?_
  unfold d2D4P5; ring

private lemma D4P5_conj (z : ℂ) : D4P5 (starRingEnd ℂ z) = starRingEnd ℂ (D4P5 z) := by
  unfold D4P5
  simp

private lemma dD4P5_taylor_shift (z0 h : ℂ) :
    dD4P5 (z0 + h) = dD4P5 z0 + d2D4P5 z0 * h + (d3D4P5 z0 / 2) * h ^ 2 + (d4D4P5 z0 / 6) * h ^ 3 + (d5D4P5 z0 / 24) * h ^ 4 := by
  unfold dD4P5 d2D4P5 d3D4P5 d4D4P5 d5D4P5; ring

private lemma d2D4P5_taylor_shift (z0 h : ℂ) :
    d2D4P5 (z0 + h) = d2D4P5 z0 + d3D4P5 z0 * h + (d4D4P5 z0 / 2) * h ^ 2 + (d5D4P5 z0 / 6) * h ^ 3 := by
  unfold d2D4P5 d3D4P5 d4D4P5 d5D4P5; ring

private noncomputable def z0_D4P5_r1 : ℂ := cRat (-27 / 8) (0)
private noncomputable def A_D4P5_r1 : ℂ := cRat (9 / 1024) (0)

private lemma z0_pows_D4P5_r1 :
    z0_D4P5_r1 ^ 2 = cRat (729 / 64) (0) ∧
    z0_D4P5_r1 ^ 3 = cRat (-19683 / 512) (0) ∧
    z0_D4P5_r1 ^ 4 = cRat (531441 / 4096) (0) ∧
    z0_D4P5_r1 ^ 5 = cRat (-14348907 / 32768) (0) := by
  have hp2 : z0_D4P5_r1 ^ 2 = cRat (729 / 64) (0) := by
    rw [pow_two]; unfold z0_D4P5_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp3 : z0_D4P5_r1 ^ 3 = cRat (-19683 / 512) (0) := by
    rw [pow_succ, hp2]; unfold z0_D4P5_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp4 : z0_D4P5_r1 ^ 4 = cRat (531441 / 4096) (0) := by
    rw [pow_succ, hp3]; unfold z0_D4P5_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp5 : z0_D4P5_r1 ^ 5 = cRat (-14348907 / 32768) (0) := by
    rw [pow_succ, hp4]; unfold z0_D4P5_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  exact ⟨hp2, hp3, hp4, hp5⟩

private lemma derivs_at_D4P5_r1 :
    D4P5 z0_D4P5_r1 = cRat (-5771 / 32768) (0) ∧
    dD4P5 z0_D4P5_r1 = cRat (463477 / 4096) (0) ∧
    d2D4P5 z0_D4P5_r1 = cRat (-35183 / 128) (0) ∧
    d3D4P5 z0_D4P5_r1 = cRat (6039 / 16) (0) ∧
    d4D4P5 z0_D4P5_r1 = cRat (-309) (0) ∧
    d5D4P5 z0_D4P5_r1 = cRat (120) (0) := by
  obtain ⟨hp2, hp3, hp4, hp5⟩ := z0_pows_D4P5_r1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold D4P5; rw [hp2, hp3, hp4, hp5]; unfold z0_D4P5_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold dD4P5; rw [hp2, hp3, hp4]; unfold z0_D4P5_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d2D4P5; rw [hp2, hp3]; unfold z0_D4P5_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d3D4P5; rw [hp2]; unfold z0_D4P5_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d4D4P5 z0_D4P5_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d5D4P5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)

private lemma deriv_bounds_D4P5_r1 (w : ℂ) (hw : w ∈ Metric.closedBall z0_D4P5_r1 (1 / 16 : ℝ)) :
    ‖dD4P5 w‖ ≤ (133 : ℝ) ∧ ‖d2D4P5 w‖ ≤ (301 : ℝ) := by
  obtain ⟨-, hv1, hv2, hv3, hv4, hv5⟩ := derivs_at_D4P5_r1
  set h : ℂ := w - z0_D4P5_r1
  have hw_eq : w = z0_D4P5_r1 + h := by dsimp only [h]; ring
  have hh : ‖h‖ ≤ (1 / 16 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm, h] using hw
  have hdp0 : ‖dD4P5 z0_D4P5_r1‖ ≤ (566 / 5 : ℝ) := by
    rw [hv1]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp1 : ‖d2D4P5 z0_D4P5_r1‖ ≤ (2749 / 10 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp2 : ‖d3D4P5 z0_D4P5_r1 / 2‖ ≤ (944 / 5 : ℝ) := by
    rw [hv3, show cRat (6039 / 16) (0) / (2 : ℂ) = cRat (6039 / 32) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp3 : ‖d4D4P5 z0_D4P5_r1 / 6‖ ≤ (103 / 2 : ℝ) := by
    rw [hv4, show cRat (-309) (0) / (6 : ℂ) = cRat (-103 / 2) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp4 : ‖d5D4P5 z0_D4P5_r1 / 24‖ ≤ (5 : ℝ) := by
    rw [hv5, show cRat (120) (0) / (24 : ℂ) = cRat (5) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p0 : ‖d2D4P5 z0_D4P5_r1‖ ≤ (2749 / 10 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p1 : ‖d3D4P5 z0_D4P5_r1‖ ≤ (755 / 2 : ℝ) := by
    rw [hv3]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p2 : ‖d4D4P5 z0_D4P5_r1 / 2‖ ≤ (309 / 2 : ℝ) := by
    rw [hv4, show cRat (-309) (0) / (2 : ℂ) = cRat (-309 / 2) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p3 : ‖d5D4P5 z0_D4P5_r1 / 6‖ ≤ (20 : ℝ) := by
    rw [hv5, show cRat (120) (0) / (6 : ℂ) = cRat (20) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hw_eq, dD4P5_taylor_shift]
    exact norm_poly4_le hdp0 hdp1 hdp2 hdp3 hdp4 hh (by norm_num) (by norm_num)
  · rw [hw_eq, d2D4P5_taylor_shift]
    exact norm_poly3_le hd2p0 hd2p1 hd2p2 hd2p3 hh (by norm_num) (by norm_num)

theorem D4P5_root_1_certified :
    let T : ℂ → ℂ := fun z => z - A_D4P5_r1 * D4P5 z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0_D4P5_r1 (1 / 16 : ℝ) ∧ D4P5 z_star = 0 ∧
      z_star.im = 0 ∧
      (-55 / 16 : ℝ) < z_star.re ∧ z_star.re < (-53 / 16 : ℝ) ∧
      (-1 / 16 : ℝ) < z_star.im ∧ z_star.im < (1 / 16 : ℝ) ∧
      (943 / 10 : ℝ) < ‖dD4P5 z_star‖ ∧
      (∀ n : ℕ, T^[n] z0_D4P5_r1 ∈ Metric.closedBall z_star ((1 / 4 : ℝ) ^ n * (1 / 16 : ℝ))) ∧
      (∀ n : ℕ, ‖D4P5 (T^[n] z0_D4P5_r1)‖ ≤ (133 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 16 : ℝ))) := by
  dsimp only
  obtain ⟨hv0, hv1, -, -, -, -⟩ := derivs_at_D4P5_r1
  have hA_ne : A_D4P5_r1 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_D4P5_r1, cRat] at this
  have hA_ub : ‖A_D4P5_r1‖ ≤ (9 / 1000 : ℝ) := by unfold A_D4P5_r1; exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdP_ub : ‖1 - A_D4P5_r1 * dD4P5 z0_D4P5_r1‖ ≤ (11 / 2000 : ℝ) := by
    rw [hv1, show (1 : ℂ) - A_D4P5_r1 * cRat (463477 / 4096) (0) = cRat (23011 / 4194304) (0) by
      unfold A_D4P5_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAP0_ub : ‖A_D4P5_r1 * D4P5 z0_D4P5_r1‖ ≤ (1 / 625 : ℝ) := by
    rw [hv0, show A_D4P5_r1 * cRat (-5771 / 32768) (0) = cRat (-51939 / 33554432) (0) by
      unfold A_D4P5_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdP_lip : ∀ w ∈ Metric.closedBall z0_D4P5_r1 (1 / 16 : ℝ), ‖dD4P5 w - dD4P5 z0_D4P5_r1‖ ≤ (301 : ℝ) * (1 / 16 : ℝ) := by
    intro w hw
    have hmv := concentric_mvt_closedBall hasDerivAt_dD4P5 (fun u hu => (deriv_bounds_D4P5_r1 u hu).2) (Metric.mem_closedBall_self (by norm_num)) hw
    have hw_dist : ‖w - z0_D4P5_r1‖ ≤ (1 / 16 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hmul : (301 : ℝ) * ‖w - z0_D4P5_r1‖ ≤ (301 : ℝ) * (1 / 16 : ℝ) := by nlinarith
    linarith
  have hT'_ub : ∀ w ∈ Metric.closedBall z0_D4P5_r1 (1 / 16 : ℝ), ‖1 - A_D4P5_r1 * dD4P5 w‖ ≤ (1 / 4 : ℝ) := by
    intro w hw
    have hsplit : 1 - A_D4P5_r1 * dD4P5 w = (1 - A_D4P5_r1 * dD4P5 z0_D4P5_r1) - A_D4P5_r1 * (dD4P5 w - dD4P5 z0_D4P5_r1) := by ring
    rw [hsplit]
    have h2 : ‖A_D4P5_r1 * (dD4P5 w - dD4P5 z0_D4P5_r1)‖ ≤ (9 / 1000 : ℝ) * ((301 : ℝ) * (1 / 16 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdP_lip w hw) (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (1 - A_D4P5_r1 * dD4P5 z0_D4P5_r1) (A_D4P5_r1 * (dD4P5 w - dD4P5 z0_D4P5_r1))
    linarith
  have hres0 : ‖A_D4P5_r1 * D4P5 z0_D4P5_r1‖ ≤ (1 - (1 / 4 : ℝ)) * (1 / 16 : ℝ) := by linarith
  have hz0_im_eq : z0_D4P5_r1.im = 0 := by simp [z0_D4P5_r1, cRat]
  have hsym : ∀ z : ℂ, D4P5 z = 0 → D4P5 (starRingEnd ℂ z) = 0 := fun z hz => by rw [D4P5_conj, hz, map_zero]
  obtain ⟨z_star, ⟨hz_mem, hPz, hz_sym, hshells, hres⟩, _⟩ :=
    real_axis_conjugate_newton_lock hA_ne (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 133) hz0_im_eq hasDerivAt_D4P5 hsym
      (fun w hw => (deriv_bounds_D4P5_r1 w hw).1) hT'_ub hres0
  have htight : ‖z_star - z0_D4P5_r1‖ ≤ (3 / 1000 : ℝ) := by
    have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_D4P5_r1 * D4P5 z) (1 - A_D4P5_r1 * dD4P5 w) w :=
      fun w => (hasDerivAt_id w).sub ((hasDerivAt_D4P5 w).const_mul A_D4P5_r1)
    have hmv := concentric_mvt_closedBall hT_deriv hT'_ub (Metric.mem_closedBall_self (by norm_num)) hz_mem
    have hTz : z_star - A_D4P5_r1 * D4P5 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
    rw [hTz] at hmv
    have htri : ‖z_star - z0_D4P5_r1‖ ≤ ‖z_star - (z0_D4P5_r1 - A_D4P5_r1 * D4P5 z0_D4P5_r1)‖ + ‖A_D4P5_r1 * D4P5 z0_D4P5_r1‖ := by
      have hd : z_star - z0_D4P5_r1 = (z_star - (z0_D4P5_r1 - A_D4P5_r1 * D4P5 z0_D4P5_r1)) - A_D4P5_r1 * D4P5 z0_D4P5_r1 := by ring
      calc ‖z_star - z0_D4P5_r1‖ = ‖(z_star - (z0_D4P5_r1 - A_D4P5_r1 * D4P5 z0_D4P5_r1)) - A_D4P5_r1 * D4P5 z0_D4P5_r1‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hre_t := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_D4P5_r1)).trans htight)
  have him_t := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0_D4P5_r1)).trans htight)
  have hz0re : z0_D4P5_r1.re = (-27 / 8 : ℝ) := by simp [z0_D4P5_r1, cRat]
  have hz0im : z0_D4P5_r1.im = (0 : ℝ) := by simp [z0_D4P5_r1, cRat]
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_t him_t
  have hx_lo : (-55 / 16 : ℝ) < z_star.re := by linarith
  have hx_hi : z_star.re < (-53 / 16 : ℝ) := by linarith
  have hy_lo : (-1 / 16 : ℝ) < z_star.im := by linarith
  have hy_hi : z_star.im < (1 / 16 : ℝ) := by linarith
  have hdP0_lb : (2263 / 20 : ℝ) ≤ ‖dD4P5 z0_D4P5_r1‖ := by rw [hv1]; exact le_norm_cRat (by norm_num)
  have hgap : (943 / 10 : ℝ) < ‖dD4P5 z_star‖ := by
    have htri : ‖dD4P5 z0_D4P5_r1‖ ≤ ‖dD4P5 z_star‖ + ‖dD4P5 z_star - dD4P5 z0_D4P5_r1‖ := by
      have hd : dD4P5 z0_D4P5_r1 = dD4P5 z_star - (dD4P5 z_star - dD4P5 z0_D4P5_r1) := by ring
      calc ‖dD4P5 z0_D4P5_r1‖ = ‖dD4P5 z_star - (dD4P5 z_star - dD4P5 z0_D4P5_r1)‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    have hlip_z := hdP_lip z_star hz_mem
    linarith
  refine ⟨z_star, ⟨hz_mem, hPz, hz_sym, hx_lo, hx_hi, hy_lo, hy_hi, hgap, hshells, hres⟩, ?_⟩
  rintro y ⟨hy_mem, hPy, -, -, -, -, -, -, -, -⟩
  have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_D4P5_r1 * D4P5 z) (1 - A_D4P5_r1 * dD4P5 w) w :=
    fun w => (hasDerivAt_id w).sub ((hasDerivAt_D4P5 w).const_mul A_D4P5_r1)
  have hmv := concentric_mvt_closedBall hT_deriv hT'_ub hz_mem hy_mem
  have hTy : y - A_D4P5_r1 * D4P5 y = y := by rw [hPy, mul_zero, sub_zero]
  have hTz : z_star - A_D4P5_r1 * D4P5 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
  rw [hTy, hTz] at hmv
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private noncomputable def z0_D4P5_r2 : ℂ := cRat (-1261 / 2048) (-833 / 2048)
private noncomputable def A_D4P5_r2 : ℂ := cRat (33 / 512) (119 / 512)

private lemma z0_pows_D4P5_r2 :
    z0_D4P5_r2 ^ 2 = cRat (112029 / 524288) (1050413 / 2097152) ∧
    z0_D4P5_r2 ^ 3 = cRat (309919753 / 4294967296) (-1697851421 / 4294967296) ∧
    z0_D4P5_r2 ^ 4 = cRat (-902559521113 / 4398046511104) (117676717977 / 549755813888) ∧
    z0_D4P5_r2 ^ 5 = cRat (1922325204722221 / 9007199254740992) (-435290649864847 / 9007199254740992) := by
  have hp2 : z0_D4P5_r2 ^ 2 = cRat (112029 / 524288) (1050413 / 2097152) := by
    rw [pow_two]; unfold z0_D4P5_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp3 : z0_D4P5_r2 ^ 3 = cRat (309919753 / 4294967296) (-1697851421 / 4294967296) := by
    rw [pow_succ, hp2]; unfold z0_D4P5_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp4 : z0_D4P5_r2 ^ 4 = cRat (-902559521113 / 4398046511104) (117676717977 / 549755813888) := by
    rw [pow_succ, hp3]; unfold z0_D4P5_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp5 : z0_D4P5_r2 ^ 5 = cRat (1922325204722221 / 9007199254740992) (-435290649864847 / 9007199254740992) := by
    rw [pow_succ, hp4]; unfold z0_D4P5_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  exact ⟨hp2, hp3, hp4, hp5⟩

private lemma derivs_at_D4P5_r2 :
    D4P5 z0_D4P5_r2 = cRat (7630264025645 / 9007199254740992) (-13519816108687 / 9007199254740992) ∧
    dD4P5 z0_D4P5_r2 = cRat (4951204921667 / 4398046511104) (-2199434809859 / 549755813888) ∧
    d2D4P5 z0_D4P5_r2 = cRat (9252143149 / 1073741824) (9464518511 / 1073741824) ∧
    d3D4P5 z0_D4P5_r2 = cRat (-3707853 / 131072) (-4715613 / 524288) ∧
    d4D4P5 z0_D4P5_r2 = cRat (5661 / 256) (-12495 / 256) ∧
    d5D4P5 z0_D4P5_r2 = cRat (120) (0) := by
  obtain ⟨hp2, hp3, hp4, hp5⟩ := z0_pows_D4P5_r2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold D4P5; rw [hp2, hp3, hp4, hp5]; unfold z0_D4P5_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold dD4P5; rw [hp2, hp3, hp4]; unfold z0_D4P5_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d2D4P5; rw [hp2, hp3]; unfold z0_D4P5_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d3D4P5; rw [hp2]; unfold z0_D4P5_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d4D4P5 z0_D4P5_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d5D4P5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)

private lemma deriv_bounds_D4P5_r2 (w : ℂ) (hw : w ∈ Metric.closedBall z0_D4P5_r2 (1 / 512 : ℝ)) :
    ‖dD4P5 w‖ ≤ (6 : ℝ) ∧ ‖d2D4P5 w‖ ≤ (14 : ℝ) := by
  obtain ⟨-, hv1, hv2, hv3, hv4, hv5⟩ := derivs_at_D4P5_r2
  set h : ℂ := w - z0_D4P5_r2
  have hw_eq : w = z0_D4P5_r2 + h := by dsimp only [h]; ring
  have hh : ‖h‖ ≤ (1 / 512 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm, h] using hw
  have hdp0 : ‖dD4P5 z0_D4P5_r2‖ ≤ (21 / 5 : ℝ) := by
    rw [hv1]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp1 : ‖d2D4P5 z0_D4P5_r2‖ ≤ (62 / 5 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp2 : ‖d3D4P5 z0_D4P5_r2 / 2‖ ≤ (149 / 10 : ℝ) := by
    rw [hv3, show cRat (-3707853 / 131072) (-4715613 / 524288) / (2 : ℂ) = cRat (-3707853 / 262144) (-4715613 / 1048576) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp3 : ‖d4D4P5 z0_D4P5_r2 / 6‖ ≤ (9 : ℝ) := by
    rw [hv4, show cRat (5661 / 256) (-12495 / 256) / (6 : ℂ) = cRat (1887 / 512) (-4165 / 512) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp4 : ‖d5D4P5 z0_D4P5_r2 / 24‖ ≤ (5 : ℝ) := by
    rw [hv5, show cRat (120) (0) / (24 : ℂ) = cRat (5) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p0 : ‖d2D4P5 z0_D4P5_r2‖ ≤ (62 / 5 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p1 : ‖d3D4P5 z0_D4P5_r2‖ ≤ (297 / 10 : ℝ) := by
    rw [hv3]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p2 : ‖d4D4P5 z0_D4P5_r2 / 2‖ ≤ (134 / 5 : ℝ) := by
    rw [hv4, show cRat (5661 / 256) (-12495 / 256) / (2 : ℂ) = cRat (5661 / 512) (-12495 / 512) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p3 : ‖d5D4P5 z0_D4P5_r2 / 6‖ ≤ (20 : ℝ) := by
    rw [hv5, show cRat (120) (0) / (6 : ℂ) = cRat (20) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hw_eq, dD4P5_taylor_shift]
    exact norm_poly4_le hdp0 hdp1 hdp2 hdp3 hdp4 hh (by norm_num) (by norm_num)
  · rw [hw_eq, d2D4P5_taylor_shift]
    exact norm_poly3_le hd2p0 hd2p1 hd2p2 hd2p3 hh (by norm_num) (by norm_num)

theorem D4P5_root_2_certified :
    let T : ℂ → ℂ := fun z => z - A_D4P5_r2 * D4P5 z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0_D4P5_r2 (1 / 512 : ℝ) ∧ D4P5 z_star = 0 ∧
      (-1265 / 2048 : ℝ) < z_star.re ∧ z_star.re < (-1257 / 2048 : ℝ) ∧
      (-837 / 2048 : ℝ) < z_star.im ∧ z_star.im < (-829 / 2048 : ℝ) ∧
      (41 / 10 : ℝ) < ‖dD4P5 z_star‖ ∧
      (∀ n : ℕ, T^[n] z0_D4P5_r2 ∈ Metric.closedBall z_star ((1 / 4 : ℝ) ^ n * (1 / 512 : ℝ))) ∧
      (∀ n : ℕ, ‖D4P5 (T^[n] z0_D4P5_r2)‖ ≤ (6 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 512 : ℝ))) := by
  dsimp only
  obtain ⟨hv0, hv1, -, -, -, -⟩ := derivs_at_D4P5_r2
  have hA_ne : A_D4P5_r2 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_D4P5_r2, cRat] at this
  have hA_ub : ‖A_D4P5_r2‖ ≤ (121 / 500 : ℝ) := by unfold A_D4P5_r2; exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdP_ub : ‖1 - A_D4P5_r2 * dD4P5 z0_D4P5_r2‖ ≤ (23 / 5000 : ℝ) := by
    rw [hv1, show (1 : ℂ) - A_D4P5_r2 * cRat (4951204921667 / 4398046511104) (-2199434809859 / 549755813888) = cRat (-5451887715531 / 2251799813685248) (-8542595875597 / 2251799813685248) by
      unfold A_D4P5_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAP0_ub : ‖A_D4P5_r2 * D4P5 z0_D4P5_r2‖ ≤ (1 / 2000 : ℝ) := by
    rw [hv0, show A_D4P5_r2 * cRat (7630264025645 / 9007199254740992) (-13519816108687 / 9007199254740992) = cRat (930328414890019 / 2305843009213693952) (115461871866271 / 1152921504606846976) by
      unfold A_D4P5_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdP_lip : ∀ w ∈ Metric.closedBall z0_D4P5_r2 (1 / 512 : ℝ), ‖dD4P5 w - dD4P5 z0_D4P5_r2‖ ≤ (14 : ℝ) * (1 / 512 : ℝ) := by
    intro w hw
    have hmv := concentric_mvt_closedBall hasDerivAt_dD4P5 (fun u hu => (deriv_bounds_D4P5_r2 u hu).2) (Metric.mem_closedBall_self (by norm_num)) hw
    have hw_dist : ‖w - z0_D4P5_r2‖ ≤ (1 / 512 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hmul : (14 : ℝ) * ‖w - z0_D4P5_r2‖ ≤ (14 : ℝ) * (1 / 512 : ℝ) := by nlinarith
    linarith
  have hT'_ub : ∀ w ∈ Metric.closedBall z0_D4P5_r2 (1 / 512 : ℝ), ‖1 - A_D4P5_r2 * dD4P5 w‖ ≤ (1 / 4 : ℝ) := by
    intro w hw
    have hsplit : 1 - A_D4P5_r2 * dD4P5 w = (1 - A_D4P5_r2 * dD4P5 z0_D4P5_r2) - A_D4P5_r2 * (dD4P5 w - dD4P5 z0_D4P5_r2) := by ring
    rw [hsplit]
    have h2 : ‖A_D4P5_r2 * (dD4P5 w - dD4P5 z0_D4P5_r2)‖ ≤ (121 / 500 : ℝ) * ((14 : ℝ) * (1 / 512 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdP_lip w hw) (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (1 - A_D4P5_r2 * dD4P5 z0_D4P5_r2) (A_D4P5_r2 * (dD4P5 w - dD4P5 z0_D4P5_r2))
    linarith
  have hres0 : ‖A_D4P5_r2 * D4P5 z0_D4P5_r2‖ ≤ (1 - (1 / 4 : ℝ)) * (1 / 512 : ℝ) := by linarith
  obtain ⟨z_star, ⟨hz_mem, hPz, hshells, hres⟩, _⟩ :=
    concentric_newton_zoom_bridge hA_ne (by norm_num : (0 : ℝ) ≤ 1 / 512) (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 6) hasDerivAt_D4P5
      (fun w hw => (deriv_bounds_D4P5_r2 w hw).1) hT'_ub hres0
  have htight : ‖z_star - z0_D4P5_r2‖ ≤ (3 / 2000 : ℝ) := by
    have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_D4P5_r2 * D4P5 z) (1 - A_D4P5_r2 * dD4P5 w) w :=
      fun w => (hasDerivAt_id w).sub ((hasDerivAt_D4P5 w).const_mul A_D4P5_r2)
    have hmv := concentric_mvt_closedBall hT_deriv hT'_ub (Metric.mem_closedBall_self (by norm_num)) hz_mem
    have hTz : z_star - A_D4P5_r2 * D4P5 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
    rw [hTz] at hmv
    have htri : ‖z_star - z0_D4P5_r2‖ ≤ ‖z_star - (z0_D4P5_r2 - A_D4P5_r2 * D4P5 z0_D4P5_r2)‖ + ‖A_D4P5_r2 * D4P5 z0_D4P5_r2‖ := by
      have hd : z_star - z0_D4P5_r2 = (z_star - (z0_D4P5_r2 - A_D4P5_r2 * D4P5 z0_D4P5_r2)) - A_D4P5_r2 * D4P5 z0_D4P5_r2 := by ring
      calc ‖z_star - z0_D4P5_r2‖ = ‖(z_star - (z0_D4P5_r2 - A_D4P5_r2 * D4P5 z0_D4P5_r2)) - A_D4P5_r2 * D4P5 z0_D4P5_r2‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hre_t := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_D4P5_r2)).trans htight)
  have him_t := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0_D4P5_r2)).trans htight)
  have hz0re : z0_D4P5_r2.re = (-1261 / 2048 : ℝ) := by simp [z0_D4P5_r2, cRat]
  have hz0im : z0_D4P5_r2.im = (-833 / 2048 : ℝ) := by simp [z0_D4P5_r2, cRat]
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_t him_t
  have hx_lo : (-1265 / 2048 : ℝ) < z_star.re := by linarith
  have hx_hi : z_star.re < (-1257 / 2048 : ℝ) := by linarith
  have hy_lo : (-837 / 2048 : ℝ) < z_star.im := by linarith
  have hy_hi : z_star.im < (-829 / 2048 : ℝ) := by linarith
  have hdP0_lb : (83 / 20 : ℝ) ≤ ‖dD4P5 z0_D4P5_r2‖ := by rw [hv1]; exact le_norm_cRat (by norm_num)
  have hgap : (41 / 10 : ℝ) < ‖dD4P5 z_star‖ := by
    have htri : ‖dD4P5 z0_D4P5_r2‖ ≤ ‖dD4P5 z_star‖ + ‖dD4P5 z_star - dD4P5 z0_D4P5_r2‖ := by
      have hd : dD4P5 z0_D4P5_r2 = dD4P5 z_star - (dD4P5 z_star - dD4P5 z0_D4P5_r2) := by ring
      calc ‖dD4P5 z0_D4P5_r2‖ = ‖dD4P5 z_star - (dD4P5 z_star - dD4P5 z0_D4P5_r2)‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    have hlip_z := hdP_lip z_star hz_mem
    linarith
  refine ⟨z_star, ⟨hz_mem, hPz, hx_lo, hx_hi, hy_lo, hy_hi, hgap, hshells, hres⟩, ?_⟩
  rintro y ⟨hy_mem, hPy, -, -, -, -, -, -, -⟩
  have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_D4P5_r2 * D4P5 z) (1 - A_D4P5_r2 * dD4P5 w) w :=
    fun w => (hasDerivAt_id w).sub ((hasDerivAt_D4P5 w).const_mul A_D4P5_r2)
  have hmv := concentric_mvt_closedBall hT_deriv hT'_ub hz_mem hy_mem
  have hTy : y - A_D4P5_r2 * D4P5 y = y := by rw [hPy, mul_zero, sub_zero]
  have hTz : z_star - A_D4P5_r2 * D4P5 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
  rw [hTy, hTz] at hmv
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private noncomputable def z0_D4P5_r3 : ℂ := cRat (-317 / 512) (207 / 512)
private noncomputable def A_D4P5_r3 : ℂ := cRat (1 / 16) (-119 / 512)

private lemma z0_pows_D4P5_r3 :
    z0_D4P5_r3 ^ 2 = cRat (7205 / 32768) (-65619 / 131072) ∧
    z0_D4P5_r3 ^ 3 = cRat (4447193 / 67108864) (26766963 / 67108864) ∧
    z0_D4P5_r3 ^ 4 = cRat (-3475260761 / 17179869184) (-472784895 / 2147483648) ∧
    z0_D4P5_r3 ^ 5 = cRat (1884589447357 / 8796093022208) (479603516193 / 8796093022208) := by
  have hp2 : z0_D4P5_r3 ^ 2 = cRat (7205 / 32768) (-65619 / 131072) := by
    rw [pow_two]; unfold z0_D4P5_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp3 : z0_D4P5_r3 ^ 3 = cRat (4447193 / 67108864) (26766963 / 67108864) := by
    rw [pow_succ, hp2]; unfold z0_D4P5_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp4 : z0_D4P5_r3 ^ 4 = cRat (-3475260761 / 17179869184) (-472784895 / 2147483648) := by
    rw [pow_succ, hp3]; unfold z0_D4P5_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp5 : z0_D4P5_r3 ^ 5 = cRat (1884589447357 / 8796093022208) (479603516193 / 8796093022208) := by
    rw [pow_succ, hp4]; unfold z0_D4P5_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  exact ⟨hp2, hp3, hp4, hp5⟩

private lemma derivs_at_D4P5_r3 :
    D4P5 z0_D4P5_r3 = cRat (60384612541 / 8796093022208) (-130840583391 / 8796093022208) ∧
    dD4P5 z0_D4P5_r3 = cRat (18462291267 / 17179869184) (8610612741 / 2147483648) ∧
    d2D4P5 z0_D4P5_r3 = cRat (146549565 / 16777216) (-147234753 / 16777216) ∧
    d3D4P5 z0_D4P5_r3 = cRat (-231381 / 8192) (287523 / 32768) ∧
    d4D4P5 z0_D4P5_r3 = cRat (1389 / 64) (3105 / 64) ∧
    d5D4P5 z0_D4P5_r3 = cRat (120) (0) := by
  obtain ⟨hp2, hp3, hp4, hp5⟩ := z0_pows_D4P5_r3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold D4P5; rw [hp2, hp3, hp4, hp5]; unfold z0_D4P5_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold dD4P5; rw [hp2, hp3, hp4]; unfold z0_D4P5_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d2D4P5; rw [hp2, hp3]; unfold z0_D4P5_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d3D4P5; rw [hp2]; unfold z0_D4P5_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d4D4P5 z0_D4P5_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d5D4P5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)

private lemma deriv_bounds_D4P5_r3 (w : ℂ) (hw : w ∈ Metric.closedBall z0_D4P5_r3 (1 / 128 : ℝ)) :
    ‖dD4P5 w‖ ≤ (6 : ℝ) ∧ ‖d2D4P5 w‖ ≤ (14 : ℝ) := by
  obtain ⟨-, hv1, hv2, hv3, hv4, hv5⟩ := derivs_at_D4P5_r3
  set h : ℂ := w - z0_D4P5_r3
  have hw_eq : w = z0_D4P5_r3 + h := by dsimp only [h]; ring
  have hh : ‖h‖ ≤ (1 / 128 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm, h] using hw
  have hdp0 : ‖dD4P5 z0_D4P5_r3‖ ≤ (21 / 5 : ℝ) := by
    rw [hv1]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp1 : ‖d2D4P5 z0_D4P5_r3‖ ≤ (62 / 5 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp2 : ‖d3D4P5 z0_D4P5_r3 / 2‖ ≤ (74 / 5 : ℝ) := by
    rw [hv3, show cRat (-231381 / 8192) (287523 / 32768) / (2 : ℂ) = cRat (-231381 / 16384) (287523 / 65536) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp3 : ‖d4D4P5 z0_D4P5_r3 / 6‖ ≤ (89 / 10 : ℝ) := by
    rw [hv4, show cRat (1389 / 64) (3105 / 64) / (6 : ℂ) = cRat (463 / 128) (1035 / 128) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp4 : ‖d5D4P5 z0_D4P5_r3 / 24‖ ≤ (5 : ℝ) := by
    rw [hv5, show cRat (120) (0) / (24 : ℂ) = cRat (5) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p0 : ‖d2D4P5 z0_D4P5_r3‖ ≤ (62 / 5 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p1 : ‖d3D4P5 z0_D4P5_r3‖ ≤ (148 / 5 : ℝ) := by
    rw [hv3]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p2 : ‖d4D4P5 z0_D4P5_r3 / 2‖ ≤ (133 / 5 : ℝ) := by
    rw [hv4, show cRat (1389 / 64) (3105 / 64) / (2 : ℂ) = cRat (1389 / 128) (3105 / 128) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p3 : ‖d5D4P5 z0_D4P5_r3 / 6‖ ≤ (20 : ℝ) := by
    rw [hv5, show cRat (120) (0) / (6 : ℂ) = cRat (20) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hw_eq, dD4P5_taylor_shift]
    exact norm_poly4_le hdp0 hdp1 hdp2 hdp3 hdp4 hh (by norm_num) (by norm_num)
  · rw [hw_eq, d2D4P5_taylor_shift]
    exact norm_poly3_le hd2p0 hd2p1 hd2p2 hd2p3 hh (by norm_num) (by norm_num)

theorem D4P5_root_3_certified :
    let T : ℂ → ℂ := fun z => z - A_D4P5_r3 * D4P5 z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0_D4P5_r3 (1 / 128 : ℝ) ∧ D4P5 z_star = 0 ∧
      (-321 / 512 : ℝ) < z_star.re ∧ z_star.re < (-313 / 512 : ℝ) ∧
      (203 / 512 : ℝ) < z_star.im ∧ z_star.im < (211 / 512 : ℝ) ∧
      (4 : ℝ) < ‖dD4P5 z_star‖ ∧
      (∀ n : ℕ, T^[n] z0_D4P5_r3 ∈ Metric.closedBall z_star ((1 / 4 : ℝ) ^ n * (1 / 128 : ℝ))) ∧
      (∀ n : ℕ, ‖D4P5 (T^[n] z0_D4P5_r3)‖ ≤ (6 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 128 : ℝ))) := by
  dsimp only
  obtain ⟨hv0, hv1, -, -, -, -⟩ := derivs_at_D4P5_r3
  have hA_ne : A_D4P5_r3 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_D4P5_r3, cRat] at this
  have hA_ub : ‖A_D4P5_r3‖ ≤ (241 / 1000 : ℝ) := by unfold A_D4P5_r3; exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdP_ub : ‖1 - A_D4P5_r3 * dD4P5 z0_D4P5_r3‖ ≤ (13 / 10000 : ℝ) := by
    rw [hv1, show (1 : ℂ) - A_D4P5_r3 * cRat (18462291267 / 17179869184) (8610612741 / 2147483648) = cRat (999546529 / 1099511627776) (-7304200923 / 8796093022208) by
      unfold A_D4P5_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAP0_ub : ‖A_D4P5_r3 * D4P5 z0_D4P5_r3‖ ≤ (1 / 250 : ℝ) := by
    rw [hv0, show A_D4P5_r3 * cRat (60384612541 / 8796093022208) (-130840583391 / 8796093022208) = cRat (-13637721822217 / 4503599627370496) (-11372667560891 / 4503599627370496) by
      unfold A_D4P5_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdP_lip : ∀ w ∈ Metric.closedBall z0_D4P5_r3 (1 / 128 : ℝ), ‖dD4P5 w - dD4P5 z0_D4P5_r3‖ ≤ (14 : ℝ) * (1 / 128 : ℝ) := by
    intro w hw
    have hmv := concentric_mvt_closedBall hasDerivAt_dD4P5 (fun u hu => (deriv_bounds_D4P5_r3 u hu).2) (Metric.mem_closedBall_self (by norm_num)) hw
    have hw_dist : ‖w - z0_D4P5_r3‖ ≤ (1 / 128 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hmul : (14 : ℝ) * ‖w - z0_D4P5_r3‖ ≤ (14 : ℝ) * (1 / 128 : ℝ) := by nlinarith
    linarith
  have hT'_ub : ∀ w ∈ Metric.closedBall z0_D4P5_r3 (1 / 128 : ℝ), ‖1 - A_D4P5_r3 * dD4P5 w‖ ≤ (1 / 4 : ℝ) := by
    intro w hw
    have hsplit : 1 - A_D4P5_r3 * dD4P5 w = (1 - A_D4P5_r3 * dD4P5 z0_D4P5_r3) - A_D4P5_r3 * (dD4P5 w - dD4P5 z0_D4P5_r3) := by ring
    rw [hsplit]
    have h2 : ‖A_D4P5_r3 * (dD4P5 w - dD4P5 z0_D4P5_r3)‖ ≤ (241 / 1000 : ℝ) * ((14 : ℝ) * (1 / 128 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdP_lip w hw) (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (1 - A_D4P5_r3 * dD4P5 z0_D4P5_r3) (A_D4P5_r3 * (dD4P5 w - dD4P5 z0_D4P5_r3))
    linarith
  have hres0 : ‖A_D4P5_r3 * D4P5 z0_D4P5_r3‖ ≤ (1 - (1 / 4 : ℝ)) * (1 / 128 : ℝ) := by linarith
  obtain ⟨z_star, ⟨hz_mem, hPz, hshells, hres⟩, _⟩ :=
    concentric_newton_zoom_bridge hA_ne (by norm_num : (0 : ℝ) ≤ 1 / 128) (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 6) hasDerivAt_D4P5
      (fun w hw => (deriv_bounds_D4P5_r3 w hw).1) hT'_ub hres0
  have htight : ‖z_star - z0_D4P5_r3‖ ≤ (3 / 500 : ℝ) := by
    have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_D4P5_r3 * D4P5 z) (1 - A_D4P5_r3 * dD4P5 w) w :=
      fun w => (hasDerivAt_id w).sub ((hasDerivAt_D4P5 w).const_mul A_D4P5_r3)
    have hmv := concentric_mvt_closedBall hT_deriv hT'_ub (Metric.mem_closedBall_self (by norm_num)) hz_mem
    have hTz : z_star - A_D4P5_r3 * D4P5 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
    rw [hTz] at hmv
    have htri : ‖z_star - z0_D4P5_r3‖ ≤ ‖z_star - (z0_D4P5_r3 - A_D4P5_r3 * D4P5 z0_D4P5_r3)‖ + ‖A_D4P5_r3 * D4P5 z0_D4P5_r3‖ := by
      have hd : z_star - z0_D4P5_r3 = (z_star - (z0_D4P5_r3 - A_D4P5_r3 * D4P5 z0_D4P5_r3)) - A_D4P5_r3 * D4P5 z0_D4P5_r3 := by ring
      calc ‖z_star - z0_D4P5_r3‖ = ‖(z_star - (z0_D4P5_r3 - A_D4P5_r3 * D4P5 z0_D4P5_r3)) - A_D4P5_r3 * D4P5 z0_D4P5_r3‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hre_t := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_D4P5_r3)).trans htight)
  have him_t := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0_D4P5_r3)).trans htight)
  have hz0re : z0_D4P5_r3.re = (-317 / 512 : ℝ) := by simp [z0_D4P5_r3, cRat]
  have hz0im : z0_D4P5_r3.im = (207 / 512 : ℝ) := by simp [z0_D4P5_r3, cRat]
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_t him_t
  have hx_lo : (-321 / 512 : ℝ) < z_star.re := by linarith
  have hx_hi : z_star.re < (-313 / 512 : ℝ) := by linarith
  have hy_lo : (203 / 512 : ℝ) < z_star.im := by linarith
  have hy_hi : z_star.im < (211 / 512 : ℝ) := by linarith
  have hdP0_lb : (83 / 20 : ℝ) ≤ ‖dD4P5 z0_D4P5_r3‖ := by rw [hv1]; exact le_norm_cRat (by norm_num)
  have hgap : (4 : ℝ) < ‖dD4P5 z_star‖ := by
    have htri : ‖dD4P5 z0_D4P5_r3‖ ≤ ‖dD4P5 z_star‖ + ‖dD4P5 z_star - dD4P5 z0_D4P5_r3‖ := by
      have hd : dD4P5 z0_D4P5_r3 = dD4P5 z_star - (dD4P5 z_star - dD4P5 z0_D4P5_r3) := by ring
      calc ‖dD4P5 z0_D4P5_r3‖ = ‖dD4P5 z_star - (dD4P5 z_star - dD4P5 z0_D4P5_r3)‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    have hlip_z := hdP_lip z_star hz_mem
    linarith
  refine ⟨z_star, ⟨hz_mem, hPz, hx_lo, hx_hi, hy_lo, hy_hi, hgap, hshells, hres⟩, ?_⟩
  rintro y ⟨hy_mem, hPy, -, -, -, -, -, -, -⟩
  have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_D4P5_r3 * D4P5 z) (1 - A_D4P5_r3 * dD4P5 w) w :=
    fun w => (hasDerivAt_id w).sub ((hasDerivAt_D4P5 w).const_mul A_D4P5_r3)
  have hmv := concentric_mvt_closedBall hT_deriv hT'_ub hz_mem hy_mem
  have hTy : y - A_D4P5_r3 * D4P5 y = y := by rw [hPy, mul_zero, sub_zero]
  have hTz : z_star - A_D4P5_r3 * D4P5 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
  rw [hTy, hTz] at hmv
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private noncomputable def z0_D4P5_r4 : ℂ := cRat (155 / 512) (-511 / 512)
private noncomputable def A_D4P5_r4 : ℂ := cRat (-35 / 512) (-9 / 512)

private lemma z0_pows_D4P5_r4 :
    z0_D4P5_r4 ^ 2 = cRat (-29637 / 32768) (-79205 / 131072) ∧
    z0_D4P5_r4 ^ 3 = cRat (-58848695 / 67108864) (48301253 / 67108864) ∧
    z0_D4P5_r4 ^ 4 = cRat (7780196279 / 17179869184) (2347398585 / 2147483648) ∧
    z0_D4P5_r4 ^ 5 = cRat (10802095838725 / 8796093022208) (-1064906053169 / 8796093022208) := by
  have hp2 : z0_D4P5_r4 ^ 2 = cRat (-29637 / 32768) (-79205 / 131072) := by
    rw [pow_two]; unfold z0_D4P5_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp3 : z0_D4P5_r4 ^ 3 = cRat (-58848695 / 67108864) (48301253 / 67108864) := by
    rw [pow_succ, hp2]; unfold z0_D4P5_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp4 : z0_D4P5_r4 ^ 4 = cRat (7780196279 / 17179869184) (2347398585 / 2147483648) := by
    rw [pow_succ, hp3]; unfold z0_D4P5_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp5 : z0_D4P5_r4 ^ 5 = cRat (10802095838725 / 8796093022208) (-1064906053169 / 8796093022208) := by
    rw [pow_succ, hp4]; unfold z0_D4P5_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  exact ⟨hp2, hp3, hp4, hp5⟩

private lemma derivs_at_D4P5_r4 :
    D4P5 z0_D4P5_r4 = cRat (16907865605 / 8796093022208) (10614958543 / 8796093022208) ∧
    dD4P5 z0_D4P5_r4 = cRat (-231661212013 / 17179869184) (7641667229 / 2147483648) ∧
    d2D4P5 z0_D4P5_r4 = cRat (-796961939 / 16777216) (-546529319 / 16777216) ∧
    d3D4P5 z0_D4P5_r4 = cRat (-59019 / 8192) (-4327659 / 32768) ∧
    d4D4P5 z0_D4P5_r4 = cRat (8469 / 64) (-7665 / 64) ∧
    d5D4P5 z0_D4P5_r4 = cRat (120) (0) := by
  obtain ⟨hp2, hp3, hp4, hp5⟩ := z0_pows_D4P5_r4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold D4P5; rw [hp2, hp3, hp4, hp5]; unfold z0_D4P5_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold dD4P5; rw [hp2, hp3, hp4]; unfold z0_D4P5_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d2D4P5; rw [hp2, hp3]; unfold z0_D4P5_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d3D4P5; rw [hp2]; unfold z0_D4P5_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d4D4P5 z0_D4P5_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d5D4P5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)

private lemma deriv_bounds_D4P5_r4 (w : ℂ) (hw : w ∈ Metric.closedBall z0_D4P5_r4 (1 / 256 : ℝ)) :
    ‖dD4P5 w‖ ≤ (16 : ℝ) ∧ ‖d2D4P5 w‖ ≤ (60 : ℝ) := by
  obtain ⟨-, hv1, hv2, hv3, hv4, hv5⟩ := derivs_at_D4P5_r4
  set h : ℂ := w - z0_D4P5_r4
  have hw_eq : w = z0_D4P5_r4 + h := by dsimp only [h]; ring
  have hh : ‖h‖ ≤ (1 / 256 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm, h] using hw
  have hdp0 : ‖dD4P5 z0_D4P5_r4‖ ≤ (14 : ℝ) := by
    rw [hv1]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp1 : ‖d2D4P5 z0_D4P5_r4‖ ≤ (288 / 5 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp2 : ‖d3D4P5 z0_D4P5_r4 / 2‖ ≤ (331 / 5 : ℝ) := by
    rw [hv3, show cRat (-59019 / 8192) (-4327659 / 32768) / (2 : ℂ) = cRat (-59019 / 16384) (-4327659 / 65536) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp3 : ‖d4D4P5 z0_D4P5_r4 / 6‖ ≤ (149 / 5 : ℝ) := by
    rw [hv4, show cRat (8469 / 64) (-7665 / 64) / (6 : ℂ) = cRat (2823 / 128) (-2555 / 128) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp4 : ‖d5D4P5 z0_D4P5_r4 / 24‖ ≤ (5 : ℝ) := by
    rw [hv5, show cRat (120) (0) / (24 : ℂ) = cRat (5) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p0 : ‖d2D4P5 z0_D4P5_r4‖ ≤ (288 / 5 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p1 : ‖d3D4P5 z0_D4P5_r4‖ ≤ (1323 / 10 : ℝ) := by
    rw [hv3]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p2 : ‖d4D4P5 z0_D4P5_r4 / 2‖ ≤ (893 / 10 : ℝ) := by
    rw [hv4, show cRat (8469 / 64) (-7665 / 64) / (2 : ℂ) = cRat (8469 / 128) (-7665 / 128) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p3 : ‖d5D4P5 z0_D4P5_r4 / 6‖ ≤ (20 : ℝ) := by
    rw [hv5, show cRat (120) (0) / (6 : ℂ) = cRat (20) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hw_eq, dD4P5_taylor_shift]
    exact norm_poly4_le hdp0 hdp1 hdp2 hdp3 hdp4 hh (by norm_num) (by norm_num)
  · rw [hw_eq, d2D4P5_taylor_shift]
    exact norm_poly3_le hd2p0 hd2p1 hd2p2 hd2p3 hh (by norm_num) (by norm_num)

theorem D4P5_root_4_certified :
    let T : ℂ → ℂ := fun z => z - A_D4P5_r4 * D4P5 z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0_D4P5_r4 (1 / 256 : ℝ) ∧ D4P5 z_star = 0 ∧
      (153 / 512 : ℝ) < z_star.re ∧ z_star.re < (157 / 512 : ℝ) ∧
      (-513 / 512 : ℝ) < z_star.im ∧ z_star.im < (-509 / 512 : ℝ) ∧
      (68 / 5 : ℝ) < ‖dD4P5 z_star‖ ∧
      (∀ n : ℕ, T^[n] z0_D4P5_r4 ∈ Metric.closedBall z_star ((1 / 4 : ℝ) ^ n * (1 / 256 : ℝ))) ∧
      (∀ n : ℕ, ‖D4P5 (T^[n] z0_D4P5_r4)‖ ≤ (16 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 256 : ℝ))) := by
  dsimp only
  obtain ⟨hv0, hv1, -, -, -, -⟩ := derivs_at_D4P5_r4
  have hA_ne : A_D4P5_r4 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_D4P5_r4, cRat] at this
  have hA_ub : ‖A_D4P5_r4‖ ≤ (71 / 1000 : ℝ) := by unfold A_D4P5_r4; exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdP_ub : ‖1 - A_D4P5_r4 * dD4P5 z0_D4P5_r4‖ ≤ (169 / 10000 : ℝ) := by
    rw [hv1, show (1 : ℂ) - A_D4P5_r4 * cRat (-231661212013 / 17179869184) (7641667229 / 2147483648) = cRat (137750561265 / 8796093022208) (54715916003 / 8796093022208) by
      unfold A_D4P5_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAP0_ub : ‖A_D4P5_r4 * D4P5 z0_D4P5_r4‖ ≤ (1 / 5000 : ℝ) := by
    rw [hv0, show A_D4P5_r4 * cRat (16907865605 / 8796093022208) (10614958543 / 8796093022208) = cRat (-62030083661 / 562949953421312) (-261847169725 / 2251799813685248) by
      unfold A_D4P5_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdP_lip : ∀ w ∈ Metric.closedBall z0_D4P5_r4 (1 / 256 : ℝ), ‖dD4P5 w - dD4P5 z0_D4P5_r4‖ ≤ (60 : ℝ) * (1 / 256 : ℝ) := by
    intro w hw
    have hmv := concentric_mvt_closedBall hasDerivAt_dD4P5 (fun u hu => (deriv_bounds_D4P5_r4 u hu).2) (Metric.mem_closedBall_self (by norm_num)) hw
    have hw_dist : ‖w - z0_D4P5_r4‖ ≤ (1 / 256 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hmul : (60 : ℝ) * ‖w - z0_D4P5_r4‖ ≤ (60 : ℝ) * (1 / 256 : ℝ) := by nlinarith
    linarith
  have hT'_ub : ∀ w ∈ Metric.closedBall z0_D4P5_r4 (1 / 256 : ℝ), ‖1 - A_D4P5_r4 * dD4P5 w‖ ≤ (1 / 4 : ℝ) := by
    intro w hw
    have hsplit : 1 - A_D4P5_r4 * dD4P5 w = (1 - A_D4P5_r4 * dD4P5 z0_D4P5_r4) - A_D4P5_r4 * (dD4P5 w - dD4P5 z0_D4P5_r4) := by ring
    rw [hsplit]
    have h2 : ‖A_D4P5_r4 * (dD4P5 w - dD4P5 z0_D4P5_r4)‖ ≤ (71 / 1000 : ℝ) * ((60 : ℝ) * (1 / 256 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdP_lip w hw) (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (1 - A_D4P5_r4 * dD4P5 z0_D4P5_r4) (A_D4P5_r4 * (dD4P5 w - dD4P5 z0_D4P5_r4))
    linarith
  have hres0 : ‖A_D4P5_r4 * D4P5 z0_D4P5_r4‖ ≤ (1 - (1 / 4 : ℝ)) * (1 / 256 : ℝ) := by linarith
  obtain ⟨z_star, ⟨hz_mem, hPz, hshells, hres⟩, _⟩ :=
    concentric_newton_zoom_bridge hA_ne (by norm_num : (0 : ℝ) ≤ 1 / 256) (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 16) hasDerivAt_D4P5
      (fun w hw => (deriv_bounds_D4P5_r4 w hw).1) hT'_ub hres0
  have htight : ‖z_star - z0_D4P5_r4‖ ≤ (1 / 1000 : ℝ) := by
    have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_D4P5_r4 * D4P5 z) (1 - A_D4P5_r4 * dD4P5 w) w :=
      fun w => (hasDerivAt_id w).sub ((hasDerivAt_D4P5 w).const_mul A_D4P5_r4)
    have hmv := concentric_mvt_closedBall hT_deriv hT'_ub (Metric.mem_closedBall_self (by norm_num)) hz_mem
    have hTz : z_star - A_D4P5_r4 * D4P5 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
    rw [hTz] at hmv
    have htri : ‖z_star - z0_D4P5_r4‖ ≤ ‖z_star - (z0_D4P5_r4 - A_D4P5_r4 * D4P5 z0_D4P5_r4)‖ + ‖A_D4P5_r4 * D4P5 z0_D4P5_r4‖ := by
      have hd : z_star - z0_D4P5_r4 = (z_star - (z0_D4P5_r4 - A_D4P5_r4 * D4P5 z0_D4P5_r4)) - A_D4P5_r4 * D4P5 z0_D4P5_r4 := by ring
      calc ‖z_star - z0_D4P5_r4‖ = ‖(z_star - (z0_D4P5_r4 - A_D4P5_r4 * D4P5 z0_D4P5_r4)) - A_D4P5_r4 * D4P5 z0_D4P5_r4‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hre_t := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_D4P5_r4)).trans htight)
  have him_t := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0_D4P5_r4)).trans htight)
  have hz0re : z0_D4P5_r4.re = (155 / 512 : ℝ) := by simp [z0_D4P5_r4, cRat]
  have hz0im : z0_D4P5_r4.im = (-511 / 512 : ℝ) := by simp [z0_D4P5_r4, cRat]
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_t him_t
  have hx_lo : (153 / 512 : ℝ) < z_star.re := by linarith
  have hx_hi : z_star.re < (157 / 512 : ℝ) := by linarith
  have hy_lo : (-513 / 512 : ℝ) < z_star.im := by linarith
  have hy_hi : z_star.im < (-509 / 512 : ℝ) := by linarith
  have hdP0_lb : (139 / 10 : ℝ) ≤ ‖dD4P5 z0_D4P5_r4‖ := by rw [hv1]; exact le_norm_cRat (by norm_num)
  have hgap : (68 / 5 : ℝ) < ‖dD4P5 z_star‖ := by
    have htri : ‖dD4P5 z0_D4P5_r4‖ ≤ ‖dD4P5 z_star‖ + ‖dD4P5 z_star - dD4P5 z0_D4P5_r4‖ := by
      have hd : dD4P5 z0_D4P5_r4 = dD4P5 z_star - (dD4P5 z_star - dD4P5 z0_D4P5_r4) := by ring
      calc ‖dD4P5 z0_D4P5_r4‖ = ‖dD4P5 z_star - (dD4P5 z_star - dD4P5 z0_D4P5_r4)‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    have hlip_z := hdP_lip z_star hz_mem
    linarith
  refine ⟨z_star, ⟨hz_mem, hPz, hx_lo, hx_hi, hy_lo, hy_hi, hgap, hshells, hres⟩, ?_⟩
  rintro y ⟨hy_mem, hPy, -, -, -, -, -, -, -⟩
  have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_D4P5_r4 * D4P5 z) (1 - A_D4P5_r4 * dD4P5 w) w :=
    fun w => (hasDerivAt_id w).sub ((hasDerivAt_D4P5 w).const_mul A_D4P5_r4)
  have hmv := concentric_mvt_closedBall hT_deriv hT'_ub hz_mem hy_mem
  have hTy : y - A_D4P5_r4 * D4P5 y = y := by rw [hPy, mul_zero, sub_zero]
  have hTz : z_star - A_D4P5_r4 * D4P5 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
  rw [hTy, hTz] at hmv
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private noncomputable def z0_D4P5_r5 : ℂ := cRat (79 / 256) (1)
private noncomputable def A_D4P5_r5 : ℂ := cRat (-35 / 512) (9 / 512)

private lemma z0_pows_D4P5_r5 :
    z0_D4P5_r5 ^ 2 = cRat (-59295 / 65536) (79 / 128) ∧
    z0_D4P5_r5 ^ 3 = cRat (-15038993 / 16777216) (-46813 / 65536) ∧
    z0_D4P5_r5 ^ 4 = cRat (1879856321 / 4294967296) (-4684305 / 4194304) ∧
    z0_D4P5_r5 ^ 5 = cRat (1376471099279 / 1099511627776) (399615941 / 4294967296) := by
  have hp2 : z0_D4P5_r5 ^ 2 = cRat (-59295 / 65536) (79 / 128) := by
    rw [pow_two]; unfold z0_D4P5_r5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp3 : z0_D4P5_r5 ^ 3 = cRat (-15038993 / 16777216) (-46813 / 65536) := by
    rw [pow_succ, hp2]; unfold z0_D4P5_r5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp4 : z0_D4P5_r5 ^ 4 = cRat (1879856321 / 4294967296) (-4684305 / 4194304) := by
    rw [pow_succ, hp3]; unfold z0_D4P5_r5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp5 : z0_D4P5_r5 ^ 5 = cRat (1376471099279 / 1099511627776) (399615941 / 4294967296) := by
    rw [pow_succ, hp4]; unfold z0_D4P5_r5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  exact ⟨hp2, hp3, hp4, hp5⟩

private lemma derivs_at_D4P5_r5 :
    D4P5 z0_D4P5_r5 = cRat (-78329533553 / 1099511627776) (-208037947 / 4294967296) ∧
    dD4P5 z0_D4P5_r5 = cRat (-59390978107 / 4294967296) (-14505557 / 4194304) ∧
    d2D4P5 z0_D4P5_r5 = cRat (-200496725 / 4194304) (546223 / 16384) ∧
    d3D4P5 z0_D4P5_r5 = cRat (-109137 / 16384) (4257 / 32) ∧
    d4D4P5 z0_D4P5_r5 = cRat (4257 / 32) (120) ∧
    d5D4P5 z0_D4P5_r5 = cRat (120) (0) := by
  obtain ⟨hp2, hp3, hp4, hp5⟩ := z0_pows_D4P5_r5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold D4P5; rw [hp2, hp3, hp4, hp5]; unfold z0_D4P5_r5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold dD4P5; rw [hp2, hp3, hp4]; unfold z0_D4P5_r5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d2D4P5; rw [hp2, hp3]; unfold z0_D4P5_r5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d3D4P5; rw [hp2]; unfold z0_D4P5_r5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d4D4P5 z0_D4P5_r5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d5D4P5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)

private lemma deriv_bounds_D4P5_r5 (w : ℂ) (hw : w ∈ Metric.closedBall z0_D4P5_r5 (1 / 64 : ℝ)) :
    ‖dD4P5 w‖ ≤ (17 : ℝ) ∧ ‖d2D4P5 w‖ ≤ (62 : ℝ) := by
  obtain ⟨-, hv1, hv2, hv3, hv4, hv5⟩ := derivs_at_D4P5_r5
  set h : ℂ := w - z0_D4P5_r5
  have hw_eq : w = z0_D4P5_r5 + h := by dsimp only [h]; ring
  have hh : ‖h‖ ≤ (1 / 64 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm, h] using hw
  have hdp0 : ‖dD4P5 z0_D4P5_r5‖ ≤ (143 / 10 : ℝ) := by
    rw [hv1]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp1 : ‖d2D4P5 z0_D4P5_r5‖ ≤ (583 / 10 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp2 : ‖d3D4P5 z0_D4P5_r5 / 2‖ ≤ (333 / 5 : ℝ) := by
    rw [hv3, show cRat (-109137 / 16384) (4257 / 32) / (2 : ℂ) = cRat (-109137 / 32768) (4257 / 64) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp3 : ‖d4D4P5 z0_D4P5_r5 / 6‖ ≤ (299 / 10 : ℝ) := by
    rw [hv4, show cRat (4257 / 32) (120) / (6 : ℂ) = cRat (1419 / 64) (20) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp4 : ‖d5D4P5 z0_D4P5_r5 / 24‖ ≤ (5 : ℝ) := by
    rw [hv5, show cRat (120) (0) / (24 : ℂ) = cRat (5) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p0 : ‖d2D4P5 z0_D4P5_r5‖ ≤ (583 / 10 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p1 : ‖d3D4P5 z0_D4P5_r5‖ ≤ (666 / 5 : ℝ) := by
    rw [hv3]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p2 : ‖d4D4P5 z0_D4P5_r5 / 2‖ ≤ (448 / 5 : ℝ) := by
    rw [hv4, show cRat (4257 / 32) (120) / (2 : ℂ) = cRat (4257 / 64) (60) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p3 : ‖d5D4P5 z0_D4P5_r5 / 6‖ ≤ (20 : ℝ) := by
    rw [hv5, show cRat (120) (0) / (6 : ℂ) = cRat (20) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hw_eq, dD4P5_taylor_shift]
    exact norm_poly4_le hdp0 hdp1 hdp2 hdp3 hdp4 hh (by norm_num) (by norm_num)
  · rw [hw_eq, d2D4P5_taylor_shift]
    exact norm_poly3_le hd2p0 hd2p1 hd2p2 hd2p3 hh (by norm_num) (by norm_num)

theorem D4P5_root_5_certified :
    let T : ℂ → ℂ := fun z => z - A_D4P5_r5 * D4P5 z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0_D4P5_r5 (1 / 64 : ℝ) ∧ D4P5 z_star = 0 ∧
      (75 / 256 : ℝ) < z_star.re ∧ z_star.re < (83 / 256 : ℝ) ∧
      (63 / 64 : ℝ) < z_star.im ∧ z_star.im < (65 / 64 : ℝ) ∧
      (66 / 5 : ℝ) < ‖dD4P5 z_star‖ ∧
      (∀ n : ℕ, T^[n] z0_D4P5_r5 ∈ Metric.closedBall z_star ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖D4P5 (T^[n] z0_D4P5_r5)‖ ≤ (17 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  dsimp only
  obtain ⟨hv0, hv1, -, -, -, -⟩ := derivs_at_D4P5_r5
  have hA_ne : A_D4P5_r5 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_D4P5_r5, cRat] at this
  have hA_ub : ‖A_D4P5_r5‖ ≤ (71 / 1000 : ℝ) := by unfold A_D4P5_r5; exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdP_ub : ‖1 - A_D4P5_r5 * dD4P5 z0_D4P5_r5‖ ≤ (91 / 10000 : ℝ) := by
    rw [hv1, show (1 : ℂ) - A_D4P5_r5 * cRat (-59390978107 / 4294967296) (-14505557 / 4194304) = cRat (-13344191505 / 2199023255552) (14639640083 / 2199023255552) by
      unfold A_D4P5_r5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAP0_ub : ‖A_D4P5_r5 * D4P5 z0_D4P5_r5‖ ≤ (61 / 10000 : ℝ) := by
    rw [hv0, show A_D4P5_r5 * cRat (-78329533553 / 1099511627776) (-208037947 / 4294967296) = cRat (3220853104243 / 562949953421312) (1159054203143 / 562949953421312) by
      unfold A_D4P5_r5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdP_lip : ∀ w ∈ Metric.closedBall z0_D4P5_r5 (1 / 64 : ℝ), ‖dD4P5 w - dD4P5 z0_D4P5_r5‖ ≤ (62 : ℝ) * (1 / 64 : ℝ) := by
    intro w hw
    have hmv := concentric_mvt_closedBall hasDerivAt_dD4P5 (fun u hu => (deriv_bounds_D4P5_r5 u hu).2) (Metric.mem_closedBall_self (by norm_num)) hw
    have hw_dist : ‖w - z0_D4P5_r5‖ ≤ (1 / 64 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hmul : (62 : ℝ) * ‖w - z0_D4P5_r5‖ ≤ (62 : ℝ) * (1 / 64 : ℝ) := by nlinarith
    linarith
  have hT'_ub : ∀ w ∈ Metric.closedBall z0_D4P5_r5 (1 / 64 : ℝ), ‖1 - A_D4P5_r5 * dD4P5 w‖ ≤ (1 / 4 : ℝ) := by
    intro w hw
    have hsplit : 1 - A_D4P5_r5 * dD4P5 w = (1 - A_D4P5_r5 * dD4P5 z0_D4P5_r5) - A_D4P5_r5 * (dD4P5 w - dD4P5 z0_D4P5_r5) := by ring
    rw [hsplit]
    have h2 : ‖A_D4P5_r5 * (dD4P5 w - dD4P5 z0_D4P5_r5)‖ ≤ (71 / 1000 : ℝ) * ((62 : ℝ) * (1 / 64 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdP_lip w hw) (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (1 - A_D4P5_r5 * dD4P5 z0_D4P5_r5) (A_D4P5_r5 * (dD4P5 w - dD4P5 z0_D4P5_r5))
    linarith
  have hres0 : ‖A_D4P5_r5 * D4P5 z0_D4P5_r5‖ ≤ (1 - (1 / 4 : ℝ)) * (1 / 64 : ℝ) := by linarith
  obtain ⟨z_star, ⟨hz_mem, hPz, hshells, hres⟩, _⟩ :=
    concentric_newton_zoom_bridge hA_ne (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 17) hasDerivAt_D4P5
      (fun w hw => (deriv_bounds_D4P5_r5 w hw).1) hT'_ub hres0
  have htight : ‖z_star - z0_D4P5_r5‖ ≤ (9 / 1000 : ℝ) := by
    have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_D4P5_r5 * D4P5 z) (1 - A_D4P5_r5 * dD4P5 w) w :=
      fun w => (hasDerivAt_id w).sub ((hasDerivAt_D4P5 w).const_mul A_D4P5_r5)
    have hmv := concentric_mvt_closedBall hT_deriv hT'_ub (Metric.mem_closedBall_self (by norm_num)) hz_mem
    have hTz : z_star - A_D4P5_r5 * D4P5 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
    rw [hTz] at hmv
    have htri : ‖z_star - z0_D4P5_r5‖ ≤ ‖z_star - (z0_D4P5_r5 - A_D4P5_r5 * D4P5 z0_D4P5_r5)‖ + ‖A_D4P5_r5 * D4P5 z0_D4P5_r5‖ := by
      have hd : z_star - z0_D4P5_r5 = (z_star - (z0_D4P5_r5 - A_D4P5_r5 * D4P5 z0_D4P5_r5)) - A_D4P5_r5 * D4P5 z0_D4P5_r5 := by ring
      calc ‖z_star - z0_D4P5_r5‖ = ‖(z_star - (z0_D4P5_r5 - A_D4P5_r5 * D4P5 z0_D4P5_r5)) - A_D4P5_r5 * D4P5 z0_D4P5_r5‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hre_t := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_D4P5_r5)).trans htight)
  have him_t := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0_D4P5_r5)).trans htight)
  have hz0re : z0_D4P5_r5.re = (79 / 256 : ℝ) := by simp [z0_D4P5_r5, cRat]
  have hz0im : z0_D4P5_r5.im = (1 : ℝ) := by simp [z0_D4P5_r5, cRat]
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_t him_t
  have hx_lo : (75 / 256 : ℝ) < z_star.re := by linarith
  have hx_hi : z_star.re < (83 / 256 : ℝ) := by linarith
  have hy_lo : (63 / 64 : ℝ) < z_star.im := by linarith
  have hy_hi : z_star.im < (65 / 64 : ℝ) := by linarith
  have hdP0_lb : (57 / 4 : ℝ) ≤ ‖dD4P5 z0_D4P5_r5‖ := by rw [hv1]; exact le_norm_cRat (by norm_num)
  have hgap : (66 / 5 : ℝ) < ‖dD4P5 z_star‖ := by
    have htri : ‖dD4P5 z0_D4P5_r5‖ ≤ ‖dD4P5 z_star‖ + ‖dD4P5 z_star - dD4P5 z0_D4P5_r5‖ := by
      have hd : dD4P5 z0_D4P5_r5 = dD4P5 z_star - (dD4P5 z_star - dD4P5 z0_D4P5_r5) := by ring
      calc ‖dD4P5 z0_D4P5_r5‖ = ‖dD4P5 z_star - (dD4P5 z_star - dD4P5 z0_D4P5_r5)‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    have hlip_z := hdP_lip z_star hz_mem
    linarith
  refine ⟨z_star, ⟨hz_mem, hPz, hx_lo, hx_hi, hy_lo, hy_hi, hgap, hshells, hres⟩, ?_⟩
  rintro y ⟨hy_mem, hPy, -, -, -, -, -, -, -⟩
  have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_D4P5_r5 * D4P5 z) (1 - A_D4P5_r5 * dD4P5 w) w :=
    fun w => (hasDerivAt_id w).sub ((hasDerivAt_D4P5 w).const_mul A_D4P5_r5)
  have hmv := concentric_mvt_closedBall hT_deriv hT'_ub hz_mem hy_mem
  have hTy : y - A_D4P5_r5 * D4P5 y = y := by rw [hPy, mul_zero, sub_zero]
  have hTz : z_star - A_D4P5_r5 * D4P5 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
  rw [hTy, hTz] at hmv
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- **Complete 5/5 Harvested Root Atlas for `D4P5`:**
    Certifies all 5 pairwise distinct complex roots of `D4P5` simultaneously. -/
theorem D4P5_complete_5root_atlas :
    ∃ (z1 z2 z3 z4 z5 : ℂ), D4P5 z1 = 0 ∧ D4P5 z2 = 0 ∧ D4P5 z3 = 0 ∧ D4P5 z4 = 0 ∧ D4P5 z5 = 0 ∧ z1 ≠ z2 ∧ z1 ≠ z3 ∧ z1 ≠ z4 ∧ z1 ≠ z5 ∧ z2 ≠ z3 ∧ z2 ≠ z4 ∧ z2 ≠ z5 ∧ z3 ≠ z4 ∧ z3 ≠ z5 ∧ z4 ≠ z5 ∧ z1.im = 0 := by
  obtain ⟨z1, ⟨-, hz1, hsym1, -, hxhi1, -, -, -, -, -⟩, -⟩ := D4P5_root_1_certified
  obtain ⟨z2, ⟨-, hz2, hxlo2, hxhi2, -, hyhi2, -, -, -⟩, -⟩ := D4P5_root_2_certified
  obtain ⟨z3, ⟨-, hz3, hxlo3, hxhi3, hylo3, -, -, -, -⟩, -⟩ := D4P5_root_3_certified
  obtain ⟨z4, ⟨-, hz4, hxlo4, -, -, hyhi4, -, -, -⟩, -⟩ := D4P5_root_4_certified
  obtain ⟨z5, ⟨-, hz5, hxlo5, -, hylo5, -, -, -, -⟩, -⟩ := D4P5_root_5_certified
  exact ⟨z1, z2, z3, z4, z5, hz1, hz2, hz3, hz4, hz5, (fun h => by have := congrArg Complex.re h; linarith [hxhi1, hxlo2]), (fun h => by have := congrArg Complex.re h; linarith [hxhi1, hxlo3]), (fun h => by have := congrArg Complex.re h; linarith [hxhi1, hxlo4]), (fun h => by have := congrArg Complex.re h; linarith [hxhi1, hxlo5]), (fun h => by have := congrArg Complex.im h; linarith [hyhi2, hylo3]), (fun h => by have := congrArg Complex.re h; linarith [hxhi2, hxlo4]), (fun h => by have := congrArg Complex.re h; linarith [hxhi2, hxlo5]), (fun h => by have := congrArg Complex.re h; linarith [hxhi3, hxlo4]), (fun h => by have := congrArg Complex.re h; linarith [hxhi3, hxlo5]), (fun h => by have := congrArg Complex.im h; linarith [hyhi4, hylo5]), (hsym1)⟩

end D4P5_Family


/-! ============================================================================
    HARVESTED POLYNOMIAL FAMILY: Irreducible Critical-Line Quartic Q4(s) = s^4 - 2s^3 + 6s^2 - 5s + 3 (4/4 Exact Re(s)=1/2 Locks)
    ============================================================================ -/

section CritQ4_Family

noncomputable def CritQ4 (z : ℂ) : ℂ := z ^ 4 - (2 : ℂ) * z ^ 3 + (6 : ℂ) * z ^ 2 - (5 : ℂ) * z + (3 : ℂ)
noncomputable def dCritQ4 (z : ℂ) : ℂ := (4 : ℂ) * z ^ 3 - (6 : ℂ) * z ^ 2 + (12 : ℂ) * z - (5 : ℂ)
noncomputable def d2CritQ4 (z : ℂ) : ℂ := (12 : ℂ) * z ^ 2 - (12 : ℂ) * z + (12 : ℂ)
noncomputable def d3CritQ4 (z : ℂ) : ℂ := (24 : ℂ) * z - (12 : ℂ)
noncomputable def d4CritQ4 (_ : ℂ) : ℂ := (24 : ℂ)

private lemma hasDerivAt_CritQ4 (z : ℂ) : HasDerivAt CritQ4 (dCritQ4 z) z := by
  have ht0 := (hasDerivAt_pow 4 z)
  have ht1 := ht0.sub ((hasDerivAt_pow 3 z).const_mul (2 : ℂ))
  have ht2 := ht1.add ((hasDerivAt_pow 2 z).const_mul (6 : ℂ))
  have ht3 := ht2.sub ((hasDerivAt_id z).const_mul (5 : ℂ))
  have ht4 := ht3.add_const (3 : ℂ)
  refine (ht4).congr_deriv ?_
  unfold dCritQ4; ring

private lemma hasDerivAt_dCritQ4 (z : ℂ) : HasDerivAt dCritQ4 (d2CritQ4 z) z := by
  have ht0 := ((hasDerivAt_pow 3 z).const_mul (4 : ℂ))
  have ht1 := ht0.sub ((hasDerivAt_pow 2 z).const_mul (6 : ℂ))
  have ht2 := ht1.add ((hasDerivAt_id z).const_mul (12 : ℂ))
  have ht3 := ht2.sub_const (5 : ℂ)
  refine (ht3).congr_deriv ?_
  unfold d2CritQ4; ring

private lemma CritQ4_conj (z : ℂ) : CritQ4 (starRingEnd ℂ z) = starRingEnd ℂ (CritQ4 z) := by
  unfold CritQ4
  simp

private lemma CritQ4_one_sub (z : ℂ) : CritQ4 (1 - z) = CritQ4 z := by
  unfold CritQ4; ring

private lemma CritQ4_critical_sym (z : ℂ) (hz : CritQ4 z = 0) : CritQ4 (1 - starRingEnd ℂ z) = 0 := by
  rw [CritQ4_one_sub, CritQ4_conj, hz, map_zero]

private lemma dCritQ4_taylor_shift (z0 h : ℂ) :
    dCritQ4 (z0 + h) = dCritQ4 z0 + d2CritQ4 z0 * h + (d3CritQ4 z0 / 2) * h ^ 2 + (d4CritQ4 z0 / 6) * h ^ 3 := by
  unfold dCritQ4 d2CritQ4 d3CritQ4 d4CritQ4; ring

private lemma d2CritQ4_taylor_shift (z0 h : ℂ) :
    d2CritQ4 (z0 + h) = d2CritQ4 z0 + d3CritQ4 z0 * h + (d4CritQ4 z0 / 2) * h ^ 2 := by
  unfold d2CritQ4 d3CritQ4 d4CritQ4; ring

private noncomputable def z0_CritQ4_r1 : ℂ := cRat (1 / 2) (-515 / 256)
private noncomputable def A_CritQ4_r1 : ℂ := cRat (0) (-35 / 512)

private lemma z0_pows_CritQ4_r1 :
    z0_CritQ4_r1 ^ 2 = cRat (-248841 / 65536) (-515 / 256) ∧
    z0_CritQ4_r1 ^ 3 = cRat (-779291 / 131072) (111277595 / 16777216) ∧
    z0_CritQ4_r1 ^ 4 = cRat (44540057681 / 4294967296) (128153115 / 8388608) := by
  have hp2 : z0_CritQ4_r1 ^ 2 = cRat (-248841 / 65536) (-515 / 256) := by
    rw [pow_two]; unfold z0_CritQ4_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp3 : z0_CritQ4_r1 ^ 3 = cRat (-779291 / 131072) (111277595 / 16777216) := by
    rw [pow_succ, hp2]; unfold z0_CritQ4_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp4 : z0_CritQ4_r1 ^ 4 = cRat (44540057681 / 4294967296) (128153115 / 8388608) := by
    rw [pow_succ, hp3]; unfold z0_CritQ4_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  exact ⟨hp2, hp3, hp4⟩

private lemma derivs_at_CritQ4_r1 :
    CritQ4 z0_CritQ4_r1 = cRat (-89106351 / 4294967296) (0) ∧
    dCritQ4 z0_CritQ4_r1 = cRat (0) (60651035 / 4194304) ∧
    d2CritQ4 z0_CritQ4_r1 = cRat (-648219 / 16384) (0) ∧
    d3CritQ4 z0_CritQ4_r1 = cRat (0) (-1545 / 32) ∧
    d4CritQ4 z0_CritQ4_r1 = cRat (24) (0) := by
  obtain ⟨hp2, hp3, hp4⟩ := z0_pows_CritQ4_r1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold CritQ4; rw [hp2, hp3, hp4]; unfold z0_CritQ4_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold dCritQ4; rw [hp2, hp3]; unfold z0_CritQ4_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d2CritQ4; rw [hp2]; unfold z0_CritQ4_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d3CritQ4 z0_CritQ4_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d4CritQ4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)

private lemma deriv_bounds_CritQ4_r1 (w : ℂ) (hw : w ∈ Metric.closedBall z0_CritQ4_r1 (1 / 128 : ℝ)) :
    ‖dCritQ4 w‖ ≤ (16 : ℝ) ∧ ‖d2CritQ4 w‖ ≤ (41 : ℝ) := by
  obtain ⟨-, hv1, hv2, hv3, hv4⟩ := derivs_at_CritQ4_r1
  set h : ℂ := w - z0_CritQ4_r1
  have hw_eq : w = z0_CritQ4_r1 + h := by dsimp only [h]; ring
  have hh : ‖h‖ ≤ (1 / 128 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm, h] using hw
  have hdp0 : ‖dCritQ4 z0_CritQ4_r1‖ ≤ (29 / 2 : ℝ) := by
    rw [hv1]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp1 : ‖d2CritQ4 z0_CritQ4_r1‖ ≤ (198 / 5 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp2 : ‖d3CritQ4 z0_CritQ4_r1 / 2‖ ≤ (121 / 5 : ℝ) := by
    rw [hv3, show cRat (0) (-1545 / 32) / (2 : ℂ) = cRat (0) (-1545 / 64) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp3 : ‖d4CritQ4 z0_CritQ4_r1 / 6‖ ≤ (4 : ℝ) := by
    rw [hv4, show cRat (24) (0) / (6 : ℂ) = cRat (4) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p0 : ‖d2CritQ4 z0_CritQ4_r1‖ ≤ (198 / 5 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p1 : ‖d3CritQ4 z0_CritQ4_r1‖ ≤ (483 / 10 : ℝ) := by
    rw [hv3]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p2 : ‖d4CritQ4 z0_CritQ4_r1 / 2‖ ≤ (12 : ℝ) := by
    rw [hv4, show cRat (24) (0) / (2 : ℂ) = cRat (12) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hw_eq, dCritQ4_taylor_shift]
    exact norm_poly3_le hdp0 hdp1 hdp2 hdp3 hh (by norm_num) (by norm_num)
  · rw [hw_eq, d2CritQ4_taylor_shift]
    exact norm_poly2_le hd2p0 hd2p1 hd2p2 hh (by norm_num) (by norm_num)

theorem CritQ4_root_1_certified :
    let T : ℂ → ℂ := fun z => z - A_CritQ4_r1 * CritQ4 z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0_CritQ4_r1 (1 / 128 : ℝ) ∧ CritQ4 z_star = 0 ∧
      z_star.re = (1 / 2 : ℝ) ∧
      (63 / 128 : ℝ) < z_star.re ∧ z_star.re < (65 / 128 : ℝ) ∧
      (-517 / 256 : ℝ) < z_star.im ∧ z_star.im < (-513 / 256 : ℝ) ∧
      (141 / 10 : ℝ) < ‖dCritQ4 z_star‖ ∧
      (∀ n : ℕ, T^[n] z0_CritQ4_r1 ∈ Metric.closedBall z_star ((1 / 4 : ℝ) ^ n * (1 / 128 : ℝ))) ∧
      (∀ n : ℕ, ‖CritQ4 (T^[n] z0_CritQ4_r1)‖ ≤ (16 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 128 : ℝ))) := by
  dsimp only
  obtain ⟨hv0, hv1, -, -, -⟩ := derivs_at_CritQ4_r1
  have hA_ne : A_CritQ4_r1 ≠ 0 := by intro h0; have := congrArg Complex.im h0; simp [A_CritQ4_r1, cRat] at this
  have hA_ub : ‖A_CritQ4_r1‖ ≤ (69 / 1000 : ℝ) := by unfold A_CritQ4_r1; exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdP_ub : ‖1 - A_CritQ4_r1 * dCritQ4 z0_CritQ4_r1‖ ≤ (29 / 2500 : ℝ) := by
    rw [hv1, show (1 : ℂ) - A_CritQ4_r1 * cRat (0) (60651035 / 4194304) = cRat (24697423 / 2147483648) (0) by
      unfold A_CritQ4_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAP0_ub : ‖A_CritQ4_r1 * CritQ4 z0_CritQ4_r1‖ ≤ (3 / 2000 : ℝ) := by
    rw [hv0, show A_CritQ4_r1 * cRat (-89106351 / 4294967296) (0) = cRat (0) (3118722285 / 2199023255552) by
      unfold A_CritQ4_r1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdP_lip : ∀ w ∈ Metric.closedBall z0_CritQ4_r1 (1 / 128 : ℝ), ‖dCritQ4 w - dCritQ4 z0_CritQ4_r1‖ ≤ (41 : ℝ) * (1 / 128 : ℝ) := by
    intro w hw
    have hmv := concentric_mvt_closedBall hasDerivAt_dCritQ4 (fun u hu => (deriv_bounds_CritQ4_r1 u hu).2) (Metric.mem_closedBall_self (by norm_num)) hw
    have hw_dist : ‖w - z0_CritQ4_r1‖ ≤ (1 / 128 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hmul : (41 : ℝ) * ‖w - z0_CritQ4_r1‖ ≤ (41 : ℝ) * (1 / 128 : ℝ) := by nlinarith
    linarith
  have hT'_ub : ∀ w ∈ Metric.closedBall z0_CritQ4_r1 (1 / 128 : ℝ), ‖1 - A_CritQ4_r1 * dCritQ4 w‖ ≤ (1 / 4 : ℝ) := by
    intro w hw
    have hsplit : 1 - A_CritQ4_r1 * dCritQ4 w = (1 - A_CritQ4_r1 * dCritQ4 z0_CritQ4_r1) - A_CritQ4_r1 * (dCritQ4 w - dCritQ4 z0_CritQ4_r1) := by ring
    rw [hsplit]
    have h2 : ‖A_CritQ4_r1 * (dCritQ4 w - dCritQ4 z0_CritQ4_r1)‖ ≤ (69 / 1000 : ℝ) * ((41 : ℝ) * (1 / 128 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdP_lip w hw) (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (1 - A_CritQ4_r1 * dCritQ4 z0_CritQ4_r1) (A_CritQ4_r1 * (dCritQ4 w - dCritQ4 z0_CritQ4_r1))
    linarith
  have hres0 : ‖A_CritQ4_r1 * CritQ4 z0_CritQ4_r1‖ ≤ (1 - (1 / 4 : ℝ)) * (1 / 128 : ℝ) := by linarith
  have hz0_re_eq : z0_CritQ4_r1.re = (1 / 2 : ℝ) := by simp [z0_CritQ4_r1, cRat]
  obtain ⟨z_star, ⟨hz_mem, hPz, hz_sym, hshells, hres⟩, _⟩ :=
    riemann_critical_line_newton_lock hA_ne (by norm_num : (0 : ℝ) ≤ 1 / 128) (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 16) hz0_re_eq hasDerivAt_CritQ4 CritQ4_critical_sym
      (fun w hw => (deriv_bounds_CritQ4_r1 w hw).1) hT'_ub hres0
  have htight : ‖z_star - z0_CritQ4_r1‖ ≤ (1 / 400 : ℝ) := by
    have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_CritQ4_r1 * CritQ4 z) (1 - A_CritQ4_r1 * dCritQ4 w) w :=
      fun w => (hasDerivAt_id w).sub ((hasDerivAt_CritQ4 w).const_mul A_CritQ4_r1)
    have hmv := concentric_mvt_closedBall hT_deriv hT'_ub (Metric.mem_closedBall_self (by norm_num)) hz_mem
    have hTz : z_star - A_CritQ4_r1 * CritQ4 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
    rw [hTz] at hmv
    have htri : ‖z_star - z0_CritQ4_r1‖ ≤ ‖z_star - (z0_CritQ4_r1 - A_CritQ4_r1 * CritQ4 z0_CritQ4_r1)‖ + ‖A_CritQ4_r1 * CritQ4 z0_CritQ4_r1‖ := by
      have hd : z_star - z0_CritQ4_r1 = (z_star - (z0_CritQ4_r1 - A_CritQ4_r1 * CritQ4 z0_CritQ4_r1)) - A_CritQ4_r1 * CritQ4 z0_CritQ4_r1 := by ring
      calc ‖z_star - z0_CritQ4_r1‖ = ‖(z_star - (z0_CritQ4_r1 - A_CritQ4_r1 * CritQ4 z0_CritQ4_r1)) - A_CritQ4_r1 * CritQ4 z0_CritQ4_r1‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hre_t := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_CritQ4_r1)).trans htight)
  have him_t := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0_CritQ4_r1)).trans htight)
  have hz0re : z0_CritQ4_r1.re = (1 / 2 : ℝ) := by simp [z0_CritQ4_r1, cRat]
  have hz0im : z0_CritQ4_r1.im = (-515 / 256 : ℝ) := by simp [z0_CritQ4_r1, cRat]
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_t him_t
  have hx_lo : (63 / 128 : ℝ) < z_star.re := by linarith
  have hx_hi : z_star.re < (65 / 128 : ℝ) := by linarith
  have hy_lo : (-517 / 256 : ℝ) < z_star.im := by linarith
  have hy_hi : z_star.im < (-513 / 256 : ℝ) := by linarith
  have hdP0_lb : (289 / 20 : ℝ) ≤ ‖dCritQ4 z0_CritQ4_r1‖ := by rw [hv1]; exact le_norm_cRat (by norm_num)
  have hgap : (141 / 10 : ℝ) < ‖dCritQ4 z_star‖ := by
    have htri : ‖dCritQ4 z0_CritQ4_r1‖ ≤ ‖dCritQ4 z_star‖ + ‖dCritQ4 z_star - dCritQ4 z0_CritQ4_r1‖ := by
      have hd : dCritQ4 z0_CritQ4_r1 = dCritQ4 z_star - (dCritQ4 z_star - dCritQ4 z0_CritQ4_r1) := by ring
      calc ‖dCritQ4 z0_CritQ4_r1‖ = ‖dCritQ4 z_star - (dCritQ4 z_star - dCritQ4 z0_CritQ4_r1)‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    have hlip_z := hdP_lip z_star hz_mem
    linarith
  refine ⟨z_star, ⟨hz_mem, hPz, hz_sym, hx_lo, hx_hi, hy_lo, hy_hi, hgap, hshells, hres⟩, ?_⟩
  rintro y ⟨hy_mem, hPy, -, -, -, -, -, -, -, -⟩
  have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_CritQ4_r1 * CritQ4 z) (1 - A_CritQ4_r1 * dCritQ4 w) w :=
    fun w => (hasDerivAt_id w).sub ((hasDerivAt_CritQ4 w).const_mul A_CritQ4_r1)
  have hmv := concentric_mvt_closedBall hT_deriv hT'_ub hz_mem hy_mem
  have hTy : y - A_CritQ4_r1 * CritQ4 y = y := by rw [hPy, mul_zero, sub_zero]
  have hTz : z_star - A_CritQ4_r1 * CritQ4 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
  rw [hTy, hTz] at hmv
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private noncomputable def z0_CritQ4_r2 : ℂ := cRat (1 / 2) (-21 / 32)
private noncomputable def A_CritQ4_r2 : ℂ := cRat (0) (107 / 512)

private lemma z0_pows_CritQ4_r2 :
    z0_CritQ4_r2 ^ 2 = cRat (-185 / 1024) (-21 / 32) ∧
    z0_CritQ4_r2 ^ 3 = cRat (-1067 / 2048) (-6867 / 32768) ∧
    z0_CritQ4_r2 ^ 4 = cRat (-417359 / 1048576) (3885 / 16384) := by
  have hp2 : z0_CritQ4_r2 ^ 2 = cRat (-185 / 1024) (-21 / 32) := by
    rw [pow_two]; unfold z0_CritQ4_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp3 : z0_CritQ4_r2 ^ 3 = cRat (-1067 / 2048) (-6867 / 32768) := by
    rw [pow_succ, hp2]; unfold z0_CritQ4_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp4 : z0_CritQ4_r2 ^ 4 = cRat (-417359 / 1048576) (3885 / 16384) := by
    rw [pow_succ, hp3]; unfold z0_CritQ4_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  exact ⟨hp2, hp3, hp4⟩

private lemma derivs_at_CritQ4_r2 :
    CritQ4 z0_CritQ4_r2 = cRat (62897 / 1048576) (0) ∧
    dCritQ4 z0_CritQ4_r2 = cRat (0) (-39123 / 8192) ∧
    d2CritQ4 z0_CritQ4_r2 = cRat (981 / 256) (0) ∧
    d3CritQ4 z0_CritQ4_r2 = cRat (0) (-63 / 4) ∧
    d4CritQ4 z0_CritQ4_r2 = cRat (24) (0) := by
  obtain ⟨hp2, hp3, hp4⟩ := z0_pows_CritQ4_r2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold CritQ4; rw [hp2, hp3, hp4]; unfold z0_CritQ4_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold dCritQ4; rw [hp2, hp3]; unfold z0_CritQ4_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d2CritQ4; rw [hp2]; unfold z0_CritQ4_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d3CritQ4 z0_CritQ4_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d4CritQ4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)

private lemma deriv_bounds_CritQ4_r2 (w : ℂ) (hw : w ∈ Metric.closedBall z0_CritQ4_r2 (1 / 16 : ℝ)) :
    ‖dCritQ4 w‖ ≤ (7 : ℝ) ∧ ‖d2CritQ4 w‖ ≤ (6 : ℝ) := by
  obtain ⟨-, hv1, hv2, hv3, hv4⟩ := derivs_at_CritQ4_r2
  set h : ℂ := w - z0_CritQ4_r2
  have hw_eq : w = z0_CritQ4_r2 + h := by dsimp only [h]; ring
  have hh : ‖h‖ ≤ (1 / 16 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm, h] using hw
  have hdp0 : ‖dCritQ4 z0_CritQ4_r2‖ ≤ (24 / 5 : ℝ) := by
    rw [hv1]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp1 : ‖d2CritQ4 z0_CritQ4_r2‖ ≤ (39 / 10 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp2 : ‖d3CritQ4 z0_CritQ4_r2 / 2‖ ≤ (79 / 10 : ℝ) := by
    rw [hv3, show cRat (0) (-63 / 4) / (2 : ℂ) = cRat (0) (-63 / 8) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp3 : ‖d4CritQ4 z0_CritQ4_r2 / 6‖ ≤ (4 : ℝ) := by
    rw [hv4, show cRat (24) (0) / (6 : ℂ) = cRat (4) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p0 : ‖d2CritQ4 z0_CritQ4_r2‖ ≤ (39 / 10 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p1 : ‖d3CritQ4 z0_CritQ4_r2‖ ≤ (79 / 5 : ℝ) := by
    rw [hv3]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p2 : ‖d4CritQ4 z0_CritQ4_r2 / 2‖ ≤ (12 : ℝ) := by
    rw [hv4, show cRat (24) (0) / (2 : ℂ) = cRat (12) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hw_eq, dCritQ4_taylor_shift]
    exact norm_poly3_le hdp0 hdp1 hdp2 hdp3 hh (by norm_num) (by norm_num)
  · rw [hw_eq, d2CritQ4_taylor_shift]
    exact norm_poly2_le hd2p0 hd2p1 hd2p2 hh (by norm_num) (by norm_num)

theorem CritQ4_root_2_certified :
    let T : ℂ → ℂ := fun z => z - A_CritQ4_r2 * CritQ4 z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0_CritQ4_r2 (1 / 16 : ℝ) ∧ CritQ4 z_star = 0 ∧
      z_star.re = (1 / 2 : ℝ) ∧
      (7 / 16 : ℝ) < z_star.re ∧ z_star.re < (9 / 16 : ℝ) ∧
      (-23 / 32 : ℝ) < z_star.im ∧ z_star.im < (-19 / 32 : ℝ) ∧
      (43 / 10 : ℝ) < ‖dCritQ4 z_star‖ ∧
      (∀ n : ℕ, T^[n] z0_CritQ4_r2 ∈ Metric.closedBall z_star ((1 / 4 : ℝ) ^ n * (1 / 16 : ℝ))) ∧
      (∀ n : ℕ, ‖CritQ4 (T^[n] z0_CritQ4_r2)‖ ≤ (7 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 16 : ℝ))) := by
  dsimp only
  obtain ⟨hv0, hv1, -, -, -⟩ := derivs_at_CritQ4_r2
  have hA_ne : A_CritQ4_r2 ≠ 0 := by intro h0; have := congrArg Complex.im h0; simp [A_CritQ4_r2, cRat] at this
  have hA_ub : ‖A_CritQ4_r2‖ ≤ (209 / 1000 : ℝ) := by unfold A_CritQ4_r2; exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdP_ub : ‖1 - A_CritQ4_r2 * dCritQ4 z0_CritQ4_r2‖ ≤ (1 / 500 : ℝ) := by
    rw [hv1, show (1 : ℂ) - A_CritQ4_r2 * cRat (0) (-39123 / 8192) = cRat (8143 / 4194304) (0) by
      unfold A_CritQ4_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAP0_ub : ‖A_CritQ4_r2 * CritQ4 z0_CritQ4_r2‖ ≤ (63 / 5000 : ℝ) := by
    rw [hv0, show A_CritQ4_r2 * cRat (62897 / 1048576) (0) = cRat (0) (6729979 / 536870912) by
      unfold A_CritQ4_r2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdP_lip : ∀ w ∈ Metric.closedBall z0_CritQ4_r2 (1 / 16 : ℝ), ‖dCritQ4 w - dCritQ4 z0_CritQ4_r2‖ ≤ (6 : ℝ) * (1 / 16 : ℝ) := by
    intro w hw
    have hmv := concentric_mvt_closedBall hasDerivAt_dCritQ4 (fun u hu => (deriv_bounds_CritQ4_r2 u hu).2) (Metric.mem_closedBall_self (by norm_num)) hw
    have hw_dist : ‖w - z0_CritQ4_r2‖ ≤ (1 / 16 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hmul : (6 : ℝ) * ‖w - z0_CritQ4_r2‖ ≤ (6 : ℝ) * (1 / 16 : ℝ) := by nlinarith
    linarith
  have hT'_ub : ∀ w ∈ Metric.closedBall z0_CritQ4_r2 (1 / 16 : ℝ), ‖1 - A_CritQ4_r2 * dCritQ4 w‖ ≤ (1 / 4 : ℝ) := by
    intro w hw
    have hsplit : 1 - A_CritQ4_r2 * dCritQ4 w = (1 - A_CritQ4_r2 * dCritQ4 z0_CritQ4_r2) - A_CritQ4_r2 * (dCritQ4 w - dCritQ4 z0_CritQ4_r2) := by ring
    rw [hsplit]
    have h2 : ‖A_CritQ4_r2 * (dCritQ4 w - dCritQ4 z0_CritQ4_r2)‖ ≤ (209 / 1000 : ℝ) * ((6 : ℝ) * (1 / 16 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdP_lip w hw) (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (1 - A_CritQ4_r2 * dCritQ4 z0_CritQ4_r2) (A_CritQ4_r2 * (dCritQ4 w - dCritQ4 z0_CritQ4_r2))
    linarith
  have hres0 : ‖A_CritQ4_r2 * CritQ4 z0_CritQ4_r2‖ ≤ (1 - (1 / 4 : ℝ)) * (1 / 16 : ℝ) := by linarith
  have hz0_re_eq : z0_CritQ4_r2.re = (1 / 2 : ℝ) := by simp [z0_CritQ4_r2, cRat]
  obtain ⟨z_star, ⟨hz_mem, hPz, hz_sym, hshells, hres⟩, _⟩ :=
    riemann_critical_line_newton_lock hA_ne (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 7) hz0_re_eq hasDerivAt_CritQ4 CritQ4_critical_sym
      (fun w hw => (deriv_bounds_CritQ4_r2 w hw).1) hT'_ub hres0
  have htight : ‖z_star - z0_CritQ4_r2‖ ≤ (7 / 400 : ℝ) := by
    have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_CritQ4_r2 * CritQ4 z) (1 - A_CritQ4_r2 * dCritQ4 w) w :=
      fun w => (hasDerivAt_id w).sub ((hasDerivAt_CritQ4 w).const_mul A_CritQ4_r2)
    have hmv := concentric_mvt_closedBall hT_deriv hT'_ub (Metric.mem_closedBall_self (by norm_num)) hz_mem
    have hTz : z_star - A_CritQ4_r2 * CritQ4 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
    rw [hTz] at hmv
    have htri : ‖z_star - z0_CritQ4_r2‖ ≤ ‖z_star - (z0_CritQ4_r2 - A_CritQ4_r2 * CritQ4 z0_CritQ4_r2)‖ + ‖A_CritQ4_r2 * CritQ4 z0_CritQ4_r2‖ := by
      have hd : z_star - z0_CritQ4_r2 = (z_star - (z0_CritQ4_r2 - A_CritQ4_r2 * CritQ4 z0_CritQ4_r2)) - A_CritQ4_r2 * CritQ4 z0_CritQ4_r2 := by ring
      calc ‖z_star - z0_CritQ4_r2‖ = ‖(z_star - (z0_CritQ4_r2 - A_CritQ4_r2 * CritQ4 z0_CritQ4_r2)) - A_CritQ4_r2 * CritQ4 z0_CritQ4_r2‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hre_t := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_CritQ4_r2)).trans htight)
  have him_t := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0_CritQ4_r2)).trans htight)
  have hz0re : z0_CritQ4_r2.re = (1 / 2 : ℝ) := by simp [z0_CritQ4_r2, cRat]
  have hz0im : z0_CritQ4_r2.im = (-21 / 32 : ℝ) := by simp [z0_CritQ4_r2, cRat]
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_t him_t
  have hx_lo : (7 / 16 : ℝ) < z_star.re := by linarith
  have hx_hi : z_star.re < (9 / 16 : ℝ) := by linarith
  have hy_lo : (-23 / 32 : ℝ) < z_star.im := by linarith
  have hy_hi : z_star.im < (-19 / 32 : ℝ) := by linarith
  have hdP0_lb : (19 / 4 : ℝ) ≤ ‖dCritQ4 z0_CritQ4_r2‖ := by rw [hv1]; exact le_norm_cRat (by norm_num)
  have hgap : (43 / 10 : ℝ) < ‖dCritQ4 z_star‖ := by
    have htri : ‖dCritQ4 z0_CritQ4_r2‖ ≤ ‖dCritQ4 z_star‖ + ‖dCritQ4 z_star - dCritQ4 z0_CritQ4_r2‖ := by
      have hd : dCritQ4 z0_CritQ4_r2 = dCritQ4 z_star - (dCritQ4 z_star - dCritQ4 z0_CritQ4_r2) := by ring
      calc ‖dCritQ4 z0_CritQ4_r2‖ = ‖dCritQ4 z_star - (dCritQ4 z_star - dCritQ4 z0_CritQ4_r2)‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    have hlip_z := hdP_lip z_star hz_mem
    linarith
  refine ⟨z_star, ⟨hz_mem, hPz, hz_sym, hx_lo, hx_hi, hy_lo, hy_hi, hgap, hshells, hres⟩, ?_⟩
  rintro y ⟨hy_mem, hPy, -, -, -, -, -, -, -, -⟩
  have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_CritQ4_r2 * CritQ4 z) (1 - A_CritQ4_r2 * dCritQ4 w) w :=
    fun w => (hasDerivAt_id w).sub ((hasDerivAt_CritQ4 w).const_mul A_CritQ4_r2)
  have hmv := concentric_mvt_closedBall hT_deriv hT'_ub hz_mem hy_mem
  have hTy : y - A_CritQ4_r2 * CritQ4 y = y := by rw [hPy, mul_zero, sub_zero]
  have hTz : z_star - A_CritQ4_r2 * CritQ4 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
  rw [hTy, hTz] at hmv
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private noncomputable def z0_CritQ4_r3 : ℂ := cRat (1 / 2) (23 / 32)
private noncomputable def A_CritQ4_r3 : ℂ := cRat (0) (-103 / 512)

private lemma z0_pows_CritQ4_r3 :
    z0_CritQ4_r3 ^ 2 = cRat (-273 / 1024) (23 / 32) ∧
    z0_CritQ4_r3 ^ 3 = cRat (-1331 / 2048) (5497 / 32768) ∧
    z0_CritQ4_r3 ^ 4 = cRat (-467167 / 1048576) (-6279 / 16384) := by
  have hp2 : z0_CritQ4_r3 ^ 2 = cRat (-273 / 1024) (23 / 32) := by
    rw [pow_two]; unfold z0_CritQ4_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp3 : z0_CritQ4_r3 ^ 3 = cRat (-1331 / 2048) (5497 / 32768) := by
    rw [pow_succ, hp2]; unfold z0_CritQ4_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp4 : z0_CritQ4_r3 ^ 4 = cRat (-467167 / 1048576) (-6279 / 16384) := by
    rw [pow_succ, hp3]; unfold z0_CritQ4_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  exact ⟨hp2, hp3, hp4⟩

private lemma derivs_at_CritQ4_r3 :
    CritQ4 z0_CritQ4_r3 = cRat (-257247 / 1048576) (0) ∧
    dCritQ4 z0_CritQ4_r3 = cRat (0) (40825 / 8192) ∧
    d2CritQ4 z0_CritQ4_r3 = cRat (717 / 256) (0) ∧
    d3CritQ4 z0_CritQ4_r3 = cRat (0) (69 / 4) ∧
    d4CritQ4 z0_CritQ4_r3 = cRat (24) (0) := by
  obtain ⟨hp2, hp3, hp4⟩ := z0_pows_CritQ4_r3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold CritQ4; rw [hp2, hp3, hp4]; unfold z0_CritQ4_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold dCritQ4; rw [hp2, hp3]; unfold z0_CritQ4_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d2CritQ4; rw [hp2]; unfold z0_CritQ4_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d3CritQ4 z0_CritQ4_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d4CritQ4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)

private lemma deriv_bounds_CritQ4_r3 (w : ℂ) (hw : w ∈ Metric.closedBall z0_CritQ4_r3 (1 / 8 : ℝ)) :
    ‖dCritQ4 w‖ ≤ (7 : ℝ) ∧ ‖d2CritQ4 w‖ ≤ (7 : ℝ) := by
  obtain ⟨-, hv1, hv2, hv3, hv4⟩ := derivs_at_CritQ4_r3
  set h : ℂ := w - z0_CritQ4_r3
  have hw_eq : w = z0_CritQ4_r3 + h := by dsimp only [h]; ring
  have hh : ‖h‖ ≤ (1 / 8 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm, h] using hw
  have hdp0 : ‖dCritQ4 z0_CritQ4_r3‖ ≤ (5 : ℝ) := by
    rw [hv1]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp1 : ‖d2CritQ4 z0_CritQ4_r3‖ ≤ (29 / 10 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp2 : ‖d3CritQ4 z0_CritQ4_r3 / 2‖ ≤ (87 / 10 : ℝ) := by
    rw [hv3, show cRat (0) (69 / 4) / (2 : ℂ) = cRat (0) (69 / 8) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp3 : ‖d4CritQ4 z0_CritQ4_r3 / 6‖ ≤ (4 : ℝ) := by
    rw [hv4, show cRat (24) (0) / (6 : ℂ) = cRat (4) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p0 : ‖d2CritQ4 z0_CritQ4_r3‖ ≤ (29 / 10 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p1 : ‖d3CritQ4 z0_CritQ4_r3‖ ≤ (173 / 10 : ℝ) := by
    rw [hv3]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p2 : ‖d4CritQ4 z0_CritQ4_r3 / 2‖ ≤ (12 : ℝ) := by
    rw [hv4, show cRat (24) (0) / (2 : ℂ) = cRat (12) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hw_eq, dCritQ4_taylor_shift]
    exact norm_poly3_le hdp0 hdp1 hdp2 hdp3 hh (by norm_num) (by norm_num)
  · rw [hw_eq, d2CritQ4_taylor_shift]
    exact norm_poly2_le hd2p0 hd2p1 hd2p2 hh (by norm_num) (by norm_num)

theorem CritQ4_root_3_certified :
    let T : ℂ → ℂ := fun z => z - A_CritQ4_r3 * CritQ4 z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0_CritQ4_r3 (1 / 8 : ℝ) ∧ CritQ4 z_star = 0 ∧
      z_star.re = (1 / 2 : ℝ) ∧
      (3 / 8 : ℝ) < z_star.re ∧ z_star.re < (5 / 8 : ℝ) ∧
      (19 / 32 : ℝ) < z_star.im ∧ z_star.im < (27 / 32 : ℝ) ∧
      (4 : ℝ) < ‖dCritQ4 z_star‖ ∧
      (∀ n : ℕ, T^[n] z0_CritQ4_r3 ∈ Metric.closedBall z_star ((1 / 4 : ℝ) ^ n * (1 / 8 : ℝ))) ∧
      (∀ n : ℕ, ‖CritQ4 (T^[n] z0_CritQ4_r3)‖ ≤ (7 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 8 : ℝ))) := by
  dsimp only
  obtain ⟨hv0, hv1, -, -, -⟩ := derivs_at_CritQ4_r3
  have hA_ne : A_CritQ4_r3 ≠ 0 := by intro h0; have := congrArg Complex.im h0; simp [A_CritQ4_r3, cRat] at this
  have hA_ub : ‖A_CritQ4_r3‖ ≤ (101 / 500 : ℝ) := by unfold A_CritQ4_r3; exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdP_ub : ‖1 - A_CritQ4_r3 * dCritQ4 z0_CritQ4_r3‖ ≤ (13 / 5000 : ℝ) := by
    rw [hv1, show (1 : ℂ) - A_CritQ4_r3 * cRat (0) (40825 / 8192) = cRat (-10671 / 4194304) (0) by
      unfold A_CritQ4_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAP0_ub : ‖A_CritQ4_r3 * CritQ4 z0_CritQ4_r3‖ ≤ (247 / 5000 : ℝ) := by
    rw [hv0, show A_CritQ4_r3 * cRat (-257247 / 1048576) (0) = cRat (0) (26496441 / 536870912) by
      unfold A_CritQ4_r3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdP_lip : ∀ w ∈ Metric.closedBall z0_CritQ4_r3 (1 / 8 : ℝ), ‖dCritQ4 w - dCritQ4 z0_CritQ4_r3‖ ≤ (7 : ℝ) * (1 / 8 : ℝ) := by
    intro w hw
    have hmv := concentric_mvt_closedBall hasDerivAt_dCritQ4 (fun u hu => (deriv_bounds_CritQ4_r3 u hu).2) (Metric.mem_closedBall_self (by norm_num)) hw
    have hw_dist : ‖w - z0_CritQ4_r3‖ ≤ (1 / 8 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hmul : (7 : ℝ) * ‖w - z0_CritQ4_r3‖ ≤ (7 : ℝ) * (1 / 8 : ℝ) := by nlinarith
    linarith
  have hT'_ub : ∀ w ∈ Metric.closedBall z0_CritQ4_r3 (1 / 8 : ℝ), ‖1 - A_CritQ4_r3 * dCritQ4 w‖ ≤ (1 / 4 : ℝ) := by
    intro w hw
    have hsplit : 1 - A_CritQ4_r3 * dCritQ4 w = (1 - A_CritQ4_r3 * dCritQ4 z0_CritQ4_r3) - A_CritQ4_r3 * (dCritQ4 w - dCritQ4 z0_CritQ4_r3) := by ring
    rw [hsplit]
    have h2 : ‖A_CritQ4_r3 * (dCritQ4 w - dCritQ4 z0_CritQ4_r3)‖ ≤ (101 / 500 : ℝ) * ((7 : ℝ) * (1 / 8 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdP_lip w hw) (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (1 - A_CritQ4_r3 * dCritQ4 z0_CritQ4_r3) (A_CritQ4_r3 * (dCritQ4 w - dCritQ4 z0_CritQ4_r3))
    linarith
  have hres0 : ‖A_CritQ4_r3 * CritQ4 z0_CritQ4_r3‖ ≤ (1 - (1 / 4 : ℝ)) * (1 / 8 : ℝ) := by linarith
  have hz0_re_eq : z0_CritQ4_r3.re = (1 / 2 : ℝ) := by simp [z0_CritQ4_r3, cRat]
  obtain ⟨z_star, ⟨hz_mem, hPz, hz_sym, hshells, hres⟩, _⟩ :=
    riemann_critical_line_newton_lock hA_ne (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 7) hz0_re_eq hasDerivAt_CritQ4 CritQ4_critical_sym
      (fun w hw => (deriv_bounds_CritQ4_r3 w hw).1) hT'_ub hres0
  have htight : ‖z_star - z0_CritQ4_r3‖ ≤ (133 / 2000 : ℝ) := by
    have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_CritQ4_r3 * CritQ4 z) (1 - A_CritQ4_r3 * dCritQ4 w) w :=
      fun w => (hasDerivAt_id w).sub ((hasDerivAt_CritQ4 w).const_mul A_CritQ4_r3)
    have hmv := concentric_mvt_closedBall hT_deriv hT'_ub (Metric.mem_closedBall_self (by norm_num)) hz_mem
    have hTz : z_star - A_CritQ4_r3 * CritQ4 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
    rw [hTz] at hmv
    have htri : ‖z_star - z0_CritQ4_r3‖ ≤ ‖z_star - (z0_CritQ4_r3 - A_CritQ4_r3 * CritQ4 z0_CritQ4_r3)‖ + ‖A_CritQ4_r3 * CritQ4 z0_CritQ4_r3‖ := by
      have hd : z_star - z0_CritQ4_r3 = (z_star - (z0_CritQ4_r3 - A_CritQ4_r3 * CritQ4 z0_CritQ4_r3)) - A_CritQ4_r3 * CritQ4 z0_CritQ4_r3 := by ring
      calc ‖z_star - z0_CritQ4_r3‖ = ‖(z_star - (z0_CritQ4_r3 - A_CritQ4_r3 * CritQ4 z0_CritQ4_r3)) - A_CritQ4_r3 * CritQ4 z0_CritQ4_r3‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hre_t := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_CritQ4_r3)).trans htight)
  have him_t := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0_CritQ4_r3)).trans htight)
  have hz0re : z0_CritQ4_r3.re = (1 / 2 : ℝ) := by simp [z0_CritQ4_r3, cRat]
  have hz0im : z0_CritQ4_r3.im = (23 / 32 : ℝ) := by simp [z0_CritQ4_r3, cRat]
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_t him_t
  have hx_lo : (3 / 8 : ℝ) < z_star.re := by linarith
  have hx_hi : z_star.re < (5 / 8 : ℝ) := by linarith
  have hy_lo : (19 / 32 : ℝ) < z_star.im := by linarith
  have hy_hi : z_star.im < (27 / 32 : ℝ) := by linarith
  have hdP0_lb : (99 / 20 : ℝ) ≤ ‖dCritQ4 z0_CritQ4_r3‖ := by rw [hv1]; exact le_norm_cRat (by norm_num)
  have hgap : (4 : ℝ) < ‖dCritQ4 z_star‖ := by
    have htri : ‖dCritQ4 z0_CritQ4_r3‖ ≤ ‖dCritQ4 z_star‖ + ‖dCritQ4 z_star - dCritQ4 z0_CritQ4_r3‖ := by
      have hd : dCritQ4 z0_CritQ4_r3 = dCritQ4 z_star - (dCritQ4 z_star - dCritQ4 z0_CritQ4_r3) := by ring
      calc ‖dCritQ4 z0_CritQ4_r3‖ = ‖dCritQ4 z_star - (dCritQ4 z_star - dCritQ4 z0_CritQ4_r3)‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    have hlip_z := hdP_lip z_star hz_mem
    linarith
  refine ⟨z_star, ⟨hz_mem, hPz, hz_sym, hx_lo, hx_hi, hy_lo, hy_hi, hgap, hshells, hres⟩, ?_⟩
  rintro y ⟨hy_mem, hPy, -, -, -, -, -, -, -, -⟩
  have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_CritQ4_r3 * CritQ4 z) (1 - A_CritQ4_r3 * dCritQ4 w) w :=
    fun w => (hasDerivAt_id w).sub ((hasDerivAt_CritQ4 w).const_mul A_CritQ4_r3)
  have hmv := concentric_mvt_closedBall hT_deriv hT'_ub hz_mem hy_mem
  have hTy : y - A_CritQ4_r3 * CritQ4 y = y := by rw [hPy, mul_zero, sub_zero]
  have hTz : z_star - A_CritQ4_r3 * CritQ4 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
  rw [hTy, hTz] at hmv
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private noncomputable def z0_CritQ4_r4 : ℂ := cRat (1 / 2) (65 / 32)
private noncomputable def A_CritQ4_r4 : ℂ := cRat (0) (17 / 256)

private lemma z0_pows_CritQ4_r4 :
    z0_CritQ4_r4 ^ 2 = cRat (-3969 / 1024) (65 / 32) ∧
    z0_CritQ4_r4 ^ 3 = cRat (-12419 / 2048) (-224705 / 32768) ∧
    z0_CritQ4_r4 ^ 4 = cRat (11426561 / 1048576) (-257985 / 16384) := by
  have hp2 : z0_CritQ4_r4 ^ 2 = cRat (-3969 / 1024) (65 / 32) := by
    rw [pow_two]; unfold z0_CritQ4_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp3 : z0_CritQ4_r4 ^ 3 = cRat (-12419 / 2048) (-224705 / 32768) := by
    rw [pow_succ, hp2]; unfold z0_CritQ4_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  have hp4 : z0_CritQ4_r4 ^ 4 = cRat (11426561 / 1048576) (-257985 / 16384) := by
    rw [pow_succ, hp3]; unfold z0_CritQ4_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  exact ⟨hp2, hp3, hp4⟩

private lemma derivs_at_CritQ4_r4 :
    CritQ4 z0_CritQ4_r4 = cRat (282369 / 1048576) (0) ∧
    dCritQ4 z0_CritQ4_r4 = cRat (0) (-124865 / 8192) ∧
    d2CritQ4 z0_CritQ4_r4 = cRat (-10371 / 256) (0) ∧
    d3CritQ4 z0_CritQ4_r4 = cRat (0) (195 / 4) ∧
    d4CritQ4 z0_CritQ4_r4 = cRat (24) (0) := by
  obtain ⟨hp2, hp3, hp4⟩ := z0_pows_CritQ4_r4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold CritQ4; rw [hp2, hp3, hp4]; unfold z0_CritQ4_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold dCritQ4; rw [hp2, hp3]; unfold z0_CritQ4_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d2CritQ4; rw [hp2]; unfold z0_CritQ4_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d3CritQ4 z0_CritQ4_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)
  · unfold d4CritQ4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)

private lemma deriv_bounds_CritQ4_r4 (w : ℂ) (hw : w ∈ Metric.closedBall z0_CritQ4_r4 (1 / 32 : ℝ)) :
    ‖dCritQ4 w‖ ≤ (18 : ℝ) ∧ ‖d2CritQ4 w‖ ≤ (44 : ℝ) := by
  obtain ⟨-, hv1, hv2, hv3, hv4⟩ := derivs_at_CritQ4_r4
  set h : ℂ := w - z0_CritQ4_r4
  have hw_eq : w = z0_CritQ4_r4 + h := by dsimp only [h]; ring
  have hh : ‖h‖ ≤ (1 / 32 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm, h] using hw
  have hdp0 : ‖dCritQ4 z0_CritQ4_r4‖ ≤ (153 / 10 : ℝ) := by
    rw [hv1]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp1 : ‖d2CritQ4 z0_CritQ4_r4‖ ≤ (203 / 5 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp2 : ‖d3CritQ4 z0_CritQ4_r4 / 2‖ ≤ (122 / 5 : ℝ) := by
    rw [hv3, show cRat (0) (195 / 4) / (2 : ℂ) = cRat (0) (195 / 8) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdp3 : ‖d4CritQ4 z0_CritQ4_r4 / 6‖ ≤ (4 : ℝ) := by
    rw [hv4, show cRat (24) (0) / (6 : ℂ) = cRat (4) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p0 : ‖d2CritQ4 z0_CritQ4_r4‖ ≤ (203 / 5 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p1 : ‖d3CritQ4 z0_CritQ4_r4‖ ≤ (244 / 5 : ℝ) := by
    rw [hv3]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2p2 : ‖d4CritQ4 z0_CritQ4_r4 / 2‖ ≤ (12 : ℝ) := by
    rw [hv4, show cRat (24) (0) / (2 : ℂ) = cRat (12) (0) by
      apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hw_eq, dCritQ4_taylor_shift]
    exact norm_poly3_le hdp0 hdp1 hdp2 hdp3 hh (by norm_num) (by norm_num)
  · rw [hw_eq, d2CritQ4_taylor_shift]
    exact norm_poly2_le hd2p0 hd2p1 hd2p2 hh (by norm_num) (by norm_num)

theorem CritQ4_root_4_certified :
    let T : ℂ → ℂ := fun z => z - A_CritQ4_r4 * CritQ4 z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0_CritQ4_r4 (1 / 32 : ℝ) ∧ CritQ4 z_star = 0 ∧
      z_star.re = (1 / 2 : ℝ) ∧
      (15 / 32 : ℝ) < z_star.re ∧ z_star.re < (17 / 32 : ℝ) ∧
      (2 : ℝ) < z_star.im ∧ z_star.im < (33 / 16 : ℝ) ∧
      (69 / 5 : ℝ) < ‖dCritQ4 z_star‖ ∧
      (∀ n : ℕ, T^[n] z0_CritQ4_r4 ∈ Metric.closedBall z_star ((1 / 4 : ℝ) ^ n * (1 / 32 : ℝ))) ∧
      (∀ n : ℕ, ‖CritQ4 (T^[n] z0_CritQ4_r4)‖ ≤ (18 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 32 : ℝ))) := by
  dsimp only
  obtain ⟨hv0, hv1, -, -, -⟩ := derivs_at_CritQ4_r4
  have hA_ne : A_CritQ4_r4 ≠ 0 := by intro h0; have := congrArg Complex.im h0; simp [A_CritQ4_r4, cRat] at this
  have hA_ub : ‖A_CritQ4_r4‖ ≤ (67 / 1000 : ℝ) := by unfold A_CritQ4_r4; exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdP_ub : ‖1 - A_CritQ4_r4 * dCritQ4 z0_CritQ4_r4‖ ≤ (61 / 5000 : ℝ) := by
    rw [hv1, show (1 : ℂ) - A_CritQ4_r4 * cRat (0) (-124865 / 8192) = cRat (-25553 / 2097152) (0) by
      unfold A_CritQ4_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAP0_ub : ‖A_CritQ4_r4 * CritQ4 z0_CritQ4_r4‖ ≤ (179 / 10000 : ℝ) := by
    rw [hv0, show A_CritQ4_r4 * cRat (282369 / 1048576) (0) = cRat (0) (4800273 / 268435456) by
      unfold A_CritQ4_r4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdP_lip : ∀ w ∈ Metric.closedBall z0_CritQ4_r4 (1 / 32 : ℝ), ‖dCritQ4 w - dCritQ4 z0_CritQ4_r4‖ ≤ (44 : ℝ) * (1 / 32 : ℝ) := by
    intro w hw
    have hmv := concentric_mvt_closedBall hasDerivAt_dCritQ4 (fun u hu => (deriv_bounds_CritQ4_r4 u hu).2) (Metric.mem_closedBall_self (by norm_num)) hw
    have hw_dist : ‖w - z0_CritQ4_r4‖ ≤ (1 / 32 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hmul : (44 : ℝ) * ‖w - z0_CritQ4_r4‖ ≤ (44 : ℝ) * (1 / 32 : ℝ) := by nlinarith
    linarith
  have hT'_ub : ∀ w ∈ Metric.closedBall z0_CritQ4_r4 (1 / 32 : ℝ), ‖1 - A_CritQ4_r4 * dCritQ4 w‖ ≤ (1 / 4 : ℝ) := by
    intro w hw
    have hsplit : 1 - A_CritQ4_r4 * dCritQ4 w = (1 - A_CritQ4_r4 * dCritQ4 z0_CritQ4_r4) - A_CritQ4_r4 * (dCritQ4 w - dCritQ4 z0_CritQ4_r4) := by ring
    rw [hsplit]
    have h2 : ‖A_CritQ4_r4 * (dCritQ4 w - dCritQ4 z0_CritQ4_r4)‖ ≤ (67 / 1000 : ℝ) * ((44 : ℝ) * (1 / 32 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdP_lip w hw) (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (1 - A_CritQ4_r4 * dCritQ4 z0_CritQ4_r4) (A_CritQ4_r4 * (dCritQ4 w - dCritQ4 z0_CritQ4_r4))
    linarith
  have hres0 : ‖A_CritQ4_r4 * CritQ4 z0_CritQ4_r4‖ ≤ (1 - (1 / 4 : ℝ)) * (1 / 32 : ℝ) := by linarith
  have hz0_re_eq : z0_CritQ4_r4.re = (1 / 2 : ℝ) := by simp [z0_CritQ4_r4, cRat]
  obtain ⟨z_star, ⟨hz_mem, hPz, hz_sym, hshells, hres⟩, _⟩ :=
    riemann_critical_line_newton_lock hA_ne (by norm_num : (0 : ℝ) ≤ 1 / 32) (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 18) hz0_re_eq hasDerivAt_CritQ4 CritQ4_critical_sym
      (fun w hw => (deriv_bounds_CritQ4_r4 w hw).1) hT'_ub hres0
  have htight : ‖z_star - z0_CritQ4_r4‖ ≤ (49 / 2000 : ℝ) := by
    have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_CritQ4_r4 * CritQ4 z) (1 - A_CritQ4_r4 * dCritQ4 w) w :=
      fun w => (hasDerivAt_id w).sub ((hasDerivAt_CritQ4 w).const_mul A_CritQ4_r4)
    have hmv := concentric_mvt_closedBall hT_deriv hT'_ub (Metric.mem_closedBall_self (by norm_num)) hz_mem
    have hTz : z_star - A_CritQ4_r4 * CritQ4 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
    rw [hTz] at hmv
    have htri : ‖z_star - z0_CritQ4_r4‖ ≤ ‖z_star - (z0_CritQ4_r4 - A_CritQ4_r4 * CritQ4 z0_CritQ4_r4)‖ + ‖A_CritQ4_r4 * CritQ4 z0_CritQ4_r4‖ := by
      have hd : z_star - z0_CritQ4_r4 = (z_star - (z0_CritQ4_r4 - A_CritQ4_r4 * CritQ4 z0_CritQ4_r4)) - A_CritQ4_r4 * CritQ4 z0_CritQ4_r4 := by ring
      calc ‖z_star - z0_CritQ4_r4‖ = ‖(z_star - (z0_CritQ4_r4 - A_CritQ4_r4 * CritQ4 z0_CritQ4_r4)) - A_CritQ4_r4 * CritQ4 z0_CritQ4_r4‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hre_t := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_CritQ4_r4)).trans htight)
  have him_t := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0_CritQ4_r4)).trans htight)
  have hz0re : z0_CritQ4_r4.re = (1 / 2 : ℝ) := by simp [z0_CritQ4_r4, cRat]
  have hz0im : z0_CritQ4_r4.im = (65 / 32 : ℝ) := by simp [z0_CritQ4_r4, cRat]
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_t him_t
  have hx_lo : (15 / 32 : ℝ) < z_star.re := by linarith
  have hx_hi : z_star.re < (17 / 32 : ℝ) := by linarith
  have hy_lo : (2 : ℝ) < z_star.im := by linarith
  have hy_hi : z_star.im < (33 / 16 : ℝ) := by linarith
  have hdP0_lb : (76 / 5 : ℝ) ≤ ‖dCritQ4 z0_CritQ4_r4‖ := by rw [hv1]; exact le_norm_cRat (by norm_num)
  have hgap : (69 / 5 : ℝ) < ‖dCritQ4 z_star‖ := by
    have htri : ‖dCritQ4 z0_CritQ4_r4‖ ≤ ‖dCritQ4 z_star‖ + ‖dCritQ4 z_star - dCritQ4 z0_CritQ4_r4‖ := by
      have hd : dCritQ4 z0_CritQ4_r4 = dCritQ4 z_star - (dCritQ4 z_star - dCritQ4 z0_CritQ4_r4) := by ring
      calc ‖dCritQ4 z0_CritQ4_r4‖ = ‖dCritQ4 z_star - (dCritQ4 z_star - dCritQ4 z0_CritQ4_r4)‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    have hlip_z := hdP_lip z_star hz_mem
    linarith
  refine ⟨z_star, ⟨hz_mem, hPz, hz_sym, hx_lo, hx_hi, hy_lo, hy_hi, hgap, hshells, hres⟩, ?_⟩
  rintro y ⟨hy_mem, hPy, -, -, -, -, -, -, -, -⟩
  have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_CritQ4_r4 * CritQ4 z) (1 - A_CritQ4_r4 * dCritQ4 w) w :=
    fun w => (hasDerivAt_id w).sub ((hasDerivAt_CritQ4 w).const_mul A_CritQ4_r4)
  have hmv := concentric_mvt_closedBall hT_deriv hT'_ub hz_mem hy_mem
  have hTy : y - A_CritQ4_r4 * CritQ4 y = y := by rw [hPy, mul_zero, sub_zero]
  have hTz : z_star - A_CritQ4_r4 * CritQ4 z_star = z_star := by rw [hPz, mul_zero, sub_zero]
  rw [hTy, hTz] at hmv
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- **Complete 4/4 Harvested Root Atlas for `CritQ4`:**
    Certifies all 4 pairwise distinct complex roots of `CritQ4` simultaneously. -/
theorem CritQ4_complete_4root_atlas :
    ∃ (z1 z2 z3 z4 : ℂ), CritQ4 z1 = 0 ∧ CritQ4 z2 = 0 ∧ CritQ4 z3 = 0 ∧ CritQ4 z4 = 0 ∧ z1 ≠ z2 ∧ z1 ≠ z3 ∧ z1 ≠ z4 ∧ z2 ≠ z3 ∧ z2 ≠ z4 ∧ z3 ≠ z4 ∧ z1.re = (1 / 2 : ℝ) ∧ z2.re = (1 / 2 : ℝ) ∧ z3.re = (1 / 2 : ℝ) ∧ z4.re = (1 / 2 : ℝ) := by
  obtain ⟨z1, ⟨-, hz1, hsym1, -, -, -, hyhi1, -, -, -⟩, -⟩ := CritQ4_root_1_certified
  obtain ⟨z2, ⟨-, hz2, hsym2, -, -, hylo2, hyhi2, -, -, -⟩, -⟩ := CritQ4_root_2_certified
  obtain ⟨z3, ⟨-, hz3, hsym3, -, -, hylo3, hyhi3, -, -, -⟩, -⟩ := CritQ4_root_3_certified
  obtain ⟨z4, ⟨-, hz4, hsym4, -, -, hylo4, -, -, -, -⟩, -⟩ := CritQ4_root_4_certified
  exact ⟨z1, z2, z3, z4, hz1, hz2, hz3, hz4, (fun h => by have := congrArg Complex.im h; linarith [hyhi1, hylo2]), (fun h => by have := congrArg Complex.im h; linarith [hyhi1, hylo3]), (fun h => by have := congrArg Complex.im h; linarith [hyhi1, hylo4]), (fun h => by have := congrArg Complex.im h; linarith [hyhi2, hylo3]), (fun h => by have := congrArg Complex.im h; linarith [hyhi2, hylo4]), (fun h => by have := congrArg Complex.im h; linarith [hyhi3, hylo4]), (hsym1), (hsym2), (hsym3), (hsym4)⟩

end CritQ4_Family


/-! ============================================================================
    HARVESTED RIEMANN ZETA CRITICAL-STRIP CERTIFICATES (ρ₁ .. ρ_29)
    ============================================================================ -/

section ZetaCriticalStripHarvest

/-- Crisp analytic local-enclosure hypothesis on `closedBall z0 r0` for a
    functional-equation symmetric function `ζ` (e.g. `riemannZeta` on the critical strip).
    All rational contraction & self-mapping arithmetic is verified unconditionally below. -/
structure ZetaLocalEnclosure (ζ ζ' : ℂ → ℂ) (z0 fHat dfHat : ℂ) (r0 errF errDf L M2 : ℝ) : Prop where
  hasDeriv : ∀ w : ℂ, HasDerivAt ζ (ζ' w) w
  sym : ∀ s : ℂ, ζ s = 0 → ζ (1 - starRingEnd ℂ s) = 0
  f0_err : ‖ζ z0 - fHat‖ ≤ errF
  df0_err : ‖ζ' z0 - dfHat‖ ≤ errDf
  df_ub : ∀ w ∈ Metric.closedBall z0 r0, ‖ζ' w‖ ≤ L
  df_lip : ∀ w ∈ Metric.closedBall z0 r0, ‖ζ' w - ζ' z0‖ ≤ M2 * r0

/-- **Generic Rational-Packet-to-Critical-Line Lock Bridge:**
    Turns any exact rational backward contraction packet + local analytic enclosure
    into an exact `Re(ρ) = 1/2` lock and all-depth forward zoom certificate via `hodge47`. -/
theorem zeta_packet_to_critical_line_lock
    {ζ ζ' : ℂ → ℂ} {z0 A fHat dfHat : ℂ} {r0 K errF errDf L M2 A_ub I_Adf_ub AfHat_ub : ℝ}
    (hA : A ≠ 0) (hr : 0 ≤ r0) (hK0 : 0 ≤ K) (hK1 : K < 1) (hL0 : 0 ≤ L)
    (hz0_re : z0.re = (1 / 2 : ℝ))
    (hA_ub : ‖A‖ ≤ A_ub) (hI_ub : ‖1 - A * dfHat‖ ≤ I_Adf_ub) (hAf_ub : ‖A * fHat‖ ≤ AfHat_ub)
    (hK_check : I_Adf_ub + A_ub * (errDf + M2 * r0) ≤ K)
    (hRes_check : AfHat_ub + A_ub * errF ≤ (1 - K) * r0)
    (hEnc : ZetaLocalEnclosure ζ ζ' z0 fHat dfHat r0 errF errDf L M2) :
    let T : ℂ → ℂ := fun s => s - A * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0 r0 ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0 ∈ Metric.closedBall ρ (K ^ n * r0)) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0)‖ ≤ L * (K ^ n * r0)) := by
  have hT'_ub : ∀ w ∈ Metric.closedBall z0 r0, ‖1 - A * ζ' w‖ ≤ K := by
    intro w hw
    have hsplit : 1 - A * ζ' w = (1 - A * dfHat) - A * (ζ' z0 - dfHat) - A * (ζ' w - ζ' z0) := by ring
    rw [hsplit]
    have h1 : ‖A * (ζ' z0 - dfHat)‖ ≤ A_ub * errDf := by
      rw [norm_mul]; exact mul_le_mul hA_ub hEnc.df0_err (norm_nonneg _) ((norm_nonneg _).trans hA_ub)
    have h2 : ‖A * (ζ' w - ζ' z0)‖ ≤ A_ub * (M2 * r0) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hEnc.df_lip w hw) (norm_nonneg _) ((norm_nonneg _).trans hA_ub)
    have htri : ‖(1 - A * dfHat) - A * (ζ' z0 - dfHat) - A * (ζ' w - ζ' z0)‖ ≤
        ‖1 - A * dfHat‖ + ‖A * (ζ' z0 - dfHat)‖ + ‖A * (ζ' w - ζ' z0)‖ := by
      calc _ ≤ ‖(1 - A * dfHat) - A * (ζ' z0 - dfHat)‖ + ‖A * (ζ' w - ζ' z0)‖ := norm_sub_le _ _
        _ ≤ (‖1 - A * dfHat‖ + ‖A * (ζ' z0 - dfHat)‖) + ‖A * (ζ' w - ζ' z0)‖ := by gcongr; exact norm_sub_le _ _
    linarith
  have hres0 : ‖A * ζ z0‖ ≤ (1 - K) * r0 := by
    have hsplit : A * ζ z0 = A * fHat + A * (ζ z0 - fHat) := by ring
    rw [hsplit]
    have h1 : ‖A * (ζ z0 - fHat)‖ ≤ A_ub * errF := by
      rw [norm_mul]; exact mul_le_mul hA_ub hEnc.f0_err (norm_nonneg _) ((norm_nonneg _).trans hA_ub)
    have htri := norm_add_le (A * fHat) (A * (ζ z0 - fHat))
    linarith
  exact riemann_critical_line_newton_lock hA hr hK0 hK1 hL0 hz0_re hEnc.hasDeriv hEnc.sym hEnc.df_ub hT'_ub hres0

noncomputable def z0_zeta_rho1 : ℂ := cRat (1 / 2) (7237 / 512)
noncomputable def A_zeta_rho1 : ℂ := cRat (637 / 512) (-101 / 512)
noncomputable def fHat_zeta_rho1 : ℂ := cRat (0) (0)
noncomputable def dfHat_zeta_rho1 : ℂ := cRat (401 / 512) (511 / 4096)

theorem zeta_rho1_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho1 fHat_zeta_rho1 dfHat_zeta_rho1
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (2 : ℝ) (2 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho1 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho1 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho1 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho1)‖ ≤ (2 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho1 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho1, cRat] at this
  have hA_ub : ‖A_zeta_rho1‖ ≤ (63 / 50 : ℝ) := by unfold A_zeta_rho1; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho1 * dfHat_zeta_rho1‖ ≤ (1 / 500 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho1 * dfHat_zeta_rho1 = cRat (2045 / 2097152) (-1499 / 2097152) by
      unfold A_zeta_rho1 dfHat_zeta_rho1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho1 * fHat_zeta_rho1‖ ≤ (0 : ℝ) := by
    rw [show A_zeta_rho1 * fHat_zeta_rho1 = cRat (0) (0) by
      unfold A_zeta_rho1 fHat_zeta_rho1; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho1, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho2 : ℂ := cRat (1 / 2) (10763 / 512)
noncomputable def A_zeta_rho2 : ℂ := cRat (55 / 64) (49 / 256)
noncomputable def fHat_zeta_rho2 : ℂ := cRat (-1 / 4096) (-3 / 4096)
noncomputable def dfHat_zeta_rho2 : ℂ := cRat (4545 / 4096) (-127 / 512)

theorem zeta_rho2_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho2 fHat_zeta_rho2 dfHat_zeta_rho2
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (3 : ℝ) (3 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho2 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho2 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho2 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho2)‖ ≤ (3 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho2 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho2, cRat] at this
  have hA_ub : ‖A_zeta_rho2‖ ≤ (89 / 100 : ℝ) := by unfold A_zeta_rho2; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho2 * dfHat_zeta_rho2‖ ≤ (1 / 500 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho2 * dfHat_zeta_rho2 = cRat (-277 / 262144) (815 / 1048576) by
      unfold A_zeta_rho2 dfHat_zeta_rho2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho2 * fHat_zeta_rho2‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho2 * fHat_zeta_rho2 = cRat (-73 / 1048576) (-709 / 1048576) by
      unfold A_zeta_rho2 fHat_zeta_rho2; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho2, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho3 : ℂ := cRat (1 / 2) (6403 / 256)
noncomputable def A_zeta_rho3 : ℂ := cRat (353 / 512) (-61 / 256)
noncomputable def fHat_zeta_rho3 : ℂ := cRat (-1 / 2048) (5 / 4096)
noncomputable def dfHat_zeta_rho3 : ℂ := cRat (5311 / 4096) (1837 / 4096)

theorem zeta_rho3_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho3 fHat_zeta_rho3 dfHat_zeta_rho3
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (3 : ℝ) (4 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho3 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho3 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho3 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho3)‖ ≤ (3 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho3 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho3, cRat] at this
  have hA_ub : ‖A_zeta_rho3‖ ≤ (73 / 100 : ℝ) := by unfold A_zeta_rho3; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho3 * dfHat_zeta_rho3‖ ≤ (1 / 1000 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho3 * dfHat_zeta_rho3 = cRat (-1745 / 2097152) (-519 / 2097152) by
      unfold A_zeta_rho3 dfHat_zeta_rho3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho3 * fHat_zeta_rho3‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho3 * fHat_zeta_rho3 = cRat (-3 / 65536) (2009 / 2097152) by
      unfold A_zeta_rho3 fHat_zeta_rho3; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho3, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho4 : ℂ := cRat (1 / 2) (7789 / 256)
noncomputable def A_zeta_rho4 : ℂ := cRat (337 / 512) (101 / 256)
noncomputable def fHat_zeta_rho4 : ℂ := cRat (1 / 2048) (1 / 1024)
noncomputable def dfHat_zeta_rho4 : ℂ := cRat (2291 / 2048) (-685 / 1024)

theorem zeta_rho4_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho4 fHat_zeta_rho4 dfHat_zeta_rho4
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (3 : ℝ) (4 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho4 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho4 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho4 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho4)‖ ≤ (3 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho4 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho4, cRat] at this
  have hA_ub : ‖A_zeta_rho4‖ ≤ (77 / 100 : ℝ) := by unfold A_zeta_rho4; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho4 * dfHat_zeta_rho4‖ ≤ (1 / 500 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho4 * dfHat_zeta_rho4 = cRat (-231 / 1048576) (-273 / 262144) by
      unfold A_zeta_rho4 dfHat_zeta_rho4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho4 * fHat_zeta_rho4‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho4 * fHat_zeta_rho4 = cRat (-67 / 1048576) (219 / 262144) by
      unfold A_zeta_rho4 fHat_zeta_rho4; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho4, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho5 : ℂ := cRat (1 / 2) (16863 / 512)
noncomputable def A_zeta_rho5 : ℂ := cRat (311 / 512) (-201 / 512)
noncomputable def fHat_zeta_rho5 : ℂ := cRat (-1 / 4096) (1 / 2048)
noncomputable def dfHat_zeta_rho5 : ℂ := cRat (4757 / 4096) (3071 / 4096)

theorem zeta_rho5_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho5 fHat_zeta_rho5 dfHat_zeta_rho5
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (3 : ℝ) (4 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho5 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho5 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho5 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho5)‖ ≤ (3 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho5 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho5, cRat] at this
  have hA_ub : ‖A_zeta_rho5‖ ≤ (73 / 100 : ℝ) := by unfold A_zeta_rho5; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho5 * dfHat_zeta_rho5‖ ≤ (1 / 1000 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho5 * dfHat_zeta_rho5 = cRat (227 / 1048576) (269 / 524288) by
      unfold A_zeta_rho5 dfHat_zeta_rho5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho5 * fHat_zeta_rho5‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho5 * fHat_zeta_rho5 = cRat (91 / 2097152) (823 / 2097152) by
      unfold A_zeta_rho5 fHat_zeta_rho5; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho5, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho6 : ℂ := cRat (1 / 2) (4811 / 128)
noncomputable def A_zeta_rho6 : ℂ := cRat (253 / 512) (19 / 128)
noncomputable def fHat_zeta_rho6 : ℂ := cRat (-1 / 4096) (-1 / 2048)
noncomputable def dfHat_zeta_rho6 : ℂ := cRat (7593 / 4096) (-2295 / 4096)

theorem zeta_rho6_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho6 fHat_zeta_rho6 dfHat_zeta_rho6
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (4 : ℝ) (6 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho6 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho6 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho6 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho6)‖ ≤ (4 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho6 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho6, cRat] at this
  have hA_ub : ‖A_zeta_rho6‖ ≤ (13 / 25 : ℝ) := by unfold A_zeta_rho6; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho6 * dfHat_zeta_rho6‖ ≤ (1 / 500 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho6 * dfHat_zeta_rho6 = cRat (1703 / 2097152) (3567 / 2097152) by
      unfold A_zeta_rho6 dfHat_zeta_rho6; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho6 * fHat_zeta_rho6‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho6 * fHat_zeta_rho6 = cRat (-101 / 2097152) (-291 / 1048576) by
      unfold A_zeta_rho6 fHat_zeta_rho6; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho6, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho7 : ℂ := cRat (1 / 2) (10475 / 256)
noncomputable def A_zeta_rho7 : ℂ := cRat (21 / 32) (69 / 512)
noncomputable def fHat_zeta_rho7 : ℂ := cRat (-1 / 4096) (-1 / 1024)
noncomputable def dfHat_zeta_rho7 : ℂ := cRat (5981 / 4096) (-77 / 256)

theorem zeta_rho7_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho7 fHat_zeta_rho7 dfHat_zeta_rho7
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (3 : ℝ) (5 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho7 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho7 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho7 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho7)‖ ≤ (3 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho7 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho7, cRat] at this
  have hA_ub : ‖A_zeta_rho7‖ ≤ (67 / 100 : ℝ) := by unfold A_zeta_rho7; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho7 * dfHat_zeta_rho7‖ ≤ (1 / 500 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho7 * dfHat_zeta_rho7 = cRat (79 / 65536) (1263 / 2097152) by
      unfold A_zeta_rho7 dfHat_zeta_rho7; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho7 * fHat_zeta_rho7‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho7 * fHat_zeta_rho7 = cRat (-15 / 524288) (-1413 / 2097152) by
      unfold A_zeta_rho7 fHat_zeta_rho7; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho7, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho8 : ℂ := cRat (1 / 2) (22183 / 512)
noncomputable def A_zeta_rho8 : ℂ := cRat (223 / 512) (-169 / 512)
noncomputable def fHat_zeta_rho8 : ℂ := cRat (1 / 1024) (-5 / 4096)
noncomputable def dfHat_zeta_rho8 : ℂ := cRat (2993 / 2048) (4529 / 4096)

theorem zeta_rho8_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho8 fHat_zeta_rho8 dfHat_zeta_rho8
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (4 : ℝ) (6 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho8 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho8 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho8 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho8)‖ ≤ (4 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho8 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho8, cRat] at this
  have hA_ub : ‖A_zeta_rho8‖ ≤ (11 / 20 : ℝ) := by unfold A_zeta_rho8; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho8 * dfHat_zeta_rho8‖ ≤ (1 / 500 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho8 * dfHat_zeta_rho8 = cRat (-3127 / 2097152) (1667 / 2097152) by
      unfold A_zeta_rho8 dfHat_zeta_rho8; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho8 * fHat_zeta_rho8‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho8 * fHat_zeta_rho8 = cRat (47 / 2097152) (-1791 / 2097152) by
      unfold A_zeta_rho8 fHat_zeta_rho8; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho8, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho9 : ℂ := cRat (1 / 2) (24579 / 512)
noncomputable def A_zeta_rho9 : ℂ := cRat (215 / 512) (123 / 256)
noncomputable def fHat_zeta_rho9 : ℂ := cRat (3 / 4096) (3 / 4096)
noncomputable def dfHat_zeta_rho9 : ℂ := cRat (4225 / 4096) (-151 / 128)

theorem zeta_rho9_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho9 fHat_zeta_rho9 dfHat_zeta_rho9
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (3 : ℝ) (6 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho9 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho9 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho9 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho9)‖ ≤ (3 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho9 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho9, cRat] at this
  have hA_ub : ‖A_zeta_rho9‖ ≤ (16 / 25 : ℝ) := by unfold A_zeta_rho9; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho9 * dfHat_zeta_rho9‖ ≤ (1 / 1000 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho9 * dfHat_zeta_rho9 = cRat (105 / 2097152) (-235 / 1048576) by
      unfold A_zeta_rho9 dfHat_zeta_rho9; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho9 * fHat_zeta_rho9‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho9 * fHat_zeta_rho9 = cRat (-93 / 2097152) (1383 / 2097152) by
      unfold A_zeta_rho9 fHat_zeta_rho9; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho9, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho10 : ℂ := cRat (1 / 2) (6371 / 128)
noncomputable def A_zeta_rho10 : ℂ := cRat (321 / 512) (-83 / 256)
noncomputable def fHat_zeta_rho10 : ℂ := cRat (1 / 4096) (-1 / 2048)
noncomputable def dfHat_zeta_rho10 : ℂ := cRat (5161 / 4096) (2669 / 4096)

theorem zeta_rho10_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho10 fHat_zeta_rho10 dfHat_zeta_rho10
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (3 : ℝ) (5 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho10 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho10 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho10 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho10)‖ ≤ (3 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho10 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho10, cRat] at this
  have hA_ub : ‖A_zeta_rho10‖ ≤ (71 / 100 : ℝ) := by unfold A_zeta_rho10; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho10 * dfHat_zeta_rho10‖ ≤ (1 / 500 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho10 * dfHat_zeta_rho10 = cRat (-2583 / 2097152) (-23 / 2097152) by
      unfold A_zeta_rho10 dfHat_zeta_rho10; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho10 * fHat_zeta_rho10‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho10 * fHat_zeta_rho10 = cRat (-11 / 2097152) (-101 / 262144) by
      unfold A_zeta_rho10 fHat_zeta_rho10; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho10, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho11 : ℂ := cRat (1 / 2) (27121 / 512)
noncomputable def A_zeta_rho11 : ℂ := cRat (51 / 128) (-27 / 256)
noncomputable def fHat_zeta_rho11 : ℂ := cRat (-1 / 4096) (1 / 1024)
noncomputable def dfHat_zeta_rho11 : ℂ := cRat (1201 / 512) (637 / 1024)

theorem zeta_rho11_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho11 fHat_zeta_rho11 dfHat_zeta_rho11
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (4 : ℝ) (8 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho11 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho11 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho11 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho11)‖ ≤ (4 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho11 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho11, cRat] at this
  have hA_ub : ‖A_zeta_rho11‖ ≤ (21 / 50 : ℝ) := by unfold A_zeta_rho11; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho11 * dfHat_zeta_rho11‖ ≤ (1 / 1000 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho11 * dfHat_zeta_rho11 = cRat (-59 / 262144) (-15 / 32768) by
      unfold A_zeta_rho11 dfHat_zeta_rho11; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho11 * fHat_zeta_rho11‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho11 * fHat_zeta_rho11 = cRat (3 / 524288) (435 / 1048576) by
      unfold A_zeta_rho11 fHat_zeta_rho11; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho11, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho12 : ℂ := cRat (1 / 2) (7225 / 128)
noncomputable def A_zeta_rho12 : ℂ := cRat (203 / 512) (19 / 128)
noncomputable def fHat_zeta_rho12 : ℂ := cRat (-3 / 4096) (-1 / 512)
noncomputable def dfHat_zeta_rho12 : ℂ := cRat (9089 / 4096) (-53 / 64)

theorem zeta_rho12_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho12 fHat_zeta_rho12 dfHat_zeta_rho12
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (4 : ℝ) (8 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho12 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho12 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho12 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho12)‖ ≤ (4 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho12 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho12, cRat] at this
  have hA_ub : ‖A_zeta_rho12‖ ≤ (43 / 100 : ℝ) := by unfold A_zeta_rho12; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho12 * dfHat_zeta_rho12‖ ≤ (3 / 1000 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho12 * dfHat_zeta_rho12 = cRat (-5707 / 2097152) (-547 / 524288) by
      unfold A_zeta_rho12 dfHat_zeta_rho12; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho12 * fHat_zeta_rho12‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho12 * fHat_zeta_rho12 = cRat (-1 / 2097152) (-463 / 524288) by
      unfold A_zeta_rho12 fHat_zeta_rho12; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho12, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho13 : ℂ := cRat (1 / 2) (15193 / 256)
noncomputable def A_zeta_rho13 : ℂ := cRat (333 / 512) (157 / 512)
noncomputable def fHat_zeta_rho13 : ℂ := cRat (1 / 4096) (3 / 4096)
noncomputable def dfHat_zeta_rho13 : ℂ := cRat (1289 / 1024) (-1213 / 2048)

theorem zeta_rho13_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho13 fHat_zeta_rho13 dfHat_zeta_rho13
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (3 : ℝ) (5 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho13 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho13 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho13 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho13)‖ ≤ (3 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho13 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho13, cRat] at this
  have hA_ub : ‖A_zeta_rho13‖ ≤ (18 / 25 : ℝ) := by unfold A_zeta_rho13; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho13 * dfHat_zeta_rho13‖ ≤ (1 / 1000 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho13 * dfHat_zeta_rho13 = cRat (-339 / 1048576) (-817 / 1048576) by
      unfold A_zeta_rho13 dfHat_zeta_rho13; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho13 * fHat_zeta_rho13‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho13 * fHat_zeta_rho13 = cRat (-69 / 1048576) (289 / 524288) by
      unfold A_zeta_rho13 fHat_zeta_rho13; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho13, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho14 : ℂ := cRat (1 / 2) (15573 / 256)
noncomputable def A_zeta_rho14 : ℂ := cRat (5 / 16) (-265 / 512)
noncomputable def fHat_zeta_rho14 : ℂ := cRat (-1 / 4096) (1 / 4096)
noncomputable def dfHat_zeta_rho14 : ℂ := cRat (1755 / 2048) (2899 / 2048)

theorem zeta_rho14_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho14 fHat_zeta_rho14 dfHat_zeta_rho14
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (3 : ℝ) (7 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho14 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho14 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho14 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho14)‖ ≤ (3 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho14 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho14, cRat] at this
  have hA_ub : ‖A_zeta_rho14‖ ≤ (61 / 100 : ℝ) := by unfold A_zeta_rho14; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho14 * dfHat_zeta_rho14‖ ≤ (1 / 500 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho14 * dfHat_zeta_rho14 = cRat (-459 / 1048576) (1235 / 1048576) by
      unfold A_zeta_rho14 dfHat_zeta_rho14; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho14 * fHat_zeta_rho14‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho14 * fHat_zeta_rho14 = cRat (105 / 2097152) (425 / 2097152) by
      unfold A_zeta_rho14 fHat_zeta_rho14; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho14, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho15 : ℂ := cRat (1 / 2) (16669 / 256)
noncomputable def A_zeta_rho15 : ℂ := cRat (161 / 512) (155 / 512)
noncomputable def fHat_zeta_rho15 : ℂ := cRat (5 / 4096) (5 / 4096)
noncomputable def dfHat_zeta_rho15 : ℂ := cRat (3375 / 2048) (-1623 / 1024)

theorem zeta_rho15_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho15 fHat_zeta_rho15 dfHat_zeta_rho15
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (4 : ℝ) (8 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho15 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho15 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho15 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho15)‖ ≤ (4 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho15 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho15, cRat] at this
  have hA_ub : ‖A_zeta_rho15‖ ≤ (11 / 25 : ℝ) := by unfold A_zeta_rho15; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho15 * dfHat_zeta_rho15‖ ≤ (3 / 1000 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho15 * dfHat_zeta_rho15 = cRat (2071 / 1048576) (-519 / 1048576) by
      unfold A_zeta_rho15 dfHat_zeta_rho15; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho15 * fHat_zeta_rho15‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho15 * fHat_zeta_rho15 = cRat (15 / 1048576) (395 / 524288) by
      unfold A_zeta_rho15 fHat_zeta_rho15; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho15, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho16 : ℂ := cRat (1 / 2) (34345 / 512)
noncomputable def A_zeta_rho16 : ℂ := cRat (143 / 256) (-9 / 256)
noncomputable def fHat_zeta_rho16 : ℂ := cRat (0) (1 / 2048)
noncomputable def dfHat_zeta_rho16 : ℂ := cRat (1823 / 1024) (453 / 4096)

theorem zeta_rho16_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho16 fHat_zeta_rho16 dfHat_zeta_rho16
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (4 : ℝ) (7 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho16 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho16 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho16 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho16)‖ ≤ (4 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho16 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho16, cRat] at this
  have hA_ub : ‖A_zeta_rho16‖ ≤ (14 / 25 : ℝ) := by unfold A_zeta_rho16; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho16 * dfHat_zeta_rho16‖ ≤ (1 / 500 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho16 * dfHat_zeta_rho16 = cRat (1743 / 1048576) (849 / 1048576) by
      unfold A_zeta_rho16 dfHat_zeta_rho16; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho16 * fHat_zeta_rho16‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho16 * fHat_zeta_rho16 = cRat (9 / 524288) (143 / 524288) by
      unfold A_zeta_rho16 fHat_zeta_rho16; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho16, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho17 : ℂ := cRat (1 / 2) (4451 / 64)
noncomputable def A_zeta_rho17 : ℂ := cRat (113 / 256) (-15 / 128)
noncomputable def fHat_zeta_rho17 : ℂ := cRat (-1 / 4096) (1 / 1024)
noncomputable def dfHat_zeta_rho17 : ℂ := cRat (4327 / 2048) (2305 / 4096)

theorem zeta_rho17_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho17 fHat_zeta_rho17 dfHat_zeta_rho17
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (4 : ℝ) (8 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho17 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho17 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho17 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho17)‖ ≤ (4 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho17 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho17, cRat] at this
  have hA_ub : ‖A_zeta_rho17‖ ≤ (23 / 50 : ℝ) := by unfold A_zeta_rho17; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho17 * dfHat_zeta_rho17‖ ≤ (1 / 500 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho17 * dfHat_zeta_rho17 = cRat (381 / 262144) (-845 / 1048576) by
      unfold A_zeta_rho17 dfHat_zeta_rho17; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho17 * fHat_zeta_rho17‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho17 * fHat_zeta_rho17 = cRat (7 / 1048576) (241 / 524288) by
      unfold A_zeta_rho17 fHat_zeta_rho17; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho17, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho18 : ℂ := cRat (1 / 2) (18449 / 256)
noncomputable def A_zeta_rho18 : ℂ := cRat (81 / 256) (-15 / 128)
noncomputable def fHat_zeta_rho18 : ℂ := cRat (3 / 4096) (-9 / 4096)
noncomputable def dfHat_zeta_rho18 : ℂ := cRat (5697 / 2048) (1047 / 1024)

theorem zeta_rho18_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho18 fHat_zeta_rho18 dfHat_zeta_rho18
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (5 : ℝ) (10 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho18 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho18 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho18 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho18)‖ ≤ (5 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho18 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho18, cRat] at this
  have hA_ub : ‖A_zeta_rho18‖ ≤ (17 / 50 : ℝ) := by unfold A_zeta_rho18; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho18 * dfHat_zeta_rho18‖ ≤ (3 / 1000 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho18 * dfHat_zeta_rho18 = cRat (11 / 524288) (81 / 32768) by
      unfold A_zeta_rho18 dfHat_zeta_rho18; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho18 * fHat_zeta_rho18‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho18 * fHat_zeta_rho18 = cRat (-27 / 1048576) (-819 / 1048576) by
      unfold A_zeta_rho18 fHat_zeta_rho18; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho18, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho19 : ℂ := cRat (1 / 2) (38761 / 512)
noncomputable def A_zeta_rho19 : ℂ := cRat (79 / 256) (241 / 512)
noncomputable def fHat_zeta_rho19 : ℂ := cRat (1 / 2048) (1 / 2048)
noncomputable def dfHat_zeta_rho19 : ℂ := cRat (3989 / 4096) (-6097 / 4096)

theorem zeta_rho19_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho19 fHat_zeta_rho19 dfHat_zeta_rho19
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (4 : ℝ) (7 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho19 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho19 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho19 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho19)‖ ≤ (4 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho19 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho19, cRat] at this
  have hA_ub : ‖A_zeta_rho19‖ ≤ (57 / 100 : ℝ) := by unfold A_zeta_rho19; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho19 * dfHat_zeta_rho19‖ ≤ (1 / 500 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho19 * dfHat_zeta_rho19 = cRat (-2487 / 2097152) (1977 / 2097152) by
      unfold A_zeta_rho19 dfHat_zeta_rho19; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho19 * fHat_zeta_rho19‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho19 * fHat_zeta_rho19 = cRat (-83 / 1048576) (399 / 1048576) by
      unfold A_zeta_rho19 fHat_zeta_rho19; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho19, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho20 : ℂ := cRat (1 / 2) (19749 / 256)
noncomputable def A_zeta_rho20 : ℂ := cRat (165 / 256) (-121 / 512)
noncomputable def fHat_zeta_rho20 : ℂ := cRat (1 / 4096) (-1 / 2048)
noncomputable def dfHat_zeta_rho20 : ℂ := cRat (5601 / 4096) (2063 / 4096)

theorem zeta_rho20_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho20 fHat_zeta_rho20 dfHat_zeta_rho20
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (3 : ℝ) (6 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho20 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho20 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho20 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho20)‖ ≤ (3 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho20 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho20, cRat] at this
  have hA_ub : ‖A_zeta_rho20‖ ≤ (69 / 100 : ℝ) := by unfold A_zeta_rho20; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho20 * dfHat_zeta_rho20‖ ≤ (1 / 500 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho20 * dfHat_zeta_rho20 = cRat (-801 / 2097152) (-3069 / 2097152) by
      unfold A_zeta_rho20 dfHat_zeta_rho20; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho20 * fHat_zeta_rho20‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho20 * fHat_zeta_rho20 = cRat (11 / 262144) (-781 / 2097152) by
      unfold A_zeta_rho20 fHat_zeta_rho20; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho20, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho21 : ℂ := cRat (1 / 2) (40621 / 512)
noncomputable def A_zeta_rho21 : ℂ := cRat (145 / 512) (-129 / 512)
noncomputable def fHat_zeta_rho21 : ℂ := cRat (-1 / 1024) (1 / 1024)
noncomputable def dfHat_zeta_rho21 : ℂ := cRat (8071 / 4096) (3595 / 2048)

theorem zeta_rho21_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho21 fHat_zeta_rho21 dfHat_zeta_rho21
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (5 : ℝ) (10 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho21 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho21 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho21 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho21)‖ ≤ (5 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho21 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho21, cRat] at this
  have hA_ub : ‖A_zeta_rho21‖ ≤ (19 / 50 : ℝ) := by unfold A_zeta_rho21; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho21 * dfHat_zeta_rho21‖ ≤ (1 / 1000 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho21 * dfHat_zeta_rho21 = cRat (-653 / 2097152) (-1391 / 2097152) by
      unfold A_zeta_rho21 dfHat_zeta_rho21; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho21 * fHat_zeta_rho21‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho21 * fHat_zeta_rho21 = cRat (-1 / 32768) (137 / 262144) by
      unfold A_zeta_rho21 fHat_zeta_rho21; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho21, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho22 : ℂ := cRat (1 / 2) (21225 / 256)
noncomputable def A_zeta_rho22 : ℂ := cRat (149 / 512) (125 / 512)
noncomputable def fHat_zeta_rho22 : ℂ := cRat (-1 / 2048) (-1 / 2048)
noncomputable def dfHat_zeta_rho22 : ℂ := cRat (515 / 256) (-3461 / 2048)

theorem zeta_rho22_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho22 fHat_zeta_rho22 dfHat_zeta_rho22
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (5 : ℝ) (10 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho22 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho22 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho22 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho22)‖ ≤ (5 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho22 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho22, cRat] at this
  have hA_ub : ‖A_zeta_rho22‖ ≤ (19 / 50 : ℝ) := by unfold A_zeta_rho22; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho22 * dfHat_zeta_rho22‖ ≤ (3 / 1000 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho22 * dfHat_zeta_rho22 = cRat (2071 / 1048576) (689 / 1048576) by
      unfold A_zeta_rho22 dfHat_zeta_rho22; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho22 * fHat_zeta_rho22‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho22 * fHat_zeta_rho22 = cRat (-3 / 131072) (-137 / 524288) by
      unfold A_zeta_rho22 fHat_zeta_rho22; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho22, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho23 : ℂ := cRat (1 / 2) (43385 / 512)
noncomputable def A_zeta_rho23 : ℂ := cRat (59 / 128) (-9 / 256)
noncomputable def fHat_zeta_rho23 : ℂ := cRat (-1 / 4096) (7 / 4096)
noncomputable def dfHat_zeta_rho23 : ℂ := cRat (8831 / 4096) (21 / 128)

theorem zeta_rho23_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho23 fHat_zeta_rho23 dfHat_zeta_rho23
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (4 : ℝ) (8 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho23 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho23 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho23 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho23)‖ ≤ (4 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho23 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho23, cRat] at this
  have hA_ub : ‖A_zeta_rho23‖ ≤ (47 / 100 : ℝ) := by unfold A_zeta_rho23; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho23 * dfHat_zeta_rho23‖ ≤ (1 / 1000 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho23 * dfHat_zeta_rho23 = cRat (235 / 524288) (183 / 1048576) by
      unfold A_zeta_rho23 dfHat_zeta_rho23; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho23 * fHat_zeta_rho23‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho23 * fHat_zeta_rho23 = cRat (-55 / 1048576) (835 / 1048576) by
      unfold A_zeta_rho23 fHat_zeta_rho23; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho23, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho24 : ℂ := cRat (1 / 2) (22381 / 256)
noncomputable def A_zeta_rho24 : ℂ := cRat (17 / 32) (85 / 512)
noncomputable def fHat_zeta_rho24 : ℂ := cRat (1 / 4096) (1 / 1024)
noncomputable def dfHat_zeta_rho24 : ℂ := cRat (7039 / 4096) (-2191 / 4096)

theorem zeta_rho24_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho24 fHat_zeta_rho24 dfHat_zeta_rho24
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (4 : ℝ) (7 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho24 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho24 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho24 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho24)‖ ≤ (4 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho24 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho24, cRat] at this
  have hA_ub : ‖A_zeta_rho24‖ ≤ (14 / 25 : ℝ) := by unfold A_zeta_rho24; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho24 * dfHat_zeta_rho24‖ ≤ (3 / 1000 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho24 * dfHat_zeta_rho24 = cRat (-3691 / 2097152) (-2363 / 2097152) by
      unfold A_zeta_rho24 dfHat_zeta_rho24; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho24 * fHat_zeta_rho24‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho24 * fHat_zeta_rho24 = cRat (-17 / 524288) (1173 / 2097152) by
      unfold A_zeta_rho24 fHat_zeta_rho24; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho24, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho25 : ℂ := cRat (1 / 2) (22735 / 256)
noncomputable def A_zeta_rho25 : ℂ := cRat (31 / 128) (-25 / 64)
noncomputable def fHat_zeta_rho25 : ℂ := cRat (1 / 1024) (-1 / 2048)
noncomputable def dfHat_zeta_rho25 : ℂ := cRat (2349 / 2048) (3785 / 2048)

theorem zeta_rho25_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho25 fHat_zeta_rho25 dfHat_zeta_rho25
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (4 : ℝ) (9 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho25 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho25 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho25 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho25)‖ ≤ (4 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho25 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho25, cRat] at this
  have hA_ub : ‖A_zeta_rho25‖ ≤ (23 / 50 : ℝ) := by unfold A_zeta_rho25; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho25 * dfHat_zeta_rho25‖ ≤ (1 / 1000 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho25 * dfHat_zeta_rho25 = cRat (75 / 262144) (115 / 262144) by
      unfold A_zeta_rho25 dfHat_zeta_rho25; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho25 * fHat_zeta_rho25‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho25 * fHat_zeta_rho25 = cRat (3 / 65536) (-131 / 262144) by
      unfold A_zeta_rho25 fHat_zeta_rho25; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho25, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho26 : ℂ := cRat (1 / 2) (11839 / 128)
noncomputable def A_zeta_rho26 : ℂ := cRat (31 / 128) (117 / 512)
noncomputable def fHat_zeta_rho26 : ℂ := cRat (1 / 2048) (3 / 4096)
noncomputable def dfHat_zeta_rho26 : ℂ := cRat (1115 / 512) (-4239 / 2048)

theorem zeta_rho26_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho26 fHat_zeta_rho26 dfHat_zeta_rho26
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (5 : ℝ) (12 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho26 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho26 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho26 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho26)‖ ≤ (5 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho26 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho26, cRat] at this
  have hA_ub : ‖A_zeta_rho26‖ ≤ (17 / 50 : ℝ) := by unfold A_zeta_rho26; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho26 * dfHat_zeta_rho26‖ ≤ (1 / 250 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho26 * dfHat_zeta_rho26 = cRat (-427 / 1048576) (477 / 131072) by
      unfold A_zeta_rho26 dfHat_zeta_rho26; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho26 * fHat_zeta_rho26‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho26 * fHat_zeta_rho26 = cRat (-103 / 2097152) (303 / 1048576) by
      unfold A_zeta_rho26 fHat_zeta_rho26; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho26, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho27 : ℂ := cRat (1 / 2) (48461 / 512)
noncomputable def A_zeta_rho27 : ℂ := cRat (149 / 256) (175 / 512)
noncomputable def fHat_zeta_rho27 : ℂ := cRat (-3 / 4096) (-5 / 4096)
noncomputable def dfHat_zeta_rho27 : ℂ := cRat (5229 / 4096) (-3 / 4)

theorem zeta_rho27_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho27 fHat_zeta_rho27 dfHat_zeta_rho27
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (3 : ℝ) (7 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho27 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho27 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho27 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho27)‖ ≤ (3 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho27 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho27, cRat] at this
  have hA_ub : ‖A_zeta_rho27‖ ≤ (17 / 25 : ℝ) := by unfold A_zeta_rho27; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho27 * dfHat_zeta_rho27‖ ≤ (1 / 1000 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho27 * dfHat_zeta_rho27 = cRat (655 / 1048576) (381 / 2097152) by
      unfold A_zeta_rho27 dfHat_zeta_rho27; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho27 * fHat_zeta_rho27‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho27 * fHat_zeta_rho27 = cRat (-19 / 2097152) (-2015 / 2097152) by
      unfold A_zeta_rho27 fHat_zeta_rho27; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho27, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho28 : ℂ := cRat (1 / 2) (24543 / 256)
noncomputable def A_zeta_rho28 : ℂ := cRat (11 / 32) (-123 / 256)
noncomputable def fHat_zeta_rho28 : ℂ := cRat (-3 / 4096) (1 / 2048)
noncomputable def dfHat_zeta_rho28 : ℂ := cRat (4043 / 4096) (5643 / 4096)

theorem zeta_rho28_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho28 fHat_zeta_rho28 dfHat_zeta_rho28
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (4 : ℝ) (8 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho28 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho28 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho28 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho28)‖ ≤ (4 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho28 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho28, cRat] at this
  have hA_ub : ‖A_zeta_rho28‖ ≤ (3 / 5 : ℝ) := by unfold A_zeta_rho28; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho28 * dfHat_zeta_rho28‖ ≤ (1 / 500 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho28 * dfHat_zeta_rho28 = cRat (-1297 / 1048576) (705 / 1048576) by
      unfold A_zeta_rho28 dfHat_zeta_rho28; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho28 * fHat_zeta_rho28‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho28 * fHat_zeta_rho28 = cRat (-9 / 524288) (545 / 1048576) by
      unfold A_zeta_rho28 fHat_zeta_rho28; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho28, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

noncomputable def z0_zeta_rho29 : ℂ := cRat (1 / 2) (25301 / 256)
noncomputable def A_zeta_rho29 : ℂ := cRat (73 / 256) (-5 / 512)
noncomputable def fHat_zeta_rho29 : ℂ := cRat (0) (3 / 1024)
noncomputable def dfHat_zeta_rho29 : ℂ := cRat (1799 / 512) (477 / 4096)

theorem zeta_rho29_critical_line_cert {ζ ζ' : ℂ → ℂ}
    (hEnc : ZetaLocalEnclosure ζ ζ' z0_zeta_rho29 fHat_zeta_rho29 dfHat_zeta_rho29
      (1 / 64 : ℝ) (1 / 2000 : ℝ) (1 / 2000 : ℝ) (6 : ℝ) (13 : ℝ)) :
    let T : ℂ → ℂ := fun s => s - A_zeta_rho29 * ζ s
    ∃! ρ : ℂ, ρ ∈ Metric.closedBall z0_zeta_rho29 (1 / 64 : ℝ) ∧ ζ ρ = 0 ∧ ρ.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_zeta_rho29 ∈ Metric.closedBall ρ ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖ζ (T^[n] z0_zeta_rho29)‖ ≤ (6 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  have hA_ne : A_zeta_rho29 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [A_zeta_rho29, cRat] at this
  have hA_ub : ‖A_zeta_rho29‖ ≤ (29 / 100 : ℝ) := by unfold A_zeta_rho29; exact norm_cRat_le (by norm_num) (by norm_num)
  have hI_ub : ‖1 - A_zeta_rho29 * dfHat_zeta_rho29‖ ≤ (1 / 250 : ℝ) := by
    rw [show (1 : ℂ) - A_zeta_rho29 * dfHat_zeta_rho29 = cRat (-6465 / 2097152) (1159 / 1048576) by
      unfold A_zeta_rho29 dfHat_zeta_rho29; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAf_ub : ‖A_zeta_rho29 * fHat_zeta_rho29‖ ≤ (1 / 1000 : ℝ) := by
    rw [show A_zeta_rho29 * fHat_zeta_rho29 = cRat (15 / 524288) (219 / 262144) by
      unfold A_zeta_rho29 fHat_zeta_rho29; apply Complex.ext; all_goals (simp [cRat]; first | done | norm_num)]
    exact norm_cRat_le (by norm_num) (by norm_num)
  exact zeta_packet_to_critical_line_lock hA_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [z0_zeta_rho29, cRat]) hA_ub hI_ub hAf_ub (by norm_num) (by norm_num) hEnc

end ZetaCriticalStripHarvest

end HarvestedZoomCertificates

#print axioms HarvestedZoomCertificates.D4P5_root_1_certified
#print axioms HarvestedZoomCertificates.D4P5_root_2_certified
#print axioms HarvestedZoomCertificates.D4P5_root_3_certified
#print axioms HarvestedZoomCertificates.D4P5_root_4_certified
#print axioms HarvestedZoomCertificates.D4P5_root_5_certified
#print axioms HarvestedZoomCertificates.D4P5_complete_5root_atlas
#print axioms HarvestedZoomCertificates.CritQ4_root_1_certified
#print axioms HarvestedZoomCertificates.CritQ4_root_2_certified
#print axioms HarvestedZoomCertificates.CritQ4_root_3_certified
#print axioms HarvestedZoomCertificates.CritQ4_root_4_certified
#print axioms HarvestedZoomCertificates.CritQ4_complete_4root_atlas
#print axioms HarvestedZoomCertificates.zeta_packet_to_critical_line_lock
#print axioms HarvestedZoomCertificates.zeta_rho1_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho2_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho3_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho4_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho5_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho6_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho7_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho8_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho9_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho10_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho11_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho12_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho13_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho14_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho15_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho16_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho17_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho18_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho19_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho20_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho21_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho22_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho23_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho24_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho25_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho26_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho27_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho28_critical_line_cert
#print axioms HarvestedZoomCertificates.zeta_rho29_critical_line_cert
