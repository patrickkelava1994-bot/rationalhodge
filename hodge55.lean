/-
  hodge55.lean (SigmoidSplitVortexHalfCert)

  Self-contained Lean 4 + Mathlib4 complex interval-verified certificate pushing
  `hodge44.lean`'s near-pole vortical intersection `P_{π/6}(z) = f_γ(z)` PAST the
  critical double-pole symmetry-breaking cutoff `γ_c = 1/4` into the **split-vortex
  regime `γ = 1/2`** (`f_{1/2}(z) = 1 + 4 / (1 + e^(-z) + (1/2) e^(-2z))`),
  importing `hodge54.lean`'s universal `generalized_darboux_bridge`:

    1. Exact Gaussian Split-Vortex Euler Pole-Shift (`exp_neg_eq_split_vortex_shift`):
       at the upper split vortex pole `p_+ = -ln(2)/2 + (5π/4) i`, proves the exact
       zero-approximation identity `e^(-w) = (-1 + i) · e^(-(w - p_+))` and exact
       denominator expansion
         `D_{1/2}(e^(-w)) = (-1 - i) u + (-1 + i)(e^u - (1 + u)) - i (e^(2u) - (1 + 2u))`.
    2. Self-Contained Rational Bracket for `ln(2)/2` (`log2_half_approx`), `π`, and `√3`,
       plus uniform split-vortex pole avoidance on `closedBall z_0 (1/1024)`:
         `3/50 < ‖D_{1/2}(e^(-w))‖ ≤ 1/10`, `‖e^(-w)‖ ≤ 38/25`, `‖g''_{1/2}(w)‖ ≤ 695`.
    3. Main Theorem (`T_VORT_PI6_gamma_half_interval_verified`): unique complex root
       `z* ∈ closedBall z_0 (1/1024) ⊂ (-31/100, -29/100) × (79/20, 99/25)` via
       simplified Newton contraction (`K = 1/4`), satisfying `P_{π/6}(z*) = f_{1/2}(z*)`,
       `g_{1/2}(z*) = 0`, exact generalized Darboux identity via `hodge54.lean`, and
       certified complex Darboux transversality gaps `68 < ‖dg_{1/2}(z*)‖` and
       `680 < ‖dP_{π/6}(z*) - df_{1/2}(z*)‖`.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib
import hodge54

open scoped BigOperators
open Filter Topology
open SigmoidSymmetryBreakingBridge

namespace SigmoidSplitVortexHalfCert

/-! ============================================================================
    SECTION 1 — DEFINITIONS, COMPLEX MVT & BANACH CONTRACTION ENGINE
    ============================================================================ -/

section Engine

private noncomputable def cRat (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

/-- Complex split-vortex sigmoid `f_{1/2}(z) = 1 + 4 / (1 + e^(-z) + (1/2) e^(-2z))`. -/
noncomputable def fHalfC (z : ℂ) : ℂ := sigG (1 / 2 : ℂ) (Complex.exp (-z))

/-- Exact complex derivative `f'_{1/2}(z)`. -/
noncomputable def dfHalfC (z : ℂ) : ℂ := dSigG (1 / 2 : ℂ) (Complex.exp (-z))

/-- Phase-twisted roots of the `α = π/6` vortical polynomial `P_{π/6}(z)`. -/
noncomputable def r1Pi6 : ℂ := (1 + (1 / 2 : ℂ) * Complex.I) * Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I)
noncomputable def r2Pi6 : ℂ := (3 / 10 : ℂ) * Complex.exp (((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I)
noncomputable def r3Pi6 : ℂ := -(4 / 5 : ℂ)

noncomputable def Ppi6 (z : ℂ) : ℂ := (z - r1Pi6) * (z - r2Pi6) * (z - r3Pi6)

noncomputable def dPpi6 (z : ℂ) : ℂ :=
  (z - r2Pi6) * (z - r3Pi6) + (z - r1Pi6) * (z - r3Pi6) + (z - r1Pi6) * (z - r2Pi6)

noncomputable def d2Ppi6 (z : ℂ) : ℂ :=
  2 * ((z - r1Pi6) + (z - r2Pi6) + (z - r3Pi6))

/-- Cleared-denominator entire intersection function `g_{1/2}(z)` via `hodge54.lean`. -/
noncomputable def gHalfPi6 (z : ℂ) : ℂ := interEntireG (1 / 2 : ℂ) (Ppi6 z) (Complex.exp (-z))

/-- Exact complex first derivative `dg_{1/2}(z)` via `hodge54.lean`. -/
noncomputable def dgHalfPi6 (z : ℂ) : ℂ :=
  dInterEntireG (1 / 2 : ℂ) (Ppi6 z) (dPpi6 z) (Complex.exp (-z))

/-- Exact complex second derivative `d²g_{1/2}(z)`. -/
noncomputable def d2gHalfPi6 (z : ℂ) : ℂ :=
  denomG (1 / 2 : ℂ) (Complex.exp (-z)) * d2Ppi6 z -
    2 * (Complex.exp (-z) + Complex.exp (-z) ^ 2) * dPpi6 z +
    (Ppi6 z - 1) * (Complex.exp (-z) + 2 * Complex.exp (-z) ^ 2)

private lemma hasDerivAt_Ppi6 (z : ℂ) : HasDerivAt Ppi6 (dPpi6 z) z := by
  have h1 : HasDerivAt (fun t : ℂ => t - r1Pi6) 1 z := (hasDerivAt_id z).sub_const r1Pi6
  have h2 : HasDerivAt (fun t : ℂ => t - r2Pi6) 1 z := (hasDerivAt_id z).sub_const r2Pi6
  have h3 : HasDerivAt (fun t : ℂ => t - r3Pi6) 1 z := (hasDerivAt_id z).sub_const r3Pi6
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  unfold dPpi6; simp only [Pi.mul_apply]; ring

private lemma hasDerivAt_dPpi6 (z : ℂ) : HasDerivAt dPpi6 (d2Ppi6 z) z := by
  have h1 : HasDerivAt (fun t : ℂ => t - r1Pi6) 1 z := (hasDerivAt_id z).sub_const r1Pi6
  have h2 : HasDerivAt (fun t : ℂ => t - r2Pi6) 1 z := (hasDerivAt_id z).sub_const r2Pi6
  have h3 : HasDerivAt (fun t : ℂ => t - r3Pi6) 1 z := (hasDerivAt_id z).sub_const r3Pi6
  refine (((h2.mul h3).add (h1.mul h3)).add (h1.mul h2)).congr_deriv ?_
  unfold d2Ppi6; ring

private lemma hasDerivAt_gHalfPi6 (z : ℂ) : HasDerivAt gHalfPi6 (dgHalfPi6 z) z := by
  have hneg : HasDerivAt (fun t : ℂ => -t) (-1) z := (hasDerivAt_id' z).neg
  have hexp : HasDerivAt (fun t : ℂ => Complex.exp (-t)) (Complex.exp (-z) * -1) z :=
    (Complex.hasDerivAt_exp (-z)).comp z hneg
  have hexp2 : HasDerivAt (fun t : ℂ => Complex.exp (-t) * Complex.exp (-t))
      ((Complex.exp (-z) * -1) * Complex.exp (-z) + Complex.exp (-z) * (Complex.exp (-z) * -1)) z :=
    hexp.mul hexp
  have hquad : HasDerivAt (fun t : ℂ => Complex.exp (-t) + (1 / 2 : ℂ) * (Complex.exp (-t) * Complex.exp (-t)))
      (Complex.exp (-z) * -1 + (1 / 2 : ℂ) * ((Complex.exp (-z) * -1) * Complex.exp (-z) +
        Complex.exp (-z) * (Complex.exp (-z) * -1))) z :=
    hexp.add (hexp2.const_mul (1 / 2 : ℂ))
  have hmul := ((hasDerivAt_Ppi6 z).sub_const 1).mul hquad
  have hadd := hmul.add ((hasDerivAt_Ppi6 z).sub_const 5)
  have hfn : gHalfPi6 = fun t : ℂ =>
      (Ppi6 t - 1) * (Complex.exp (-t) + (1 / 2 : ℂ) * (Complex.exp (-t) * Complex.exp (-t))) +
        (Ppi6 t - 5) := by
    funext t; unfold gHalfPi6 interEntireG; ring
  rw [hfn]
  refine hadd.congr_deriv ?_
  unfold dgHalfPi6 dInterEntireG denomG dDenomG; ring

private lemma hasDerivAt_dgHalfPi6 (z : ℂ) : HasDerivAt dgHalfPi6 (d2gHalfPi6 z) z := by
  have hneg : HasDerivAt (fun t : ℂ => -t) (-1) z := (hasDerivAt_id' z).neg
  have hexp : HasDerivAt (fun t : ℂ => Complex.exp (-t)) (Complex.exp (-z) * -1) z :=
    (Complex.hasDerivAt_exp (-z)).comp z hneg
  have hexp2 : HasDerivAt (fun t : ℂ => Complex.exp (-t) * Complex.exp (-t))
      ((Complex.exp (-z) * -1) * Complex.exp (-z) + Complex.exp (-z) * (Complex.exp (-z) * -1)) z :=
    hexp.mul hexp
  have hD : HasDerivAt (fun t : ℂ => 1 + Complex.exp (-t) + (1 / 2 : ℂ) * (Complex.exp (-t) * Complex.exp (-t)))
      (Complex.exp (-z) * -1 + (1 / 2 : ℂ) * ((Complex.exp (-z) * -1) * Complex.exp (-z) +
        Complex.exp (-z) * (Complex.exp (-z) * -1))) z :=
    (hexp.const_add 1).add (hexp2.const_mul (1 / 2 : ℂ))
  have hwD : HasDerivAt (fun t : ℂ => Complex.exp (-t) + Complex.exp (-t) * Complex.exp (-t))
      (Complex.exp (-z) * -1 + ((Complex.exp (-z) * -1) * Complex.exp (-z) +
        Complex.exp (-z) * (Complex.exp (-z) * -1))) z :=
    hexp.add hexp2
  have h1 := hD.mul (hasDerivAt_dPpi6 z)
  have h2 := ((hasDerivAt_Ppi6 z).sub_const 1).mul hwD
  have hfn : dgHalfPi6 = fun t : ℂ =>
      (1 + Complex.exp (-t) + (1 / 2 : ℂ) * (Complex.exp (-t) * Complex.exp (-t))) * dPpi6 t -
        (Ppi6 t - 1) * (Complex.exp (-t) + Complex.exp (-t) * Complex.exp (-t)) := by
    funext t; unfold dgHalfPi6 dInterEntireG denomG dDenomG; ring
  rw [hfn]
  refine (h1.sub h2).congr_deriv ?_
  unfold d2gHalfPi6 denomG; ring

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

private lemma complex_mvt_closedBall {f f' : ℂ → ℂ} {z0 x y : ℂ} {r C : ℝ}
    (hf : ∀ w : ℂ, HasDerivAt f (f' w) w)
    (hbound : ∀ w ∈ Metric.closedBall z0 r, ‖f' w‖ ≤ C)
    (hx : x ∈ Metric.closedBall z0 r) (hy : y ∈ Metric.closedBall z0 r) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  let γ : ℝ → ℂ := fun t => x + t • (y - x)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall z0 r := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hy ⊢
    have hcomb : γ t - z0 = (1 - t) • (x - z0) + t • (y - z0) := by
      dsimp only [γ]; rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [hcomb]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    calc ‖(1 - t) • (x - z0) + t • (y - z0)‖
        ≤ ‖(1 - t) • (x - z0)‖ + ‖t • (y - z0)‖ := norm_add_le _ _
      _ = (1 - t) * ‖x - z0‖ + t * ‖y - z0‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * r + t * r := by nlinarith
      _ = r := by ring
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => x + s • (y - x)) ((1 : ℝ) • (y - x)) t :=
      ((hasDerivAt_id t).smul_const (y - x)).const_add x
    rwa [one_smul] at h1
  have hcomp : ∀ t : ℝ, HasDerivAt (f ∘ γ) ((y - x) * f' (γ t)) t := fun t => by
    simpa [smul_eq_mul] using (hf (γ t)).scomp t (hγ_deriv t)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hcomp t).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound (γ t) (hγ_mem t ht)) (norm_nonneg _))
    (convex_Icc (0 : ℝ) 1)
    (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (by simp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have h0 : (f ∘ γ) 0 = f x := by simp [γ]
  have h1 : (f ∘ γ) 1 = f y := by simp [γ]
  rw [h0, h1] at hmv
  simpa using hmv

private theorem banach_closedBall {T : ℂ → ℂ} {z0 : ℂ} {r K : ℝ}
    (hr : 0 ≤ r) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hLip : ∀ x ∈ Metric.closedBall z0 r, ∀ y ∈ Metric.closedBall z0 r, ‖T y - T x‖ ≤ K * ‖y - x‖)
    (h0 : ‖T z0 - z0‖ ≤ (1 - K) * r) :
    ∃! z : ℂ, z ∈ Metric.closedBall z0 r ∧ T z = z := by
  have hz0_mem : z0 ∈ Metric.closedBall z0 r := Metric.mem_closedBall_self hr
  have hmaps : ∀ z ∈ Metric.closedBall z0 r, T z ∈ Metric.closedBall z0 r := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have h1 := hLip z0 hz0_mem z (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
    have htri : ‖T z - z0‖ ≤ ‖T z - T z0‖ + ‖T z0 - z0‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (T z - T z0) (T z0 - z0)
    nlinarith
  let seq : ℕ → ℂ := fun n => T^[n] z0
  have hseq_mem : ∀ n : ℕ, seq n ∈ Metric.closedBall z0 r := by
    intro n
    induction n with
    | zero => exact hz0_mem
    | succ k ih => simpa [seq, Function.iterate_succ_apply'] using hmaps (seq k) ih
  have hstep : ∀ n : ℕ, dist (seq n) (seq (n + 1)) ≤ ‖T z0 - z0‖ * K ^ n := by
    intro n
    induction n with
    | zero =>
        simp only [seq, Function.iterate_zero, id_eq, pow_zero, mul_one,
          dist_eq_norm, norm_sub_rev]
        exact le_rfl
    | succ k ih =>
        have heq1 : seq (k + 1) = T (seq k) := Function.iterate_succ_apply' T k z0
        have heq2 : seq (k + 2) = T (seq (k + 1)) := Function.iterate_succ_apply' T (k + 1) z0
        have hl := hLip (seq k) (hseq_mem k) (seq (k + 1)) (hseq_mem (k + 1))
        rw [dist_eq_norm, norm_sub_rev] at ih ⊢
        calc ‖seq (k + 2) - seq (k + 1)‖
            = ‖T (seq (k + 1)) - T (seq k)‖ := by rw [heq2, heq1]
          _ ≤ K * ‖seq (k + 1) - seq k‖ := hl
          _ ≤ K * (‖T z0 - z0‖ * K ^ k) := mul_le_mul_of_nonneg_left ih hK0
          _ = ‖T z0 - z0‖ * K ^ (k + 1) := by rw [pow_succ]; ring
  have hcauchy : CauchySeq seq := cauchySeq_of_le_geometric K ‖T z0 - z0‖ hK1 hstep
  obtain ⟨z_star, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_mem : z_star ∈ Metric.closedBall z0 r :=
    Metric.isClosed_closedBall.mem_of_tendsto hz_lim (Filter.Eventually.of_forall hseq_mem)
  have hT_lim : Tendsto (fun n => T (seq n)) atTop (nhds (T z_star)) := by
    rw [Metric.tendsto_nhds] at hz_lim ⊢
    intro ε hε
    by_cases hKz : K = 0
    · filter_upwards [hz_lim 1 zero_lt_one] with n _
      rw [dist_eq_norm]
      have hl := hLip z_star hz_mem (seq n) (hseq_mem n)
      rw [hKz, zero_mul] at hl
      linarith
    · have hKpos : 0 < K := lt_of_le_of_ne hK0 (Ne.symm hKz)
      filter_upwards [hz_lim (ε / K) (div_pos hε hKpos)] with n hn
      rw [dist_eq_norm] at hn ⊢
      have hl := hLip z_star hz_mem (seq n) (hseq_mem n)
      have hmul : K * ‖seq n - z_star‖ < K * (ε / K) := mul_lt_mul_of_pos_left hn hKpos
      rw [mul_div_cancel₀ ε hKz] at hmul
      linarith
  have hshift_lim : Tendsto (fun n => T (seq n)) atTop (nhds z_star) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr hz_lim
    refine h1.congr fun n => ?_
    exact Function.iterate_succ_apply' T n z0
  have hTz : T z_star = z_star := tendsto_nhds_unique hT_lim hshift_lim
  refine ⟨z_star, ⟨hz_mem, hTz⟩, ?_⟩
  rintro y ⟨hy_mem, hTy⟩
  have hle : ‖y - z_star‖ ≤ K * ‖y - z_star‖ := by
    have hl := hLip z_star hz_mem y hy_mem
    rwa [hTy, hTz] at hl
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end Engine

/-! ============================================================================
    SECTION 2 — EXACT GAUSSIAN SPLIT-VORTEX POLE-SHIFT & RATIONAL BRACKETS
    ============================================================================ -/

section SplitVortexShiftAndCert

/-- Upper split vortex pole `p_+ = -ln(2)/2 + (5π/4) i` where `D_{1/2}(e^(-p_+)) = 0`. -/
noncomputable def pPlus : ℂ := cRat (-(Real.log 2 / 2)) (5 * Real.pi / 4)

private noncomputable def u0_half : ℂ := cRat (-49 / 1024) (-15 / 512)
private noncomputable def z0_half : ℂ := pPlus - u0_half
private noncomputable def z0Hat_half : ℂ := cRat (-191183 / 640000) (253199 / 64000)
private noncomputable def A_half : ℂ := cRat (3 / 256) (9 / 1024)
private noncomputable def wHat_half : ℂ := cRat (-5958894233 / 6442450944) (6318696413 / 6442450944)
private noncomputable def b1_half : ℂ := cRat (-585439 / 640000) (967431 / 320000)
private noncomputable def b2_half : ℂ := cRat (-1787299 / 3200000) (262799 / 64000)
private noncomputable def b3_half : ℂ := cRat (320817 / 640000) (253199 / 64000)

/-- **Theorem 1 (Exact Gaussian Split-Vortex Euler Pole-Shift):**
    At `p_+ = -ln(2)/2 + (5π/4) i`, `e^(-p_+) = -1 + i` identically, so
      1. `e^(-w) = (-1 + i) · e^(-(w - p_+))` for EVERY `w ∈ ℂ`;
      2. `D_{1/2}(e^(-w)) = (-1 - i) u + (-1 + i)(e^u - (1 + u)) - i (e^(2u) - (1 + 2u))`
         for `u = -(w - p_+)`. -/
theorem exp_neg_eq_split_vortex_shift (w : ℂ) :
    Complex.exp (-w) = (-1 + Complex.I) * Complex.exp (-(w - pPlus)) ∧
    denomG (1 / 2 : ℂ) (Complex.exp (-w)) =
      (-1 - Complex.I) * (-(w - pPlus)) +
      (-1 + Complex.I) * (Complex.exp (-(w - pPlus)) - (1 + (-(w - pPlus)))) -
      Complex.I * (Complex.exp (2 * (-(w - pPlus))) - (1 + 2 * (-(w - pPlus)))) := by
  have hexp_p : Complex.exp (-pPlus) = -1 + Complex.I := by
    have hsplit : -pPlus = ((Real.log 2 / 2 : ℝ) : ℂ) + ((-(5 * Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      unfold pPlus; apply Complex.ext
      · simp [cRat]
      · simp [cRat]; ring
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hsq : Real.exp (Real.log 2 / 2) * Real.exp (Real.log 2 / 2) = 2 := by
      rw [← Real.exp_add, show Real.log 2 / 2 + Real.log 2 / 2 = Real.log 2 by ring,
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hrt : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
      rw [← Real.sqrt_mul_self (Real.exp_pos _).le, hsq]
    have hcos : Real.cos (-(5 * Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
      rw [Real.cos_neg, show (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi by ring,
          Real.cos_add_pi, Real.cos_pi_div_four]
    have hsin : Real.sin (-(5 * Real.pi / 4)) = Real.sqrt 2 / 2 := by
      rw [Real.sin_neg, show (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_four, neg_neg]
    rw [hrt, hcos, hsin]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    apply Complex.ext
    · simp; nlinarith
    · simp; nlinarith
  have h1 : Complex.exp (-w) = (-1 + Complex.I) * Complex.exp (-(w - pPlus)) := by
    have harg : -w = -pPlus + -(w - pPlus) := by ring
    rw [harg, Complex.exp_add, hexp_p]
  refine ⟨h1, ?_⟩
  set u : ℂ := -(w - pPlus)
  have he2 : Complex.exp u ^ 2 = Complex.exp (2 * u) := by
    rw [pow_two, ← Complex.exp_add, two_mul]
  unfold denomG
  rw [h1, mul_pow, he2]
  have hgi : (-1 + Complex.I) ^ 2 = -2 * Complex.I := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hgi]
  ring

private lemma pi_approx : |Real.pi - (62831 / 20000 : ℝ)| ≤ (1 / 20000 : ℝ) := by
  have hlo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hhi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sqrt3_approx : |Real.sqrt 3 - (34641 / 20000 : ℝ)| ≤ (1 / 100000 : ℝ) := by
  have hlo : (34641 / 20000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 3 < (34641 / 20000 + 1 / 100000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma log2_half_approx : |Real.log 2 / 2 - (69315 / 200000 : ℝ)| ≤ (1 / 200000 : ℝ) := by
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma r1Pi6_eq :
    r1Pi6 = ((Real.sqrt 3 / 2 - 1 / 4 : ℝ) : ℂ) + ((1 / 2 + Real.sqrt 3 / 4 : ℝ) : ℂ) * Complex.I := by
  unfold r1Pi6
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
  apply Complex.ext <;> (simp; ring)

private lemma r2Pi6_eq :
    r2Pi6 = ((3 * Real.sqrt 3 / 20 : ℝ) : ℂ) + (-(3 / 20 : ℝ) : ℂ) * Complex.I := by
  unfold r2Pi6
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
  apply Complex.ext <;> (simp; ring)

private lemma exp_approx_half :
    ‖Complex.exp (-z0_half) - wHat_half‖ ≤ (71 / 50 : ℝ) * ((3 / 50 : ℝ) ^ 4 * (5 / 96 : ℝ)) := by
  have hsh := (exp_neg_eq_split_vortex_shift z0_half).1
  have hu_eq : -(z0_half - pPlus) = u0_half := by unfold z0_half; ring
  rw [hsh, hu_eq]
  have hnu_le : ‖u0_half‖ ≤ (3 / 50 : ℝ) := by
    unfold u0_half; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb := Complex.exp_bound (hnu_le.trans (by norm_num)) (show 0 < 4 by norm_num)
  have hp2 : u0_half ^ 2 = cRat (1501 / 1048576) (735 / 262144) := by
    rw [pow_two]; unfold u0_half; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp3 : u0_half ^ 3 = cRat (14651 / 1073741824) (-94545 / 536870912) := by
    rw [pow_succ, hp2]; unfold u0_half; apply Complex.ext <;> simp [cRat] <;> norm_num
  let expHat : ℂ := cRat (6138795323 / 6442450944) (-29983515 / 1073741824)
  have hsum : (∑ m ∈ Finset.range 4, u0_half ^ m / (m.factorial : ℂ)) = expHat := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, hp2, hp3]
    unfold u0_half; dsimp only [expHat]
    apply Complex.ext <;> simp [cRat, Nat.factorial] <;> norm_num
  rw [hsum] at hb
  have hw_fac : wHat_half = (-1 + Complex.I) * expHat := by
    unfold wHat_half; dsimp only [expHat]; apply Complex.ext <;> simp [cRat] <;> norm_num
  rw [hw_fac, ← mul_sub, norm_mul]
  have hgi : ‖(-1 : ℂ) + Complex.I‖ ≤ (71 / 50 : ℝ) := by
    have : (-1 : ℂ) + Complex.I = cRat (-1) 1 := by simp [cRat]
    rw [this]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hpow : ‖u0_half‖ ^ 4 ≤ (3 / 50 : ℝ) ^ 4 := by gcongr
  norm_num [Nat.factorial] at hb
  have herr : ‖Complex.exp u0_half - expHat‖ ≤ (3 / 50 : ℝ) ^ 4 * (5 / 96 : ℝ) :=
    hb.trans (mul_le_mul_of_nonneg_right hpow (by norm_num))
  exact mul_le_mul hgi herr (norm_nonneg _) (by norm_num)

private lemma factor_errors_half :
    ‖(z0_half - r1Pi6) - b1_half‖ ≤ (147 / 2000000 : ℝ) ∧
    ‖(z0_half - r2Pi6) - b2_half‖ ≤ (69 / 1000000 : ℝ) ∧
    ‖(z0_half - r3Pi6) - b3_half‖ ≤ (27 / 400000 : ℝ) := by
  have hpi := pi_approx
  have hs := sqrt3_approx
  have hln := log2_half_approx
  have hz_diff : z0_half - z0Hat_half =
      ((-(Real.log 2 / 2 - 69315 / 200000) : ℝ) : ℂ) +
      ((5 / 4 * (Real.pi - 62831 / 20000) : ℝ) : ℂ) * Complex.I := by
    unfold z0_half pPlus u0_half z0Hat_half
    apply Complex.ext <;> simp [cRat] <;> ring
  have hnz : ‖z0_half - z0Hat_half‖ ≤ (27 / 400000 : ℝ) := by
    rw [hz_diff]
    have hre : ‖((-(Real.log 2 / 2 - 69315 / 200000) : ℝ) : ℂ)‖ ≤ (1 / 200000 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hln
    have him : ‖((5 / 4 * (Real.pi - 62831 / 20000) : ℝ) : ℂ) * Complex.I‖ ≤ (5 / 4 : ℝ) * (1 / 20000 : ℝ) := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      linarith
    have htri := norm_add_le (((-(Real.log 2 / 2 - 69315 / 200000) : ℝ) : ℂ))
      (((5 / 4 * (Real.pi - 62831 / 20000) : ℝ) : ℂ) * Complex.I)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hdecomp : (z0_half - r1Pi6) - b1_half =
        (z0_half - z0Hat_half) - ((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ) * cRat (1 / 2) (1 / 4) := by
      rw [r1Pi6_eq]; unfold z0_half pPlus u0_half z0Hat_half b1_half
      apply Complex.ext <;> simp [cRat] <;> ring
    rw [hdecomp]
    have hc : ‖cRat (1 / 2) (1 / 4)‖ ≤ (3 / 5 : ℝ) := norm_cRat_le (by norm_num) (by norm_num)
    have hs_c : ‖((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ)‖ ≤ (1 / 100000 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hs
    have hmul : ‖((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ) * cRat (1 / 2) (1 / 4)‖ ≤ (1 / 100000 : ℝ) * (3 / 5 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hs_c hc (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (z0_half - z0Hat_half) (((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ) * cRat (1 / 2) (1 / 4))
    linarith
  · have hdecomp : (z0_half - r2Pi6) - b2_half =
        (z0_half - z0Hat_half) - ((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ) * ((3 / 20 : ℝ) : ℂ) := by
      rw [r2Pi6_eq]; unfold z0_half pPlus u0_half z0Hat_half b2_half
      apply Complex.ext <;> simp [cRat] <;> ring
    rw [hdecomp]
    have hs_c : ‖((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ)‖ ≤ (1 / 100000 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hs
    have hc : ‖((3 / 20 : ℝ) : ℂ)‖ ≤ (3 / 20 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hmul : ‖((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ) * ((3 / 20 : ℝ) : ℂ)‖ ≤ (1 / 100000 : ℝ) * (3 / 20 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hs_c hc (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (z0_half - z0Hat_half) (((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ) * ((3 / 20 : ℝ) : ℂ))
    linarith
  · have hdecomp : (z0_half - r3Pi6) - b3_half = z0_half - z0Hat_half := by
      unfold r3Pi6 z0_half pPlus u0_half z0Hat_half b3_half
      apply Complex.ext
      · simp [cRat]; ring
      · simp [cRat]
    rw [hdecomp]; exact hnz

/-- Uniform split-vortex pole avoidance and exponential bounds across `closedBall z0_half (1/1024)`. -/
private lemma ball_exp_bounds_half (w : ℂ) (hw : w ∈ Metric.closedBall z0_half (1 / 1024 : ℝ)) :
    (3 / 50 : ℝ) < ‖denomG (1 / 2 : ℂ) (Complex.exp (-w))‖ ∧
    ‖denomG (1 / 2 : ℂ) (Complex.exp (-w))‖ ≤ (1 / 10 : ℝ) ∧
    ‖Complex.exp (-w)‖ ≤ (38 / 25 : ℝ) := by
  have hdist : ‖w - z0_half‖ ≤ (1 / 1024 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  set u : ℂ := -(w - pPlus)
  have hu_diff : u - u0_half = -(w - z0_half) := by dsimp only [u]; unfold z0_half; ring
  have hdiff_n : ‖u - u0_half‖ ≤ (1 / 1024 : ℝ) := by rw [hu_diff, norm_neg]; exact hdist
  have hu0_ub : ‖u0_half‖ ≤ (58 / 1024 : ℝ) := by
    unfold u0_half; exact norm_cRat_le (by norm_num) (by norm_num)
  have hu0_lb : (11 / 200 + 1 / 1024 : ℝ) ≤ ‖u0_half‖ := by
    unfold u0_half; exact le_norm_cRat (by norm_num)
  have hu_ub : ‖u‖ ≤ (3 / 50 : ℝ) := by
    have htri : ‖u‖ ≤ ‖u0_half‖ + ‖u - u0_half‖ := by
      calc ‖u‖ = ‖u0_half + (u - u0_half)‖ := by ring_nf
        _ ≤ ‖u0_half‖ + ‖u - u0_half‖ := norm_add_le _ _
    linarith
  have hu_lb : (11 / 200 : ℝ) ≤ ‖u‖ := by
    have htri : ‖u0_half‖ ≤ ‖u‖ + ‖u - u0_half‖ := by
      calc ‖u0_half‖ = ‖u - (u - u0_half)‖ := by ring_nf
        _ ≤ ‖u‖ + ‖u - u0_half‖ := norm_sub_le _ _
    linarith
  have h2u_ub : ‖(2 : ℂ) * u‖ ≤ (3 / 25 : ℝ) := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have hb1 := Complex.exp_bound (hu_ub.trans (by norm_num)) (show 0 < 2 by norm_num)
  have hb2 := Complex.exp_bound (h2u_ub.trans (by norm_num)) (show 0 < 2 by norm_num)
  have hs1 : (∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℂ)) = 1 + u := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hs2 : (∑ m ∈ Finset.range 2, (2 * u) ^ m / (m.factorial : ℂ)) = 1 + 2 * u := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hs1] at hb1; rw [hs2] at hb2
  norm_num [Nat.factorial] at hb1 hb2
  have hR1 : ‖Complex.exp u - (1 + u)‖ ≤ (27 / 10000 : ℝ) := by
    have hsq : ‖u‖ ^ 2 ≤ (3 / 50 : ℝ) ^ 2 := by gcongr
    have h1 := hb1.trans (mul_le_mul_of_nonneg_right hsq (by norm_num))
    linarith [show (3 / 50 : ℝ) ^ 2 * (3 / 4 : ℝ) = 27 / 10000 by norm_num]
  have hR2 : ‖Complex.exp (2 * u) - (1 + 2 * u)‖ ≤ (27 / 2500 : ℝ) := by
    have hsq : (2 * ‖u‖) ^ 2 ≤ (3 / 25 : ℝ) ^ 2 := by nlinarith [norm_nonneg u]
    have h1 := hb2.trans (mul_le_mul_of_nonneg_right hsq (by norm_num))
    linarith [show (3 / 25 : ℝ) ^ 2 * (3 / 4 : ℝ) = 27 / 2500 by norm_num]
  have hgi_p_ub : ‖(-1 : ℂ) + Complex.I‖ ≤ (71 / 50 : ℝ) := by
    have : (-1 : ℂ) + Complex.I = cRat (-1) 1 := by simp [cRat]
    rw [this]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hgi_m_ub : ‖(-1 : ℂ) - Complex.I‖ ≤ (71 / 50 : ℝ) := by
    have : (-1 : ℂ) - Complex.I = cRat (-1) (-1) := by simp [cRat]; ring
    rw [this]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hgi_m_lb : (7 / 5 : ℝ) ≤ ‖(-1 : ℂ) - Complex.I‖ := by
    have : (-1 : ℂ) - Complex.I = cRat (-1) (-1) := by simp [cRat]; ring
    rw [this]; exact le_norm_cRat (by norm_num)
  obtain ⟨hw_sh, hD_sh⟩ := exp_neg_eq_split_vortex_shift w
  change _ ∧ _ ∧ _
  have hlin_lb : (77 / 1000 : ℝ) ≤ ‖((-1 : ℂ) - Complex.I) * u‖ := by
    rw [norm_mul]
    have h1 := mul_le_mul hgi_m_lb hu_lb (by norm_num) (by norm_num)
    linarith [show (7 / 5 : ℝ) * (11 / 200 : ℝ) = 77 / 1000 by norm_num]
  have hlin_ub : ‖((-1 : ℂ) - Complex.I) * u‖ ≤ (213 / 2500 : ℝ) := by
    rw [norm_mul]
    have h1 := mul_le_mul hgi_m_ub hu_ub (norm_nonneg _) (by norm_num)
    linarith [show (71 / 50 : ℝ) * (3 / 50 : ℝ) = 213 / 2500 by norm_num]
  have hr1_t : ‖((-1 : ℂ) + Complex.I) * (Complex.exp u - (1 + u))‖ ≤ (1917 / 500000 : ℝ) := by
    rw [norm_mul]
    have h1 := mul_le_mul hgi_p_ub hR1 (norm_nonneg _) (by norm_num)
    linarith [show (71 / 50 : ℝ) * (27 / 10000 : ℝ) = 1917 / 500000 by norm_num]
  have hr2_t : ‖Complex.I * (Complex.exp (2 * u) - (1 + 2 * u))‖ ≤ (27 / 2500 : ℝ) := by
    rw [norm_mul, Complex.norm_I, one_mul]; exact hR2
  refine ⟨?_, ?_, ?_⟩
  · have hdecomp : ((-1 : ℂ) - Complex.I) * u =
        denomG (1 / 2 : ℂ) (Complex.exp (-w)) -
        ((-1 + Complex.I) * (Complex.exp u - (1 + u))) +
        (Complex.I * (Complex.exp (2 * u) - (1 + 2 * u))) := by rw [hD_sh]; ring
    have htri : ‖((-1 : ℂ) - Complex.I) * u‖ ≤
        ‖denomG (1 / 2 : ℂ) (Complex.exp (-w))‖ +
        ‖((-1 : ℂ) + Complex.I) * (Complex.exp u - (1 + u))‖ +
        ‖Complex.I * (Complex.exp (2 * u) - (1 + 2 * u))‖ := by
      calc ‖((-1 : ℂ) - Complex.I) * u‖
          = ‖denomG (1 / 2 : ℂ) (Complex.exp (-w)) - ((-1 + Complex.I) * (Complex.exp u - (1 + u))) +
              (Complex.I * (Complex.exp (2 * u) - (1 + 2 * u)))‖ := by rw [← hdecomp]
        _ ≤ ‖denomG (1 / 2 : ℂ) (Complex.exp (-w)) - ((-1 + Complex.I) * (Complex.exp u - (1 + u)))‖ +
              ‖Complex.I * (Complex.exp (2 * u) - (1 + 2 * u))‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    linarith
  · rw [hD_sh]
    have htri : ‖((-1 : ℂ) - Complex.I) * u + ((-1 : ℂ) + Complex.I) * (Complex.exp u - (1 + u)) -
        Complex.I * (Complex.exp (2 * u) - (1 + 2 * u))‖ ≤
        ‖((-1 : ℂ) - Complex.I) * u‖ + ‖((-1 : ℂ) + Complex.I) * (Complex.exp u - (1 + u))‖ +
        ‖Complex.I * (Complex.exp (2 * u) - (1 + 2 * u))‖ := by
      calc _ ≤ ‖((-1 : ℂ) - Complex.I) * u + ((-1 : ℂ) + Complex.I) * (Complex.exp u - (1 + u))‖ +
              ‖Complex.I * (Complex.exp (2 * u) - (1 + 2 * u))‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  · rw [hw_sh, norm_mul]
    have heu : ‖Complex.exp u‖ ≤ (107 / 100 : ℝ) := by
      have hdecomp : Complex.exp u = (1 + u) + (Complex.exp u - (1 + u)) := by ring
      have htri : ‖Complex.exp u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ + ‖Complex.exp u - (1 + u)‖ := by
        calc ‖Complex.exp u‖ = ‖(1 + u) + (Complex.exp u - (1 + u))‖ := by rw [← hdecomp]
          _ ≤ ‖(1 : ℂ) + u‖ + ‖Complex.exp u - (1 + u)‖ := norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      rw [norm_one] at htri; linarith
    have hmul := mul_le_mul hgi_p_ub heu (norm_nonneg _) (by norm_num)
    linarith [show (71 / 50 : ℝ) * (107 / 100 : ℝ) = 7597 / 5000 by norm_num]

private lemma d2gHalfPi6_bound (w : ℂ) (hw : w ∈ Metric.closedBall z0_half (1 / 1024 : ℝ)) :
    ‖d2gHalfPi6 w‖ ≤ (702 : ℝ) := by
  obtain ⟨he1, he2, he3⟩ := factor_errors_half
  obtain ⟨-, hD_ub, hexp_ub⟩ := ball_exp_bounds_half w hw
  have hdist : ‖w - z0_half‖ ≤ (1 / 1024 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hb1 : ‖b1_half‖ ≤ (16 / 5 : ℝ) := by unfold b1_half; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb2 : ‖b2_half‖ ≤ (21 / 5 : ℝ) := by unfold b2_half; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb3 : ‖b3_half‖ ≤ (4 : ℝ) := by unfold b3_half; exact norm_cRat_le (by norm_num) (by norm_num)
  have hw1 : ‖w - r1Pi6‖ ≤ (321 / 100 : ℝ) := by
    have hd : w - r1Pi6 = b1_half + ((z0_half - r1Pi6) - b1_half) + (w - z0_half) := by ring
    rw [hd]
    have htri : ‖b1_half + ((z0_half - r1Pi6) - b1_half) + (w - z0_half)‖ ≤
        ‖b1_half‖ + ‖(z0_half - r1Pi6) - b1_half‖ + ‖w - z0_half‖ := by
      calc _ ≤ ‖b1_half + ((z0_half - r1Pi6) - b1_half)‖ + ‖w - z0_half‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  have hw2 : ‖w - r2Pi6‖ ≤ (421 / 100 : ℝ) := by
    have hd : w - r2Pi6 = b2_half + ((z0_half - r2Pi6) - b2_half) + (w - z0_half) := by ring
    rw [hd]
    have htri : ‖b2_half + ((z0_half - r2Pi6) - b2_half) + (w - z0_half)‖ ≤
        ‖b2_half‖ + ‖(z0_half - r2Pi6) - b2_half‖ + ‖w - z0_half‖ := by
      calc _ ≤ ‖b2_half + ((z0_half - r2Pi6) - b2_half)‖ + ‖w - z0_half‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  have hw3 : ‖w - r3Pi6‖ ≤ (401 / 100 : ℝ) := by
    have hd : w - r3Pi6 = b3_half + ((z0_half - r3Pi6) - b3_half) + (w - z0_half) := by ring
    rw [hd]
    have htri : ‖b3_half + ((z0_half - r3Pi6) - b3_half) + (w - z0_half)‖ ≤
        ‖b3_half‖ + ‖(z0_half - r3Pi6) - b3_half‖ + ‖w - z0_half‖ := by
      calc _ ≤ ‖b3_half + ((z0_half - r3Pi6) - b3_half)‖ + ‖w - z0_half‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  have hPm1 : ‖Ppi6 w - 1‖ ≤ (56 : ℝ) := by
    have hP : ‖Ppi6 w‖ ≤ (321 / 100 : ℝ) * (421 / 100 : ℝ) * (401 / 100 : ℝ) := by
      unfold Ppi6; rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hw1 hw2 (norm_nonneg _) (by norm_num)) hw3 (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (Ppi6 w) (1 : ℂ); rw [norm_one] at htri; linarith
  have hdP : ‖dPpi6 w‖ ≤ (44 : ℝ) := by
    unfold dPpi6
    have h23 : ‖(w - r2Pi6) * (w - r3Pi6)‖ ≤ (421 / 100 : ℝ) * (401 / 100 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hw2 hw3 (norm_nonneg _) (by norm_num)
    have h13 : ‖(w - r1Pi6) * (w - r3Pi6)‖ ≤ (321 / 100 : ℝ) * (401 / 100 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hw1 hw3 (norm_nonneg _) (by norm_num)
    have h12 : ‖(w - r1Pi6) * (w - r2Pi6)‖ ≤ (321 / 100 : ℝ) * (421 / 100 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hw1 hw2 (norm_nonneg _) (by norm_num)
    have htri : ‖(w - r2Pi6) * (w - r3Pi6) + (w - r1Pi6) * (w - r3Pi6) + (w - r1Pi6) * (w - r2Pi6)‖ ≤
        ‖(w - r2Pi6) * (w - r3Pi6)‖ + ‖(w - r1Pi6) * (w - r3Pi6)‖ + ‖(w - r1Pi6) * (w - r2Pi6)‖ := by
      calc _ ≤ ‖(w - r2Pi6) * (w - r3Pi6) + (w - r1Pi6) * (w - r3Pi6)‖ + ‖(w - r1Pi6) * (w - r2Pi6)‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  have hd2P : ‖d2Ppi6 w‖ ≤ (23 : ℝ) := by
    unfold d2Ppi6; rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have htri : ‖(w - r1Pi6) + (w - r2Pi6) + (w - r3Pi6)‖ ≤ ‖w - r1Pi6‖ + ‖w - r2Pi6‖ + ‖w - r3Pi6‖ := by
      calc _ ≤ ‖(w - r1Pi6) + (w - r2Pi6)‖ + ‖w - r3Pi6‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  have hw2_ub : ‖Complex.exp (-w) ^ 2‖ ≤ (38 / 25 : ℝ) ^ 2 := by
    rw [norm_pow]; gcongr
  have hwDp : ‖Complex.exp (-w) + Complex.exp (-w) ^ 2‖ ≤ (4 : ℝ) := by
    have := norm_add_le (Complex.exp (-w)) (Complex.exp (-w) ^ 2); linarith
  have hw2Dp : ‖Complex.exp (-w) + 2 * Complex.exp (-w) ^ 2‖ ≤ (31 / 5 : ℝ) := by
    have h1 := norm_add_le (Complex.exp (-w)) (2 * Complex.exp (-w) ^ 2)
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h1; linarith
  unfold d2gHalfPi6
  have ht1 : ‖denomG (1 / 2 : ℂ) (Complex.exp (-w)) * d2Ppi6 w‖ ≤ (1 / 10 : ℝ) * 23 := by
    rw [norm_mul]; exact mul_le_mul hD_ub hd2P (norm_nonneg _) (by norm_num)
  have ht2 : ‖2 * (Complex.exp (-w) + Complex.exp (-w) ^ 2) * dPpi6 w‖ ≤ 2 * 4 * 44 := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul (by linarith) hdP (norm_nonneg _) (by norm_num)
  have ht3 : ‖(Ppi6 w - 1) * (Complex.exp (-w) + 2 * Complex.exp (-w) ^ 2)‖ ≤ 56 * (31 / 5 : ℝ) := by
    rw [norm_mul]; exact mul_le_mul hPm1 hw2Dp (norm_nonneg _) (by norm_num)
  have hsub_t := norm_sub_le (denomG (1 / 2 : ℂ) (Complex.exp (-w)) * d2Ppi6 w)
    (2 * (Complex.exp (-w) + Complex.exp (-w) ^ 2) * dPpi6 w)
  have hadd_t := norm_add_le
    (denomG (1 / 2 : ℂ) (Complex.exp (-w)) * d2Ppi6 w - 2 * (Complex.exp (-w) + Complex.exp (-w) ^ 2) * dPpi6 w)
    ((Ppi6 w - 1) * (Complex.exp (-w) + 2 * Complex.exp (-w) ^ 2))
  linarith only [ht1, ht2, ht3, hsub_t, hadd_t]

set_option maxHeartbeats 800000 in
/-- **Theorem 2 (MAIN THEOREM — Split-Vortex Complex Certificate at `γ = 1/2`):**
    Past the critical double pole `γ_c = 1/4`, there exists a UNIQUE complex root
    `z* ∈ Metric.closedBall z0_half (1/1024)` of `P_{π/6}(z) = f_{1/2}(z)` satisfying:
      1. Strict box enclosure `-31/100 < Re(z*) < -29/100` and `79/20 < Im(z*) < 99/25`;
      2. Exact root equivalence `Ppi6 z* = fHalfC z* ∧ gHalfPi6 z* = 0`;
      3. Exact generalized Darboux identity via `hodge54.lean`:
         `dgHalfPi6 z* = denomG (1/2) (e^(-z*)) · (dPpi6 z* - dfHalfC z*)`;
      4. Certified complex Darboux transversality gaps `68 < ‖dgHalfPi6 z*‖` and
         `680 < ‖dPpi6 z* - dfHalfC z*‖`. -/
theorem T_VORT_PI6_gamma_half_interval_verified :
    ∃! z : ℂ, z ∈ Metric.closedBall z0_half (1 / 1024 : ℝ) ∧ Ppi6 z = fHalfC z ∧
      -(31 / 100 : ℝ) < z.re ∧ z.re < -(29 / 100 : ℝ) ∧
      (79 / 20 : ℝ) < z.im ∧ z.im < (99 / 25 : ℝ) ∧
      gHalfPi6 z = 0 ∧
      dgHalfPi6 z = denomG (1 / 2 : ℂ) (Complex.exp (-z)) * (dPpi6 z - dfHalfC z) ∧
      (68 : ℝ) < ‖dgHalfPi6 z‖ ∧
      (680 : ℝ) < ‖dPpi6 z - dfHalfC z‖ := by
  obtain ⟨he1, he2, he3⟩ := factor_errors_half
  have hw0_err := exp_approx_half
  have hz0_mem : z0_half ∈ Metric.closedBall z0_half (1 / 1024 : ℝ) :=
    Metric.mem_closedBall_self (by norm_num)
  obtain ⟨-, hD0_ub, hw0_ub⟩ := ball_exp_bounds_half z0_half hz0_mem
  have hA_ne : A_half ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [A_half, cRat] at this
  have hA_ub : ‖A_half‖ ≤ (3 / 200 : ℝ) := by
    unfold A_half; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb1 : ‖b1_half‖ ≤ (16 / 5 : ℝ) := by unfold b1_half; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb2 : ‖b2_half‖ ≤ (21 / 5 : ℝ) := by unfold b2_half; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb3 : ‖b3_half‖ ≤ (4 : ℝ) := by unfold b3_half; exact norm_cRat_le (by norm_num) (by norm_num)
  have ha2 : ‖z0_half - r2Pi6‖ ≤ (21 / 5 + 69 / 1000000 : ℝ) := by
    have htri : ‖z0_half - r2Pi6‖ ≤ ‖b2_half‖ + ‖(z0_half - r2Pi6) - b2_half‖ := by
      simpa [add_sub_cancel] using norm_add_le b2_half ((z0_half - r2Pi6) - b2_half)
    linarith
  have ha3 : ‖z0_half - r3Pi6‖ ≤ (4 + 27 / 400000 : ℝ) := by
    have htri : ‖z0_half - r3Pi6‖ ≤ ‖b3_half‖ + ‖(z0_half - r3Pi6) - b3_half‖ := by
      simpa [add_sub_cancel] using norm_add_le b3_half ((z0_half - r3Pi6) - b3_half)
    linarith
  let PHat : ℂ := b1_half * b2_half * b3_half
  let dPHat : ℂ := b2_half * b3_half + b1_half * b3_half + b1_half * b2_half
  let DHat : ℂ := 1 + wHat_half + (1 / 2 : ℂ) * wHat_half ^ 2
  let wDpHat : ℂ := wHat_half + wHat_half ^ 2
  let gHat : ℂ := (PHat - 1) * (wHat_half + (1 / 2 : ℂ) * wHat_half ^ 2) + (PHat - 5)
  let dgHat : ℂ := DHat * dPHat - (PHat - 1) * wDpHat
  have hP_err : ‖Ppi6 z0_half - PHat‖ ≤ (31 / 10000 : ℝ) := by
    have htel : Ppi6 z0_half - PHat =
        ((z0_half - r1Pi6) - b1_half) * (z0_half - r2Pi6) * (z0_half - r3Pi6) +
        b1_half * ((z0_half - r2Pi6) - b2_half) * (z0_half - r3Pi6) +
        b1_half * b2_half * ((z0_half - r3Pi6) - b3_half) := by
      unfold Ppi6; dsimp only [PHat]; ring
    rw [htel]
    have ht1 : ‖((z0_half - r1Pi6) - b1_half) * (z0_half - r2Pi6) * (z0_half - r3Pi6)‖ ≤
        (147 / 2000000 : ℝ) * (21 / 5 + 69 / 1000000 : ℝ) * (4 + 27 / 400000 : ℝ) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul he1 ha2 (norm_nonneg _) (by norm_num)) ha3 (norm_nonneg _) (by norm_num)
    have ht2 : ‖b1_half * ((z0_half - r2Pi6) - b2_half) * (z0_half - r3Pi6)‖ ≤
        (16 / 5 : ℝ) * (69 / 1000000 : ℝ) * (4 + 27 / 400000 : ℝ) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hb1 he2 (norm_nonneg _) (by norm_num)) ha3 (norm_nonneg _) (by norm_num)
    have ht3 : ‖b1_half * b2_half * ((z0_half - r3Pi6) - b3_half)‖ ≤
        (16 / 5 : ℝ) * (21 / 5 : ℝ) * (27 / 400000 : ℝ) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hb1 hb2 (norm_nonneg _) (by norm_num)) he3 (norm_nonneg _) (by norm_num)
    have htri : ‖((z0_half - r1Pi6) - b1_half) * (z0_half - r2Pi6) * (z0_half - r3Pi6) +
        b1_half * ((z0_half - r2Pi6) - b2_half) * (z0_half - r3Pi6) +
        b1_half * b2_half * ((z0_half - r3Pi6) - b3_half)‖ ≤
        ‖((z0_half - r1Pi6) - b1_half) * (z0_half - r2Pi6) * (z0_half - r3Pi6)‖ +
        ‖b1_half * ((z0_half - r2Pi6) - b2_half) * (z0_half - r3Pi6)‖ +
        ‖b1_half * b2_half * ((z0_half - r3Pi6) - b3_half)‖ := by
      calc _ ≤ ‖((z0_half - r1Pi6) - b1_half) * (z0_half - r2Pi6) * (z0_half - r3Pi6) +
            b1_half * ((z0_half - r2Pi6) - b2_half) * (z0_half - r3Pi6)‖ +
            ‖b1_half * b2_half * ((z0_half - r3Pi6) - b3_half)‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  have hdP_err : ‖dPpi6 z0_half - dPHat‖ ≤ (1 / 625 : ℝ) := by
    have htel : dPpi6 z0_half - dPHat =
        (((z0_half - r2Pi6) - b2_half) * (z0_half - r3Pi6) + b2_half * ((z0_half - r3Pi6) - b3_half)) +
        (((z0_half - r1Pi6) - b1_half) * (z0_half - r3Pi6) + b1_half * ((z0_half - r3Pi6) - b3_half)) +
        (((z0_half - r1Pi6) - b1_half) * (z0_half - r2Pi6) + b1_half * ((z0_half - r2Pi6) - b2_half)) := by
      unfold dPpi6; dsimp only [dPHat]; ring
    rw [htel]
    have h1 : ‖((z0_half - r2Pi6) - b2_half) * (z0_half - r3Pi6)‖ ≤ (69 / 1000000 : ℝ) * (4 + 27 / 400000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul he2 ha3 (norm_nonneg _) (by norm_num)
    have h2 : ‖b2_half * ((z0_half - r3Pi6) - b3_half)‖ ≤ (21 / 5 : ℝ) * (27 / 400000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hb2 he3 (norm_nonneg _) (by norm_num)
    have h3 : ‖((z0_half - r1Pi6) - b1_half) * (z0_half - r3Pi6)‖ ≤ (147 / 2000000 : ℝ) * (4 + 27 / 400000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul he1 ha3 (norm_nonneg _) (by norm_num)
    have h4 : ‖b1_half * ((z0_half - r3Pi6) - b3_half)‖ ≤ (16 / 5 : ℝ) * (27 / 400000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hb1 he3 (norm_nonneg _) (by norm_num)
    have h5 : ‖((z0_half - r1Pi6) - b1_half) * (z0_half - r2Pi6)‖ ≤ (147 / 2000000 : ℝ) * (21 / 5 + 69 / 1000000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul he1 ha2 (norm_nonneg _) (by norm_num)
    have h6 : ‖b1_half * ((z0_half - r2Pi6) - b2_half)‖ ≤ (16 / 5 : ℝ) * (69 / 1000000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hb1 he2 (norm_nonneg _) (by norm_num)
    have ha := norm_add_le (((z0_half - r2Pi6) - b2_half) * (z0_half - r3Pi6)) (b2_half * ((z0_half - r3Pi6) - b3_half))
    have hb := norm_add_le (((z0_half - r1Pi6) - b1_half) * (z0_half - r3Pi6)) (b1_half * ((z0_half - r3Pi6) - b3_half))
    have hc := norm_add_le (((z0_half - r1Pi6) - b1_half) * (z0_half - r2Pi6)) (b1_half * ((z0_half - r2Pi6) - b2_half))
    have htot : ‖(((z0_half - r2Pi6) - b2_half) * (z0_half - r3Pi6) + b2_half * ((z0_half - r3Pi6) - b3_half)) +
        (((z0_half - r1Pi6) - b1_half) * (z0_half - r3Pi6) + b1_half * ((z0_half - r3Pi6) - b3_half)) +
        (((z0_half - r1Pi6) - b1_half) * (z0_half - r2Pi6) + b1_half * ((z0_half - r2Pi6) - b2_half))‖ ≤
        ‖((z0_half - r2Pi6) - b2_half) * (z0_half - r3Pi6) + b2_half * ((z0_half - r3Pi6) - b3_half)‖ +
        ‖((z0_half - r1Pi6) - b1_half) * (z0_half - r3Pi6) + b1_half * ((z0_half - r3Pi6) - b3_half)‖ +
        ‖((z0_half - r1Pi6) - b1_half) * (z0_half - r2Pi6) + b1_half * ((z0_half - r2Pi6) - b2_half)‖ := by
      calc _ ≤ ‖(((z0_half - r2Pi6) - b2_half) * (z0_half - r3Pi6) + b2_half * ((z0_half - r3Pi6) - b3_half)) +
            (((z0_half - r1Pi6) - b1_half) * (z0_half - r3Pi6) + b1_half * ((z0_half - r3Pi6) - b3_half))‖ +
            ‖((z0_half - r1Pi6) - b1_half) * (z0_half - r2Pi6) + b1_half * ((z0_half - r2Pi6) - b2_half)‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  have hPHat_eq : PHat = cRat (20412995016329807057 / 1310720000000000000) (-32650650210539280203 / 655360000000000000) := by
    dsimp only [PHat]; unfold b1_half b2_half b3_half; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hdPHat_eq : dPHat = cRat (-83655603396637 / 2048000000000) (-3942166329607 / 512000000000) := by
    dsimp only [dPHat]; unfold b1_half b2_half b3_half; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hDHat_eq : DHat = cRat (75544870789190087 / 3458764513820540928) (3055448055277777643 / 41505174165846491136) := by
    dsimp only [DHat]; unfold wHat_half; rw [pow_two]; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hwDpHat_eq : wDpHat = cRat (-1783641152340225593 / 1729382256910270464) (-17298497780112854293 / 20752587082923245568) := by
    dsimp only [wDpHat]; unfold wHat_half; rw [pow_two]; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hwHat_ub : ‖wHat_half‖ ≤ (38 / 25 : ℝ) := by
    unfold wHat_half; exact norm_cRat_le (by norm_num) (by norm_num)
  have hD0_err : ‖denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) - DHat‖ ≤
      ((71 / 50 : ℝ) * ((3 / 50 : ℝ) ^ 4 * (5 / 96 : ℝ))) * (63 / 25 : ℝ) := by
    have hfac : denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) - DHat =
        (Complex.exp (-z0_half) - wHat_half) * (1 + (1 / 2 : ℂ) * (Complex.exp (-z0_half) + wHat_half)) := by
      unfold denomG; dsimp only [DHat]; ring
    rw [hfac, norm_mul]
    have hsum_ub : ‖(1 : ℂ) + (1 / 2 : ℂ) * (Complex.exp (-z0_half) + wHat_half)‖ ≤ (63 / 25 : ℝ) := by
      have h1 := norm_add_le (1 : ℂ) ((1 / 2 : ℂ) * (Complex.exp (-z0_half) + wHat_half))
      have h2 := norm_add_le (Complex.exp (-z0_half)) wHat_half
      rw [norm_one, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h1
      linarith
    exact mul_le_mul hw0_err hsum_ub (norm_nonneg _) (by norm_num)
  have hwDp0_err : ‖(Complex.exp (-z0_half) + Complex.exp (-z0_half) ^ 2) - wDpHat‖ ≤
      ((71 / 50 : ℝ) * ((3 / 50 : ℝ) ^ 4 * (5 / 96 : ℝ))) * (101 / 25 : ℝ) := by
    have hfac : (Complex.exp (-z0_half) + Complex.exp (-z0_half) ^ 2) - wDpHat =
        (Complex.exp (-z0_half) - wHat_half) * (1 + Complex.exp (-z0_half) + wHat_half) := by
      dsimp only [wDpHat]; ring
    rw [hfac, norm_mul]
    have hsum_ub : ‖(1 : ℂ) + Complex.exp (-z0_half) + wHat_half‖ ≤ (101 / 25 : ℝ) := by
      have h1 := norm_add_le ((1 : ℂ) + Complex.exp (-z0_half)) wHat_half
      have h2 := norm_add_le (1 : ℂ) (Complex.exp (-z0_half))
      rw [norm_one] at h2; linarith
    exact mul_le_mul hw0_err hsum_ub (norm_nonneg _) (by norm_num)
  have hwDp0_ub : ‖Complex.exp (-z0_half) + Complex.exp (-z0_half) ^ 2‖ ≤ (4 : ℝ) := by
    have h1 := norm_add_le (Complex.exp (-z0_half)) (Complex.exp (-z0_half) ^ 2)
    have h2 : ‖Complex.exp (-z0_half) ^ 2‖ ≤ (38 / 25 : ℝ) ^ 2 := by rw [norm_pow]; gcongr
    linarith
  have hPm1Hat_ub : ‖PHat - 1‖ ≤ (55 : ℝ) := by
    rw [hPHat_eq, show cRat (20412995016329807057 / 1310720000000000000) (-32650650210539280203 / 655360000000000000) - (1 : ℂ) =
      cRat (19102275016329807057 / 1310720000000000000) (-32650650210539280203 / 655360000000000000) by apply Complex.ext <;> simp [cRat]; norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdPHat_ub : ‖dPHat‖ ≤ (44 : ℝ) := by
    rw [hdPHat_eq]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hg_err : ‖gHalfPi6 z0_half - gHat‖ ≤ (1 / 2000 : ℝ) := by
    have hd : gHalfPi6 z0_half - gHat =
        (Ppi6 z0_half - PHat) * denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) +
        (PHat - 1) * (denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) - DHat) := by
      unfold gHalfPi6 interEntireG denomG; dsimp only [gHat, DHat]; ring
    rw [hd]
    have h1 : ‖(Ppi6 z0_half - PHat) * denomG (1 / 2 : ℂ) (Complex.exp (-z0_half))‖ ≤ (31 / 10000 : ℝ) * (1 / 10 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hP_err hD0_ub (norm_nonneg _) (by norm_num)
    have h2 : ‖(PHat - 1) * (denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) - DHat)‖ ≤
        55 * (((71 / 50 : ℝ) * ((3 / 50 : ℝ) ^ 4 * (5 / 96 : ℝ))) * (63 / 25 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hPm1Hat_ub hD0_err (norm_nonneg _) (by norm_num)
    have htri := norm_add_le ((Ppi6 z0_half - PHat) * denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)))
      ((PHat - 1) * (denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) - DHat))
    linarith only [h1, h2, htri]
  have hdg_err : ‖dgHalfPi6 z0_half - dgHat‖ ≤ (13 / 1000 : ℝ) := by
    have hd : dgHalfPi6 z0_half - dgHat =
        denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) * (dPpi6 z0_half - dPHat) +
        (denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) - DHat) * dPHat -
        (Ppi6 z0_half - PHat) * (Complex.exp (-z0_half) + Complex.exp (-z0_half) ^ 2) -
        (PHat - 1) * ((Complex.exp (-z0_half) + Complex.exp (-z0_half) ^ 2) - wDpHat) := by
      unfold dgHalfPi6 dInterEntireG denomG dDenomG; dsimp only [dgHat, DHat, wDpHat]; ring
    rw [hd]
    have h1 : ‖denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) * (dPpi6 z0_half - dPHat)‖ ≤ (1 / 10 : ℝ) * (1 / 625 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hD0_ub hdP_err (norm_nonneg _) (by norm_num)
    have h2 : ‖(denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) - DHat) * dPHat‖ ≤
        (((71 / 50 : ℝ) * ((3 / 50 : ℝ) ^ 4 * (5 / 96 : ℝ))) * (63 / 25 : ℝ)) * 44 := by
      rw [norm_mul]; exact mul_le_mul hD0_err hdPHat_ub (norm_nonneg _) (by norm_num)
    have h3 : ‖(Ppi6 z0_half - PHat) * (Complex.exp (-z0_half) + Complex.exp (-z0_half) ^ 2)‖ ≤ (31 / 10000 : ℝ) * 4 := by
      rw [norm_mul]; exact mul_le_mul hP_err hwDp0_ub (norm_nonneg _) (by norm_num)
    have h4 : ‖(PHat - 1) * ((Complex.exp (-z0_half) + Complex.exp (-z0_half) ^ 2) - wDpHat)‖ ≤
        55 * (((71 / 50 : ℝ) * ((3 / 50 : ℝ) ^ 4 * (5 / 96 : ℝ))) * (101 / 25 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hPm1Hat_ub hwDp0_err (norm_nonneg _) (by norm_num)
    have htri : ‖denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) * (dPpi6 z0_half - dPHat) +
        (denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) - DHat) * dPHat -
        (Ppi6 z0_half - PHat) * (Complex.exp (-z0_half) + Complex.exp (-z0_half) ^ 2) -
        (PHat - 1) * ((Complex.exp (-z0_half) + Complex.exp (-z0_half) ^ 2) - wDpHat)‖ ≤
        ‖denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) * (dPpi6 z0_half - dPHat)‖ +
        ‖(denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) - DHat) * dPHat‖ +
        ‖(Ppi6 z0_half - PHat) * (Complex.exp (-z0_half) + Complex.exp (-z0_half) ^ 2)‖ +
        ‖(PHat - 1) * ((Complex.exp (-z0_half) + Complex.exp (-z0_half) ^ 2) - wDpHat)‖ := by
      calc _ ≤ ‖denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) * (dPpi6 z0_half - dPHat) +
            (denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) - DHat) * dPHat -
            (Ppi6 z0_half - PHat) * (Complex.exp (-z0_half) + Complex.exp (-z0_half) ^ 2)‖ +
            ‖(PHat - 1) * ((Complex.exp (-z0_half) + Complex.exp (-z0_half) ^ 2) - wDpHat)‖ := norm_sub_le _ _
        _ ≤ (‖denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) * (dPpi6 z0_half - dPHat) +
            (denomG (1 / 2 : ℂ) (Complex.exp (-z0_half)) - DHat) * dPHat‖ +
            ‖(Ppi6 z0_half - PHat) * (Complex.exp (-z0_half) + Complex.exp (-z0_half) ^ 2)‖) + _ := by
              gcongr; exact norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith only [h1, h2, h3, h4, htri]
  have hgHat_eq : gHat = cRat (-382484688640165468610063169251834717 / 27200830941329156430888960000000000000)
      (-92458953565709072597856759756946357 / 6044629098073145873530880000000000000) := by
    have hge : gHat = (PHat - 1) * (DHat - 1) + (PHat - 5) := by dsimp only [gHat, DHat]; ring
    rw [hge, hPHat_eq, hDHat_eq]; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hdgHat_eq : dgHat = cRat (152962350761429210344020647890857416057 / 2720083094132915643088896000000000000)
      (-230723291900302425879566304108660652679 / 5440166188265831286177792000000000000) := by
    dsimp only [dgHat]; rw [hPHat_eq, hdPHat_eq, hDHat_eq, hwDpHat_eq]
    apply Complex.ext <;> simp [cRat] <;> norm_num
  have hAgHat_ub : ‖A_half * gHat‖ ≤ (1 / 3000 : ℝ) := by
    rw [hgHat_eq, show A_half * cRat (-382484688640165468610063169251834717 / 27200830941329156430888960000000000000)
      (-92458953565709072597856759756946357 / 6044629098073145873530880000000000000) =
      cRat (-563485762847178788738372840577126097 / 18569100589280704123486863360000000000000)
        (-937238410034419904197203727793512859 / 3094850098213450687247810560000000000000) by
      unfold A_half; apply Complex.ext <;> simp [cRat] <;> norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdgHat_ub : ‖1 - A_half * dgHat‖ ≤ (1 / 30 : ℝ) := by
    rw [hdgHat_eq, show (1 : ℂ) - A_half * cRat (152962350761429210344020647890857416057 / 2720083094132915643088896000000000000)
      (-230723291900302425879566304108660652679 / 5440166188265831286177792000000000000) =
      cRat (-58958622864270548042177759452841286493 / 1856910058928070412348686336000000000000)
        (2559531516317220727070664544749057187 / 928455029464035206174343168000000000000) by
      unfold A_half; apply Complex.ext <;> simp [cRat] <;> norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdgHat_lb : (70 : ℝ) ≤ ‖dgHat‖ := by
    rw [hdgHat_eq]; exact le_norm_cRat (by norm_num)
  clear hPHat_eq hdPHat_eq hDHat_eq hwDpHat_eq hgHat_eq hdgHat_eq
  let T : ℂ → ℂ := fun z => z - A_half * gHalfPi6 z
  have hT_deriv : ∀ z : ℂ, HasDerivAt T (1 - A_half * dgHalfPi6 z) z := fun z =>
    (hasDerivAt_id z).sub ((hasDerivAt_gHalfPi6 z).const_mul A_half)
  have hdg_lip : ∀ z ∈ Metric.closedBall z0_half (1 / 1024 : ℝ),
      ‖dgHalfPi6 z - dgHalfPi6 z0_half‖ ≤ (702 : ℝ) * (1 / 1024 : ℝ) := by
    intro z hz
    have hmv := complex_mvt_closedBall hasDerivAt_dgHalfPi6 d2gHalfPi6_bound hz0_mem hz
    have hz_dist : ‖z - z0_half‖ ≤ (1 / 1024 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    nlinarith only [hmv, hz_dist]
  have hT'_ub : ∀ z ∈ Metric.closedBall z0_half (1 / 1024 : ℝ),
      ‖1 - A_half * dgHalfPi6 z‖ ≤ (1 / 4 : ℝ) := by
    intro z hz
    have hsplit : 1 - A_half * dgHalfPi6 z =
        (1 - A_half * dgHat) - A_half * (dgHalfPi6 z0_half - dgHat) - A_half * (dgHalfPi6 z - dgHalfPi6 z0_half) := by ring
    rw [hsplit]
    have h1 : ‖A_half * (dgHalfPi6 z0_half - dgHat)‖ ≤ (3 / 200 : ℝ) * (13 / 1000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hA_ub hdg_err (norm_nonneg _) (by norm_num)
    have h2 : ‖A_half * (dgHalfPi6 z - dgHalfPi6 z0_half)‖ ≤ (3 / 200 : ℝ) * (702 * (1 / 1024 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdg_lip z hz) (norm_nonneg _) (by norm_num)
    have htri : ‖(1 - A_half * dgHat) - A_half * (dgHalfPi6 z0_half - dgHat) - A_half * (dgHalfPi6 z - dgHalfPi6 z0_half)‖ ≤
        ‖1 - A_half * dgHat‖ + ‖A_half * (dgHalfPi6 z0_half - dgHat)‖ + ‖A_half * (dgHalfPi6 z - dgHalfPi6 z0_half)‖ := by
      calc _ ≤ ‖(1 - A_half * dgHat) - A_half * (dgHalfPi6 z0_half - dgHat)‖ + ‖A_half * (dgHalfPi6 z - dgHalfPi6 z0_half)‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    linarith only [hIAdgHat_ub, h1, h2, htri]
  have hT_lip : ∀ x ∈ Metric.closedBall z0_half (1 / 1024 : ℝ),
      ∀ y ∈ Metric.closedBall z0_half (1 / 1024 : ℝ), ‖T y - T x‖ ≤ (1 / 4 : ℝ) * ‖y - x‖ :=
    fun x hx y hy => complex_mvt_closedBall hT_deriv hT'_ub hx hy
  have hT0 : ‖T z0_half - z0_half‖ ≤ (1 - (1 / 4 : ℝ)) * (1 / 1024 : ℝ) := by
    have hsub : T z0_half - z0_half = -(A_half * gHat + A_half * (gHalfPi6 z0_half - gHat)) := by
      dsimp only [T]; ring
    rw [hsub, norm_neg]
    have h1 : ‖A_half * (gHalfPi6 z0_half - gHat)‖ ≤ (3 / 200 : ℝ) * (1 / 2000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hA_ub hg_err (norm_nonneg _) (by norm_num)
    have htri := norm_add_le (A_half * gHat) (A_half * (gHalfPi6 z0_half - gHat))
    linarith only [hAgHat_ub, h1, htri]
  obtain ⟨z_star, ⟨hz_mem, hTz⟩, huniq⟩ :=
    banach_closedBall (T := T) (z0 := z0_half) (r := (1 / 1024 : ℝ)) (K := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hT_lip hT0
  have hgz : gHalfPi6 z_star = 0 := by
    have hAz : A_half * gHalfPi6 z_star = 0 := by dsimp only [T] at hTz; linear_combination -hTz
    exact (mul_eq_zero.mp hAz).resolve_left hA_ne
  have hdist_z : ‖z_star - z0_half‖ ≤ (1 / 1024 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz_mem
  have hre_bd := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_half)).trans hdist_z)
  have him_bd := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0_half)).trans hdist_z)
  have hz0re : z0_half.re = -(Real.log 2 / 2) + 49 / 1024 := by
    unfold z0_half pPlus u0_half cRat
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]
    ring
  have hz0im : z0_half.im = 5 * Real.pi / 4 + 15 / 512 := by
    unfold z0_half pPlus u0_half cRat
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    ring
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_bd him_bd
  have hln_bd := abs_le.mp log2_half_approx
  have hpi_bd := abs_le.mp pi_approx
  have hre_lo : -(31 / 100 : ℝ) < z_star.re := by linarith only [hre_bd.1, hln_bd.2]
  have hre_hi : z_star.re < -(29 / 100 : ℝ) := by linarith only [hre_bd.2, hln_bd.1]
  have him_lo : (79 / 20 : ℝ) < z_star.im := by linarith only [him_bd.1, hpi_bd.1]
  have him_hi : z_star.im < (99 / 25 : ℝ) := by linarith only [him_bd.2, hpi_bd.2]
  obtain ⟨hD_lb, hD_ub, -⟩ := ball_exp_bounds_half z_star hz_mem
  have hD_ne : denomG (1 / 2 : ℂ) (Complex.exp (-z_star)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hD_lb; linarith only [hD_lb]
  have h54 := generalized_darboux_bridge (K := ℂ) (1 / 2 : ℂ) (Ppi6 z_star) (dPpi6 z_star)
    (Complex.exp (-z_star)) hD_ne
  have hfz : Ppi6 z_star = fHalfC z_star := h54.1.mpr hgz
  have hdg_eq : dgHalfPi6 z_star = denomG (1 / 2 : ℂ) (Complex.exp (-z_star)) * (dPpi6 z_star - dfHalfC z_star) :=
    h54.2.2 hgz
  have hdg_lb : (68 : ℝ) < ‖dgHalfPi6 z_star‖ := by
    have htri : ‖dgHat‖ ≤ ‖dgHalfPi6 z_star‖ + ‖dgHalfPi6 z_star - dgHalfPi6 z0_half‖ + ‖dgHalfPi6 z0_half - dgHat‖ := by
      have hdecomp : dgHat = dgHalfPi6 z_star - (dgHalfPi6 z_star - dgHalfPi6 z0_half) - (dgHalfPi6 z0_half - dgHat) := by ring
      calc ‖dgHat‖ = ‖dgHalfPi6 z_star - (dgHalfPi6 z_star - dgHalfPi6 z0_half) - (dgHalfPi6 z0_half - dgHat)‖ := by rw [← hdecomp]
        _ ≤ ‖dgHalfPi6 z_star - (dgHalfPi6 z_star - dgHalfPi6 z0_half)‖ + ‖dgHalfPi6 z0_half - dgHat‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    have hlip_z := hdg_lip z_star hz_mem
    linarith only [hdgHat_lb, htri, hlip_z, hdg_err]
  have hgap_lb : (680 : ℝ) < ‖dPpi6 z_star - dfHalfC z_star‖ := by
    have hmul : ‖dgHalfPi6 z_star‖ = ‖denomG (1 / 2 : ℂ) (Complex.exp (-z_star))‖ * ‖dPpi6 z_star - dfHalfC z_star‖ := by
      rw [hdg_eq, norm_mul]
    have hle : ‖dgHalfPi6 z_star‖ ≤ (1 / 10 : ℝ) * ‖dPpi6 z_star - dfHalfC z_star‖ := by
      rw [hmul]; exact mul_le_mul_of_nonneg_right hD_ub (norm_nonneg _)
    linarith only [hdg_lb, hle]
  refine ⟨z_star, ⟨hz_mem, hfz, hre_lo, hre_hi, him_lo, him_hi, hgz, hdg_eq, hdg_lb, hgap_lb⟩, ?_⟩
  rintro y ⟨hy_mem, -, -, -, -, -, hgy, -, -, -⟩
  have hTy : T y = y := by dsimp only [T]; rw [hgy, mul_zero, sub_zero]
  exact huniq y ⟨hy_mem, hTy⟩

end SplitVortexShiftAndCert

end SigmoidSplitVortexHalfCert

#print axioms SigmoidSplitVortexHalfCert.exp_neg_eq_split_vortex_shift
#print axioms SigmoidSplitVortexHalfCert.T_VORT_PI6_gamma_half_interval_verified
