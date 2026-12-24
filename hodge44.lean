/-
  hodge44.lean (SigmoidVortexPi6IntervalCert)

  Self-contained Lean 4 + Mathlib4 interval-verified certificate upgrading the
  FINAL remaining transversal certificate `T_VORT_PI6` (`P_{π/6}(z) = f₁(z)` on
  `[-0.052, 0.048] × [3.233, 3.333]`) in `ledger2.py` / `transversals.csv` from
  `"numerical"` to `"interval_verified"` (closing 6/6 = 100% of `transversals.csv`
  together with `hodge32.lean` and `hodge43.lean`), importing `hodge22.lean`:

  Here `P_{π/6}(z) := (z - r₁)(z - r₂)(z - r₃)` is the degree-3 viewport-angle
  `α = π/6` vortical polynomial
    `r₁ = (1 + i/2) e^(i π/6)`, `r₂ = (3/10) e^(-i π/6)`, `r₃ = -4/5`,
  intersecting the logistic sigmoid `f₁(z) = 1 + 4 / (1 + e⁻ᶻ)` right beside its
  pole `z = i π`:

    1. Exact algebraic simplification of `r₁, r₂` via `Real.cos_pi_div_six` and
       `Real.sin_pi_div_six` (linear in `√3`), plus exact rational brackets for
       `π` (`Real.pi_gt_d4`, `Real.pi_lt_d4`) and `√3`.
    2. Exact Euler pole-shift cancellation `e^(-z) = -e^(-(z - i π))` at the
       dyadic-offset center `z₀ = -1/512 + (π + 73/512) i`, reducing the
       exponential approximation at `z₀` to a 4-term `Complex.exp_bound` at
       `u₀ = 1/512 - (73/512) i` (`‖u₀‖ ≤ 37/256`).
    3. Exact uniform pole-avoidance & sharp denominator bounds across the entire
       closed ball `closedBall z₀ (1/512)`:
         `1/10 < ‖1 + e^(-w)‖ ≤ 163/1000` and `‖e^(-w)‖ ≤ 256/255`
       (proving `1 + e^(-z*) ≠ 0` and uniform second-derivative bound `‖g''(w)‖ ≤ 100`).
    4. Main Theorem `T_VORT_PI6_interval_verified`: unique complex root
       `z* ∈ closedBall z₀ (1/512) ⊂ (-52/1000, 48/1000) × (3233/1000, 3333/1000)`
       via simplified Newton contraction (`K = 1/4`), satisfying `P_{π/6}(z*) = f₁(z*)`,
       `g_{π/6}(z*) = 0`, exact Darboux identity
       `dg_{π/6}(z*) = (1 + e^(-z*))(dP_{π/6}(z*) - df₁(z*))`, and certified
       complex Darboux transversality gaps `32 < ‖dg_{π/6}(z*)‖` and
       `196 < ‖dP_{π/6}(z*) - df₁(z*)‖`.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib
import hodge22

open scoped BigOperators
open Filter Topology
open ConformalSigmoidAndTransversality

namespace SigmoidVortexPi6IntervalCert

/-! ============================================================================
    SECTION 1 — VORTICAL POLYNOMIAL `P_{π/6}`, SIGMOID `f₁`, & COMPLEX ENGINE
    ============================================================================ -/

section DefinitionsAndEngine

private noncomputable def cRat (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

/-- Complex logistic sigmoid `f₁(z) = 1 + 4 / (1 + e⁻ᶻ)` via `hodge22.lean`. -/
noncomputable def f1C (z : ℂ) : ℂ := sigW (Complex.exp (-z))

/-- Complex sigmoid derivative `f₁'(z) = 4 e⁻ᶻ / (1 + e⁻ᶻ)²`. -/
noncomputable def df1C (z : ℂ) : ℂ :=
  4 * Complex.exp (-z) / (1 + Complex.exp (-z)) ^ 2

/-- Phase-twisted roots of the viewport `α = π/6` vortical polynomial `P_{π/6}(z)`. -/
noncomputable def r1Pi6 : ℂ := (1 + (1 / 2 : ℂ) * Complex.I) * Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I)
noncomputable def r2Pi6 : ℂ := (3 / 10 : ℂ) * Complex.exp (((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I)
noncomputable def r3Pi6 : ℂ := -(4 / 5 : ℂ)

/-- Degree-3 viewport `α = π/6` vortical polynomial `P_{π/6}(z) = (z - r₁)(z - r₂)(z - r₃)`. -/
noncomputable def Ppi6 (z : ℂ) : ℂ := (z - r1Pi6) * (z - r2Pi6) * (z - r3Pi6)

/-- Exact first derivative `P_{π/6}'(z)`. -/
noncomputable def dPpi6 (z : ℂ) : ℂ :=
  (z - r2Pi6) * (z - r3Pi6) + (z - r1Pi6) * (z - r3Pi6) + (z - r1Pi6) * (z - r2Pi6)

/-- Exact second derivative `P_{π/6}''(z)`. -/
noncomputable def d2Ppi6 (z : ℂ) : ℂ :=
  2 * ((z - r1Pi6) + (z - r2Pi6) + (z - r3Pi6))

/-- Complex entire intersection function `g_{π/6}(z) = (P_{π/6}(z) - 1) e⁻ᶻ + (P_{π/6}(z) - 5)`. -/
noncomputable def gPi6 (z : ℂ) : ℂ := interEntire (Ppi6 z) (Complex.exp (-z))

/-- Exact complex first derivative `g_{π/6}'(z)`. -/
noncomputable def dgPi6 (z : ℂ) : ℂ :=
  (1 + Complex.exp (-z)) * dPpi6 z - (Ppi6 z - 1) * Complex.exp (-z)

/-- Exact complex second derivative `g_{π/6}''(z)`. -/
noncomputable def d2gPi6 (z : ℂ) : ℂ :=
  (1 + Complex.exp (-z)) * d2Ppi6 z - 2 * Complex.exp (-z) * dPpi6 z +
    (Ppi6 z - 1) * Complex.exp (-z)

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

private lemma hasDerivAt_gPi6 (z : ℂ) : HasDerivAt gPi6 (dgPi6 z) z := by
  have hneg : HasDerivAt (fun t : ℂ => -t) (-1) z := (hasDerivAt_id' z).neg
  have hexp : HasDerivAt (fun t : ℂ => Complex.exp (-t)) (Complex.exp (-z) * -1) z :=
    (Complex.hasDerivAt_exp (-z)).comp z hneg
  have hmul := ((hasDerivAt_Ppi6 z).sub_const 1).mul hexp
  have hadd := hmul.add ((hasDerivAt_Ppi6 z).sub_const 5)
  refine hadd.congr_deriv ?_
  unfold dgPi6; ring

private lemma hasDerivAt_dgPi6 (z : ℂ) : HasDerivAt dgPi6 (d2gPi6 z) z := by
  have hneg : HasDerivAt (fun t : ℂ => -t) (-1) z := (hasDerivAt_id' z).neg
  have hexp : HasDerivAt (fun t : ℂ => Complex.exp (-t)) (Complex.exp (-z) * -1) z :=
    (Complex.hasDerivAt_exp (-z)).comp z hneg
  have h1 := (hexp.const_add 1).mul (hasDerivAt_dPpi6 z)
  have h2 := ((hasDerivAt_Ppi6 z).sub_const 1).mul hexp
  refine (h1.sub h2).congr_deriv ?_
  unfold d2gPi6; ring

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

/-- Complex Mean-Value Inequality on a closed ball via the 1D real segment `γ(t) = x + t(y - x)`. -/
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

/-- Self-contained complex Banach Contraction Theorem on `Metric.closedBall z0 r`. -/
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

end DefinitionsAndEngine

/-! ============================================================================
    SECTION 2 — EXACT `π`, `√3`, EULER POLE-SHIFT & `T_VORT_PI6` CERTIFICATE
    ============================================================================ -/

section VortPi6Cert

private noncomputable def z0_vort : ℂ := cRat (-1 / 512) (Real.pi + 73 / 512)
private noncomputable def z0Hat_vort : ℂ := cRat (-1 / 512) (1050921 / 320000)
private noncomputable def u0_vort : ℂ := cRat (1 / 512) (-73 / 512)
private noncomputable def A_vort : ℂ := cRat (-1 / 512) (1 / 32)
private noncomputable def wHat_vort : ℂ := cRat (-399339719 / 402653184) (57327265 / 402653184)
private noncomputable def b1_vort : ℂ := cRat (-197753 / 320000) (752357 / 320000)
private noncomputable def b2_vort : ℂ := cRat (-418817 / 1600000) (1098921 / 320000)
private noncomputable def b3_vort : ℂ := cRat (2043 / 2560) (1050921 / 320000)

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

private lemma exp_neg_eq_neg_exp_shift (w : ℂ) :
    Complex.exp (-w) = -Complex.exp (-(w - (Real.pi : ℂ) * Complex.I)) := by
  have harg : -w = -(w - (Real.pi : ℂ) * Complex.I) + -((Real.pi : ℂ) * Complex.I) := by ring
  rw [harg, Complex.exp_add, Complex.exp_neg ((Real.pi : ℂ) * Complex.I), Complex.exp_pi_mul_I]
  ring

private lemma exp_approx_vort :
    ‖Complex.exp (-z0_vort) - wHat_vort‖ ≤ (9370805 / 412316860416 : ℝ) := by
  have hshift : -(z0_vort - (Real.pi : ℂ) * Complex.I) = u0_vort := by
    unfold z0_vort u0_vort; apply Complex.ext <;> simp [cRat] <;> ring
  rw [exp_neg_eq_neg_exp_shift z0_vort, hshift]
  have hnu_le : ‖u0_vort‖ ≤ (37 / 256 : ℝ) := by
    unfold u0_vort; exact norm_cRat_le (by norm_num) (by norm_num)
  have hnu1 : ‖u0_vort‖ ≤ 1 := hnu_le.trans (by norm_num)
  have hb := Complex.exp_bound hnu1 (show 0 < 4 by norm_num)
  have hp2 : u0_vort ^ 2 = cRat (-333 / 16384) (-73 / 131072) := by
    rw [pow_two]; unfold u0_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp3 : u0_vort ^ 3 = cRat (-7993 / 67108864) (194399 / 67108864) := by
    rw [pow_succ, hp2]; unfold u0_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hsum : (∑ m ∈ Finset.range 4, u0_vort ^ m / (m.factorial : ℂ)) = -wHat_vort := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, hp2, hp3]
    unfold u0_vort wHat_vort
    apply Complex.ext <;> simp [cRat, Nat.factorial] <;> norm_num
  rw [hsum] at hb
  have hneg : ‖-Complex.exp u0_vort - wHat_vort‖ = ‖Complex.exp u0_vort - -wHat_vort‖ := by
    rw [show -Complex.exp u0_vort - wHat_vort = -(Complex.exp u0_vort - -wHat_vort) by ring, norm_neg]
  rw [hneg]
  have hpow_le : ‖u0_vort‖ ^ 4 ≤ (37 / 256 : ℝ) ^ 4 := by gcongr
  have hfac_nn : (0 : ℝ) ≤ (((4 : ℕ).succ : ℝ) / (((4 : ℕ).factorial : ℝ) * (4 : ℕ))) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hpow_le hfac_nn
  have hnum : (37 / 256 : ℝ) ^ 4 * (((4 : ℕ).succ : ℝ) / (((4 : ℕ).factorial : ℝ) * (4 : ℕ))) = (9370805 / 412316860416 : ℝ) := by
    norm_num [Nat.factorial]
  exact hb.trans (hmul.trans hnum.le)

private lemma factor_errors_vort :
    ‖(z0_vort - r1Pi6) - b1_vort‖ ≤ (7 / 125000 : ℝ) ∧
    ‖(z0_vort - r2Pi6) - b2_vort‖ ≤ (103 / 2000000 : ℝ) ∧
    ‖(z0_vort - r3Pi6) - b3_vort‖ ≤ (1 / 20000 : ℝ) := by
  have hpi := pi_approx
  have hs := sqrt3_approx
  have hz_diff : z0_vort - z0Hat_vort = ((Real.pi - 62831 / 20000 : ℝ) : ℂ) * Complex.I := by
    unfold z0_vort z0Hat_vort; apply Complex.ext <;> simp [cRat]; ring
  have hnz : ‖z0_vort - z0Hat_vort‖ ≤ (1 / 20000 : ℝ) := by
    rw [hz_diff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hpi
  refine ⟨?_, ?_, ?_⟩
  · have hdecomp : (z0_vort - r1Pi6) - b1_vort =
        (z0_vort - z0Hat_vort) - ((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ) * cRat (1 / 2) (1 / 4) := by
      rw [r1Pi6_eq]; unfold z0_vort z0Hat_vort b1_vort
      apply Complex.ext <;> simp [cRat] <;> ring
    rw [hdecomp]
    have hc : ‖cRat (1 / 2) (1 / 4)‖ ≤ (3 / 5 : ℝ) := norm_cRat_le (by norm_num) (by norm_num)
    have hs_c : ‖((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ)‖ ≤ (1 / 100000 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hs
    have hmul : ‖((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ) * cRat (1 / 2) (1 / 4)‖ ≤ (1 / 100000 : ℝ) * (3 / 5 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hs_c hc (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (z0_vort - z0Hat_vort) (((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ) * cRat (1 / 2) (1 / 4))
    linarith
  · have hdecomp : (z0_vort - r2Pi6) - b2_vort =
        (z0_vort - z0Hat_vort) - ((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ) * ((3 / 20 : ℝ) : ℂ) := by
      rw [r2Pi6_eq]; unfold z0_vort z0Hat_vort b2_vort
      apply Complex.ext <;> simp [cRat] <;> ring
    rw [hdecomp]
    have hs_c : ‖((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ)‖ ≤ (1 / 100000 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hs
    have hc : ‖((3 / 20 : ℝ) : ℂ)‖ ≤ (3 / 20 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hmul : ‖((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ) * ((3 / 20 : ℝ) : ℂ)‖ ≤ (1 / 100000 : ℝ) * (3 / 20 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hs_c hc (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (z0_vort - z0Hat_vort) (((Real.sqrt 3 - 34641 / 20000 : ℝ) : ℂ) * ((3 / 20 : ℝ) : ℂ))
    linarith
  · have hdecomp : (z0_vort - r3Pi6) - b3_vort = z0_vort - z0Hat_vort := by
      unfold r3Pi6 z0_vort z0Hat_vort b3_vort
      apply Complex.ext <;> simp [cRat]; ring
    rw [hdecomp]; exact hnz

private lemma ball_exp_bounds_vort (w : ℂ) (hw : w ∈ Metric.closedBall z0_vort (1 / 512 : ℝ)) :
    (1 / 10 : ℝ) < ‖(1 : ℂ) + Complex.exp (-w)‖ ∧
    ‖(1 : ℂ) + Complex.exp (-w)‖ ≤ (163 / 1000 : ℝ) ∧
    ‖Complex.exp (-w)‖ ≤ (256 / 255 : ℝ) := by
  have hdist : ‖w - z0_vort‖ ≤ (1 / 512 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  set u : ℂ := -(w - (Real.pi : ℂ) * Complex.I)
  have hu_diff : u - u0_vort = -(w - z0_vort) := by
    dsimp only [u]; unfold z0_vort u0_vort; apply Complex.ext <;> simp [cRat] <;> ring
  have hu0_ub : ‖u0_vort‖ ≤ (37 / 256 : ℝ) := by
    unfold u0_vort; exact norm_cRat_le (by norm_num) (by norm_num)
  have hu0_lb : (73 / 512 : ℝ) ≤ ‖u0_vort‖ := by
    unfold u0_vort; exact le_norm_cRat (by norm_num)
  have hdiff_norm : ‖u - u0_vort‖ ≤ (1 / 512 : ℝ) := by
    rw [hu_diff, norm_neg]; exact hdist
  have hu_ub : ‖u‖ ≤ (75 / 512 : ℝ) := by
    have htri : ‖u‖ ≤ ‖u0_vort‖ + ‖u - u0_vort‖ := by
      calc ‖u‖ = ‖u0_vort + (u - u0_vort)‖ := by ring_nf
        _ ≤ ‖u0_vort‖ + ‖u - u0_vort‖ := norm_add_le _ _
    linarith
  have hu_lb : (9 / 64 : ℝ) ≤ ‖u‖ := by
    have htri : ‖u0_vort‖ ≤ ‖u‖ + ‖u - u0_vort‖ := by
      calc ‖u0_vort‖ = ‖u - (u - u0_vort)‖ := by ring_nf
        _ ≤ ‖u‖ + ‖u - u0_vort‖ := norm_sub_le _ _
    linarith
  have hu1 : ‖u‖ ≤ 1 := hu_ub.trans (by norm_num)
  have hb2 := Complex.exp_bound hu1 (show 0 < 2 by norm_num)
  have hsum2 : (∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℂ)) = 1 + u := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum2] at hb2
  have hrem : ‖Complex.exp u - (1 + u)‖ ≤ (75 / 512 : ℝ) ^ 2 * (3 / 4 : ℝ) := by
    have hsq : ‖u‖ ^ 2 ≤ (75 / 512 : ℝ) ^ 2 := by gcongr
    have hfac_nn : (0 : ℝ) ≤ (((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℕ))) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsq hfac_nn
    have hnum : (75 / 512 : ℝ) ^ 2 * (((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℕ))) =
        (75 / 512 : ℝ) ^ 2 * (3 / 4 : ℝ) := by norm_num [Nat.factorial]
    exact hb2.trans (hmul.trans hnum.le)
  have h1w_eq : (1 : ℂ) + Complex.exp (-w) = -(Complex.exp u - 1) := by
    rw [exp_neg_eq_neg_exp_shift w]; dsimp only [u]; ring
  have hre_lb : -(1 / 256 : ℝ) ≤ w.re := by
    have hre_sub : |w.re - (z0_vort).re| ≤ ‖w - z0_vort‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z0_vort)
    have hz0re : (z0_vort).re = -(1 / 512 : ℝ) := by simp [z0_vort, cRat]; norm_num
    have h1 := (abs_le.mp (hre_sub.trans hdist)).1
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [h1w_eq, norm_neg]
    have htri : ‖u‖ ≤ ‖Complex.exp u - 1‖ + ‖Complex.exp u - (1 + u)‖ := by
      have hdecomp : u = (Complex.exp u - 1) - (Complex.exp u - (1 + u)) := by ring
      calc ‖u‖ = ‖(Complex.exp u - 1) - (Complex.exp u - (1 + u))‖ := by rw [← hdecomp]
        _ ≤ ‖Complex.exp u - 1‖ + ‖Complex.exp u - (1 + u)‖ := norm_sub_le _ _
    linarith
  · rw [h1w_eq, norm_neg]
    have htri : ‖Complex.exp u - 1‖ ≤ ‖u‖ + ‖Complex.exp u - (1 + u)‖ := by
      have hdecomp : Complex.exp u - 1 = u + (Complex.exp u - (1 + u)) := by ring
      rw [hdecomp]; exact norm_add_le _ _
    linarith
  · rw [Complex.norm_exp, Complex.neg_re, Real.exp_neg]
    have hadd : (255 / 256 : ℝ) ≤ Real.exp w.re := by
      have := Real.add_one_le_exp w.re; linarith
    have hinv : (Real.exp w.re)⁻¹ ≤ (255 / 256 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hadd
    linarith [show (255 / 256 : ℝ)⁻¹ = 256 / 255 by norm_num]

private lemma d2gPi6_bound_vort (w : ℂ) (hw : w ∈ Metric.closedBall z0_vort (1 / 512 : ℝ)) :
    ‖d2gPi6 w‖ ≤ (100 : ℝ) := by
  obtain ⟨he1, he2, he3⟩ := factor_errors_vort
  obtain ⟨-, h1w_ub, hexp_ub⟩ := ball_exp_bounds_vort w hw
  have hdist : ‖w - z0_vort‖ ≤ (1 / 512 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hb1 : ‖b1_vort‖ ≤ (5 / 2 : ℝ) := by
    unfold b1_vort; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb2 : ‖b2_vort‖ ≤ (7 / 2 : ℝ) := by
    unfold b2_vort; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb3 : ‖b3_vort‖ ≤ (17 / 5 : ℝ) := by
    unfold b3_vort; exact norm_cRat_le (by norm_num) (by norm_num)
  have hw1 : ‖w - r1Pi6‖ ≤ (13 / 5 : ℝ) := by
    have hd : w - r1Pi6 = b1_vort + ((z0_vort - r1Pi6) - b1_vort) + (w - z0_vort) := by ring
    rw [hd]
    have htri : ‖b1_vort + ((z0_vort - r1Pi6) - b1_vort) + (w - z0_vort)‖ ≤
        ‖b1_vort‖ + ‖(z0_vort - r1Pi6) - b1_vort‖ + ‖w - z0_vort‖ := by
      calc _ ≤ ‖b1_vort + ((z0_vort - r1Pi6) - b1_vort)‖ + ‖w - z0_vort‖ := norm_add_le _ _
        _ ≤ (‖b1_vort‖ + ‖(z0_vort - r1Pi6) - b1_vort‖) + ‖w - z0_vort‖ := by gcongr; exact norm_add_le _ _
    linarith
  have hw2 : ‖w - r2Pi6‖ ≤ (18 / 5 : ℝ) := by
    have hd : w - r2Pi6 = b2_vort + ((z0_vort - r2Pi6) - b2_vort) + (w - z0_vort) := by ring
    rw [hd]
    have htri : ‖b2_vort + ((z0_vort - r2Pi6) - b2_vort) + (w - z0_vort)‖ ≤
        ‖b2_vort‖ + ‖(z0_vort - r2Pi6) - b2_vort‖ + ‖w - z0_vort‖ := by
      calc _ ≤ ‖b2_vort + ((z0_vort - r2Pi6) - b2_vort)‖ + ‖w - z0_vort‖ := norm_add_le _ _
        _ ≤ (‖b2_vort‖ + ‖(z0_vort - r2Pi6) - b2_vort‖) + ‖w - z0_vort‖ := by gcongr; exact norm_add_le _ _
    linarith
  have hw3 : ‖w - r3Pi6‖ ≤ (7 / 2 : ℝ) := by
    have hd : w - r3Pi6 = b3_vort + ((z0_vort - r3Pi6) - b3_vort) + (w - z0_vort) := by ring
    rw [hd]
    have htri : ‖b3_vort + ((z0_vort - r3Pi6) - b3_vort) + (w - z0_vort)‖ ≤
        ‖b3_vort‖ + ‖(z0_vort - r3Pi6) - b3_vort‖ + ‖w - z0_vort‖ := by
      calc _ ≤ ‖b3_vort + ((z0_vort - r3Pi6) - b3_vort)‖ + ‖w - z0_vort‖ := norm_add_le _ _
        _ ≤ (‖b3_vort‖ + ‖(z0_vort - r3Pi6) - b3_vort‖) + ‖w - z0_vort‖ := by gcongr; exact norm_add_le _ _
    linarith
  have hPm1 : ‖Ppi6 w - 1‖ ≤ (844 / 25 : ℝ) := by
    have hP : ‖Ppi6 w‖ ≤ (819 / 25 : ℝ) := by
      unfold Ppi6
      rw [norm_mul, norm_mul]
      have h12 : ‖w - r1Pi6‖ * ‖w - r2Pi6‖ ≤ (13 / 5 : ℝ) * (18 / 5 : ℝ) :=
        mul_le_mul hw1 hw2 (norm_nonneg _) (by norm_num)
      have h123 := mul_le_mul h12 hw3 (norm_nonneg _) (by norm_num)
      linarith
    have htri := norm_sub_le (Ppi6 w) (1 : ℂ)
    rw [norm_one] at htri
    linarith
  have hdP : ‖dPpi6 w‖ ≤ (1553 / 50 : ℝ) := by
    unfold dPpi6
    have h23 : ‖(w - r2Pi6) * (w - r3Pi6)‖ ≤ (18 / 5 : ℝ) * (7 / 2 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hw2 hw3 (norm_nonneg _) (by norm_num)
    have h13 : ‖(w - r1Pi6) * (w - r3Pi6)‖ ≤ (13 / 5 : ℝ) * (7 / 2 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hw1 hw3 (norm_nonneg _) (by norm_num)
    have h12 : ‖(w - r1Pi6) * (w - r2Pi6)‖ ≤ (13 / 5 : ℝ) * (18 / 5 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hw1 hw2 (norm_nonneg _) (by norm_num)
    have htri : ‖(w - r2Pi6) * (w - r3Pi6) + (w - r1Pi6) * (w - r3Pi6) + (w - r1Pi6) * (w - r2Pi6)‖ ≤
        ‖(w - r2Pi6) * (w - r3Pi6)‖ + ‖(w - r1Pi6) * (w - r3Pi6)‖ + ‖(w - r1Pi6) * (w - r2Pi6)‖ := by
      calc _ ≤ ‖(w - r2Pi6) * (w - r3Pi6) + (w - r1Pi6) * (w - r3Pi6)‖ + ‖(w - r1Pi6) * (w - r2Pi6)‖ := norm_add_le _ _
        _ ≤ (‖(w - r2Pi6) * (w - r3Pi6)‖ + ‖(w - r1Pi6) * (w - r3Pi6)‖) + ‖(w - r1Pi6) * (w - r2Pi6)‖ := by gcongr; exact norm_add_le _ _
    linarith
  have hd2P : ‖d2Ppi6 w‖ ≤ (97 / 5 : ℝ) := by
    unfold d2Ppi6
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have htri : ‖(w - r1Pi6) + (w - r2Pi6) + (w - r3Pi6)‖ ≤ ‖w - r1Pi6‖ + ‖w - r2Pi6‖ + ‖w - r3Pi6‖ := by
      calc _ ≤ ‖(w - r1Pi6) + (w - r2Pi6)‖ + ‖w - r3Pi6‖ := norm_add_le _ _
        _ ≤ (‖w - r1Pi6‖ + ‖w - r2Pi6‖) + ‖w - r3Pi6‖ := by gcongr; exact norm_add_le _ _
    linarith
  unfold d2gPi6
  have ht1 : ‖((1 : ℂ) + Complex.exp (-w)) * d2Ppi6 w‖ ≤ (163 / 1000 : ℝ) * (97 / 5 : ℝ) := by
    rw [norm_mul]; exact mul_le_mul h1w_ub hd2P (norm_nonneg _) (by norm_num)
  have ht2 : ‖(2 : ℂ) * Complex.exp (-w) * dPpi6 w‖ ≤ (2 * (256 / 255 : ℝ)) * (1553 / 50 : ℝ) := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h2e : 2 * ‖Complex.exp (-w)‖ ≤ 2 * (256 / 255 : ℝ) := by linarith
    exact mul_le_mul h2e hdP (norm_nonneg _) (by norm_num)
  have ht3 : ‖(Ppi6 w - 1) * Complex.exp (-w)‖ ≤ (844 / 25 : ℝ) * (256 / 255 : ℝ) := by
    rw [norm_mul]; exact mul_le_mul hPm1 hexp_ub (norm_nonneg _) (by norm_num)
  calc ‖((1 : ℂ) + Complex.exp (-w)) * d2Ppi6 w - 2 * Complex.exp (-w) * dPpi6 w + (Ppi6 w - 1) * Complex.exp (-w)‖
      ≤ ‖((1 : ℂ) + Complex.exp (-w)) * d2Ppi6 w - 2 * Complex.exp (-w) * dPpi6 w‖ + ‖(Ppi6 w - 1) * Complex.exp (-w)‖ := norm_add_le _ _
    _ ≤ (‖((1 : ℂ) + Complex.exp (-w)) * d2Ppi6 w‖ + ‖(2 : ℂ) * Complex.exp (-w) * dPpi6 w‖) + ‖(Ppi6 w - 1) * Complex.exp (-w)‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (100 : ℝ) := by linarith

/-- **MAIN THEOREM (`T_VORT_PI6` Interval-Verified Complex Vortex Transversal Certificate):**
    There exists a unique complex root `z* ∈ Metric.closedBall z0_vort (1/512)`
    (strictly inside `ledger2.py`'s box `(-52/1000, 48/1000) × (3233/1000, 3333/1000)`)
    of `P_{π/6}(z) = f₁(z)`, satisfying:
      1. Exact root equivalence `Ppi6 z* = f1C z* ∧ gPi6 z* = 0`;
      2. Pole avoidance `1 / 10 < ‖1 + Complex.exp (-z*)‖ ≤ 163 / 1000`;
      3. Exact Darboux identity `dgPi6 z* = (1 + e^(-z*)) (dPpi6 z* - df1C z*)` (via `hodge22.lean`);
      4. Certified complex Darboux transversality gaps `32 < ‖dgPi6 z*‖` and
         `196 < ‖dPpi6 z* - df1C z*‖`. -/
theorem T_VORT_PI6_interval_verified :
    ∃! z : ℂ, z ∈ Metric.closedBall z0_vort (1 / 512 : ℝ) ∧ Ppi6 z = f1C z ∧
      -(52 / 1000 : ℝ) < z.re ∧ z.re < (48 / 1000 : ℝ) ∧
      (3233 / 1000 : ℝ) < z.im ∧ z.im < (3333 / 1000 : ℝ) ∧
      gPi6 z = 0 ∧
      dgPi6 z = (1 + Complex.exp (-z)) * (dPpi6 z - df1C z) ∧
      (32 : ℝ) < ‖dgPi6 z‖ ∧
      (196 : ℝ) < ‖dPpi6 z - df1C z‖ := by
  obtain ⟨he1, he2, he3⟩ := factor_errors_vort
  have hexp0 := exp_approx_vort
  have hA_ne : A_vort ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [A_vort, cRat] at this
  have hA_ub : ‖A_vort‖ ≤ (4 / 125 : ℝ) := by
    unfold A_vort; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb1 : ‖b1_vort‖ ≤ (5 / 2 : ℝ) := by
    unfold b1_vort; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb2 : ‖b2_vort‖ ≤ (7 / 2 : ℝ) := by
    unfold b2_vort; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb3 : ‖b3_vort‖ ≤ (17 / 5 : ℝ) := by
    unfold b3_vort; exact norm_cRat_le (by norm_num) (by norm_num)
  have ha2 : ‖z0_vort - r2Pi6‖ ≤ (7000103 / 2000000 : ℝ) := by
    have htri : ‖z0_vort - r2Pi6‖ ≤ ‖b2_vort‖ + ‖(z0_vort - r2Pi6) - b2_vort‖ := by
      simpa [add_sub_cancel] using norm_add_le b2_vort ((z0_vort - r2Pi6) - b2_vort)
    linarith
  have ha3 : ‖z0_vort - r3Pi6‖ ≤ (68001 / 20000 : ℝ) := by
    have htri : ‖z0_vort - r3Pi6‖ ≤ ‖b3_vort‖ + ‖(z0_vort - r3Pi6) - b3_vort‖ := by
      simpa [add_sub_cancel] using norm_add_le b3_vort ((z0_vort - r3Pi6) - b3_vort)
    linarith
  let PHat : ℂ := b1_vort * b2_vort * b3_vort
  let dPHat : ℂ := b2_vort * b3_vort + b1_vort * b3_vort + b1_vort * b2_vort
  let gHat : ℂ := (PHat - 1) * wHat_vort + (PHat - 5)
  let dgHat : ℂ := (1 + wHat_vort) * dPHat - (PHat - 1) * wHat_vort
  have hP_err : ‖Ppi6 z0_vort - PHat‖ ≤ (7708380216221 / 5000000000000000 : ℝ) := by
    have htel : Ppi6 z0_vort - PHat =
        ((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r2Pi6) * (z0_vort - r3Pi6) +
        b1_vort * ((z0_vort - r2Pi6) - b2_vort) * (z0_vort - r3Pi6) +
        b1_vort * b2_vort * ((z0_vort - r3Pi6) - b3_vort) := by
      unfold Ppi6; dsimp only [PHat]; ring
    rw [htel]
    have ht1 : ‖((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r2Pi6) * (z0_vort - r3Pi6)‖ ≤
        (7 / 125000 : ℝ) * (7000103 / 2000000 : ℝ) * (68001 / 20000 : ℝ) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul he1 ha2 (norm_nonneg _) (by norm_num)) ha3 (norm_nonneg _) (by norm_num)
    have ht2 : ‖b1_vort * ((z0_vort - r2Pi6) - b2_vort) * (z0_vort - r3Pi6)‖ ≤
        (5 / 2 : ℝ) * (103 / 2000000 : ℝ) * (68001 / 20000 : ℝ) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hb1 he2 (norm_nonneg _) (by norm_num)) ha3 (norm_nonneg _) (by norm_num)
    have ht3 : ‖b1_vort * b2_vort * ((z0_vort - r3Pi6) - b3_vort)‖ ≤
        (5 / 2 : ℝ) * (7 / 2 : ℝ) * (1 / 20000 : ℝ) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hb1 hb2 (norm_nonneg _) (by norm_num)) he3 (norm_nonneg _) (by norm_num)
    have htri : ‖((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r2Pi6) * (z0_vort - r3Pi6) +
        b1_vort * ((z0_vort - r2Pi6) - b2_vort) * (z0_vort - r3Pi6) +
        b1_vort * b2_vort * ((z0_vort - r3Pi6) - b3_vort)‖ ≤
        ‖((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r2Pi6) * (z0_vort - r3Pi6)‖ +
        ‖b1_vort * ((z0_vort - r2Pi6) - b2_vort) * (z0_vort - r3Pi6)‖ +
        ‖b1_vort * b2_vort * ((z0_vort - r3Pi6) - b3_vort)‖ := by
      calc _ ≤ ‖((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r2Pi6) * (z0_vort - r3Pi6) +
            b1_vort * ((z0_vort - r2Pi6) - b2_vort) * (z0_vort - r3Pi6)‖ +
            ‖b1_vort * b2_vort * ((z0_vort - r3Pi6) - b3_vort)‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  have hdP_err : ‖dPpi6 z0_vort - dPHat‖ ≤ (990258259 / 1000000000000 : ℝ) := by
    have htel : dPpi6 z0_vort - dPHat =
        (((z0_vort - r2Pi6) - b2_vort) * (z0_vort - r3Pi6) + b2_vort * ((z0_vort - r3Pi6) - b3_vort)) +
        (((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r3Pi6) + b1_vort * ((z0_vort - r3Pi6) - b3_vort)) +
        (((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r2Pi6) + b1_vort * ((z0_vort - r2Pi6) - b2_vort)) := by
      unfold dPpi6; dsimp only [dPHat]; ring
    rw [htel]
    have h1 : ‖((z0_vort - r2Pi6) - b2_vort) * (z0_vort - r3Pi6)‖ ≤ (103 / 2000000 : ℝ) * (68001 / 20000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul he2 ha3 (norm_nonneg _) (by norm_num)
    have h2 : ‖b2_vort * ((z0_vort - r3Pi6) - b3_vort)‖ ≤ (7 / 2 : ℝ) * (1 / 20000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hb2 he3 (norm_nonneg _) (by norm_num)
    have h3 : ‖((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r3Pi6)‖ ≤ (7 / 125000 : ℝ) * (68001 / 20000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul he1 ha3 (norm_nonneg _) (by norm_num)
    have h4 : ‖b1_vort * ((z0_vort - r3Pi6) - b3_vort)‖ ≤ (5 / 2 : ℝ) * (1 / 20000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hb1 he3 (norm_nonneg _) (by norm_num)
    have h5 : ‖((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r2Pi6)‖ ≤ (7 / 125000 : ℝ) * (7000103 / 2000000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul he1 ha2 (norm_nonneg _) (by norm_num)
    have h6 : ‖b1_vort * ((z0_vort - r2Pi6) - b2_vort)‖ ≤ (5 / 2 : ℝ) * (103 / 2000000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hb1 he2 (norm_nonneg _) (by norm_num)
    have ha := norm_add_le (((z0_vort - r2Pi6) - b2_vort) * (z0_vort - r3Pi6)) (b2_vort * ((z0_vort - r3Pi6) - b3_vort))
    have hb := norm_add_le (((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r3Pi6)) (b1_vort * ((z0_vort - r3Pi6) - b3_vort))
    have hc := norm_add_le (((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r2Pi6)) (b1_vort * ((z0_vort - r2Pi6) - b2_vort))
    have htot : ‖(((z0_vort - r2Pi6) - b2_vort) * (z0_vort - r3Pi6) + b2_vort * ((z0_vort - r3Pi6) - b3_vort)) +
        (((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r3Pi6) + b1_vort * ((z0_vort - r3Pi6) - b3_vort)) +
        (((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r2Pi6) + b1_vort * ((z0_vort - r2Pi6) - b2_vort))‖ ≤
        ‖((z0_vort - r2Pi6) - b2_vort) * (z0_vort - r3Pi6) + b2_vort * ((z0_vort - r3Pi6) - b3_vort)‖ +
        ‖((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r3Pi6) + b1_vort * ((z0_vort - r3Pi6) - b3_vort)‖ +
        ‖((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r2Pi6) + b1_vort * ((z0_vort - r2Pi6) - b2_vort)‖ := by
      calc _ ≤ ‖(((z0_vort - r2Pi6) - b2_vort) * (z0_vort - r3Pi6) + b2_vort * ((z0_vort - r3Pi6) - b3_vort)) +
            (((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r3Pi6) + b1_vort * ((z0_vort - r3Pi6) - b3_vort))‖ +
            ‖((z0_vort - r1Pi6) - b1_vort) * (z0_vort - r2Pi6) + b1_vort * ((z0_vort - r2Pi6) - b2_vort)‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  have hPHat_eq : PHat = cRat (219252035913340257 / 81920000000000000) (-2307660002460097407 / 81920000000000000) := by
    dsimp only [PHat]; unfold b1_vort b2_vort b3_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hdPHat_eq : dPHat = cRat (-441821190757 / 16000000000) (-258540705503 / 256000000000) := by
    dsimp only [dPHat]; unfold b1_vort b2_vort b3_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
  have h1pw0_ub : ‖(1 : ℂ) + Complex.exp (-z0_vort)‖ ≤ (309284499337 / 2061584302080 : ℝ) := by
    have hw1 : ‖(1 : ℂ) + wHat_vort‖ ≤ (3 / 20 : ℝ) := by
      rw [show (1 : ℂ) + wHat_vort = cRat (3313465 / 402653184) (57327265 / 402653184) by unfold wHat_vort; apply Complex.ext <;> simp [cRat]; norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have htri : ‖(1 : ℂ) + Complex.exp (-z0_vort)‖ ≤ ‖(1 : ℂ) + wHat_vort‖ + ‖Complex.exp (-z0_vort) - wHat_vort‖ := by
      simpa [add_sub_cancel] using norm_add_le ((1 : ℂ) + wHat_vort) (Complex.exp (-z0_vort) - wHat_vort)
    linarith
  have hw0_ub : ‖Complex.exp (-z0_vort)‖ ≤ (10411234995629 / 10307921510400 : ℝ) := by
    have hwh : ‖wHat_vort‖ ≤ (101 / 100 : ℝ) := by
      unfold wHat_vort; exact norm_cRat_le (by norm_num) (by norm_num)
    have htri : ‖Complex.exp (-z0_vort)‖ ≤ ‖wHat_vort‖ + ‖Complex.exp (-z0_vort) - wHat_vort‖ := by
      simpa [add_sub_cancel] using norm_add_le wHat_vort (Complex.exp (-z0_vort) - wHat_vort)
    linarith
  have hPm1Hat_ub : ‖PHat - 1‖ ≤ (283 / 10 : ℝ) := by
    rw [hPHat_eq, show cRat (219252035913340257 / 81920000000000000) (-2307660002460097407 / 81920000000000000) - (1 : ℂ) = cRat (137332035913340257 / 81920000000000000) (-2307660002460097407 / 81920000000000000) by apply Complex.ext <;> simp [cRat]; norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdPmPm1Hat_ub : ‖dPHat - (PHat - 1)‖ ≤ (40 : ℝ) := by
    rw [hPHat_eq, hdPHat_eq, show cRat (-441821190757 / 16000000000) (-258540705503 / 256000000000) - (cRat (219252035913340257 / 81920000000000000) (-2307660002460097407 / 81920000000000000) - (1 : ℂ)) = cRat (-2399456532589180257 / 81920000000000000) (2224926976699137407 / 81920000000000000) by apply Complex.ext <;> simp [cRat] <;> norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hg_err : ‖gPi6 z0_vort - gHat‖ ≤ (9013927053373147791145477 / 10307921510400000000000000000 : ℝ) := by
    have hd : gPi6 z0_vort - gHat =
        (Ppi6 z0_vort - PHat) * (1 + Complex.exp (-z0_vort)) +
        (PHat - 1) * (Complex.exp (-z0_vort) - wHat_vort) := by
      unfold gPi6 interEntire; dsimp only [gHat]; ring
    rw [hd]
    have h1 : ‖(Ppi6 z0_vort - PHat) * (1 + Complex.exp (-z0_vort))‖ ≤ (7708380216221 / 5000000000000000 : ℝ) * (309284499337 / 2061584302080 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hP_err h1pw0_ub (norm_nonneg _) (by norm_num)
    have h2 : ‖(PHat - 1) * (Complex.exp (-z0_vort) - wHat_vort)‖ ≤ (283 / 10 : ℝ) * (9370805 / 412316860416 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hPm1Hat_ub hexp0 (norm_nonneg _) (by norm_num)
    have htri := norm_add_le ((Ppi6 z0_vort - PHat) * (1 + Complex.exp (-z0_vort))) ((PHat - 1) * (Complex.exp (-z0_vort) - wHat_vort))
    linarith
  have hdg_err : ‖dgPi6 z0_vort - dgHat‖ ≤ (44921523704320973288991003 / 17179869184000000000000000000 : ℝ) := by
    have hd : dgPi6 z0_vort - dgHat =
        (1 + Complex.exp (-z0_vort)) * (dPpi6 z0_vort - dPHat) -
        Complex.exp (-z0_vort) * (Ppi6 z0_vort - PHat) +
        (dPHat - (PHat - 1)) * (Complex.exp (-z0_vort) - wHat_vort) := by
      unfold dgPi6; dsimp only [dgHat]; ring
    rw [hd]
    have h1 : ‖(1 + Complex.exp (-z0_vort)) * (dPpi6 z0_vort - dPHat)‖ ≤ (309284499337 / 2061584302080 : ℝ) * (990258259 / 1000000000000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul h1pw0_ub hdP_err (norm_nonneg _) (by norm_num)
    have h2 : ‖Complex.exp (-z0_vort) * (Ppi6 z0_vort - PHat)‖ ≤ (10411234995629 / 10307921510400 : ℝ) * (7708380216221 / 5000000000000000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hw0_ub hP_err (norm_nonneg _) (by norm_num)
    have h3 : ‖(dPHat - (PHat - 1)) * (Complex.exp (-z0_vort) - wHat_vort)‖ ≤ (40 : ℝ) * (9370805 / 412316860416 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hdPmPm1Hat_ub hexp0 (norm_nonneg _) (by norm_num)
    have htri : ‖(1 + Complex.exp (-z0_vort)) * (dPpi6 z0_vort - dPHat) -
        Complex.exp (-z0_vort) * (Ppi6 z0_vort - PHat) +
        (dPHat - (PHat - 1)) * (Complex.exp (-z0_vort) - wHat_vort)‖ ≤
        ‖(1 + Complex.exp (-z0_vort)) * (dPpi6 z0_vort - dPHat)‖ +
        ‖Complex.exp (-z0_vort) * (Ppi6 z0_vort - PHat)‖ +
        ‖(dPHat - (PHat - 1)) * (Complex.exp (-z0_vort) - wHat_vort)‖ := by
      calc _ ≤ ‖(1 + Complex.exp (-z0_vort)) * (dPpi6 z0_vort - dPHat) -
            Complex.exp (-z0_vort) * (Ppi6 z0_vort - PHat)‖ +
            ‖(dPHat - (PHat - 1)) * (Complex.exp (-z0_vort) - wHat_vort)‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    linarith
  have hAgHat_ub : ‖A_vort * gHat‖ ≤ (1 / 1250 : ℝ) := by
    have heq : A_vort * gHat = cRat (-110744897601557216197799 / 422212465065984000000000000) (422041915642330131049197 / 562949953421312000000000000) := by
      dsimp only [gHat]; rw [hPHat_eq]; unfold A_vort wHat_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
    rw [heq]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdgHat_ub : ‖1 - A_vort * dgHat‖ ≤ (2 / 125 : ℝ) := by
    have heq : 1 - A_vort * dgHat = cRat (-1180025634263554911881549 / 140737488355328000000000000) (111934141695977288412564707 / 8444249301319680000000000000) := by
      dsimp only [dgHat]; rw [hPHat_eq, hdPHat_eq]; unfold A_vort wHat_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
    rw [heq]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdgHat_lb : (161 / 5 : ℝ) ≤ ‖dgHat‖ := by
    have heq : dgHat = cRat (-10025289014115885125791759 / 4123168604160000000000000) (-529684355207439359638107869 / 16492674416640000000000000) := by
      dsimp only [dgHat]; rw [hPHat_eq, hdPHat_eq]; unfold wHat_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
    rw [heq]; exact le_norm_cRat (by norm_num)
  let T : ℂ → ℂ := fun z => z - A_vort * gPi6 z
  have hT_deriv : ∀ z : ℂ, HasDerivAt T (1 - A_vort * dgPi6 z) z := fun z =>
    (hasDerivAt_id z).sub ((hasDerivAt_gPi6 z).const_mul A_vort)
  have hdg_lip : ∀ z ∈ Metric.closedBall z0_vort (1 / 512 : ℝ),
      ‖dgPi6 z - dgPi6 z0_vort‖ ≤ (100 : ℝ) * (1 / 512 : ℝ) := by
    intro z hz
    have hmv := complex_mvt_closedBall hasDerivAt_dgPi6
      (fun w hw => d2gPi6_bound_vort w hw)
      (Metric.mem_closedBall_self (by norm_num)) hz
    have hz_dist : ‖z - z0_vort‖ ≤ (1 / 512 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hmul : (100 : ℝ) * ‖z - z0_vort‖ ≤ (100 : ℝ) * (1 / 512 : ℝ) := by nlinarith
    linarith
  have hT'_ub : ∀ z ∈ Metric.closedBall z0_vort (1 / 512 : ℝ),
      ‖1 - A_vort * dgPi6 z‖ ≤ (1 / 4 : ℝ) := by
    intro z hz
    have hsplit : 1 - A_vort * dgPi6 z =
        (1 - A_vort * dgHat) - A_vort * (dgPi6 z0_vort - dgHat) - A_vort * (dgPi6 z - dgPi6 z0_vort) := by ring
    rw [hsplit]
    have h1 : ‖A_vort * (dgPi6 z0_vort - dgHat)‖ ≤ (4 / 125 : ℝ) * (44921523704320973288991003 / 17179869184000000000000000000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hA_ub hdg_err (norm_nonneg _) (by norm_num)
    have h2 : ‖A_vort * (dgPi6 z - dgPi6 z0_vort)‖ ≤ (4 / 125 : ℝ) * ((100 : ℝ) * (1 / 512 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdg_lip z hz) (norm_nonneg _) (by norm_num)
    have htri : ‖(1 - A_vort * dgHat) - A_vort * (dgPi6 z0_vort - dgHat) - A_vort * (dgPi6 z - dgPi6 z0_vort)‖ ≤
        ‖1 - A_vort * dgHat‖ + ‖A_vort * (dgPi6 z0_vort - dgHat)‖ + ‖A_vort * (dgPi6 z - dgPi6 z0_vort)‖ := by
      calc _ ≤ ‖(1 - A_vort * dgHat) - A_vort * (dgPi6 z0_vort - dgHat)‖ + ‖A_vort * (dgPi6 z - dgPi6 z0_vort)‖ := norm_sub_le _ _
        _ ≤ (‖1 - A_vort * dgHat‖ + ‖A_vort * (dgPi6 z0_vort - dgHat)‖) + ‖A_vort * (dgPi6 z - dgPi6 z0_vort)‖ := by gcongr; exact norm_sub_le _ _
    linarith
  have hT_lip : ∀ x ∈ Metric.closedBall z0_vort (1 / 512 : ℝ),
      ∀ y ∈ Metric.closedBall z0_vort (1 / 512 : ℝ), ‖T y - T x‖ ≤ (1 / 4 : ℝ) * ‖y - x‖ := by
    intro x hx y hy
    exact complex_mvt_closedBall hT_deriv hT'_ub hx hy
  have hT0 : ‖T z0_vort - z0_vort‖ ≤ (1 - (1 / 4 : ℝ)) * (1 / 512 : ℝ) := by
    have hsub : T z0_vort - z0_vort = -(A_vort * gHat + A_vort * (gPi6 z0_vort - gHat)) := by
      dsimp only [T]; ring
    rw [hsub, norm_neg]
    have h1 : ‖A_vort * (gPi6 z0_vort - gHat)‖ ≤ (4 / 125 : ℝ) * (9013927053373147791145477 / 10307921510400000000000000000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hA_ub hg_err (norm_nonneg _) (by norm_num)
    have htri := norm_add_le (A_vort * gHat) (A_vort * (gPi6 z0_vort - gHat))
    linarith
  obtain ⟨z_star, ⟨hz_mem, hTz⟩, huniq⟩ :=
    banach_closedBall (T := T) (z0 := z0_vort) (r := (1 / 512 : ℝ)) (K := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hT_lip hT0
  have hgz : gPi6 z_star = 0 := by
    have hAz : A_vort * gPi6 z_star = 0 := by dsimp only [T] at hTz; linear_combination -hTz
    exact (mul_eq_zero.mp hAz).resolve_left hA_ne
  have hdist_z : ‖z_star - z0_vort‖ ≤ (1 / 512 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz_mem
  have hre_bd := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_vort)).trans hdist_z)
  have him_bd := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0_vort)).trans hdist_z)
  have hz0re : (z0_vort).re = -(1 / 512 : ℝ) := by simp [z0_vort, cRat]; norm_num
  have hz0im : (z0_vort).im = Real.pi + 73 / 512 := by simp [z0_vort, cRat]
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_bd him_bd
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hre_lo : -(52 / 1000 : ℝ) < z_star.re := by linarith
  have hre_hi : z_star.re < (48 / 1000 : ℝ) := by linarith
  have him_lo : (3233 / 1000 : ℝ) < z_star.im := by linarith
  have him_hi : z_star.im < (3333 / 1000 : ℝ) := by linarith
  obtain ⟨h1w_lb, h1w_ub, -⟩ := ball_exp_bounds_vort z_star hz_mem
  have h1w_ne : (1 : ℂ) + Complex.exp (-z_star) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1w_lb; linarith
  have h22 := intersection_equiv_and_transversality (K := ℂ) (P := Ppi6 z_star)
    (dP := dPpi6 z_star) (w := Complex.exp (-z_star)) h1w_ne
  have hfz : Ppi6 z_star = f1C z_star := h22.1.mpr hgz
  have hdg_eq : dgPi6 z_star = (1 + Complex.exp (-z_star)) * (dPpi6 z_star - df1C z_star) := h22.2.2.1 hgz
  have hdg_lb : (32 : ℝ) < ‖dgPi6 z_star‖ := by
    have htri : ‖dgHat‖ ≤ ‖dgPi6 z_star‖ + ‖dgPi6 z_star - dgPi6 z0_vort‖ + ‖dgPi6 z0_vort - dgHat‖ := by
      have hdecomp : dgHat = dgPi6 z_star - (dgPi6 z_star - dgPi6 z0_vort) - (dgPi6 z0_vort - dgHat) := by ring
      calc ‖dgHat‖ = ‖dgPi6 z_star - (dgPi6 z_star - dgPi6 z0_vort) - (dgPi6 z0_vort - dgHat)‖ := by rw [← hdecomp]
        _ ≤ ‖dgPi6 z_star - (dgPi6 z_star - dgPi6 z0_vort)‖ + ‖dgPi6 z0_vort - dgHat‖ := norm_sub_le _ _
        _ ≤ (‖dgPi6 z_star‖ + ‖dgPi6 z_star - dgPi6 z0_vort‖) + ‖dgPi6 z0_vort - dgHat‖ := by gcongr; exact norm_sub_le _ _
    have hlip_z := hdg_lip z_star hz_mem
    linarith
  have hgap_lb : (196 : ℝ) < ‖dPpi6 z_star - df1C z_star‖ := by
    have hmul : ‖dgPi6 z_star‖ = ‖(1 : ℂ) + Complex.exp (-z_star)‖ * ‖dPpi6 z_star - df1C z_star‖ := by
      rw [hdg_eq, norm_mul]
    have hle : ‖dgPi6 z_star‖ ≤ (163 / 1000 : ℝ) * ‖dPpi6 z_star - df1C z_star‖ := by
      rw [hmul]; exact mul_le_mul_of_nonneg_right h1w_ub (norm_nonneg _)
    nlinarith
  refine ⟨z_star, ⟨hz_mem, hfz, hre_lo, hre_hi, him_lo, him_hi, hgz, hdg_eq, hdg_lb, hgap_lb⟩, ?_⟩
  rintro y ⟨hy_mem, -, -, -, -, -, hgy, -, -, -⟩
  have hTy : T y = y := by dsimp only [T]; rw [hgy, mul_zero, sub_zero]
  exact huniq y ⟨hy_mem, hTy⟩

end VortPi6Cert

end SigmoidVortexPi6IntervalCert

#print axioms SigmoidVortexPi6IntervalCert.T_VORT_PI6_interval_verified
