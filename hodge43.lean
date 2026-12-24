/-
  hodge43.lean (SigmoidF52IntervalCert)

  Self-contained Lean 4 + Mathlib4 interval-verified certificate upgrading ALL FOUR
  `f_{5,2}(z) = f₁(z)` transversal certificates in `ledger2.py` (`T_F52_R1`, `T_F52_R2`,
  `T_F52_C1`, `T_F52_C2`) from `"numerical"` to `"interval_verified"`, importing
  `hodge22.lean` and `hodge32.lean`:

  Here `f_{5,2}(z) := (105 / 8) z² (1 - z)² (15 - 50 z + 39 z²)` is the exact `D = 5`
  gravitational Swampland smearing polynomial (Theorem 2 of
  `graviton_and_string_frontier.pdf`), and `f₁(z) = 1 + 4 / (1 + e⁻ᶻ)` is the logistic
  sigmoid of `hodge22.lean` / `hodge32.lean`.

    1. Real Root `T_F52_R1_interval_verified`: unique real root `x₁* ∈ (-1/8, -1/16)`
       via IVT + shifted-polynomial strict monotonicity (`df₅₂ < -39`), with certified
       Darboux gap `39 < |df₅₂(x₁*) - df₁(x₁*)|` and `78 < |dg₅₂(x₁*)|`.
    2. Real Root `T_F52_R2_interval_verified`: unique real root `x₂* ∈ (9/8, 19/16)`
       via IVT + shifted-polynomial strict monotonicity (`df₅₂ > 47`), with certified
       Darboux gap `46 < df₅₂(x₂*) - df₁(x₂*)` and `46 < dg₅₂(x₂*)`.
    3. Self-Contained Complex MVT + Banach Contraction Engine (`complex_mvt_closedBall`,
       `banach_closedBall`) & Universal Degree-6 Complex Taylor Shift Identities
       (`f52C_taylor_shift`, `df52C_taylor_shift`, `d2f52C_taylor_shift`).
    4. Complex Root `T_F52_C1_interval_verified`: unique complex root
       `z₁* ∈ closedBall (29/128 + 7/64 i) (1/128) ⊂ (3/16, 1/4) × (3/32, 5/32)` via
       4-term `Complex.exp_bound` + simplified Newton contraction (`K = 1/3`), with
       certified complex Darboux gaps `28 < ‖dg₅₂(z₁*)‖` and `15 < ‖df₅₂(z₁*) - df₁(z₁*)‖`.
    5. Complex Root `T_F52_C2_interval_verified`: unique complex root
       `z₂* ∈ closedBall (113/128 + 31/128 i) (1/128) ⊂ (27/32, 29/32) × (7/32, 9/32)`
       via 7-term `Complex.exp_bound` + simplified Newton contraction (`K = 1/3`), with
       certified complex Darboux gaps `54 < ‖dg₅₂(z₂*)‖` and `35 < ‖df₅₂(z₂*) - df₁(z₂*)‖`.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib
import hodge22
import hodge32

open scoped BigOperators
open Filter Topology
open ConformalSigmoidAndTransversality
open SigmoidFixedPointIntervalCert

namespace SigmoidF52IntervalCert

/-! ============================================================================
    SECTION 1 — REAL `f_{5,2}` DEFINITIONS & CERTIFICATES `T_F52_R1`, `T_F52_R2`
    ============================================================================ -/

section RealF52Certificates

/-- The `D = 5` gravitational Swampland polynomial `f_{5,2}(x) = (105/8) x² (1 - x)² (15 - 50x + 39x²)`. -/
noncomputable def f52Real (x : ℝ) : ℝ :=
  (105 / 8 : ℝ) * x ^ 2 * (1 - x) ^ 2 * (15 - 50 * x + 39 * x ^ 2)

/-- Exact first derivative `f_{5,2}'(x)`. -/
noncomputable def df52Real (x : ℝ) : ℝ :=
  (12285 / 4 : ℝ) * x ^ 5 - 8400 * x ^ 4 + 8085 * x ^ 3 - 3150 * x ^ 2 + (1575 / 4 : ℝ) * x

/-- Real entire intersection function `g_{5,2}(x) = (f_{5,2}(x) - 1) e⁻ˣ + (f_{5,2}(x) - 5)`. -/
noncomputable def g52Real (x : ℝ) : ℝ :=
  interEntire (f52Real x) (Real.exp (-x))

/-- Exact analytic derivative `g_{5,2}'(x) = (1 + e⁻ˣ) f_{5,2}'(x) - (f_{5,2}(x) - 1) e⁻ˣ`. -/
noncomputable def dg52Real (x : ℝ) : ℝ :=
  (1 + Real.exp (-x)) * df52Real x - (f52Real x - 1) * Real.exp (-x)

private lemma f52Real_eq_poly (x : ℝ) :
    f52Real x = (4095 / 8 : ℝ) * x ^ 6 - 1680 * x ^ 5 + (8085 / 4 : ℝ) * x ^ 4 -
      1050 * x ^ 3 + (1575 / 8 : ℝ) * x ^ 2 := by
  unfold f52Real; ring

theorem hasDerivAt_f52Real (x : ℝ) : HasDerivAt f52Real (df52Real x) x := by
  have hfn : f52Real = fun t : ℝ =>
      (4095 / 8 : ℝ) * t ^ 6 - 1680 * t ^ 5 + (8085 / 4 : ℝ) * t ^ 4 -
        1050 * t ^ 3 + (1575 / 8 : ℝ) * t ^ 2 := funext f52Real_eq_poly
  rw [hfn]
  have h6 := (hasDerivAt_pow 6 x).const_mul (4095 / 8 : ℝ)
  have h5 := (hasDerivAt_pow 5 x).const_mul (1680 : ℝ)
  have h4 := (hasDerivAt_pow 4 x).const_mul (8085 / 4 : ℝ)
  have h3 := (hasDerivAt_pow 3 x).const_mul (1050 : ℝ)
  have h2 := (hasDerivAt_pow 2 x).const_mul (1575 / 8 : ℝ)
  refine ((((h6.sub h5).add h4).sub h3).add h2).congr_deriv ?_
  unfold df52Real; ring

theorem hasDerivAt_g52Real (x : ℝ) : HasDerivAt g52Real (dg52Real x) x := by
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id' x).neg
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
    (Real.hasDerivAt_exp (-x)).comp x hneg
  have hmul := ((hasDerivAt_f52Real x).sub_const 1).mul hexp
  have hadd := hmul.add ((hasDerivAt_f52Real x).sub_const 5)
  refine hadd.congr_deriv ?_
  unfold dg52Real; ring

private lemma df1Real_bounds (x : ℝ) : 0 < df1Real x ∧ df1Real x ≤ 1 := by
  unfold df1Real
  have hw : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden : 0 < (1 + Real.exp (-x)) ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hden]
  nlinarith [sq_nonneg (1 - Real.exp (-x))]

private lemma df52Real_lt_neg39_on_R1 {x : ℝ} (_hx1 : -(1 / 8 : ℝ) ≤ x) (hx2 : x ≤ -(1 / 16 : ℝ)) :
    df52Real x < -39 := by
  set t : ℝ := -(1 / 16 : ℝ) - x
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hx_eq : x = -(1 / 16 : ℝ) - t := by dsimp only [t]; ring
  have hpoly : -df52Real x =
      (12285 / 4 : ℝ) * t ^ 5 + (599025 / 64 : ℝ) * t ^ 4 + (5276145 / 512 : ℝ) * t ^ 3 +
      (39897585 / 8192 : ℝ) * t ^ 2 + (233487345 / 262144 : ℝ) * t + 163657725 / 4194304 := by
    rw [hx_eq]; unfold df52Real; ring
  have ht_pos : (0 : ℝ) ≤ (12285 / 4 : ℝ) * t ^ 5 + (599025 / 64 : ℝ) * t ^ 4 +
      (5276145 / 512 : ℝ) * t ^ 3 + (39897585 / 8192 : ℝ) * t ^ 2 +
      (233487345 / 262144 : ℝ) * t := by positivity
  have hc : (39 : ℝ) < 163657725 / 4194304 := by norm_num
  linarith

private lemma df52Real_gt_47_on_R2 {x : ℝ} (hx1 : (9 / 8 : ℝ) ≤ x) (_hx2 : x ≤ (19 / 16 : ℝ)) :
    47 < df52Real x := by
  set t : ℝ := x - (9 / 8 : ℝ)
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hx_eq : x = (9 / 8 : ℝ) + t := by dsimp only [t]; ring
  have hpoly : df52Real x =
      (12285 / 4 : ℝ) * t ^ 5 + (284025 / 32 : ℝ) * t ^ 4 + (1171905 / 128 : ℝ) * t ^ 3 +
      (4176585 / 1024 : ℝ) * t ^ 2 + (12469905 / 16384 : ℝ) * t + 6188805 / 131072 := by
    rw [hx_eq]; unfold df52Real; ring
  have ht_pos : (0 : ℝ) ≤ (12285 / 4 : ℝ) * t ^ 5 + (284025 / 32 : ℝ) * t ^ 4 +
      (1171905 / 128 : ℝ) * t ^ 3 + (4176585 / 1024 : ℝ) * t ^ 2 +
      (12469905 / 16384 : ℝ) * t := by positivity
  have hc : (47 : ℝ) < 6188805 / 131072 := by norm_num
  linarith

/-- **Theorem 1 (`T_F52_R1` Interval-Verified Real Transversal Certificate):**
    There exists a unique real root `x₁* ∈ [-1/8, -1/16]` of `f_{5,2}(x) = f₁(x)`
    (strictly inside `(-1/8, -1/16)`), satisfying `g_{5,2}(x₁*) = 0`, the exact Darboux
    identity `dg₅₂(x₁*) = (1 + e^(-x₁*))(df₅₂(x₁*) - df₁(x₁*))`, and certified Darboux
    transversality gaps `39 < |df₅₂(x₁*) - df₁(x₁*)|` and `78 < |dg₅₂(x₁*)|`. -/
theorem T_F52_R1_interval_verified :
    ∃! x : ℝ, x ∈ Set.Icc (-(1 / 8 : ℝ)) (-(1 / 16 : ℝ)) ∧ f52Real x = f1Real x ∧
      -(1 / 8 : ℝ) < x ∧ x < -(1 / 16 : ℝ) ∧
      g52Real x = 0 ∧
      dg52Real x = (1 + Real.exp (-x)) * (df52Real x - df1Real x) ∧
      (39 : ℝ) < |df52Real x - df1Real x| ∧
      (78 : ℝ) < |dg52Real x| := by
  have ha_pos : 0 < g52Real (-(1 / 8 : ℝ)) := by
    unfold g52Real interEntire f52Real
    have hw : 0 < Real.exp (-(-(1 / 8 : ℝ))) := Real.exp_pos _
    have hf : (5 : ℝ) < (105 / 8 : ℝ) * (-(1 / 8 : ℝ)) ^ 2 * (1 - -(1 / 8 : ℝ)) ^ 2 *
        (15 - 50 * -(1 / 8 : ℝ) + 39 * (-(1 / 8 : ℝ)) ^ 2) := by norm_num
    nlinarith
  have hb_neg : g52Real (-(1 / 16 : ℝ)) < 0 := by
    unfold g52Real interEntire f52Real
    have hw_lt3 : Real.exp (-(-(1 / 16 : ℝ))) < 3 := by
      have h1 : Real.exp (-(-(1 / 16 : ℝ))) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      linarith [Real.exp_one_lt_d9]
    have hw_pos : 0 < Real.exp (-(-(1 / 16 : ℝ))) := Real.exp_pos _
    have hf_hi : (105 / 8 : ℝ) * (-(1 / 16 : ℝ)) ^ 2 * (1 - -(1 / 16 : ℝ)) ^ 2 *
        (15 - 50 * -(1 / 16 : ℝ) + 39 * (-(1 / 16 : ℝ)) ^ 2) < 11 / 10 := by norm_num
    have hf_lo : (1 : ℝ) < (105 / 8 : ℝ) * (-(1 / 16 : ℝ)) ^ 2 * (1 - -(1 / 16 : ℝ)) ^ 2 *
        (15 - 50 * -(1 / 16 : ℝ) + 39 * (-(1 / 16 : ℝ)) ^ 2) := by norm_num
    nlinarith
  have hg_cont : Continuous g52Real :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_g52Real x).continuousAt
  have hivt := intermediate_value_Icc' (by norm_num : -(1 / 8 : ℝ) ≤ -(1 / 16 : ℝ))
    hg_cont.continuousOn
  obtain ⟨x0, hx0_icc, hgx0⟩ := hivt ⟨hb_neg.le, ha_pos.le⟩
  have hxa : -(1 / 8 : ℝ) < x0 := lt_of_le_of_ne hx0_icc.1 fun h => by rw [← h] at hgx0; linarith
  have hxb : x0 < -(1 / 16 : ℝ) := lt_of_le_of_ne hx0_icc.2 fun h => by rw [h] at hgx0; linarith
  have hw0_ne : 1 + Real.exp (-x0) ≠ 0 := ne_of_gt (by positivity)
  have h22 := intersection_equiv_and_transversality (K := ℝ) (P := f52Real x0)
    (dP := df52Real x0) (w := Real.exp (-x0)) hw0_ne
  have hfx0 : f52Real x0 = f1Real x0 := h22.1.mpr hgx0
  have hdg_eq : dg52Real x0 = (1 + Real.exp (-x0)) * (df52Real x0 - df1Real x0) := h22.2.2.1 hgx0
  have hdiff_neg : df52Real x0 - df1Real x0 < -39 := by
    have h1 := df52Real_lt_neg39_on_R1 hx0_icc.1 hx0_icc.2
    have h2 := (df1Real_bounds x0).1
    linarith
  have hgap : (39 : ℝ) < |df52Real x0 - df1Real x0| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hdg_gap : (78 : ℝ) < |dg52Real x0| := by
    rw [hdg_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 + Real.exp (-x0))]
    have hw_gt1 : (1 : ℝ) < Real.exp (-x0) := Real.one_lt_exp_iff.mpr (by linarith)
    nlinarith
  have hanti : StrictAntiOn (fun x : ℝ => f52Real x - f1Real x) (Set.Icc (-(1 / 8 : ℝ)) (-(1 / 16 : ℝ))) := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => f52Real t - f1Real t) (df52Real x - df1Real x) x :=
      fun x => (hasDerivAt_f52Real x).sub (hasDerivAt_f1Real x)
    have hcont : Continuous (fun t : ℝ => f52Real t - f1Real t) :=
      continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x).deriv]
    have h1 := df52Real_lt_neg39_on_R1 hx.1.le hx.2.le
    have h2 := (df1Real_bounds x).1
    linarith
  refine ⟨x0, ⟨hx0_icc, hfx0, hxa, hxb, hgx0, hdg_eq, hgap, hdg_gap⟩, ?_⟩
  rintro y ⟨hy_icc, hfy, -, -, -, -, -, -⟩
  exact hanti.injOn hy_icc hx0_icc (by linarith)

/-- **Theorem 2 (`T_F52_R2` Interval-Verified Real Transversal Certificate):**
    There exists a unique real root `x₂* ∈ [9/8, 19/16]` of `f_{5,2}(x) = f₁(x)`
    (strictly inside `(9/8, 19/16)`), satisfying `g_{5,2}(x₂*) = 0`, the exact Darboux
    identity `dg₅₂(x₂*) = (1 + e^(-x₂*))(df₅₂(x₂*) - df₁(x₂*))`, and certified Darboux
    transversality gaps `46 < df₅₂(x₂*) - df₁(x₂*)` and `46 < dg₅₂(x₂*)`. -/
theorem T_F52_R2_interval_verified :
    ∃! x : ℝ, x ∈ Set.Icc (9 / 8 : ℝ) (19 / 16 : ℝ) ∧ f52Real x = f1Real x ∧
      (9 / 8 : ℝ) < x ∧ x < (19 / 16 : ℝ) ∧
      g52Real x = 0 ∧
      dg52Real x = (1 + Real.exp (-x)) * (df52Real x - df1Real x) ∧
      (46 : ℝ) < df52Real x - df1Real x ∧
      (46 : ℝ) < dg52Real x := by
  have ha_neg : g52Real (9 / 8 : ℝ) < 0 := by
    unfold g52Real interEntire f52Real
    have hw_lt1 : Real.exp (-(9 / 8 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hf_hi : (105 / 8 : ℝ) * (9 / 8 : ℝ) ^ 2 * (1 - 9 / 8 : ℝ) ^ 2 *
        (15 - 50 * (9 / 8 : ℝ) + 39 * (9 / 8 : ℝ) ^ 2) < 11 / 5 := by norm_num
    have hf_lo : (1 : ℝ) < (105 / 8 : ℝ) * (9 / 8 : ℝ) ^ 2 * (1 - 9 / 8 : ℝ) ^ 2 *
        (15 - 50 * (9 / 8 : ℝ) + 39 * (9 / 8 : ℝ) ^ 2) := by norm_num
    nlinarith
  have hb_pos : 0 < g52Real (19 / 16 : ℝ) := by
    unfold g52Real interEntire f52Real
    have hw : 0 < Real.exp (-(19 / 16 : ℝ)) := Real.exp_pos _
    have hf : (5 : ℝ) < (105 / 8 : ℝ) * (19 / 16 : ℝ) ^ 2 * (1 - 19 / 16 : ℝ) ^ 2 *
        (15 - 50 * (19 / 16 : ℝ) + 39 * (19 / 16 : ℝ) ^ 2) := by norm_num
    nlinarith
  have hg_cont : Continuous g52Real :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_g52Real x).continuousAt
  have hivt := intermediate_value_Icc (by norm_num : (9 / 8 : ℝ) ≤ 19 / 16) hg_cont.continuousOn
  obtain ⟨x0, hx0_icc, hgx0⟩ := hivt ⟨ha_neg.le, hb_pos.le⟩
  have hxa : (9 / 8 : ℝ) < x0 := lt_of_le_of_ne hx0_icc.1 fun h => by rw [← h] at hgx0; linarith
  have hxb : x0 < (19 / 16 : ℝ) := lt_of_le_of_ne hx0_icc.2 fun h => by rw [h] at hgx0; linarith
  have hw0_ne : 1 + Real.exp (-x0) ≠ 0 := ne_of_gt (by positivity)
  have h22 := intersection_equiv_and_transversality (K := ℝ) (P := f52Real x0)
    (dP := df52Real x0) (w := Real.exp (-x0)) hw0_ne
  have hfx0 : f52Real x0 = f1Real x0 := h22.1.mpr hgx0
  have hdg_eq : dg52Real x0 = (1 + Real.exp (-x0)) * (df52Real x0 - df1Real x0) := h22.2.2.1 hgx0
  have hgap : (46 : ℝ) < df52Real x0 - df1Real x0 := by
    have h1 := df52Real_gt_47_on_R2 hx0_icc.1 hx0_icc.2
    have h2 := (df1Real_bounds x0).2
    linarith
  have hdg_gap : (46 : ℝ) < dg52Real x0 := by
    rw [hdg_eq]
    have hw_pos : 0 < Real.exp (-x0) := Real.exp_pos (-x0)
    nlinarith
  have hmono : StrictMonoOn (fun x : ℝ => f52Real x - f1Real x) (Set.Icc (9 / 8 : ℝ) (19 / 16 : ℝ)) := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => f52Real t - f1Real t) (df52Real x - df1Real x) x :=
      fun x => (hasDerivAt_f52Real x).sub (hasDerivAt_f1Real x)
    have hcont : Continuous (fun t : ℝ => f52Real t - f1Real t) :=
      continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x).deriv]
    have h1 := df52Real_gt_47_on_R2 hx.1.le hx.2.le
    have h2 := (df1Real_bounds x).2
    linarith
  refine ⟨x0, ⟨hx0_icc, hfx0, hxa, hxb, hgx0, hdg_eq, hgap, hdg_gap⟩, ?_⟩
  rintro y ⟨hy_icc, hfy, -, -, -, -, -, -⟩
  exact hmono.injOn hy_icc hx0_icc (by linarith)

end RealF52Certificates

/-! ============================================================================
    SECTION 2 — COMPLEX `f_{5,2}` DEFINITIONS, TAYLOR SHIFTS, COMPLEX MVT, AND
                SELF-CONTAINED BANACH CONTRACTION ENGINE ON CLOSED BALLS IN `ℂ`
    ============================================================================ -/

section ComplexEngine

private noncomputable def cRat (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

/-- Complex logistic sigmoid `f₁(z) = 1 + 4 / (1 + e⁻ᶻ)` via `hodge22.lean`. -/
noncomputable def f1C (z : ℂ) : ℂ := sigW (Complex.exp (-z))

/-- Complex sigmoid derivative `f₁'(z) = 4 e⁻ᶻ / (1 + e⁻ᶻ)²`. -/
noncomputable def df1C (z : ℂ) : ℂ :=
  4 * Complex.exp (-z) / (1 + Complex.exp (-z)) ^ 2

/-- Complex `D = 5` Swampland polynomial `f_{5,2}(z)` and its derivatives up to order 6. -/
noncomputable def f52C (z : ℂ) : ℂ :=
  (105 / 8 : ℂ) * z ^ 2 * (1 - z) ^ 2 * (15 - 50 * z + 39 * z ^ 2)

noncomputable def df52C (z : ℂ) : ℂ :=
  (12285 / 4 : ℂ) * z ^ 5 - 8400 * z ^ 4 + 8085 * z ^ 3 - 3150 * z ^ 2 + (1575 / 4 : ℂ) * z

noncomputable def d2f52C (z : ℂ) : ℂ :=
  (61425 / 4 : ℂ) * z ^ 4 - 33600 * z ^ 3 + 24255 * z ^ 2 - 6300 * z + (1575 / 4 : ℂ)

noncomputable def d3f52C (z : ℂ) : ℂ :=
  61425 * z ^ 3 - 100800 * z ^ 2 + 48510 * z - 6300

noncomputable def d4f52C (z : ℂ) : ℂ :=
  184275 * z ^ 2 - 201600 * z + 48510

noncomputable def d5f52C (z : ℂ) : ℂ :=
  368550 * z - 201600

noncomputable def d6f52C (_ : ℂ) : ℂ := 368550

/-- Complex entire intersection function `g_{5,2}(z) = (f_{5,2}(z) - 1) e⁻ᶻ + (f_{5,2}(z) - 5)`. -/
noncomputable def g52C (z : ℂ) : ℂ :=
  interEntire (f52C z) (Complex.exp (-z))

/-- Exact complex first derivative `g_{5,2}'(z)`. -/
noncomputable def dg52C (z : ℂ) : ℂ :=
  (1 + Complex.exp (-z)) * df52C z - (f52C z - 1) * Complex.exp (-z)

/-- Exact complex second derivative `g_{5,2}''(z)`. -/
noncomputable def d2g52C (z : ℂ) : ℂ :=
  (1 + Complex.exp (-z)) * d2f52C z - 2 * Complex.exp (-z) * df52C z +
    (f52C z - 1) * Complex.exp (-z)

private lemma f52C_eq_poly (z : ℂ) :
    f52C z = (4095 / 8 : ℂ) * z ^ 6 - 1680 * z ^ 5 + (8085 / 4 : ℂ) * z ^ 4 -
      1050 * z ^ 3 + (1575 / 8 : ℂ) * z ^ 2 := by
  unfold f52C; ring

private lemma f52C_taylor_shift (z0 h : ℂ) :
    f52C (z0 + h) - 1 = (f52C z0 - 1) + (df52C z0 / 1) * h + (d2f52C z0 / 2) * h ^ 2 +
      (d3f52C z0 / 6) * h ^ 3 + (d4f52C z0 / 24) * h ^ 4 + (d5f52C z0 / 120) * h ^ 5 +
      (d6f52C z0 / 720) * h ^ 6 := by
  unfold f52C df52C d2f52C d3f52C d4f52C d5f52C d6f52C; ring

private lemma df52C_taylor_shift (z0 h : ℂ) :
    df52C (z0 + h) = df52C z0 + (d2f52C z0 / 1) * h + (d3f52C z0 / 2) * h ^ 2 +
      (d4f52C z0 / 6) * h ^ 3 + (d5f52C z0 / 24) * h ^ 4 + (d6f52C z0 / 120) * h ^ 5 := by
  unfold df52C d2f52C d3f52C d4f52C d5f52C d6f52C; ring

private lemma d2f52C_taylor_shift (z0 h : ℂ) :
    d2f52C (z0 + h) = d2f52C z0 + (d3f52C z0 / 1) * h + (d4f52C z0 / 2) * h ^ 2 +
      (d5f52C z0 / 6) * h ^ 3 + (d6f52C z0 / 24) * h ^ 4 := by
  unfold d2f52C d3f52C d4f52C d5f52C d6f52C; ring

private lemma hasDerivAt_f52C (z : ℂ) : HasDerivAt f52C (df52C z) z := by
  have hfn : f52C = fun t : ℂ =>
      (4095 / 8 : ℂ) * t ^ 6 - 1680 * t ^ 5 + (8085 / 4 : ℂ) * t ^ 4 -
        1050 * t ^ 3 + (1575 / 8 : ℂ) * t ^ 2 := funext f52C_eq_poly
  rw [hfn]
  have h6 := (hasDerivAt_pow 6 z).const_mul (4095 / 8 : ℂ)
  have h5 := (hasDerivAt_pow 5 z).const_mul (1680 : ℂ)
  have h4 := (hasDerivAt_pow 4 z).const_mul (8085 / 4 : ℂ)
  have h3 := (hasDerivAt_pow 3 z).const_mul (1050 : ℂ)
  have h2 := (hasDerivAt_pow 2 z).const_mul (1575 / 8 : ℂ)
  refine ((((h6.sub h5).add h4).sub h3).add h2).congr_deriv ?_
  unfold df52C; ring

private lemma hasDerivAt_df52C (z : ℂ) : HasDerivAt df52C (d2f52C z) z := by
  have h5 := (hasDerivAt_pow 5 z).const_mul (12285 / 4 : ℂ)
  have h4 := (hasDerivAt_pow 4 z).const_mul (8400 : ℂ)
  have h3 := (hasDerivAt_pow 3 z).const_mul (8085 : ℂ)
  have h2 := (hasDerivAt_pow 2 z).const_mul (3150 : ℂ)
  have h1 := (hasDerivAt_id z).const_mul (1575 / 4 : ℂ)
  refine ((((h5.sub h4).add h3).sub h2).add h1).congr_deriv ?_
  unfold d2f52C; ring

private lemma hasDerivAt_g52C (z : ℂ) : HasDerivAt g52C (dg52C z) z := by
  have hneg : HasDerivAt (fun t : ℂ => -t) (-1) z := (hasDerivAt_id' z).neg
  have hexp : HasDerivAt (fun t : ℂ => Complex.exp (-t)) (Complex.exp (-z) * -1) z :=
    (Complex.hasDerivAt_exp (-z)).comp z hneg
  have hmul := ((hasDerivAt_f52C z).sub_const 1).mul hexp
  have hadd := hmul.add ((hasDerivAt_f52C z).sub_const 5)
  refine hadd.congr_deriv ?_
  unfold dg52C; ring

private lemma hasDerivAt_dg52C (z : ℂ) : HasDerivAt dg52C (d2g52C z) z := by
  have hneg : HasDerivAt (fun t : ℂ => -t) (-1) z := (hasDerivAt_id' z).neg
  have hexp : HasDerivAt (fun t : ℂ => Complex.exp (-t)) (Complex.exp (-z) * -1) z :=
    (Complex.hasDerivAt_exp (-z)).comp z hneg
  have h1 := (hexp.const_add 1).mul (hasDerivAt_df52C z)
  have h2 := ((hasDerivAt_f52C z).sub_const 1).mul hexp
  refine (h1.sub h2).congr_deriv ?_
  unfold d2g52C; ring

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

private lemma norm_poly4_le {c0 c1 c2 c3 c4 h : ℂ} {u0 u1 u2 u3 u4 r B : ℝ}
    (h0 : ‖c0‖ ≤ u0) (h1 : ‖c1‖ ≤ u1) (h2 : ‖c2‖ ≤ u2) (h3 : ‖c3‖ ≤ u3) (h4 : ‖c4‖ ≤ u4)
    (hh : ‖h‖ ≤ r) (_hr : 0 ≤ r)
    (hsum : u0 + u1 * r + u2 * r ^ 2 + u3 * r ^ 3 + u4 * r ^ 4 ≤ B) :
    ‖c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3 + c4 * h ^ 4‖ ≤ B := by
  have hp1 : ‖c1 * h‖ ≤ u1 * r := by
    rw [norm_mul]; exact mul_le_mul h1 hh (norm_nonneg _) ((norm_nonneg _).trans h1)
  have hp2 : ‖c2 * h ^ 2‖ ≤ u2 * r ^ 2 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul h2 (by gcongr) (by positivity) ((norm_nonneg _).trans h2)
  have hp3 : ‖c3 * h ^ 3‖ ≤ u3 * r ^ 3 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul h3 (by gcongr) (by positivity) ((norm_nonneg _).trans h3)
  have hp4 : ‖c4 * h ^ 4‖ ≤ u4 * r ^ 4 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul h4 (by gcongr) (by positivity) ((norm_nonneg _).trans h4)
  have htri : ‖c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3 + c4 * h ^ 4‖ ≤
      ‖c0‖ + ‖c1 * h‖ + ‖c2 * h ^ 2‖ + ‖c3 * h ^ 3‖ + ‖c4 * h ^ 4‖ := by
    calc _ ≤ ‖c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3‖ + ‖c4 * h ^ 4‖ := norm_add_le _ _
      _ ≤ (‖c0 + c1 * h + c2 * h ^ 2‖ + ‖c3 * h ^ 3‖) + ‖c4 * h ^ 4‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖c0 + c1 * h‖ + ‖c2 * h ^ 2‖) + ‖c3 * h ^ 3‖) + ‖c4 * h ^ 4‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (((‖c0‖ + ‖c1 * h‖) + ‖c2 * h ^ 2‖) + ‖c3 * h ^ 3‖) + ‖c4 * h ^ 4‖ := by gcongr; exact norm_add_le _ _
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

private lemma norm_poly6_le {c0 c1 c2 c3 c4 c5 c6 h : ℂ} {u0 u1 u2 u3 u4 u5 u6 r B : ℝ}
    (h0 : ‖c0‖ ≤ u0) (h1 : ‖c1‖ ≤ u1) (h2 : ‖c2‖ ≤ u2) (h3 : ‖c3‖ ≤ u3) (h4 : ‖c4‖ ≤ u4)
    (h5 : ‖c5‖ ≤ u5) (h6 : ‖c6‖ ≤ u6)
    (hh : ‖h‖ ≤ r) (hr : 0 ≤ r)
    (hsum : u0 + u1 * r + u2 * r ^ 2 + u3 * r ^ 3 + u4 * r ^ 4 + u5 * r ^ 5 + u6 * r ^ 6 ≤ B) :
    ‖c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3 + c4 * h ^ 4 + c5 * h ^ 5 + c6 * h ^ 6‖ ≤ B := by
  have h5b := norm_poly5_le h0 h1 h2 h3 h4 h5 hh hr le_rfl
  have hp6 : ‖c6 * h ^ 6‖ ≤ u6 * r ^ 6 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul h6 (by gcongr) (by positivity) ((norm_nonneg _).trans h6)
  have htri := norm_add_le (c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3 + c4 * h ^ 4 + c5 * h ^ 5) (c6 * h ^ 6)
  linarith

/-- **Self-Contained Complex Banach Contraction Theorem on `Metric.closedBall z0 r`:**
    Any `K`-Lipschitz map `T : ℂ → ℂ` (`0 ≤ K < 1`) on `closedBall z0 r` with
    `‖T z0 - z0‖ ≤ (1 - K) * r` has a unique fixed point inside `closedBall z0 r`. -/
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

end ComplexEngine

/-! ============================================================================
    SECTION 3 — COMPLEX CERTIFICATES `T_F52_C1` & `T_F52_C2`
    ============================================================================ -/

section T_F52_C1_Cert

private noncomputable def z0_T_F52_C1 : ℂ := cRat (29 / 128) (7 / 64)
private noncomputable def A_T_F52_C1 : ℂ := cRat (-1 / 256) (1 / 32)
private noncomputable def wHat_T_F52_C1 : ℂ := cRat (9972439 / 12582912) (-548513 / 6291456)

private lemma exp_approx_T_F52_C1 :
    ‖Complex.exp (-z0_T_F52_C1) - wHat_T_F52_C1‖ ≤ (5 / 7776 : ℝ) := by
  have hnz_le : ‖-z0_T_F52_C1‖ ≤ (1 / 3 : ℝ) := by
    rw [norm_neg]; unfold z0_T_F52_C1
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hnz1 : ‖-z0_T_F52_C1‖ ≤ 1 := hnz_le.trans (by norm_num)
  have hb := Complex.exp_bound hnz1 (show 0 < 4 by norm_num)
  have hp2 : (-z0_T_F52_C1) ^ 2 = cRat (645 / 16384) (203 / 4096) := by
    rw [pow_two]; unfold z0_T_F52_C1; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp3 : (-z0_T_F52_C1) ^ 3 = cRat (-7337 / 2097152) (-16289 / 1048576) := by
    rw [pow_succ, hp2]; unfold z0_T_F52_C1; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hsum : (∑ m ∈ Finset.range 4, (-z0_T_F52_C1) ^ m / (m.factorial : ℂ)) = wHat_T_F52_C1 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, hp2, hp3]
    unfold z0_T_F52_C1 wHat_T_F52_C1
    apply Complex.ext <;> simp [cRat, Nat.factorial] <;> norm_num
  rw [hsum] at hb
  have hpow_le : ‖-z0_T_F52_C1‖ ^ 4 ≤ (1 / 3 : ℝ) ^ 4 := by
    gcongr
  have hfac_nn : (0 : ℝ) ≤ (((4 : ℕ).succ : ℝ) / (((4 : ℕ).factorial : ℝ) * (4 : ℕ))) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hpow_le hfac_nn
  have hnum : (1 / 3 : ℝ) ^ 4 * (((4 : ℕ).succ : ℝ) / (((4 : ℕ).factorial : ℝ) * (4 : ℕ))) = (5 / 7776 : ℝ) := by
    norm_num [Nat.factorial]
  exact hb.trans (hmul.trans hnum.le)

private lemma z0_pows_T_F52_C1 :
    z0_T_F52_C1 ^ 2 = cRat (645 / 16384) (203 / 4096) ∧
    z0_T_F52_C1 ^ 3 = cRat (7337 / 2097152) (16289 / 1048576) ∧
    z0_T_F52_C1 ^ 4 = cRat (-243319 / 268435456) (130935 / 33554432) ∧
    z0_T_F52_C1 ^ 5 = cRat (-21720971 / 34359738368) (13485227 / 17179869184) ∧
    z0_T_F52_C1 ^ 6 = cRat (-1007494515 / 4398046511104) (119512393 / 1099511627776) := by
  have hp2 : z0_T_F52_C1 ^ 2 = cRat (645 / 16384) (203 / 4096) := by
    rw [pow_two]; unfold z0_T_F52_C1; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp3 : z0_T_F52_C1 ^ 3 = cRat (7337 / 2097152) (16289 / 1048576) := by
    rw [pow_succ, hp2]; unfold z0_T_F52_C1; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp4 : z0_T_F52_C1 ^ 4 = cRat (-243319 / 268435456) (130935 / 33554432) := by
    rw [pow_succ, hp3]; unfold z0_T_F52_C1; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp5 : z0_T_F52_C1 ^ 5 = cRat (-21720971 / 34359738368) (13485227 / 17179869184) := by
    rw [pow_succ, hp4]; unfold z0_T_F52_C1; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp6 : z0_T_F52_C1 ^ 6 = cRat (-1007494515 / 4398046511104) (119512393 / 1099511627776) := by
    rw [pow_succ, hp5]; unfold z0_T_F52_C1; apply Complex.ext <;> simp [cRat] <;> norm_num
  exact ⟨hp2, hp3, hp4, hp5, hp6⟩

private lemma f52_derivs_at_z0_T_F52_C1 :
    f52C z0_T_F52_C1 = cRat (112226716693875 / 35184372088832) (618369618615 / 8796093022208) ∧
    df52C z0_T_F52_C1 = cRat (-115568370015 / 137438953472) (-1224658763265 / 68719476736) ∧
    d2f52C z0_T_F52_C1 = cRat (-225702272775 / 1073741824) (6844479495 / 134217728) ∧
    d3f52C z0_T_F52_C1 = cRat (1965416985 / 2097152) (1325692305 / 1048576) ∧
    d4f52C z0_T_F52_C1 = cRat (165306015 / 16384) (-52908975 / 4096) ∧
    d5f52C z0_T_F52_C1 = cRat (-7558425 / 64) (1289925 / 32) ∧
    d6f52C z0_T_F52_C1 = cRat (368550) (0) := by
  obtain ⟨hp2, hp3, hp4, hp5, hp6⟩ := z0_pows_T_F52_C1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f52C_eq_poly, hp2, hp3, hp4, hp5, hp6]; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold df52C; rw [hp2, hp3, hp4, hp5]; unfold z0_T_F52_C1; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d2f52C; rw [hp2, hp3, hp4]; unfold z0_T_F52_C1; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d3f52C; rw [hp2, hp3]; unfold z0_T_F52_C1; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d4f52C; rw [hp2]; unfold z0_T_F52_C1; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d5f52C z0_T_F52_C1; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d6f52C; apply Complex.ext <;> simp [cRat]

private lemma d2g52C_bound_T_F52_C1 (w : ℂ) (hw : w ∈ Metric.closedBall z0_T_F52_C1 (1 / 128 : ℝ)) :
    ‖d2g52C w‖ ≤ (503 : ℝ) := by
  obtain ⟨hf0, hdf0, hd2f0, hd3f0, hd4f0, hd5f0, hd6f0⟩ := f52_derivs_at_z0_T_F52_C1
  set h : ℂ := w - z0_T_F52_C1
  have hw_eq : w = z0_T_F52_C1 + h := by dsimp only [h]; ring
  have hh : ‖h‖ ≤ (1 / 128 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, h] using hw
  have hre : 0 ≤ w.re := by
    have hre_sub : |w.re - (z0_T_F52_C1).re| ≤ ‖h‖ := by
      simpa [h, Complex.sub_re] using Complex.abs_re_le_norm h
    have hz0re : (z0_T_F52_C1).re = (29 / 128 : ℝ) := by simp [z0_T_F52_C1, cRat]
    have h1 := (abs_le.mp (hre_sub.trans hh)).1
    linarith
  have hexp_le : ‖Complex.exp (-w)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h1exp_le : ‖(1 : ℂ) + Complex.exp (-w)‖ ≤ 2 := by
    calc ‖(1 : ℂ) + Complex.exp (-w)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-w)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by simp [hexp_le]
      _ = 2 := by norm_num
  have hfm1_ub : ‖f52C w - 1‖ ≤ (3 : ℝ) := by
    rw [hw_eq, f52C_taylor_shift, hf0, hdf0, hd2f0, hd3f0, hd4f0, hd5f0, hd6f0]
    have hc0 : ‖cRat (112226716693875 / 35184372088832) (618369618615 / 8796093022208) - 1‖ ≤ (11 / 5 : ℝ) := by
      rw [show cRat (112226716693875 / 35184372088832) (618369618615 / 8796093022208) - (1 : ℂ) = cRat (77042344605043 / 35184372088832) (618369618615 / 8796093022208) by apply Complex.ext <;> simp [cRat]; norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc1 : ‖cRat (-115568370015 / 137438953472) (-1224658763265 / 68719476736) / 1‖ ≤ (179 / 10 : ℝ) := by
      rw [show cRat (-115568370015 / 137438953472) (-1224658763265 / 68719476736) / (1 : ℂ) = cRat (-115568370015 / 137438953472) (-1224658763265 / 68719476736) by apply Complex.ext <;> simp [cRat]]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc2 : ‖cRat (-225702272775 / 1073741824) (6844479495 / 134217728) / 2‖ ≤ (541 / 5 : ℝ) := by
      rw [show cRat (-225702272775 / 1073741824) (6844479495 / 134217728) / (2 : ℂ) = cRat (-225702272775 / 2147483648) (6844479495 / 268435456) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc3 : ‖cRat (1965416985 / 2097152) (1325692305 / 1048576) / 6‖ ≤ (2623 / 10 : ℝ) := by
      rw [show cRat (1965416985 / 2097152) (1325692305 / 1048576) / (6 : ℂ) = cRat (655138995 / 4194304) (441897435 / 2097152) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc4 : ‖cRat (165306015 / 16384) (-52908975 / 4096) / 24‖ ≤ (683 : ℝ) := by
      rw [show cRat (165306015 / 16384) (-52908975 / 4096) / (24 : ℂ) = cRat (55102005 / 131072) (-17636325 / 32768) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc5 : ‖cRat (-7558425 / 64) (1289925 / 32) / 120‖ ≤ (1040 : ℝ) := by
      rw [show cRat (-7558425 / 64) (1289925 / 32) / (120 : ℂ) = cRat (-503895 / 512) (85995 / 256) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc6 : ‖cRat (368550) (0) / 720‖ ≤ (5119 / 10 : ℝ) := by
      rw [show cRat (368550) (0) / (720 : ℂ) = cRat (4095 / 8) (0) by apply Complex.ext <;> simp [cRat]; norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    exact norm_poly6_le hc0 hc1 hc2 hc3 hc4 hc5 hc6 hh (by norm_num) (by norm_num)
  have hdf_ub : ‖df52C w‖ ≤ (20 : ℝ) := by
    rw [hw_eq, df52C_taylor_shift, hdf0, hd2f0, hd3f0, hd4f0, hd5f0, hd6f0]
    have hc0 : ‖cRat (-115568370015 / 137438953472) (-1224658763265 / 68719476736)‖ ≤ (179 / 10 : ℝ) := by
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc1 : ‖cRat (-225702272775 / 1073741824) (6844479495 / 134217728) / 1‖ ≤ (2163 / 10 : ℝ) := by
      rw [show cRat (-225702272775 / 1073741824) (6844479495 / 134217728) / (1 : ℂ) = cRat (-225702272775 / 1073741824) (6844479495 / 134217728) by apply Complex.ext <;> simp [cRat]]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc2 : ‖cRat (1965416985 / 2097152) (1325692305 / 1048576) / 2‖ ≤ (7869 / 10 : ℝ) := by
      rw [show cRat (1965416985 / 2097152) (1325692305 / 1048576) / (2 : ℂ) = cRat (1965416985 / 4194304) (1325692305 / 2097152) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc3 : ‖cRat (165306015 / 16384) (-52908975 / 4096) / 6‖ ≤ (13659 / 5 : ℝ) := by
      rw [show cRat (165306015 / 16384) (-52908975 / 4096) / (6 : ℂ) = cRat (55102005 / 32768) (-17636325 / 8192) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc4 : ‖cRat (-7558425 / 64) (1289925 / 32) / 24‖ ≤ (25998 / 5 : ℝ) := by
      rw [show cRat (-7558425 / 64) (1289925 / 32) / (24 : ℂ) = cRat (-2519475 / 512) (429975 / 256) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc5 : ‖cRat (368550) (0) / 120‖ ≤ (30713 / 10 : ℝ) := by
      rw [show cRat (368550) (0) / (120 : ℂ) = cRat (12285 / 4) (0) by apply Complex.ext <;> simp [cRat]; norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    exact norm_poly5_le hc0 hc1 hc2 hc3 hc4 hc5 hh (by norm_num) (by norm_num)
  have hd2f_ub : ‖d2f52C w‖ ≤ (230 : ℝ) := by
    rw [hw_eq, d2f52C_taylor_shift, hd2f0, hd3f0, hd4f0, hd5f0, hd6f0]
    have hc0 : ‖cRat (-225702272775 / 1073741824) (6844479495 / 134217728)‖ ≤ (2163 / 10 : ℝ) := by
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc1 : ‖cRat (1965416985 / 2097152) (1325692305 / 1048576) / 1‖ ≤ (7869 / 5 : ℝ) := by
      rw [show cRat (1965416985 / 2097152) (1325692305 / 1048576) / (1 : ℂ) = cRat (1965416985 / 2097152) (1325692305 / 1048576) by apply Complex.ext <;> simp [cRat]]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc2 : ‖cRat (165306015 / 16384) (-52908975 / 4096) / 2‖ ≤ (40977 / 5 : ℝ) := by
      rw [show cRat (165306015 / 16384) (-52908975 / 4096) / (2 : ℂ) = cRat (165306015 / 32768) (-52908975 / 8192) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc3 : ‖cRat (-7558425 / 64) (1289925 / 32) / 6‖ ≤ (103992 / 5 : ℝ) := by
      rw [show cRat (-7558425 / 64) (1289925 / 32) / (6 : ℂ) = cRat (-2519475 / 128) (429975 / 64) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc4 : ‖cRat (368550) (0) / 24‖ ≤ (153563 / 10 : ℝ) := by
      rw [show cRat (368550) (0) / (24 : ℂ) = cRat (61425 / 4) (0) by apply Complex.ext <;> simp [cRat]; norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    exact norm_poly4_le hc0 hc1 hc2 hc3 hc4 hh (by norm_num) (by norm_num)
  unfold d2g52C
  have ht1 : ‖((1 : ℂ) + Complex.exp (-w)) * d2f52C w‖ ≤ 2 * (230 : ℝ) := by
    rw [norm_mul]; exact mul_le_mul h1exp_le hd2f_ub (norm_nonneg _) (by norm_num)
  have ht2 : ‖(2 : ℂ) * Complex.exp (-w) * df52C w‖ ≤ 2 * (20 : ℝ) := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h2e : 2 * ‖Complex.exp (-w)‖ ≤ 2 := by linarith
    exact mul_le_mul h2e hdf_ub (norm_nonneg _) (by norm_num)
  have ht3 : ‖(f52C w - 1) * Complex.exp (-w)‖ ≤ (3 : ℝ) := by
    rw [norm_mul]; have := mul_le_mul hfm1_ub hexp_le (norm_nonneg _) (by norm_num); linarith
  calc ‖((1 : ℂ) + Complex.exp (-w)) * d2f52C w - 2 * Complex.exp (-w) * df52C w + (f52C w - 1) * Complex.exp (-w)‖
      ≤ ‖((1 : ℂ) + Complex.exp (-w)) * d2f52C w - 2 * Complex.exp (-w) * df52C w‖ + ‖(f52C w - 1) * Complex.exp (-w)‖ := norm_add_le _ _
    _ ≤ (‖((1 : ℂ) + Complex.exp (-w)) * d2f52C w‖ + ‖(2 : ℂ) * Complex.exp (-w) * df52C w‖) + ‖(f52C w - 1) * Complex.exp (-w)‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (503 : ℝ) := by linarith

/-- **Interval-Verified Complex Transversal Certificate `T_F52_C1`:**
    There exists a unique complex root `z* ∈ Metric.closedBall z0_T_F52_C1 (1/128)`
    (strictly inside `(3/16, 1/4) × (3/32, 5/32)`) of `f_{5,2}(z) = f₁(z)`,
    with exact Darboux identity `dg52C z* = (1 + e^(-z*)) (df52C z* - df1C z*)`
    and certified complex Darboux transversality gaps `‖dg52C z*‖ > 28`
    and `‖df52C z* - df1C z*‖ > 15`. -/
theorem T_F52_C1_interval_verified :
    ∃! z : ℂ, z ∈ Metric.closedBall z0_T_F52_C1 (1 / 128 : ℝ) ∧ f52C z = f1C z ∧
      (3 / 16 : ℝ) < z.re ∧ z.re < (1 / 4 : ℝ) ∧
      (3 / 32 : ℝ) < z.im ∧ z.im < (5 / 32 : ℝ) ∧
      g52C z = 0 ∧
      dg52C z = (1 + Complex.exp (-z)) * (df52C z - df1C z) ∧
      (28 : ℝ) < ‖dg52C z‖ ∧
      (15 : ℝ) < ‖df52C z - df1C z‖ := by
  obtain ⟨hf0, hdf0, -, -, -, -, -⟩ := f52_derivs_at_z0_T_F52_C1
  have hexp0 := exp_approx_T_F52_C1
  have hA_ne : A_T_F52_C1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [A_T_F52_C1, cRat] at this
  have hA_ub : ‖A_T_F52_C1‖ ≤ (4 / 125 : ℝ) := by
    unfold A_T_F52_C1; exact norm_cRat_le (by norm_num) (by norm_num)
  have hf0m1_ub : ‖f52C z0_T_F52_C1 - 1‖ ≤ (11 / 5 : ℝ) := by
    rw [hf0, show cRat (112226716693875 / 35184372088832) (618369618615 / 8796093022208) - (1 : ℂ) = cRat (77042344605043 / 35184372088832) (618369618615 / 8796093022208) by apply Complex.ext <;> simp [cRat]; norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdf0m_ub : ‖df52C z0_T_F52_C1 - (f52C z0_T_F52_C1 - 1)‖ ≤ (91 / 5 : ℝ) := by
    rw [hf0, hdf0, show cRat (-115568370015 / 137438953472) (-1224658763265 / 68719476736) - (cRat (112226716693875 / 35184372088832) (618369618615 / 8796093022208) - 1) = cRat (-106627847328883 / 35184372088832) (-157374691316535 / 8796093022208) by apply Complex.ext <;> simp [cRat] <;> norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  let gHat : ℂ := (f52C z0_T_F52_C1 - 1) * wHat_T_F52_C1 + (f52C z0_T_F52_C1 - 5)
  let dgHat : ℂ := (1 + wHat_T_F52_C1) * df52C z0_T_F52_C1 - (f52C z0_T_F52_C1 - 1) * wHat_T_F52_C1
  have hg_err : ‖g52C z0_T_F52_C1 - gHat‖ ≤ (11 / 5 : ℝ) * (5 / 7776 : ℝ) := by
    have hdiff : g52C z0_T_F52_C1 - gHat = (f52C z0_T_F52_C1 - 1) * (Complex.exp (-z0_T_F52_C1) - wHat_T_F52_C1) := by
      unfold g52C interEntire; dsimp only [gHat]; ring
    rw [hdiff, norm_mul]; exact mul_le_mul hf0m1_ub hexp0 (norm_nonneg _) (by norm_num)
  have hdg_err : ‖dg52C z0_T_F52_C1 - dgHat‖ ≤ (91 / 5 : ℝ) * (5 / 7776 : ℝ) := by
    have hdiff : dg52C z0_T_F52_C1 - dgHat = (df52C z0_T_F52_C1 - (f52C z0_T_F52_C1 - 1)) * (Complex.exp (-z0_T_F52_C1) - wHat_T_F52_C1) := by
      unfold dg52C; dsimp only [dgHat]; ring
    rw [hdiff, norm_mul]; exact mul_le_mul hdf0m_ub hexp0 (norm_nonneg _) (by norm_num)
  have hAgHat_ub : ‖A_T_F52_C1 * gHat‖ ≤ (3 / 1000 : ℝ) := by
    have heq : A_T_F52_C1 * gHat = cRat (260275076051909297347 / 113336795588871485128704) (-35821235274273341001 / 18889465931478580854784) := by
      dsimp only [gHat]; rw [hf0]; unfold A_T_F52_C1 wHat_T_F52_C1
      apply Complex.ext <;> simp [cRat] <;> norm_num
    rw [heq]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdgHat_ub : ‖1 - A_T_F52_C1 * dgHat‖ ≤ (29 / 1000 : ℝ) := by
    have heq : 1 - A_T_F52_C1 * dgHat = cRat (-1193140578612256933949 / 113336795588871485128704) (493172570233960822199 / 18889465931478580854784) := by
      dsimp only [dgHat]; rw [hf0, hdf0]; unfold A_T_F52_C1 wHat_T_F52_C1
      apply Complex.ext <;> simp [cRat] <;> norm_num
    rw [heq]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdgHat_lb : (32 : ℝ) ≤ ‖dgHat‖ := by
    have heq : dgHat = cRat (-2126187992903290177357 / 442721857769029238784) (-7025234260911278242831 / 221360928884514619392) := by
      dsimp only [dgHat]; rw [hf0, hdf0]; unfold wHat_T_F52_C1
      apply Complex.ext <;> simp [cRat] <;> norm_num
    rw [heq]; exact le_norm_cRat (by norm_num)
  let T : ℂ → ℂ := fun z => z - A_T_F52_C1 * g52C z
  have hT_deriv : ∀ z : ℂ, HasDerivAt T (1 - A_T_F52_C1 * dg52C z) z := fun z =>
    (hasDerivAt_id z).sub ((hasDerivAt_g52C z).const_mul A_T_F52_C1)
  have hdg_lip : ∀ z ∈ Metric.closedBall z0_T_F52_C1 (1 / 128 : ℝ),
      ‖dg52C z - dg52C z0_T_F52_C1‖ ≤ (503 : ℝ) * (1 / 128 : ℝ) := by
    intro z hz
    have hmv := complex_mvt_closedBall hasDerivAt_dg52C
      (fun w hw => d2g52C_bound_T_F52_C1 w hw)
      (Metric.mem_closedBall_self (by norm_num)) hz
    have hz_dist : ‖z - z0_T_F52_C1‖ ≤ (1 / 128 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hmul : (503 : ℝ) * ‖z - z0_T_F52_C1‖ ≤ (503 : ℝ) * (1 / 128 : ℝ) := by nlinarith
    linarith
  have hT'_ub : ∀ z ∈ Metric.closedBall z0_T_F52_C1 (1 / 128 : ℝ),
      ‖1 - A_T_F52_C1 * dg52C z‖ ≤ (1 / 3 : ℝ) := by
    intro z hz
    have hsplit : 1 - A_T_F52_C1 * dg52C z =
        (1 - A_T_F52_C1 * dgHat) - A_T_F52_C1 * (dg52C z0_T_F52_C1 - dgHat) - A_T_F52_C1 * (dg52C z - dg52C z0_T_F52_C1) := by ring
    rw [hsplit]
    have h1 : ‖A_T_F52_C1 * (dg52C z0_T_F52_C1 - dgHat)‖ ≤ (4 / 125 : ℝ) * ((91 / 5 : ℝ) * (5 / 7776 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub hdg_err (norm_nonneg _) (by norm_num)
    have h2 : ‖A_T_F52_C1 * (dg52C z - dg52C z0_T_F52_C1)‖ ≤ (4 / 125 : ℝ) * ((503 : ℝ) * (1 / 128 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdg_lip z hz) (norm_nonneg _) (by norm_num)
    have htri : ‖(1 - A_T_F52_C1 * dgHat) - A_T_F52_C1 * (dg52C z0_T_F52_C1 - dgHat) - A_T_F52_C1 * (dg52C z - dg52C z0_T_F52_C1)‖ ≤
        ‖1 - A_T_F52_C1 * dgHat‖ + ‖A_T_F52_C1 * (dg52C z0_T_F52_C1 - dgHat)‖ + ‖A_T_F52_C1 * (dg52C z - dg52C z0_T_F52_C1)‖ := by
      calc _ ≤ ‖(1 - A_T_F52_C1 * dgHat) - A_T_F52_C1 * (dg52C z0_T_F52_C1 - dgHat)‖ + ‖A_T_F52_C1 * (dg52C z - dg52C z0_T_F52_C1)‖ := norm_sub_le _ _
        _ ≤ (‖1 - A_T_F52_C1 * dgHat‖ + ‖A_T_F52_C1 * (dg52C z0_T_F52_C1 - dgHat)‖) + ‖A_T_F52_C1 * (dg52C z - dg52C z0_T_F52_C1)‖ := by gcongr; exact norm_sub_le _ _
    linarith
  have hT_lip : ∀ x ∈ Metric.closedBall z0_T_F52_C1 (1 / 128 : ℝ),
      ∀ y ∈ Metric.closedBall z0_T_F52_C1 (1 / 128 : ℝ), ‖T y - T x‖ ≤ (1 / 3 : ℝ) * ‖y - x‖ := by
    intro x hx y hy
    exact complex_mvt_closedBall hT_deriv hT'_ub hx hy
  have hT0 : ‖T z0_T_F52_C1 - z0_T_F52_C1‖ ≤ (1 - (1 / 3 : ℝ)) * (1 / 128 : ℝ) := by
    have hsub : T z0_T_F52_C1 - z0_T_F52_C1 = -(A_T_F52_C1 * gHat + A_T_F52_C1 * (g52C z0_T_F52_C1 - gHat)) := by
      dsimp only [T]; ring
    rw [hsub, norm_neg]
    have h1 : ‖A_T_F52_C1 * (g52C z0_T_F52_C1 - gHat)‖ ≤ (4 / 125 : ℝ) * ((11 / 5 : ℝ) * (5 / 7776 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub hg_err (norm_nonneg _) (by norm_num)
    have htri := norm_add_le (A_T_F52_C1 * gHat) (A_T_F52_C1 * (g52C z0_T_F52_C1 - gHat))
    linarith
  obtain ⟨z_star, ⟨hz_mem, hTz⟩, huniq⟩ :=
    banach_closedBall (T := T) (z0 := z0_T_F52_C1) (r := (1 / 128 : ℝ)) (K := (1 / 3 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hT_lip hT0
  have hgz : g52C z_star = 0 := by
    have hAz : A_T_F52_C1 * g52C z_star = 0 := by dsimp only [T] at hTz; linear_combination -hTz
    exact (mul_eq_zero.mp hAz).resolve_left hA_ne
  have hdist_z : ‖z_star - z0_T_F52_C1‖ ≤ (1 / 128 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz_mem
  have hre_bd := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_T_F52_C1)).trans hdist_z)
  have him_bd := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0_T_F52_C1)).trans hdist_z)
  have hz0re : (z0_T_F52_C1).re = (29 / 128 : ℝ) := by simp [z0_T_F52_C1, cRat]
  have hz0im : (z0_T_F52_C1).im = (7 / 64 : ℝ) := by simp [z0_T_F52_C1, cRat]
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_bd him_bd
  have hre_lo : (3 / 16 : ℝ) < z_star.re := by linarith
  have hre_hi : z_star.re < (1 / 4 : ℝ) := by linarith
  have him_lo : (3 / 32 : ℝ) < z_star.im := by linarith
  have him_hi : z_star.im < (5 / 32 : ℝ) := by linarith
  have hre_min : (7 / 32 : ℝ) ≤ z_star.re := by linarith
  have hexp_lt1 : ‖Complex.exp (-z_star)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have h1w_ne : (1 : ℂ) + Complex.exp (-z_star) ≠ 0 := by
    intro h0
    have heq : Complex.exp (-z_star) = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one] at hexp_lt1; exact lt_irrefl 1 hexp_lt1
  have h22 := intersection_equiv_and_transversality (K := ℂ) (P := f52C z_star)
    (dP := df52C z_star) (w := Complex.exp (-z_star)) h1w_ne
  have hfz : f52C z_star = f1C z_star := h22.1.mpr hgz
  have hdg_eq : dg52C z_star = (1 + Complex.exp (-z_star)) * (df52C z_star - df1C z_star) := h22.2.2.1 hgz
  have hdg_lb : (28 : ℝ) < ‖dg52C z_star‖ := by
    have htri : ‖dgHat‖ ≤ ‖dg52C z_star‖ + ‖dg52C z_star - dg52C z0_T_F52_C1‖ + ‖dg52C z0_T_F52_C1 - dgHat‖ := by
      have hdecomp : dgHat = dg52C z_star - (dg52C z_star - dg52C z0_T_F52_C1) - (dg52C z0_T_F52_C1 - dgHat) := by ring
      calc ‖dgHat‖ = ‖dg52C z_star - (dg52C z_star - dg52C z0_T_F52_C1) - (dg52C z0_T_F52_C1 - dgHat)‖ := by rw [← hdecomp]
        _ ≤ ‖dg52C z_star - (dg52C z_star - dg52C z0_T_F52_C1)‖ + ‖dg52C z0_T_F52_C1 - dgHat‖ := norm_sub_le _ _
        _ ≤ (‖dg52C z_star‖ + ‖dg52C z_star - dg52C z0_T_F52_C1‖) + ‖dg52C z0_T_F52_C1 - dgHat‖ := by gcongr; exact norm_sub_le _ _
    have hlip_z := hdg_lip z_star hz_mem
    linarith
  have h1w_ub : ‖(1 : ℂ) + Complex.exp (-z_star)‖ ≤ (71 / 39 : ℝ) := by
    have hadd : (1 : ℝ) + (7 / 32 : ℝ) ≤ Real.exp z_star.re := by
      have := Real.add_one_le_exp z_star.re; linarith
    have hexp_ub : Real.exp (-z_star.re) ≤ (1 + (7 / 32 : ℝ))⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) hadd
    calc ‖(1 : ℂ) + Complex.exp (-z_star)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-z_star)‖ := norm_add_le _ _
      _ = 1 + Real.exp (-z_star.re) := by rw [norm_one, Complex.norm_exp, Complex.neg_re]
      _ ≤ 1 + (1 + (7 / 32 : ℝ))⁻¹ := by linarith
      _ = (71 / 39 : ℝ) := by norm_num
  have hgap_lb : (15 : ℝ) < ‖df52C z_star - df1C z_star‖ := by
    have hmul : ‖dg52C z_star‖ = ‖(1 : ℂ) + Complex.exp (-z_star)‖ * ‖df52C z_star - df1C z_star‖ := by
      rw [hdg_eq, norm_mul]
    have hle : ‖dg52C z_star‖ ≤ (71 / 39 : ℝ) * ‖df52C z_star - df1C z_star‖ := by
      rw [hmul]; exact mul_le_mul_of_nonneg_right h1w_ub (norm_nonneg _)
    nlinarith
  refine ⟨z_star, ⟨hz_mem, hfz, hre_lo, hre_hi, him_lo, him_hi, hgz, hdg_eq, hdg_lb, hgap_lb⟩, ?_⟩
  rintro y ⟨hy_mem, -, -, -, -, -, hgy, -, -, -⟩
  have hTy : T y = y := by dsimp only [T]; rw [hgy, mul_zero, sub_zero]
  exact huniq y ⟨hy_mem, hTy⟩

end T_F52_C1_Cert

section T_F52_C2_Cert

private noncomputable def z0_T_F52_C2 : ℂ := cRat (113 / 128) (31 / 128)
private noncomputable def A_T_F52_C2 : ℂ := cRat (1 / 512) (1 / 64)
private noncomputable def wHat_T_F52_C2 : ℂ := cRat (1103691566717 / 2748779069440) (-39227838460559 / 395824185999360)

private lemma exp_approx_T_F52_C2 :
    ‖Complex.exp (-z0_T_F52_C2) - wHat_T_F52_C2‖ ≤ (893871739 / 5644800000000 : ℝ) := by
  have hnz_le : ‖-z0_T_F52_C2‖ ≤ (19 / 20 : ℝ) := by
    rw [norm_neg]; unfold z0_T_F52_C2
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hnz1 : ‖-z0_T_F52_C2‖ ≤ 1 := hnz_le.trans (by norm_num)
  have hb := Complex.exp_bound hnz1 (show 0 < 7 by norm_num)
  have hp2 : (-z0_T_F52_C2) ^ 2 = cRat (369 / 512) (3503 / 8192) := by
    rw [pow_two]; unfold z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp3 : (-z0_T_F52_C2) ^ 3 = cRat (-558559 / 1048576) (-578863 / 1048576) := by
    rw [pow_succ, hp2]; unfold z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp4 : (-z0_T_F52_C2) ^ 4 = cRat (22586207 / 67108864) (1292607 / 2097152) := by
    rw [pow_succ, hp3]; unfold z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp5 : (-z0_T_F52_C2) ^ 5 = cRat (-1269975247 / 8589934592) (-5374239329 / 8589934592) := by
    rw [pow_succ, hp4]; unfold z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp6 : (-z0_T_F52_C2) ^ 6 = cRat (-721694259 / 34359738368) (323329138417 / 549755813888) := by
    rw [pow_succ, hp5]; unfold z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hsum : (∑ m ∈ Finset.range 7, (-z0_T_F52_C2) ^ m / (m.factorial : ℂ)) = wHat_T_F52_C2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, hp2, hp3, hp4, hp5, hp6]
    unfold z0_T_F52_C2 wHat_T_F52_C2
    apply Complex.ext <;> simp [cRat, Nat.factorial] <;> norm_num
  rw [hsum] at hb
  have hpow_le : ‖-z0_T_F52_C2‖ ^ 7 ≤ (19 / 20 : ℝ) ^ 7 := by
    gcongr
  have hfac_nn : (0 : ℝ) ≤ (((7 : ℕ).succ : ℝ) / (((7 : ℕ).factorial : ℝ) * (7 : ℕ))) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hpow_le hfac_nn
  have hnum : (19 / 20 : ℝ) ^ 7 * (((7 : ℕ).succ : ℝ) / (((7 : ℕ).factorial : ℝ) * (7 : ℕ))) = (893871739 / 5644800000000 : ℝ) := by
    norm_num [Nat.factorial]
  exact hb.trans (hmul.trans hnum.le)

private lemma z0_pows_T_F52_C2 :
    z0_T_F52_C2 ^ 2 = cRat (369 / 512) (3503 / 8192) ∧
    z0_T_F52_C2 ^ 3 = cRat (558559 / 1048576) (578863 / 1048576) ∧
    z0_T_F52_C2 ^ 4 = cRat (22586207 / 67108864) (1292607 / 2097152) ∧
    z0_T_F52_C2 ^ 5 = cRat (1269975247 / 8589934592) (5374239329 / 8589934592) ∧
    z0_T_F52_C2 ^ 6 = cRat (-721694259 / 34359738368) (323329138417 / 549755813888) := by
  have hp2 : z0_T_F52_C2 ^ 2 = cRat (369 / 512) (3503 / 8192) := by
    rw [pow_two]; unfold z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp3 : z0_T_F52_C2 ^ 3 = cRat (558559 / 1048576) (578863 / 1048576) := by
    rw [pow_succ, hp2]; unfold z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp4 : z0_T_F52_C2 ^ 4 = cRat (22586207 / 67108864) (1292607 / 2097152) := by
    rw [pow_succ, hp3]; unfold z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp5 : z0_T_F52_C2 ^ 5 = cRat (1269975247 / 8589934592) (5374239329 / 8589934592) := by
    rw [pow_succ, hp4]; unfold z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp6 : z0_T_F52_C2 ^ 6 = cRat (-721694259 / 34359738368) (323329138417 / 549755813888) := by
    rw [pow_succ, hp5]; unfold z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  exact ⟨hp2, hp3, hp4, hp5, hp6⟩

private lemma f52_derivs_at_z0_T_F52_C2 :
    f52C z0_T_F52_C2 = cRat (1020862946355 / 274877906944) (1449125925135 / 4398046511104) ∧
    df52C z0_T_F52_C2 = cRat (381232551315 / 34359738368) (-1520773461795 / 34359738368) ∧
    d2f52C z0_T_F52_C2 = cRat (-111981970065 / 268435456) (-1994738865 / 8388608) ∧
    d3f52C z0_T_F52_C2 = cRat (-3566798865 / 1048576) (2678764095 / 1048576) ∧
    d4f52C z0_T_F52_C2 = cRat (1711395 / 512) (245540925 / 8192) ∧
    d5f52C z0_T_F52_C2 = cRat (7920675 / 64) (5712525 / 64) ∧
    d6f52C z0_T_F52_C2 = cRat (368550) (0) := by
  obtain ⟨hp2, hp3, hp4, hp5, hp6⟩ := z0_pows_T_F52_C2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f52C_eq_poly, hp2, hp3, hp4, hp5, hp6]; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold df52C; rw [hp2, hp3, hp4, hp5]; unfold z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d2f52C; rw [hp2, hp3, hp4]; unfold z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d3f52C; rw [hp2, hp3]; unfold z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d4f52C; rw [hp2]; unfold z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d5f52C z0_T_F52_C2; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d6f52C; apply Complex.ext <;> simp [cRat]

private lemma d2g52C_bound_T_F52_C2 (w : ℂ) (hw : w ∈ Metric.closedBall z0_T_F52_C2 (1 / 128 : ℝ)) :
    ‖d2g52C w‖ ≤ (1134 : ℝ) := by
  obtain ⟨hf0, hdf0, hd2f0, hd3f0, hd4f0, hd5f0, hd6f0⟩ := f52_derivs_at_z0_T_F52_C2
  set h : ℂ := w - z0_T_F52_C2
  have hw_eq : w = z0_T_F52_C2 + h := by dsimp only [h]; ring
  have hh : ‖h‖ ≤ (1 / 128 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, h] using hw
  have hre : 0 ≤ w.re := by
    have hre_sub : |w.re - (z0_T_F52_C2).re| ≤ ‖h‖ := by
      simpa [h, Complex.sub_re] using Complex.abs_re_le_norm h
    have hz0re : (z0_T_F52_C2).re = (113 / 128 : ℝ) := by simp [z0_T_F52_C2, cRat]
    have h1 := (abs_le.mp (hre_sub.trans hh)).1
    linarith
  have hexp_le : ‖Complex.exp (-w)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h1exp_le : ‖(1 : ℂ) + Complex.exp (-w)‖ ≤ 2 := by
    calc ‖(1 : ℂ) + Complex.exp (-w)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-w)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by simp [hexp_le]
      _ = 2 := by norm_num
  have hfm1_ub : ‖f52C w - 1‖ ≤ (4 : ℝ) := by
    rw [hw_eq, f52C_taylor_shift, hf0, hdf0, hd2f0, hd3f0, hd4f0, hd5f0, hd6f0]
    have hc0 : ‖cRat (1020862946355 / 274877906944) (1449125925135 / 4398046511104) - 1‖ ≤ (14 / 5 : ℝ) := by
      rw [show cRat (1020862946355 / 274877906944) (1449125925135 / 4398046511104) - (1 : ℂ) = cRat (745985039411 / 274877906944) (1449125925135 / 4398046511104) by apply Complex.ext <;> simp [cRat]; norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc1 : ‖cRat (381232551315 / 34359738368) (-1520773461795 / 34359738368) / 1‖ ≤ (457 / 10 : ℝ) := by
      rw [show cRat (381232551315 / 34359738368) (-1520773461795 / 34359738368) / (1 : ℂ) = cRat (381232551315 / 34359738368) (-1520773461795 / 34359738368) by apply Complex.ext <;> simp [cRat]]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc2 : ‖cRat (-111981970065 / 268435456) (-1994738865 / 8388608) / 2‖ ≤ (2401 / 10 : ℝ) := by
      rw [show cRat (-111981970065 / 268435456) (-1994738865 / 8388608) / (2 : ℂ) = cRat (-111981970065 / 536870912) (-1994738865 / 16777216) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc3 : ‖cRat (-3566798865 / 1048576) (2678764095 / 1048576) / 6‖ ≤ (7091 / 10 : ℝ) := by
      rw [show cRat (-3566798865 / 1048576) (2678764095 / 1048576) / (6 : ℂ) = cRat (-1188932955 / 2097152) (892921365 / 2097152) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc4 : ‖cRat (1711395 / 512) (245540925 / 8192) / 24‖ ≤ (12567 / 10 : ℝ) := by
      rw [show cRat (1711395 / 512) (245540925 / 8192) / (24 : ℂ) = cRat (570465 / 4096) (81846975 / 65536) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc5 : ‖cRat (7920675 / 64) (5712525 / 64) / 120‖ ≤ (6358 / 5 : ℝ) := by
      rw [show cRat (7920675 / 64) (5712525 / 64) / (120 : ℂ) = cRat (528045 / 512) (380835 / 512) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc6 : ‖cRat (368550) (0) / 720‖ ≤ (5119 / 10 : ℝ) := by
      rw [show cRat (368550) (0) / (720 : ℂ) = cRat (4095 / 8) (0) by apply Complex.ext <;> simp [cRat]; norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    exact norm_poly6_le hc0 hc1 hc2 hc3 hc4 hc5 hc6 hh (by norm_num) (by norm_num)
  have hdf_ub : ‖df52C w‖ ≤ (50 : ℝ) := by
    rw [hw_eq, df52C_taylor_shift, hdf0, hd2f0, hd3f0, hd4f0, hd5f0, hd6f0]
    have hc0 : ‖cRat (381232551315 / 34359738368) (-1520773461795 / 34359738368)‖ ≤ (457 / 10 : ℝ) := by
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc1 : ‖cRat (-111981970065 / 268435456) (-1994738865 / 8388608) / 1‖ ≤ (2401 / 5 : ℝ) := by
      rw [show cRat (-111981970065 / 268435456) (-1994738865 / 8388608) / (1 : ℂ) = cRat (-111981970065 / 268435456) (-1994738865 / 8388608) by apply Complex.ext <;> simp [cRat]]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc2 : ‖cRat (-3566798865 / 1048576) (2678764095 / 1048576) / 2‖ ≤ (21271 / 10 : ℝ) := by
      rw [show cRat (-3566798865 / 1048576) (2678764095 / 1048576) / (2 : ℂ) = cRat (-3566798865 / 2097152) (2678764095 / 2097152) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc3 : ‖cRat (1711395 / 512) (245540925 / 8192) / 6‖ ≤ (25133 / 5 : ℝ) := by
      rw [show cRat (1711395 / 512) (245540925 / 8192) / (6 : ℂ) = cRat (570465 / 1024) (81846975 / 16384) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc4 : ‖cRat (7920675 / 64) (5712525 / 64) / 24‖ ≤ (6358 : ℝ) := by
      rw [show cRat (7920675 / 64) (5712525 / 64) / (24 : ℂ) = cRat (2640225 / 512) (1904175 / 512) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc5 : ‖cRat (368550) (0) / 120‖ ≤ (30713 / 10 : ℝ) := by
      rw [show cRat (368550) (0) / (120 : ℂ) = cRat (12285 / 4) (0) by apply Complex.ext <;> simp [cRat]; norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    exact norm_poly5_le hc0 hc1 hc2 hc3 hc4 hc5 hh (by norm_num) (by norm_num)
  have hd2f_ub : ‖d2f52C w‖ ≤ (515 : ℝ) := by
    rw [hw_eq, d2f52C_taylor_shift, hd2f0, hd3f0, hd4f0, hd5f0, hd6f0]
    have hc0 : ‖cRat (-111981970065 / 268435456) (-1994738865 / 8388608)‖ ≤ (2401 / 5 : ℝ) := by
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc1 : ‖cRat (-3566798865 / 1048576) (2678764095 / 1048576) / 1‖ ≤ (42541 / 10 : ℝ) := by
      rw [show cRat (-3566798865 / 1048576) (2678764095 / 1048576) / (1 : ℂ) = cRat (-3566798865 / 1048576) (2678764095 / 1048576) by apply Complex.ext <;> simp [cRat]]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc2 : ‖cRat (1711395 / 512) (245540925 / 8192) / 2‖ ≤ (75398 / 5 : ℝ) := by
      rw [show cRat (1711395 / 512) (245540925 / 8192) / (2 : ℂ) = cRat (1711395 / 1024) (245540925 / 16384) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc3 : ‖cRat (7920675 / 64) (5712525 / 64) / 6‖ ≤ (254317 / 10 : ℝ) := by
      rw [show cRat (7920675 / 64) (5712525 / 64) / (6 : ℂ) = cRat (2640225 / 128) (1904175 / 128) by apply Complex.ext <;> simp [cRat] <;> norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    have hc4 : ‖cRat (368550) (0) / 24‖ ≤ (153563 / 10 : ℝ) := by
      rw [show cRat (368550) (0) / (24 : ℂ) = cRat (61425 / 4) (0) by apply Complex.ext <;> simp [cRat]; norm_num]
      exact norm_cRat_le (by norm_num) (by norm_num)
    exact norm_poly4_le hc0 hc1 hc2 hc3 hc4 hh (by norm_num) (by norm_num)
  unfold d2g52C
  have ht1 : ‖((1 : ℂ) + Complex.exp (-w)) * d2f52C w‖ ≤ 2 * (515 : ℝ) := by
    rw [norm_mul]; exact mul_le_mul h1exp_le hd2f_ub (norm_nonneg _) (by norm_num)
  have ht2 : ‖(2 : ℂ) * Complex.exp (-w) * df52C w‖ ≤ 2 * (50 : ℝ) := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h2e : 2 * ‖Complex.exp (-w)‖ ≤ 2 := by linarith
    exact mul_le_mul h2e hdf_ub (norm_nonneg _) (by norm_num)
  have ht3 : ‖(f52C w - 1) * Complex.exp (-w)‖ ≤ (4 : ℝ) := by
    rw [norm_mul]; have := mul_le_mul hfm1_ub hexp_le (norm_nonneg _) (by norm_num); linarith
  calc ‖((1 : ℂ) + Complex.exp (-w)) * d2f52C w - 2 * Complex.exp (-w) * df52C w + (f52C w - 1) * Complex.exp (-w)‖
      ≤ ‖((1 : ℂ) + Complex.exp (-w)) * d2f52C w - 2 * Complex.exp (-w) * df52C w‖ + ‖(f52C w - 1) * Complex.exp (-w)‖ := norm_add_le _ _
    _ ≤ (‖((1 : ℂ) + Complex.exp (-w)) * d2f52C w‖ + ‖(2 : ℂ) * Complex.exp (-w) * df52C w‖) + ‖(f52C w - 1) * Complex.exp (-w)‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (1134 : ℝ) := by linarith

/-- **Interval-Verified Complex Transversal Certificate `T_F52_C2`:**
    There exists a unique complex root `z* ∈ Metric.closedBall z0_T_F52_C2 (1/128)`
    (strictly inside `(27/32, 29/32) × (7/32, 9/32)`) of `f_{5,2}(z) = f₁(z)`,
    with exact Darboux identity `dg52C z* = (1 + e^(-z*)) (df52C z* - df1C z*)`
    and certified complex Darboux transversality gaps `‖dg52C z*‖ > 54`
    and `‖df52C z* - df1C z*‖ > 35`. -/
theorem T_F52_C2_interval_verified :
    ∃! z : ℂ, z ∈ Metric.closedBall z0_T_F52_C2 (1 / 128 : ℝ) ∧ f52C z = f1C z ∧
      (27 / 32 : ℝ) < z.re ∧ z.re < (29 / 32 : ℝ) ∧
      (7 / 32 : ℝ) < z.im ∧ z.im < (9 / 32 : ℝ) ∧
      g52C z = 0 ∧
      dg52C z = (1 + Complex.exp (-z)) * (df52C z - df1C z) ∧
      (54 : ℝ) < ‖dg52C z‖ ∧
      (35 : ℝ) < ‖df52C z - df1C z‖ := by
  obtain ⟨hf0, hdf0, -, -, -, -, -⟩ := f52_derivs_at_z0_T_F52_C2
  have hexp0 := exp_approx_T_F52_C2
  have hA_ne : A_T_F52_C2 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [A_T_F52_C2, cRat] at this
  have hA_ub : ‖A_T_F52_C2‖ ≤ (2 / 125 : ℝ) := by
    unfold A_T_F52_C2; exact norm_cRat_le (by norm_num) (by norm_num)
  have hf0m1_ub : ‖f52C z0_T_F52_C2 - 1‖ ≤ (14 / 5 : ℝ) := by
    rw [hf0, show cRat (1020862946355 / 274877906944) (1449125925135 / 4398046511104) - (1 : ℂ) = cRat (745985039411 / 274877906944) (1449125925135 / 4398046511104) by apply Complex.ext <;> simp [cRat]; norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdf0m_ub : ‖df52C z0_T_F52_C2 - (f52C z0_T_F52_C2 - 1)‖ ≤ (227 / 5 : ℝ) := by
    rw [hf0, hdf0, show cRat (381232551315 / 34359738368) (-1520773461795 / 34359738368) - (cRat (1020862946355 / 274877906944) (1449125925135 / 4398046511104) - 1) = cRat (2303875371109 / 274877906944) (-196108129034895 / 4398046511104) by apply Complex.ext <;> simp [cRat] <;> norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  let gHat : ℂ := (f52C z0_T_F52_C2 - 1) * wHat_T_F52_C2 + (f52C z0_T_F52_C2 - 5)
  let dgHat : ℂ := (1 + wHat_T_F52_C2) * df52C z0_T_F52_C2 - (f52C z0_T_F52_C2 - 1) * wHat_T_F52_C2
  have hg_err : ‖g52C z0_T_F52_C2 - gHat‖ ≤ (14 / 5 : ℝ) * (893871739 / 5644800000000 : ℝ) := by
    have hdiff : g52C z0_T_F52_C2 - gHat = (f52C z0_T_F52_C2 - 1) * (Complex.exp (-z0_T_F52_C2) - wHat_T_F52_C2) := by
      unfold g52C interEntire; dsimp only [gHat]; ring
    rw [hdiff, norm_mul]; exact mul_le_mul hf0m1_ub hexp0 (norm_nonneg _) (by norm_num)
  have hdg_err : ‖dg52C z0_T_F52_C2 - dgHat‖ ≤ (227 / 5 : ℝ) * (893871739 / 5644800000000 : ℝ) := by
    have hdiff : dg52C z0_T_F52_C2 - dgHat = (df52C z0_T_F52_C2 - (f52C z0_T_F52_C2 - 1)) * (Complex.exp (-z0_T_F52_C2) - wHat_T_F52_C2) := by
      unfold dg52C; dsimp only [dgHat]; ring
    rw [hdiff, norm_mul]; exact mul_le_mul hdf0m_ub hexp0 (norm_nonneg _) (by norm_num)
  have hAgHat_ub : ‖A_T_F52_C2 * gHat‖ ≤ (1 / 250 : ℝ) := by
    have heq : A_T_F52_C2 * gHat = cRat (-594141918323853727841119571 / 178263365657094759585473888256) (-48634486969787656798629415 / 22282920707136844948184236032) := by
      dsimp only [gHat]; rw [hf0]; unfold A_T_F52_C2 wHat_T_F52_C2
      apply Complex.ext <;> simp [cRat] <;> norm_num
    rw [heq]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdgHat_ub : ‖1 - A_T_F52_C2 * dgHat‖ ≤ (7 / 200 : ℝ) := by
    have heq : 1 - A_T_F52_C2 * dgHat = cRat (-696084063136520865303737555 / 178263365657094759585473888256) (-754581701111327072072444695 / 22282920707136844948184236032) := by
      dsimp only [dgHat]; rw [hf0, hdf0]; unfold A_T_F52_C2 wHat_T_F52_C2
      apply Complex.ext <;> simp [cRat] <;> norm_num
    rw [heq]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hdgHat_lb : (637 / 10 : ℝ) ≤ ‖dgHat‖ := by
    have heq : dgHat = cRat (5826991758752723411882412469 / 580284393415022003858964480) (-3427016692675383718821253483 / 54401661882658312861777920) := by
      dsimp only [dgHat]; rw [hf0, hdf0]; unfold wHat_T_F52_C2
      apply Complex.ext <;> simp [cRat] <;> norm_num
    rw [heq]; exact le_norm_cRat (by norm_num)
  let T : ℂ → ℂ := fun z => z - A_T_F52_C2 * g52C z
  have hT_deriv : ∀ z : ℂ, HasDerivAt T (1 - A_T_F52_C2 * dg52C z) z := fun z =>
    (hasDerivAt_id z).sub ((hasDerivAt_g52C z).const_mul A_T_F52_C2)
  have hdg_lip : ∀ z ∈ Metric.closedBall z0_T_F52_C2 (1 / 128 : ℝ),
      ‖dg52C z - dg52C z0_T_F52_C2‖ ≤ (1134 : ℝ) * (1 / 128 : ℝ) := by
    intro z hz
    have hmv := complex_mvt_closedBall hasDerivAt_dg52C
      (fun w hw => d2g52C_bound_T_F52_C2 w hw)
      (Metric.mem_closedBall_self (by norm_num)) hz
    have hz_dist : ‖z - z0_T_F52_C2‖ ≤ (1 / 128 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hmul : (1134 : ℝ) * ‖z - z0_T_F52_C2‖ ≤ (1134 : ℝ) * (1 / 128 : ℝ) := by nlinarith
    linarith
  have hT'_ub : ∀ z ∈ Metric.closedBall z0_T_F52_C2 (1 / 128 : ℝ),
      ‖1 - A_T_F52_C2 * dg52C z‖ ≤ (1 / 3 : ℝ) := by
    intro z hz
    have hsplit : 1 - A_T_F52_C2 * dg52C z =
        (1 - A_T_F52_C2 * dgHat) - A_T_F52_C2 * (dg52C z0_T_F52_C2 - dgHat) - A_T_F52_C2 * (dg52C z - dg52C z0_T_F52_C2) := by ring
    rw [hsplit]
    have h1 : ‖A_T_F52_C2 * (dg52C z0_T_F52_C2 - dgHat)‖ ≤ (2 / 125 : ℝ) * ((227 / 5 : ℝ) * (893871739 / 5644800000000 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub hdg_err (norm_nonneg _) (by norm_num)
    have h2 : ‖A_T_F52_C2 * (dg52C z - dg52C z0_T_F52_C2)‖ ≤ (2 / 125 : ℝ) * ((1134 : ℝ) * (1 / 128 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdg_lip z hz) (norm_nonneg _) (by norm_num)
    have htri : ‖(1 - A_T_F52_C2 * dgHat) - A_T_F52_C2 * (dg52C z0_T_F52_C2 - dgHat) - A_T_F52_C2 * (dg52C z - dg52C z0_T_F52_C2)‖ ≤
        ‖1 - A_T_F52_C2 * dgHat‖ + ‖A_T_F52_C2 * (dg52C z0_T_F52_C2 - dgHat)‖ + ‖A_T_F52_C2 * (dg52C z - dg52C z0_T_F52_C2)‖ := by
      calc _ ≤ ‖(1 - A_T_F52_C2 * dgHat) - A_T_F52_C2 * (dg52C z0_T_F52_C2 - dgHat)‖ + ‖A_T_F52_C2 * (dg52C z - dg52C z0_T_F52_C2)‖ := norm_sub_le _ _
        _ ≤ (‖1 - A_T_F52_C2 * dgHat‖ + ‖A_T_F52_C2 * (dg52C z0_T_F52_C2 - dgHat)‖) + ‖A_T_F52_C2 * (dg52C z - dg52C z0_T_F52_C2)‖ := by gcongr; exact norm_sub_le _ _
    linarith
  have hT_lip : ∀ x ∈ Metric.closedBall z0_T_F52_C2 (1 / 128 : ℝ),
      ∀ y ∈ Metric.closedBall z0_T_F52_C2 (1 / 128 : ℝ), ‖T y - T x‖ ≤ (1 / 3 : ℝ) * ‖y - x‖ := by
    intro x hx y hy
    exact complex_mvt_closedBall hT_deriv hT'_ub hx hy
  have hT0 : ‖T z0_T_F52_C2 - z0_T_F52_C2‖ ≤ (1 - (1 / 3 : ℝ)) * (1 / 128 : ℝ) := by
    have hsub : T z0_T_F52_C2 - z0_T_F52_C2 = -(A_T_F52_C2 * gHat + A_T_F52_C2 * (g52C z0_T_F52_C2 - gHat)) := by
      dsimp only [T]; ring
    rw [hsub, norm_neg]
    have h1 : ‖A_T_F52_C2 * (g52C z0_T_F52_C2 - gHat)‖ ≤ (2 / 125 : ℝ) * ((14 / 5 : ℝ) * (893871739 / 5644800000000 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub hg_err (norm_nonneg _) (by norm_num)
    have htri := norm_add_le (A_T_F52_C2 * gHat) (A_T_F52_C2 * (g52C z0_T_F52_C2 - gHat))
    linarith
  obtain ⟨z_star, ⟨hz_mem, hTz⟩, huniq⟩ :=
    banach_closedBall (T := T) (z0 := z0_T_F52_C2) (r := (1 / 128 : ℝ)) (K := (1 / 3 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hT_lip hT0
  have hgz : g52C z_star = 0 := by
    have hAz : A_T_F52_C2 * g52C z_star = 0 := by dsimp only [T] at hTz; linear_combination -hTz
    exact (mul_eq_zero.mp hAz).resolve_left hA_ne
  have hdist_z : ‖z_star - z0_T_F52_C2‖ ≤ (1 / 128 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz_mem
  have hre_bd := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_T_F52_C2)).trans hdist_z)
  have him_bd := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0_T_F52_C2)).trans hdist_z)
  have hz0re : (z0_T_F52_C2).re = (113 / 128 : ℝ) := by simp [z0_T_F52_C2, cRat]
  have hz0im : (z0_T_F52_C2).im = (31 / 128 : ℝ) := by simp [z0_T_F52_C2, cRat]
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_bd him_bd
  have hre_lo : (27 / 32 : ℝ) < z_star.re := by linarith
  have hre_hi : z_star.re < (29 / 32 : ℝ) := by linarith
  have him_lo : (7 / 32 : ℝ) < z_star.im := by linarith
  have him_hi : z_star.im < (9 / 32 : ℝ) := by linarith
  have hre_min : (7 / 8 : ℝ) ≤ z_star.re := by linarith
  have hexp_lt1 : ‖Complex.exp (-z_star)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have h1w_ne : (1 : ℂ) + Complex.exp (-z_star) ≠ 0 := by
    intro h0
    have heq : Complex.exp (-z_star) = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one] at hexp_lt1; exact lt_irrefl 1 hexp_lt1
  have h22 := intersection_equiv_and_transversality (K := ℂ) (P := f52C z_star)
    (dP := df52C z_star) (w := Complex.exp (-z_star)) h1w_ne
  have hfz : f52C z_star = f1C z_star := h22.1.mpr hgz
  have hdg_eq : dg52C z_star = (1 + Complex.exp (-z_star)) * (df52C z_star - df1C z_star) := h22.2.2.1 hgz
  have hdg_lb : (54 : ℝ) < ‖dg52C z_star‖ := by
    have htri : ‖dgHat‖ ≤ ‖dg52C z_star‖ + ‖dg52C z_star - dg52C z0_T_F52_C2‖ + ‖dg52C z0_T_F52_C2 - dgHat‖ := by
      have hdecomp : dgHat = dg52C z_star - (dg52C z_star - dg52C z0_T_F52_C2) - (dg52C z0_T_F52_C2 - dgHat) := by ring
      calc ‖dgHat‖ = ‖dg52C z_star - (dg52C z_star - dg52C z0_T_F52_C2) - (dg52C z0_T_F52_C2 - dgHat)‖ := by rw [← hdecomp]
        _ ≤ ‖dg52C z_star - (dg52C z_star - dg52C z0_T_F52_C2)‖ + ‖dg52C z0_T_F52_C2 - dgHat‖ := norm_sub_le _ _
        _ ≤ (‖dg52C z_star‖ + ‖dg52C z_star - dg52C z0_T_F52_C2‖) + ‖dg52C z0_T_F52_C2 - dgHat‖ := by gcongr; exact norm_sub_le _ _
    have hlip_z := hdg_lip z_star hz_mem
    linarith
  have h1w_ub : ‖(1 : ℂ) + Complex.exp (-z_star)‖ ≤ (23 / 15 : ℝ) := by
    have hadd : (1 : ℝ) + (7 / 8 : ℝ) ≤ Real.exp z_star.re := by
      have := Real.add_one_le_exp z_star.re; linarith
    have hexp_ub : Real.exp (-z_star.re) ≤ (1 + (7 / 8 : ℝ))⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) hadd
    calc ‖(1 : ℂ) + Complex.exp (-z_star)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-z_star)‖ := norm_add_le _ _
      _ = 1 + Real.exp (-z_star.re) := by rw [norm_one, Complex.norm_exp, Complex.neg_re]
      _ ≤ 1 + (1 + (7 / 8 : ℝ))⁻¹ := by linarith
      _ = (23 / 15 : ℝ) := by norm_num
  have hgap_lb : (35 : ℝ) < ‖df52C z_star - df1C z_star‖ := by
    have hmul : ‖dg52C z_star‖ = ‖(1 : ℂ) + Complex.exp (-z_star)‖ * ‖df52C z_star - df1C z_star‖ := by
      rw [hdg_eq, norm_mul]
    have hle : ‖dg52C z_star‖ ≤ (23 / 15 : ℝ) * ‖df52C z_star - df1C z_star‖ := by
      rw [hmul]; exact mul_le_mul_of_nonneg_right h1w_ub (norm_nonneg _)
    nlinarith
  refine ⟨z_star, ⟨hz_mem, hfz, hre_lo, hre_hi, him_lo, him_hi, hgz, hdg_eq, hdg_lb, hgap_lb⟩, ?_⟩
  rintro y ⟨hy_mem, -, -, -, -, -, hgy, -, -, -⟩
  have hTy : T y = y := by dsimp only [T]; rw [hgy, mul_zero, sub_zero]
  exact huniq y ⟨hy_mem, hTy⟩

end T_F52_C2_Cert

end SigmoidF52IntervalCert

#print axioms SigmoidF52IntervalCert.hasDerivAt_f52Real
#print axioms SigmoidF52IntervalCert.hasDerivAt_g52Real
#print axioms SigmoidF52IntervalCert.T_F52_R1_interval_verified
#print axioms SigmoidF52IntervalCert.T_F52_R2_interval_verified
#print axioms SigmoidF52IntervalCert.T_F52_C1_interval_verified
#print axioms SigmoidF52IntervalCert.T_F52_C2_interval_verified
