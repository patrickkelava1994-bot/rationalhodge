/-
  hodge32.lean (SigmoidFixedPointIntervalCert)

  Self-contained Lean 4 + Mathlib4 interval-verified certificate upgrading
  `T_FP_REAL` (`x = f₁(x) = 1 + 4 / (1 + e⁻ˣ)` on `[79/16, 5]`) in `ledger2.py`
  from `"numerical"` to `"interval_verified"`, importing `hodge22.lean`:

    1. Exact 10-term Taylor lower bound `400 / 3 < Real.exp (79 / 16)` via
       `Real.sum_le_exp_of_nonneg` + `norm_num`.
    2. Analytic derivatives `HasDerivAt f1Real` and `HasDerivAt gFP` bridging
       `hodge22.lean`'s algebraic Darboux identity `g' = (1 + w)(1 - f₁')`
       directly to real calculus.
    3. Exact endpoint sign change `gFP (79/16) < 0 < gFP 5` and Intermediate
       Value Theorem existence of a fixed point `x* ∈ (79/16, 5)`.
    4. Strict monotonicity of `x ↦ x - f₁(x)` on `(0, ∞)` (combined with
       `1 < f₁(x) < 5` on all of `ℝ`), proving `x*` is the UNIQUE real fixed
       point of `f₁` on ALL of `ℝ`.
    5. Certified Darboux transversality gap `97 / 100 < 1 - f₁'(x)` and
       `97 / 100 < gFP'(x)` on the entire box `[79/16, 5]` (and at `x*`).

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib
import hodge22

open scoped BigOperators
open ConformalSigmoidAndTransversality

namespace SigmoidFixedPointIntervalCert

/-- Real logistic sigmoid `f₁(x) = 1 + 4 / (1 + e⁻ˣ)` via `hodge22.lean`. -/
noncomputable def f1Real (x : ℝ) : ℝ := sigW (Real.exp (-x))

/-- Real entire intersection function `g(x) = (x - 1) e⁻ˣ + (x - 5)` via `hodge22.lean`. -/
noncomputable def gFP (x : ℝ) : ℝ := interEntire x (Real.exp (-x))

/-- Exact analytic derivative formula `f₁'(x) = 4 e⁻ˣ / (1 + e⁻ˣ)²`. -/
noncomputable def df1Real (x : ℝ) : ℝ :=
  4 * Real.exp (-x) / (1 + Real.exp (-x)) ^ 2

/-- Exact analytic derivative formula `g'(x) = (1 + e⁻ˣ) - (x - 1) e⁻ˣ`. -/
noncomputable def dgFP (x : ℝ) : ℝ :=
  (1 + Real.exp (-x)) * 1 - (x - 1) * Real.exp (-x)

/-- **Lemma 1 (10-Term Taylor Lower Bound `400 / 3 < exp(79 / 16)`):** -/
theorem exp_79_div_16_gt_400_div_3 : (400 / 3 : ℝ) < Real.exp (79 / 16) := by
  have h := Real.sum_le_exp_of_nonneg (x := (79 / 16 : ℝ)) (by norm_num) 10
  have hnum : (400 / 3 : ℝ) < ∑ i ∈ Finset.range 10, (79 / 16 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- On `[79/16, ∞)`, `exp(-x) < 3 / 400`. -/
theorem exp_neg_lt_3_div_400 {x : ℝ} (hx : (79 / 16 : ℝ) ≤ x) :
    Real.exp (-x) < 3 / 400 := by
  have hexp : (400 / 3 : ℝ) < Real.exp x :=
    lt_of_lt_of_le exp_79_div_16_gt_400_div_3 (Real.exp_le_exp.mpr hx)
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < 400 / 3 := by norm_num
  have hinv := inv_strictAnti₀ hpos hexp
  have hval : (400 / 3 : ℝ)⁻¹ = 3 / 400 := by norm_num
  linarith

/-- **Lemma 2 (Analytic Derivatives & Continuity of `f₁` and `g`):** -/
theorem hasDerivAt_f1Real (x : ℝ) : HasDerivAt f1Real (df1Real x) x := by
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id' x).neg
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
    (Real.hasDerivAt_exp (-x)).comp x hneg
  have hden : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t)) (Real.exp (-x) * -1) x :=
    hexp.const_add 1
  have hpos : 1 + Real.exp (-x) ≠ 0 := ne_of_gt (by positivity)
  have hdiv := (hasDerivAt_const x (4 : ℝ)).div hden hpos
  have hadd : HasDerivAt f1Real
      ((0 * (1 + Real.exp (-x)) - 4 * (Real.exp (-x) * -1)) / (1 + Real.exp (-x)) ^ 2) x :=
    hdiv.const_add 1
  have heq : (0 * (1 + Real.exp (-x)) - 4 * (Real.exp (-x) * -1)) / (1 + Real.exp (-x)) ^ 2 =
      df1Real x := by
    unfold df1Real; ring
  rwa [heq] at hadd

theorem hasDerivAt_gFP (x : ℝ) : HasDerivAt gFP (dgFP x) x := by
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id' x).neg
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
    (Real.hasDerivAt_exp (-x)).comp x hneg
  have hmul := ((hasDerivAt_id' x).sub_const 1).mul hexp
  have hadd : HasDerivAt gFP (1 * Real.exp (-x) + (x - 1) * (Real.exp (-x) * -1) + 1) x :=
    hmul.add ((hasDerivAt_id' x).sub_const 5)
  have heq : 1 * Real.exp (-x) + (x - 1) * (Real.exp (-x) * -1) + 1 = dgFP x := by
    unfold dgFP; ring
  rwa [heq] at hadd

/-- **Lemma 3 (Range Bound `1 < f₁(x) < 5` for ALL `x ∈ ℝ`):** -/
theorem f1Real_bounds (x : ℝ) : 1 < f1Real x ∧ f1Real x < 5 := by
  unfold f1Real sigW
  have hw : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden : 1 < 1 + Real.exp (-x) := by linarith
  have hdiv_pos : 0 < 4 / (1 + Real.exp (-x)) := by positivity
  have hdiv_lt : 4 / (1 + Real.exp (-x)) < 4 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 4 (Strict Monotonicity of `x ↦ x - f₁(x)` on `(0, ∞)`):** -/
theorem sub_f1Real_strictMonoOn_Ioi :
    StrictMonoOn (fun x : ℝ => x - f1Real x) (Set.Ioi 0) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t - f1Real t) (1 - df1Real x) x :=
    fun x => (hasDerivAt_id x).sub (hasDerivAt_f1Real x)
  have hcont : Continuous (fun t : ℝ => t - f1Real t) :=
    continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hcont.continuousOn ?_
  intro x hx
  rw [isOpen_Ioi.interior_eq] at hx
  rw [(hderiv x).deriv]
  set w : ℝ := Real.exp (-x)
  have hw_pos : 0 < w := Real.exp_pos (-x)
  have hw_lt : w < 1 := by
    dsimp only [w]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith [Set.mem_Ioi.mp hx])
  have hden : 1 + w ≠ 0 := by positivity
  have hid : 1 - df1Real x = (1 - w) ^ 2 / (1 + w) ^ 2 := by
    unfold df1Real
    change 1 - 4 * w / (1 + w) ^ 2 = (1 - w) ^ 2 / (1 + w) ^ 2
    field_simp [hden]
    ring
  rw [hid]
  have hnum : 0 < (1 - w) ^ 2 := sq_pos_of_pos (by linarith)
  positivity

/-- **Lemma 5 (Endpoint Sign Change & Uniform Darboux Transversality Gap `> 97/100` on `[79/16, 5]`):** -/
theorem T_FP_REAL_endpoint_signs_and_gap :
    gFP (79 / 16) < 0 ∧
    0 < gFP 5 ∧
    ∀ x : ℝ, (79 / 16 : ℝ) ≤ x → (97 / 100 : ℝ) < 1 - df1Real x := by
  have hwa : Real.exp (-(79 / 16 : ℝ)) < 3 / 400 := exp_neg_lt_3_div_400 le_rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold gFP interEntire
    nlinarith
  · unfold gFP interEntire
    have hw5 : 0 < Real.exp (-5) := Real.exp_pos (-5)
    linarith
  · intro x hx
    have hwx : Real.exp (-x) < 3 / 400 := exp_neg_lt_3_div_400 hx
    have hw_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hden_ge : (1 : ℝ) ≤ (1 + Real.exp (-x)) ^ 2 := by nlinarith
    have hdf_le : df1Real x ≤ 4 * Real.exp (-x) := by
      unfold df1Real
      exact div_le_self (by positivity) hden_ge
    linarith

/-- **MAIN THEOREM (`T_FP_REAL` Interval-Verified Transversal Certificate):**
    There exists a **unique** real fixed point `x*` of `f₁(x) = 1 + 4 / (1 + e⁻ˣ)`
    across all of `ℝ`, and it satisfies:
      1. Certified interval enclosure `79 / 16 < x* ∧ x* < 5`;
      2. Exact root equivalence `x* = f1Real x* ∧ gFP x* = 0`;
      3. Exact Darboux identity `dgFP x* = (1 + e⁻ˣ*) (1 - df1Real x*)` (via `hodge22.lean`);
      4. Certified Darboux transversality gap `97 / 100 < 1 - df1Real x*` and
         `97 / 100 < dgFP x*` (hence `dgFP x* ≠ 0`, isolated transverse root). -/
theorem T_FP_REAL_interval_verified :
    ∃! x : ℝ, x = f1Real x ∧
      (79 / 16 : ℝ) < x ∧ x < 5 ∧
      gFP x = 0 ∧
      dgFP x = (1 + Real.exp (-x)) * (1 - df1Real x) ∧
      (97 / 100 : ℝ) < 1 - df1Real x ∧
      (97 / 100 : ℝ) < dgFP x := by
  obtain ⟨ha_neg, hb_pos, hgap⟩ := T_FP_REAL_endpoint_signs_and_gap
  have hg_cont : Continuous gFP :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gFP x).continuousAt
  have hivt := intermediate_value_Icc (by norm_num : (79 / 16 : ℝ) ≤ 5) hg_cont.continuousOn
  obtain ⟨x0, hx0_icc, hgx0⟩ := hivt ⟨ha_neg.le, hb_pos.le⟩
  have hxa : (79 / 16 : ℝ) < x0 := lt_of_le_of_ne hx0_icc.1 fun h => by rw [← h] at hgx0; linarith
  have hxb : x0 < 5 := lt_of_le_of_ne hx0_icc.2 fun h => by rw [h] at hgx0; linarith
  have hw0_ne : 1 + Real.exp (-x0) ≠ 0 := ne_of_gt (by positivity)
  have h22 := intersection_equiv_and_transversality (K := ℝ) (P := x0) (dP := 1)
    (w := Real.exp (-x0)) hw0_ne
  have hfx0 : x0 = f1Real x0 := h22.1.mpr hgx0
  have hdg_eq : dgFP x0 = (1 + Real.exp (-x0)) * (1 - df1Real x0) := h22.2.2.1 hgx0
  have hgap0 : (97 / 100 : ℝ) < 1 - df1Real x0 := hgap x0 hxa.le
  have hdg_gap : (97 / 100 : ℝ) < dgFP x0 := by
    rw [hdg_eq]
    have hexp_pos : 0 < Real.exp (-x0) := Real.exp_pos (-x0)
    nlinarith
  refine ⟨x0, ⟨hfx0, hxa, hxb, hgx0, hdg_eq, hgap0, hdg_gap⟩, ?_⟩
  rintro y ⟨hfy, -, -, -, -, -, -⟩
  have hx0_pos : x0 ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith
  have hy_pos : y ∈ Set.Ioi (0 : ℝ) := by
    simp only [Set.mem_Ioi]
    have := (f1Real_bounds y).1
    linarith
  exact sub_f1Real_strictMonoOn_Ioi.injOn hy_pos hx0_pos (by linarith)

end SigmoidFixedPointIntervalCert

#print axioms SigmoidFixedPointIntervalCert.exp_79_div_16_gt_400_div_3
#print axioms SigmoidFixedPointIntervalCert.hasDerivAt_f1Real
#print axioms SigmoidFixedPointIntervalCert.hasDerivAt_gFP
#print axioms SigmoidFixedPointIntervalCert.sub_f1Real_strictMonoOn_Ioi
#print axioms SigmoidFixedPointIntervalCert.T_FP_REAL_interval_verified
