/-
  hodge54.lean (SigmoidSymmetryBreakingBridge)

  Self-contained Lean 4 + Mathlib4 formalization of symmetry breaking in the
  generalized quadratic-denominator logistic sigmoid
    f_γ(z) = 1 + 4 / (1 + w + γ w²),   w = e^(-z),
  across the critical double-pole cutoff γ_c = 1/4:

    1. Universal Algebraic Generalized Darboux Bridge (`generalized_darboux_bridge`):
       over ANY field `K` with `D_γ(w) = 1 + w + γ w² ≠ 0`, proves exact root
       equivalence `P = f_γ(w) ↔ g_γ(P, w) = 0` and exact Darboux derivative
       decomposition
         `dg_γ = D_γ · (dP - df_γ) - (w · D_γ' / D_γ) · g_γ`.
    2. Exact Self-Symmetry Breaking Dichotomy (`sigmoid_symmetry_defect_exact`,
       `sigmoid_symmetry_iff_gamma_zero`):
         `f_γ(w) + f_γ(w⁻¹) - 6 = -4 γ w (γ w + w² + 1) / ((γ + w² + w)(γ w² + w + 1))`,
       proving point-reflection symmetry holds on `ℝ` if and only if `γ = 0`.
    3. Exact Critical Double-Pole Cutoff at `γ = 1/4` (`critical_quarter_double_pole_and_inflection`):
       * `D_{1/4}(w) = (w + 2)² / 4`, giving `f_{1/4}(z) = 1 + 16 / (2 + e^(-z))²`;
       * Inflection cubic factors identically as `-(w - 1)(w + 2)² / 4`, forcing
         `z_inf = 0` even while height symmetry is broken (`f_{1/4}(0) = 25/9 ≠ 3`);
       * Low-dimensional monotonicity mechanism breaks at `γ = 1/4`: peak slope
         `f'_{1/4}(0) = 32/27 > 1`.
    4. Global Certified Fixed-Point Theorem Past the Symmetry-Breaking Cutoff
       (`T_FP_REAL_gamma_quarter_interval_verified`):
       using a 10-term Taylor floor (`130 < exp(159/32)`) + a 2-stage bootstrap
       (`y ∈ (1, 5) ⇒ y > 34/9 > 3 ⇒ f'_{1/4}(y) < 1/2`) that jumps past the
       non-monotone zone near `0`, proves existence and GLOBAL uniqueness on all of `ℝ`
       of `x* = f_{1/4}(x*)` with certified enclosure `159/32 < x* < 5` and certified
       Darboux transversality gaps `63/65 < 1 - f'_{1/4}(x*)` and `63/65 < dg_{1/4}(x*)`.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib

open scoped BigOperators

namespace SigmoidSymmetryBreakingBridge

/-! ============================================================================
    SECTION 1 — UNIVERSAL GENERALIZED DARBOUX BRIDGE & SYMMETRY DICHOTOMY
    ============================================================================ -/

section AlgebraicBridge

variable {K : Type*} [Field K]

/-- Quadratic exponential denominator `D_γ(w) = 1 + w + γ w²`. -/
def denomG (γ w : K) : K := 1 + w + γ * w ^ 2

/-- Derivative `D_γ'(w) = 1 + 2 γ w`. -/
def dDenomG (γ w : K) : K := 1 + 2 * γ * w

/-- Generalized symmetry-broken sigmoid `f_γ(w) = 1 + 4 / (1 + w + γ w²)`. -/
def sigG (γ w : K) : K := 1 + 4 / denomG γ w

/-- Exact `z`-derivative `-w · d/dw f_γ(w) = 4 w (1 + 2 γ w) / (1 + w + γ w²)²`. -/
def dSigG (γ w : K) : K := 4 * w * dDenomG γ w / denomG γ w ^ 2

/-- Cleared-denominator entire intersection function `g_γ(P, w) = (P - 1)(w + γ w²) + (P - 5)`. -/
def interEntireG (γ P w : K) : K := (P - 1) * (w + γ * w ^ 2) + (P - 5)

/-- Exact `z`-derivative `dg_γ = D_γ · dP - (P - 1) · w · D_γ'`. -/
def dInterEntireG (γ P dP w : K) : K :=
  denomG γ w * dP - (P - 1) * (w * dDenomG γ w)

/-- **Theorem 1 (Universal Generalized Darboux Bridge over ANY Field `K`):**
    Whenever `D_γ(w) ≠ 0`:
      1. `P = sigG γ w ↔ interEntireG γ P w = 0`;
      2. Exact off-root Darboux decomposition:
         `dInterEntireG γ P dP w = denomG γ w * (dP - dSigG γ w) - (w * dDenomG γ w / denomG γ w) * interEntireG γ P w`;
      3. At any root (`interEntireG γ P w = 0`), `dInterEntireG γ P dP w = denomG γ w * (dP - dSigG γ w)`. -/
theorem generalized_darboux_bridge (γ P dP w : K) (hD : denomG γ w ≠ 0) :
    (P = sigG γ w ↔ interEntireG γ P w = 0) ∧
    dInterEntireG γ P dP w =
      denomG γ w * (dP - dSigG γ w) -
        (w * dDenomG γ w / denomG γ w) * interEntireG γ P w ∧
    (interEntireG γ P w = 0 → dInterEntireG γ P dP w = denomG γ w * (dP - dSigG γ w)) := by
  have h1 : P = sigG γ w ↔ interEntireG γ P w = 0 := by
    set D : K := denomG γ w
    have hsub : w + γ * w ^ 2 = D - 1 := by dsimp only [D, denomG]; ring
    unfold sigG interEntireG
    change P = 1 + 4 / D ↔ (P - 1) * (w + γ * w ^ 2) + (P - 5) = 0
    rw [hsub]
    constructor
    · intro hP
      rw [hP]
      have hmul : (1 + 4 / D - 1) * (D - 1) + (1 + 4 / D - 5) = (4 / D) * D - 4 := by ring
      rw [hmul, div_mul_cancel₀ 4 hD, sub_self]
    · intro hg
      have hmul : (P - 1) * D = 4 := by linear_combination hg
      have hdiv : P - 1 = 4 / D := (eq_div_iff hD).mpr hmul
      linear_combination hdiv
  have h2 : dInterEntireG γ P dP w =
      denomG γ w * (dP - dSigG γ w) -
        (w * dDenomG γ w / denomG γ w) * interEntireG γ P w := by
    set D : K := denomG γ w
    set D' : K := dDenomG γ w
    have hsub : w + γ * w ^ 2 = D - 1 := by dsimp only [D, denomG]; ring
    unfold dInterEntireG dSigG interEntireG
    change D * dP - (P - 1) * (w * D') =
      D * (dP - 4 * w * D' / D ^ 2) - (w * D' / D) * ((P - 1) * (w + γ * w ^ 2) + (P - 5))
    rw [hsub]
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
    have hc1 : D * (4 * w * D' / D ^ 2) * D = 4 * w * D' := by
      have : D * (4 * w * D' / D ^ 2) * D = (4 * w * D' / D ^ 2) * D ^ 2 := by ring
      rw [this, div_mul_cancel₀ _ hD2]
    have hc2 : (w * D' / D) * ((P - 1) * (D - 1) + (P - 5)) * D =
        (w * D') * ((P - 1) * (D - 1) + (P - 5)) := by
      have : (w * D' / D) * ((P - 1) * (D - 1) + (P - 5)) * D =
          ((w * D') / D * D) * ((P - 1) * (D - 1) + (P - 5)) := by ring
      rw [this, div_mul_cancel₀ _ hD]
    apply mul_right_cancel₀ hD
    have hrhs : (D * (dP - 4 * w * D' / D ^ 2) - (w * D' / D) * ((P - 1) * (D - 1) + (P - 5))) * D =
        D * dP * D - D * (4 * w * D' / D ^ 2) * D - (w * D' / D) * ((P - 1) * (D - 1) + (P - 5)) * D := by ring
    rw [hrhs, hc1, hc2]
    ring
  refine ⟨h1, h2, fun hg => ?_⟩
  rw [h2, hg, mul_zero, sub_zero]

/-- **Theorem 2A (Exact Self-Symmetry Defect Identity over ANY Field `K`):**
    Measures the exact failure of `f_γ(z) + f_γ(-z) = 6` in terms of `w = e^(-z)`. -/
theorem sigmoid_symmetry_defect_exact (γ w : K)
    (hw : w ≠ 0) (hD1 : denomG γ w ≠ 0) (hD2 : denomG γ w⁻¹ ≠ 0) :
    sigG γ w + sigG γ w⁻¹ - 6 =
      -(4 * γ * w * (γ * w + w ^ 2 + 1)) /
        ((γ + w ^ 2 + w) * (γ * w ^ 2 + w + 1)) := by
  set D1 : K := 1 + w + γ * w ^ 2
  set D2 : K := γ + w ^ 2 + w
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hD2_eq : denomG γ w⁻¹ = D2 / w ^ 2 := by
    apply mul_right_cancel₀ hw2
    rw [div_mul_cancel₀ _ hw2]
    unfold denomG
    have h1 : (1 + w⁻¹ + γ * w⁻¹ ^ 2) * w ^ 2 =
        w ^ 2 + (w⁻¹ * w) * w + γ * (w⁻¹ * w) ^ 2 := by ring
    rw [h1, inv_mul_cancel₀ hw]
    dsimp only [D2]; ring
  have hD2' : D2 ≠ 0 := by
    intro h0; apply hD2; rw [hD2_eq, h0, zero_div]
  have hD1' : D1 ≠ 0 := hD1
  unfold sigG
  rw [hD2_eq, div_div_eq_mul_div]
  change (1 + 4 / D1) + (1 + 4 * w ^ 2 / D2) - 6 =
    -(4 * γ * w * (γ * w + w ^ 2 + 1)) / (D2 * (γ * w ^ 2 + w + 1))
  have hD1_comm : γ * w ^ 2 + w + 1 = D1 := by dsimp only [D1]; ring
  rw [hD1_comm]
  have hprod : D2 * D1 ≠ 0 := mul_ne_zero hD2' hD1'
  apply mul_right_cancel₀ hprod
  rw [div_mul_cancel₀ _ hprod]
  have hc1 : (4 / D1) * (D2 * D1) = 4 * D2 := by
    have : (4 / D1) * (D2 * D1) = (4 / D1 * D1) * D2 := by ring
    rw [this, div_mul_cancel₀ _ hD1']
  have hc2 : (4 * w ^ 2 / D2) * (D2 * D1) = 4 * w ^ 2 * D1 := by
    have : (4 * w ^ 2 / D2) * (D2 * D1) = (4 * w ^ 2 / D2 * D2) * D1 := by ring
    rw [this, div_mul_cancel₀ _ hD2']
  have hexp : ((1 + 4 / D1) + (1 + 4 * w ^ 2 / D2) - 6) * (D2 * D1) =
      (4 / D1) * (D2 * D1) + (4 * w ^ 2 / D2) * (D2 * D1) - 4 * (D2 * D1) := by ring
  rw [hexp, hc1, hc2]
  dsimp only [D1, D2]
  ring

/-- **Theorem 2B (Real Symmetry-Breaking Dichotomy):**
    For `γ ≥ 0` and any `w > 0`, `f_γ(w) + f_γ(w⁻¹) = 6 ↔ γ = 0`! -/
theorem sigmoid_symmetry_iff_gamma_zero {γ w : ℝ} (hγ : 0 ≤ γ) (hw : 0 < w) :
    sigG γ w + sigG γ w⁻¹ = 6 ↔ γ = 0 := by
  have hw_ne : w ≠ 0 := ne_of_gt hw
  have hD1_pos : 0 < denomG γ w := by unfold denomG; positivity
  have hD2_pos : 0 < denomG γ w⁻¹ := by unfold denomG; positivity
  have hden_pos : 0 < (γ + w ^ 2 + w) * (γ * w ^ 2 + w + 1) := by positivity
  have hdef := sigmoid_symmetry_defect_exact γ w hw_ne (ne_of_gt hD1_pos) (ne_of_gt hD2_pos)
  constructor
  · intro hsym
    have hzero : -(4 * γ * w * (γ * w + w ^ 2 + 1)) /
        ((γ + w ^ 2 + w) * (γ * w ^ 2 + w + 1)) = 0 := by
      rw [← hdef, hsym, sub_self]
    have hnum : 4 * γ * w * (γ * w + w ^ 2 + 1) = 0 := by
      have h1 := (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hden_pos)
      linarith
    have hpos_rest : 0 < w * (γ * w + w ^ 2 + 1) := by positivity
    nlinarith
  · rintro rfl
    have hzero : sigG (0 : ℝ) w + sigG (0 : ℝ) w⁻¹ - 6 = 0 := by
      rw [hdef]; simp
    linarith

/-- **Theorem 3 (Exact Critical Double-Pole Cutoff at `γ = 1/4`):**
    1. `D_{1/4}(w) = (w + 2)² / 4` (double pole at `w = -2`, i.e., `z = -ln 2 + iπ`);
    2. `f_{1/4}(w) = 1 + 16 / (2 + w)²` and `df_{1/4}(w) = 32 w / (2 + w)³`;
    3. The inflection cubic `-4 γ² w³ - 3 γ w² + (4 γ - 1) w + 1` factors at `γ = 1/4`
       as `-(w - 1)(w + 2)² / 4`, locking `z_inf = 0` (`w = 1`) while breaking height
       symmetry (`f_{1/4}(1) = 25/9 ≠ 3`) and breaking global contractivity
       (`df_{1/4}(1) = 32/27 > 1`). -/
theorem critical_quarter_double_pole_and_inflection (w : ℝ) (hw : 2 + w ≠ 0) :
    denomG (1 / 4 : ℝ) w = (2 + w) ^ 2 / 4 ∧
    sigG (1 / 4 : ℝ) w = 1 + 16 / (2 + w) ^ 2 ∧
    dSigG (1 / 4 : ℝ) w = 32 * w / (2 + w) ^ 3 ∧
    (-(4 * (1 / 4 : ℝ) ^ 2 * w ^ 3) - 3 * (1 / 4 : ℝ) * w ^ 2 +
      (4 * (1 / 4 : ℝ) - 1) * w + 1) = -((w - 1) * (w + 2) ^ 2 / 4) ∧
    sigG (1 / 4 : ℝ) 1 = 25 / 9 ∧
    dSigG (1 / 4 : ℝ) 1 = 32 / 27 := by
  have hD : denomG (1 / 4 : ℝ) w = (2 + w) ^ 2 / 4 := by unfold denomG; ring
  have hD_ne : denomG (1 / 4 : ℝ) w ≠ 0 := by rw [hD]; positivity
  refine ⟨hD, ?_, ?_, by ring, ?_, ?_⟩
  · unfold sigG; rw [hD]; field_simp [hw]; ring
  · unfold dSigG dDenomG; rw [hD]; field_simp [hw]; ring
  · unfold sigG denomG; norm_num
  · unfold dSigG denomG dDenomG; norm_num

end AlgebraicBridge

/-! ============================================================================
    SECTION 2 — CERTIFIED REAL FIXED POINT AT THE CRITICAL CUTOFF `γ = 1/4`
                (TWO-STAGE BOOTSTRAP PAST THE NON-MONOTONE SYMMETRY-BREAKING ZONE)
    ============================================================================ -/

section CriticalQuarterRealFixedPoint

/-- Real critical double-pole sigmoid `f_{1/4}(x) = 1 + 4 / (1 + e^(-x) + (1/4) e^(-2x))`. -/
noncomputable def fQuarterReal (x : ℝ) : ℝ := sigG (1 / 4 : ℝ) (Real.exp (-x))

/-- Exact real derivative `f'_{1/4}(x) = 32 e^(-x) / (2 + e^(-x))³`. -/
noncomputable def dfQuarterReal (x : ℝ) : ℝ := dSigG (1 / 4 : ℝ) (Real.exp (-x))

/-- Real entire fixed-point function `g_{1/4}(x) = interEntireG (1/4) x (e^(-x))`. -/
noncomputable def gQuarterReal (x : ℝ) : ℝ := interEntireG (1 / 4 : ℝ) x (Real.exp (-x))

/-- Exact real derivative `dg_{1/4}(x) = dInterEntireG (1/4) x 1 (e^(-x))`. -/
noncomputable def dgQuarterReal (x : ℝ) : ℝ := dInterEntireG (1 / 4 : ℝ) x 1 (Real.exp (-x))

private lemma fQuarterReal_eq (x : ℝ) :
    fQuarterReal x = 1 + 16 / (2 + Real.exp (-x)) ^ 2 := by
  unfold fQuarterReal
  exact (critical_quarter_double_pole_and_inflection (Real.exp (-x)) (by positivity)).2.1

private lemma dfQuarterReal_eq (x : ℝ) :
    dfQuarterReal x = 32 * Real.exp (-x) / (2 + Real.exp (-x)) ^ 3 := by
  unfold dfQuarterReal
  exact (critical_quarter_double_pole_and_inflection (Real.exp (-x)) (by positivity)).2.2.1

private lemma gQuarterReal_eq (x : ℝ) :
    gQuarterReal x = ((x - 1) * (2 + Real.exp (-x)) ^ 2 - 16) / 4 := by
  unfold gQuarterReal interEntireG; ring

theorem hasDerivAt_fQuarterReal (x : ℝ) :
    HasDerivAt fQuarterReal (dfQuarterReal x) x := by
  have hfn : fQuarterReal = fun t : ℝ => 1 + 16 / (2 + Real.exp (-t)) ^ 2 :=
    funext fQuarterReal_eq
  rw [hfn, dfQuarterReal_eq]
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id' x).neg
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
    (Real.hasDerivAt_exp (-x)).comp x hneg
  have hden : HasDerivAt (fun t : ℝ => (2 + Real.exp (-t)) ^ 2)
      ((2 : ℕ) * (2 + Real.exp (-x)) ^ (2 - 1) * (Real.exp (-x) * -1)) x :=
    (hexp.const_add 2).pow 2
  have hdiv := ((hasDerivAt_const x (16 : ℝ)).div hden (by positivity)).const_add 1
  refine hdiv.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem hasDerivAt_gQuarterReal (x : ℝ) :
    HasDerivAt gQuarterReal (dgQuarterReal x) x := by
  have hfn : gQuarterReal = fun t : ℝ => ((t - 1) * (2 + Real.exp (-t)) ^ 2 - 16) / 4 :=
    funext gQuarterReal_eq
  rw [hfn]
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id' x).neg
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
    (Real.hasDerivAt_exp (-x)).comp x hneg
  have hsq : HasDerivAt (fun t : ℝ => (2 + Real.exp (-t)) ^ 2)
      ((2 : ℕ) * (2 + Real.exp (-x)) ^ (2 - 1) * (Real.exp (-x) * -1)) x :=
    (hexp.const_add 2).pow 2
  have hmul := ((hasDerivAt_id' x).sub_const 1).mul hsq
  have hsub := (hmul.sub_const 16).div_const 4
  refine hsub.congr_deriv ?_
  unfold dgQuarterReal dInterEntireG denomG dDenomG
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- 10-term exact rational Taylor floor: `130 < exp(159/32)`. -/
private lemma exp_159_div_32_gt_130 : (130 : ℝ) < Real.exp (159 / 32 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 159 / 32) 10
  have hval : (130 : ℝ) < ∑ i ∈ Finset.range 10, (159 / 32 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  linarith

/-- Certified exponential decay on `[159/32, ∞)`: `exp(-x) < 1/130`. -/
private lemma exp_neg_lt_inv130 {x : ℝ} (hx : (159 / 32 : ℝ) ≤ x) :
    Real.exp (-x) < (1 / 130 : ℝ) := by
  have hexp : (130 : ℝ) < Real.exp x :=
    lt_of_lt_of_le exp_159_div_32_gt_130 (Real.exp_le_exp.mpr hx)
  have hmul : (130 : ℝ) * Real.exp (-x) < Real.exp x * Real.exp (-x) :=
    mul_lt_mul_of_pos_right hexp (Real.exp_pos (-x))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

/-- Two-stage bootstrap past the non-monotone symmetry-breaking zone:
    EVERY real fixed point `y = f_{1/4}(y)` automatically satisfies `3 < y < 5`! -/
private lemma fixedPoint_quarter_gt_three {y : ℝ} (hy : y = fQuarterReal y) :
    (3 : ℝ) < y ∧ y < 5 := by
  have hw_pos : 0 < Real.exp (-y) := Real.exp_pos (-y)
  have hfy := fQuarterReal_eq y
  have hy_gt1 : (1 : ℝ) < y := by
    rw [hy, hfy]
    have : (0 : ℝ) < 16 / (2 + Real.exp (-y)) ^ 2 := by positivity
    linarith
  have hy_lt5 : y < 5 := by
    rw [hy, hfy]
    have h4 : (4 : ℝ) < (2 + Real.exp (-y)) ^ 2 := by nlinarith
    have hdiv : 16 / (2 + Real.exp (-y)) ^ 2 < 4 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  -- Stage 1: y > 1 => exp(y) > 5/2 => exp(-y) < 2/5
  have hexp1 : (5 / 2 : ℝ) < Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ y) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    have hquad : (5 / 2 : ℝ) < 1 + y + y ^ 2 / 2 := by nlinarith
    norm_num at hsum
    linarith
  have hw_lt : Real.exp (-y) < (2 / 5 : ℝ) := by
    have hmul : (5 / 2 : ℝ) * Real.exp (-y) < Real.exp y * Real.exp (-y) :=
      mul_lt_mul_of_pos_right hexp1 hw_pos
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  -- Stage 2: exp(-y) < 2/5 => 2 + exp(-y) < 12/5 => y = f_{1/4}(y) > 34/9 > 3!
  have hy_gt3 : (3 : ℝ) < y := by
    rw [hy, hfy]
    have hden_lt : (2 + Real.exp (-y)) ^ 2 < (12 / 5 : ℝ) ^ 2 := by nlinarith
    have hdiv : (25 / 9 : ℝ) < 16 / (2 + Real.exp (-y)) ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  exact ⟨hy_gt3, hy_lt5⟩

/-- Strict monotonicity of `x ↦ x - f_{1/4}(x)` on `(3, ∞)` (safely past the `f'_{1/4}(0) = 32/27 > 1` zone). -/
private lemma sub_fQuarterReal_strictMonoOn_Ioi3 :
    StrictMonoOn (fun x : ℝ => x - fQuarterReal x) (Set.Ioi (3 : ℝ)) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t - fQuarterReal t) (1 - dfQuarterReal x) x :=
    fun x => (hasDerivAt_id x).sub (hasDerivAt_fQuarterReal x)
  have hcont : Continuous (fun t : ℝ => t - fQuarterReal t) :=
    continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi (3 : ℝ)) hcont.continuousOn ?_
  intro x hx
  rw [interior_Ioi, Set.mem_Ioi] at hx
  rw [(hderiv x).deriv, dfQuarterReal_eq]
  have hexp8 : (8 : ℝ) < Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ x) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    have hquad : (8 : ℝ) < 1 + x + x ^ 2 / 2 := by nlinarith
    norm_num at hsum
    linarith
  have hw_lt : Real.exp (-x) < (1 / 8 : ℝ) := by
    have hmul : (8 : ℝ) * Real.exp (-x) < Real.exp x * Real.exp (-x) :=
      mul_lt_mul_of_pos_right hexp8 (Real.exp_pos (-x))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hpow : (8 : ℝ) < (2 + Real.exp (-x)) ^ 3 := by
    have hpos := Real.exp_pos (-x)
    nlinarith [sq_nonneg (Real.exp (-x))]
  have hfrac : 32 * Real.exp (-x) / (2 + Real.exp (-x)) ^ 3 < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  linarith

/-- **Theorem 4 (MAIN THEOREM — Interval-Verified Global Fixed Point at the Critical
    Symmetry-Breaking Double-Pole Cutoff `γ = 1/4`):**
    There exists a UNIQUE real `x*` on ALL of `ℝ` with `x* = f_{1/4}(x*)`, satisfying:
      1. Certified sharp enclosure `159/32 < x* < 5`;
      2. Exact root equivalence `g_{1/4}(x*) = 0`;
      3. Exact generalized Darboux identity `dg_{1/4}(x*) = D_{1/4}(e^(-x*)) · (1 - f'_{1/4}(x*))`;
      4. Certified Darboux transversality gaps `63/65 < 1 - f'_{1/4}(x*)` and `63/65 < dg_{1/4}(x*)`. -/
theorem T_FP_REAL_gamma_quarter_interval_verified :
    ∃! x : ℝ, x = fQuarterReal x ∧
      (159 / 32 : ℝ) < x ∧ x < 5 ∧
      gQuarterReal x = 0 ∧
      dgQuarterReal x = denomG (1 / 4 : ℝ) (Real.exp (-x)) * (1 - dfQuarterReal x) ∧
      (63 / 65 : ℝ) < 1 - dfQuarterReal x ∧
      (63 / 65 : ℝ) < dgQuarterReal x := by
  have ha_neg : gQuarterReal (159 / 32 : ℝ) < 0 := by
    rw [gQuarterReal_eq]
    have hw_pos : 0 < Real.exp (-(159 / 32 : ℝ)) := Real.exp_pos _
    have hw_lt : Real.exp (-(159 / 32 : ℝ)) < (1 / 130 : ℝ) := exp_neg_lt_inv130 le_rfl
    have hsq : (2 + Real.exp (-(159 / 32 : ℝ))) ^ 2 < (2 + (1 / 130 : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hb_pos : 0 < gQuarterReal 5 := by
    rw [gQuarterReal_eq]
    have hw_pos : 0 < Real.exp (-5 : ℝ) := Real.exp_pos _
    nlinarith
  have hg_cont : Continuous gQuarterReal :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gQuarterReal x).continuousAt
  have hivt := intermediate_value_Icc (by norm_num : (159 / 32 : ℝ) ≤ 5) hg_cont.continuousOn
  obtain ⟨x0, hx0_icc, hgx0⟩ := hivt ⟨ha_neg.le, hb_pos.le⟩
  have hxa : (159 / 32 : ℝ) < x0 := lt_of_le_of_ne hx0_icc.1 fun h => by rw [← h] at hgx0; linarith
  have hxb : x0 < 5 := lt_of_le_of_ne hx0_icc.2 fun h => by rw [h] at hgx0; linarith
  have hD_pos : 0 < denomG (1 / 4 : ℝ) (Real.exp (-x0)) := by
    unfold denomG; positivity
  have hbridge := generalized_darboux_bridge (1 / 4 : ℝ) x0 1 (Real.exp (-x0)) (ne_of_gt hD_pos)
  have hfx0 : x0 = fQuarterReal x0 := hbridge.1.mpr hgx0
  have hdg_eq : dgQuarterReal x0 = denomG (1 / 4 : ℝ) (Real.exp (-x0)) * (1 - dfQuarterReal x0) :=
    hbridge.2.2 hgx0
  have hgap : (63 / 65 : ℝ) < 1 - dfQuarterReal x0 := by
    rw [dfQuarterReal_eq]
    have hw_pos : 0 < Real.exp (-x0) := Real.exp_pos (-x0)
    have hw_lt : Real.exp (-x0) < (1 / 130 : ℝ) := exp_neg_lt_inv130 hx0_icc.1
    have hpow : (8 : ℝ) < (2 + Real.exp (-x0)) ^ 3 := by
      nlinarith [sq_nonneg (Real.exp (-x0))]
    have hfrac : 32 * Real.exp (-x0) / (2 + Real.exp (-x0)) ^ 3 < (2 / 65 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hdg_gap : (63 / 65 : ℝ) < dgQuarterReal x0 := by
    rw [hdg_eq]
    have hD_gt1 : (1 : ℝ) < denomG (1 / 4 : ℝ) (Real.exp (-x0)) := by
      unfold denomG; have hpos := Real.exp_pos (-x0); nlinarith
    nlinarith
  refine ⟨x0, ⟨hfx0, hxa, hxb, hgx0, hdg_eq, hgap, hdg_gap⟩, ?_⟩
  rintro y ⟨hfy, -, -, -, -, -, -⟩
  have hy3 : y ∈ Set.Ioi (3 : ℝ) := (fixedPoint_quarter_gt_three hfy).1
  have hx3 : x0 ∈ Set.Ioi (3 : ℝ) := by show (3 : ℝ) < x0; linarith
  exact sub_fQuarterReal_strictMonoOn_Ioi3.injOn hy3 hx3 (by linarith)

end CriticalQuarterRealFixedPoint

end SigmoidSymmetryBreakingBridge

#print axioms SigmoidSymmetryBreakingBridge.generalized_darboux_bridge
#print axioms SigmoidSymmetryBreakingBridge.sigmoid_symmetry_defect_exact
#print axioms SigmoidSymmetryBreakingBridge.sigmoid_symmetry_iff_gamma_zero
#print axioms SigmoidSymmetryBreakingBridge.critical_quarter_double_pole_and_inflection
#print axioms SigmoidSymmetryBreakingBridge.T_FP_REAL_gamma_quarter_interval_verified
