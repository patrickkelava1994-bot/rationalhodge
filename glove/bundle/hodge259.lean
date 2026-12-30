/-!
  hodge259.lean
  -----------------------------------------------------------------------------
  Differential-Algebraic Sigmoid, Phase Reconstruction & Julia Monodromy

  Self-contained Lean 4 / Mathlib certificate seed for the hodge259 experiment.

  Scope of the formal certificate:
    1. Exact cleared-denominator differential identity for
         S(z) = 1 + 4 / (1 + beta*exp(-z) + gamma*exp(-2z)).
       The theorem is stated in the w = exp(-z) coordinate, with the chain-rule
       slope S'(z) = 4*w*(beta + 2*gamma*w)/(1 + beta*w + gamma*w^2)^2.
    2. Three-point uniqueness for recovering the coefficients of a quadratic
       P'(X) from exact phase-gradient samples.
    3. Exact rational critical-orbit values for
         R(w) = 1 + 8/(w^2 + 2*w + 2),
       entering the trapping interval [3/2, 211/100].
    4. Invariance of that interval and the uniform derivative bound
         |R'(x)| <= 640/841 < 1.
       By the real mean-value theorem, this derivative estimate gives a
       contraction on the trapping interval.
    5. The reciprocal chart at infinity, showing R(infinity)=1 and a
       quadratic (critical) contact in the local coordinate t=1/w.

  Deliberate boundary:
    - This file does NOT claim a certified Hausdorff dimension for the Julia set.
    - The Python inverse-branch portrait is numerical.
    - The Hodge-class/algebraic-cycle reconstruction is not asserted here.

  Axiom target: standard Mathlib axioms only; no sorry/native_decide/custom axioms.
-/

import Mathlib

open Filter Topology

namespace Hodge259

/-! ========================================================================
    I. THE ASYMMETRIC SIGMOID AND ITS ALGEBRAIC DIFFERENTIAL CONSTRAINT
    ======================================================================== -/

/-- The quadratic denominator in the w = exp(-z) coordinate. -/
def sigmoidDenom {K : Type*} [CommRing K] (beta gamma w : K) : K :=
  1 + beta * w + gamma * w ^ 2

/-- The sigmoid offset u = S - 1 = 4/D. -/
def sigmoidOffset {K : Type*} [Field K] (beta gamma w : K) : K :=
  4 / sigmoidDenom beta gamma w

/-- The z-derivative of S, after substituting w = exp(-z). -/
def sigmoidZSlope {K : Type*} [Field K] (beta gamma w : K) : K :=
  4 * w * (beta + 2 * gamma * w) / (sigmoidDenom beta gamma w) ^ 2

/--
Exact polynomial differential relation for the two-parameter sigmoid.
For u = S-1 and v = dS/dz, eliminate w from
  u = 4/(1+beta*w+gamma*w^2),
  v = 4*w*(beta+2*gamma*w)/(1+beta*w+gamma*w^2)^2.
The result is polynomial in u and v; no exponential remains.
-/
theorem sigmoid_differential_algebraic_identity
    (beta gamma w : ℂ)
    (hD : sigmoidDenom beta gamma w ≠ 0) :
    beta ^ 2 * (sigmoidOffset beta gamma w) ^ 2 *
        ((sigmoidOffset beta gamma w) ^ 2 - 4 * sigmoidOffset beta gamma w +
          4 * sigmoidZSlope beta gamma w) =
      4 * gamma *
        (4 * sigmoidOffset beta gamma w - (sigmoidOffset beta gamma w) ^ 2 -
          2 * sigmoidZSlope beta gamma w) ^ 2 := by
  unfold sigmoidOffset sigmoidZSlope sigmoidDenom
  field_simp [hD]
  ring

/-- The split-vortex specialization beta=1, gamma=1/2. -/
theorem split_vortex_differential_algebraic_identity (w : ℂ)
    (hD : 1 + w + (1 / 2 : ℂ) * w ^ 2 ≠ 0) :
    (sigmoidOffset (1 : ℂ) (1 / 2 : ℂ) w) ^ 2 *
        ((sigmoidOffset 1 (1 / 2 : ℂ) w) ^ 2 -
          4 * sigmoidOffset 1 (1 / 2 : ℂ) w +
          4 * sigmoidZSlope 1 (1 / 2 : ℂ) w) =
      2 * (4 * sigmoidOffset 1 (1 / 2 : ℂ) w -
          (sigmoidOffset 1 (1 / 2 : ℂ) w) ^ 2 -
          2 * sigmoidZSlope 1 (1 / 2 : ℂ) w) ^ 2 := by
  have h := sigmoid_differential_algebraic_identity 1 (1 / 2 : ℂ) w hD
  norm_num at h ⊢
  exact h

/-! ========================================================================
    II. PHASE-GRADIENT DATA DETERMINE P' (BOUNDED DEGREE)
    ======================================================================== -/

/--
If three distinct complex sample locations annihilate a quadratic, all three
coefficients vanish. This is the exact uniqueness statement behind recovering
P'(X) = c₀ + c₁ X + c₂ X² from three exact values.
-/
theorem quadratic_coefficient_reconstruction_unique
    (x₁ x₂ x₃ c₀ c₁ c₂ : ℂ)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (h1 : c₀ + c₁ * x₁ + c₂ * x₁ ^ 2 = 0)
    (h2 : c₀ + c₁ * x₂ + c₂ * x₂ ^ 2 = 0)
    (h3 : c₀ + c₁ * x₃ + c₂ * x₃ ^ 2 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h12prod : (x₁ - x₂) * (c₁ + c₂ * (x₁ + x₂)) = 0 := by
    linear_combination h1 - h2
  have h13prod : (x₁ - x₃) * (c₁ + c₂ * (x₁ + x₃)) = 0 := by
    linear_combination h1 - h3
  have h12lin : c₁ + c₂ * (x₁ + x₂) = 0 :=
    (mul_eq_zero.mp h12prod).resolve_left (sub_ne_zero.mpr h12)
  have h13lin : c₁ + c₂ * (x₁ + x₃) = 0 :=
    (mul_eq_zero.mp h13prod).resolve_left (sub_ne_zero.mpr h13)
  have h23prod : c₂ * (x₂ - x₃) = 0 := by
    linear_combination h12lin - h13lin
  have hc2 : c₂ = 0 :=
    (mul_eq_zero.mp h23prod).resolve_right (sub_ne_zero.mpr h23)
  have hc1 : c₁ = 0 := by
    rw [hc2, mul_zero, add_zero] at h12lin
    exact h12lin
  have hc0 : c₀ = 0 := by
    rw [hc1, hc2] at h1
    simpa using h1
  exact ⟨hc0, hc1, hc2⟩

/-! ========================================================================
    III. THE SPLIT-VORTEX RATIONAL MAP
    ======================================================================== -/

/-- Rational map in the w-plane for beta=1, gamma=1/2. -/
def splitRationalMap {K : Type*} [Field K] (w : K) : K :=
  1 + 8 / (w ^ 2 + 2 * w + 2)

/-- The denominator is positive on the real axis. -/
lemma splitRationalMap_denominator_pos (x : ℝ) :
    0 < x ^ 2 + 2 * x + 2 := by
  nlinarith [sq_nonneg (x + 1)]

/-- The derivative supplied by the quotient rule. -/
def splitRationalMapDeriv (x : ℝ) : ℝ :=
  -16 * (x + 1) / (x ^ 2 + 2 * x + 2) ^ 2

/-- Exact real derivative formula for the rational map. -/
theorem hasDerivAt_splitRationalMap (x : ℝ) :
    HasDerivAt splitRationalMap (splitRationalMapDeriv x) x := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1 <;> simp
  have hlin : HasDerivAt (fun t : ℝ => 2 * t + 2) 2 x := by
    convert ((hasDerivAt_id x).const_mul 2).const_add 2 using 1 <;> ring
  have hD : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * t + 2) (2 * x + 2) x := by
    convert hsq.add hlin using 1 <;> ring
  have hDpos := splitRationalMap_denominator_pos x
  have hDne : x ^ 2 + 2 * x + 2 ≠ 0 := ne_of_gt hDpos
  have hquot := (hasDerivAt_const x (8 : ℝ)).div hD hDne
  have hsum := hquot.const_add 1
  have hfun : splitRationalMap = fun t : ℝ => 1 + 8 / (t ^ 2 + 2 * t + 2) := by
    funext t
    rfl
  rw [hfun]
  refine hsum.congr_deriv ?_
  unfold splitRationalMapDeriv
  field_simp [hDne]
  ring

/-- The local reciprocal chart t=1/w extends R continuously across w=infinity. -/
def splitReciprocalChart (t : ℝ) : ℝ :=
  1 + 8 * t ^ 2 / (1 + 2 * t + 2 * t ^ 2)

theorem reciprocal_chart_at_infinity : splitReciprocalChart 0 = 1 := by
  norm_num [splitReciprocalChart]

theorem reciprocal_chart_matches_map {t : ℝ} (ht : t ≠ 0) :
    splitRationalMap t⁻¹ = splitReciprocalChart t := by
  unfold splitRationalMap splitReciprocalChart
  field_simp [ht]
  ring

theorem reciprocal_chart_has_quadratic_contact (t : ℝ) :
    splitReciprocalChart t - splitReciprocalChart 0 =
      8 * t ^ 2 / (1 + 2 * t + 2 * t ^ 2) := by
  rw [reciprocal_chart_at_infinity]
  unfold splitReciprocalChart
  ring

/-- The finite critical point is exactly w=-1. -/
theorem finite_critical_point_minus_one : splitRationalMapDeriv (-1) = 0 := by
  norm_num [splitRationalMapDeriv]

/-! ========================================================================
    IV. EXACT CRITICAL-ORBIT CERTIFICATES
    ======================================================================== -/

theorem orbit_from_one_step1 : splitRationalMap (1 : ℚ) = 13 / 5 := by
  norm_num [splitRationalMap]

theorem orbit_from_one_step2 : splitRationalMap (13 / 5 : ℚ) = 549 / 349 := by
  norm_num [splitRationalMap]

theorem critical_orbit_from_infinity_enters_interval :
    (3 / 2 : ℚ) < splitRationalMap (splitRationalMap 1) ∧
    splitRationalMap (splitRationalMap 1) < 211 / 100 := by
  norm_num [splitRationalMap]

theorem orbit_from_minus_one_step1 : splitRationalMap (-1 : ℚ) = 9 := by
  norm_num [splitRationalMap]

theorem orbit_from_minus_one_step2 : splitRationalMap (9 : ℚ) = 109 / 101 := by
  norm_num [splitRationalMap]

theorem orbit_from_minus_one_step3 :
    splitRationalMap (109 / 101 : ℚ) = 135909 / 54301 := by
  norm_num [splitRationalMap]

theorem orbit_from_minus_one_step4 :
    splitRationalMap (135909 / 54301 : ℚ) = 62717231509 / 39128442701 := by
  norm_num [splitRationalMap]

theorem critical_orbit_from_minus_one_enters_interval :
    (3 / 2 : ℚ) < splitRationalMap (splitRationalMap (splitRationalMap (splitRationalMap (-1)))) ∧
    splitRationalMap (splitRationalMap (splitRationalMap (splitRationalMap (-1)))) < 211 / 100 := by
  norm_num [splitRationalMap]

/-! ========================================================================
    V. INVARIANT INTERVAL AND UNIFORM CONTRACTION DERIVATIVE BOUND
    ======================================================================== -/

/-- The interval [3/2, 211/100] is forward invariant under R. -/
theorem splitRationalMap_maps_trapping_interval {x : ℝ}
    (hx : x ∈ Set.Icc (3 / 2 : ℝ) (211 / 100)) :
    splitRationalMap x ∈ Set.Icc (3 / 2 : ℝ) (211 / 100) := by
  have hxlo : (3 / 2 : ℝ) ≤ x := hx.1
  have hxhi : x ≤ (211 / 100 : ℝ) := hx.2
  have hxnonneg : 0 ≤ x := by linarith
  let d : ℝ := x ^ 2 + 2 * x + 2
  have hdpos : 0 < d := by
    dsimp [d]
    nlinarith [sq_nonneg (x + 1)]
  have hdlo : (29 / 4 : ℝ) ≤ d := by
    dsimp [d]
    nlinarith [sq_nonneg (x - 3 / 2)]
  have hdhi : d ≤ 11 := by
    dsimp [d]
    have hprod : 0 ≤ ((211 / 100 : ℝ) - x) * ((211 / 100 : ℝ) + x) :=
      mul_nonneg (sub_nonneg.mpr hxhi) (by positivity)
    nlinarith [hprod]
  have hlo : (1 / 2 : ℝ) ≤ 8 / d :=
    (le_div_iff₀ hdpos).2 (by nlinarith [hdhi])
  have hhi : 8 / d ≤ (111 / 100 : ℝ) :=
    (div_le_iff₀ hdpos).2 (by nlinarith [hdlo])
  change (3 / 2 : ℝ) ≤ 1 + 8 / d ∧ 1 + 8 / d ≤ 211 / 100
  constructor <;> linarith

/-- Uniform derivative bound on the trapping interval: 640/841 < 1. -/
theorem splitRationalMap_derivative_contraction_bound {x : ℝ}
    (hx : x ∈ Set.Icc (3 / 2 : ℝ) (211 / 100)) :
    |splitRationalMapDeriv x| ≤ (640 / 841 : ℝ) := by
  have hxlo : (3 / 2 : ℝ) ≤ x := hx.1
  have hxhi : x ≤ (211 / 100 : ℝ) := hx.2
  have hxplus : 0 < x + 1 := by linarith
  have hdpos : 0 < x ^ 2 + 2 * x + 2 := splitRationalMap_denominator_pos x
  have hderiv_nonpos : splitRationalMapDeriv x ≤ 0 := by
    unfold splitRationalMapDeriv
    positivity
  rw [abs_of_nonpos hderiv_nonpos]
  have hfactor :
      0 ≤ (2 * x - 3) * (20 * x ^ 3 + 110 * x ^ 2 + 325 * x + 227) := by
    apply mul_nonneg
    · linarith
    · nlinarith
  have hpoly : 13456 * (x + 1) ≤ 640 * (x ^ 2 + 2 * x + 2) ^ 2 := by
    have hid :
        640 * (x ^ 2 + 2 * x + 2) ^ 2 - 13456 * (x + 1) =
          16 * (2 * x - 3) * (20 * x ^ 3 + 110 * x ^ 2 + 325 * x + 227) := by
      ring
    nlinarith [hfactor]
  have hscaled : 16 * (x + 1) ≤ (640 / 841 : ℝ) *
      (x ^ 2 + 2 * x + 2) ^ 2 := by
    nlinarith [hpoly]
  exact (div_le_iff₀ (sq_pos_of_pos hdpos)).2 hscaled

theorem contraction_constant_lt_one : (640 / 841 : ℝ) < 1 := by
  norm_num

end Hodge259

#print axioms Hodge259.sigmoid_differential_algebraic_identity
#print axioms Hodge259.split_vortex_differential_algebraic_identity
#print axioms Hodge259.quadratic_coefficient_reconstruction_unique
#print axioms Hodge259.hasDerivAt_splitRationalMap
#print axioms Hodge259.critical_orbit_from_infinity_enters_interval
#print axioms Hodge259.critical_orbit_from_minus_one_enters_interval
#print axioms Hodge259.splitRationalMap_maps_trapping_interval
#print axioms Hodge259.splitRationalMap_derivative_contraction_bound
