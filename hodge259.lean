import Mathlib

/-!
  hodge259.lean (Fixed & Bridged Edition)
  -----------------------------------------------------------------------------
  Differential-Algebraic Sigmoid, Analytic HasDerivAt Phase-Gradient Bridge,
  Coefficient Uniqueness & Julia Trapping Contraction (`640/841 < 1`).
  Zero `sorry`, zero `native_decide`.
-/

open Filter Topology

namespace Hodge259

/-! ========================================================================
    I. THE ASYMMETRIC SIGMOID AND ITS ALGEBRAIC DIFFERENTIAL CONSTRAINT
    ======================================================================== -/

def sigmoidDenom {K : Type*} [CommRing K] (beta gamma w : K) : K :=
  1 + beta * w + gamma * w ^ 2

def sigmoidOffset {K : Type*} [Field K] (beta gamma w : K) : K :=
  4 / sigmoidDenom beta gamma w

def sigmoidZSlope {K : Type*} [Field K] (beta gamma w : K) : K :=
  4 * w * (beta + 2 * gamma * w) / (sigmoidDenom beta gamma w) ^ 2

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

theorem split_vortex_differential_algebraic_identity (w : ℂ)
    (hD : 1 + w + (1 / 2 : ℂ) * w ^ 2 ≠ 0) :
    (sigmoidOffset (1 : ℂ) (1 / 2 : ℂ) w) ^ 2 *
        ((sigmoidOffset 1 (1 / 2 : ℂ) w) ^ 2 -
          4 * sigmoidOffset 1 (1 / 2 : ℂ) w +
          4 * sigmoidZSlope 1 (1 / 2 : ℂ) w) =
      2 * (4 * sigmoidOffset 1 (1 / 2 : ℂ) w -
          (sigmoidOffset 1 (1 / 2 : ℂ) w) ^ 2 -
          2 * sigmoidZSlope 1 (1 / 2 : ℂ) w) ^ 2 := by
  have h := sigmoid_differential_algebraic_identity 1 (1 / 2 : ℂ) w (by simpa [sigmoidDenom] using hD)
  norm_num at h ⊢
  exact h

/-! ========================================================================
    II. ANALYTIC HasDerivAt BRIDGE: S_{β,γ}(z) -> E_P(z) -> P' UNIQUENESS
    ======================================================================== -/

/-- Complex asymmetric sigmoid `S_{β,γ}(z) = 1 + 4 / (1 + β e^{-z} + γ e^{-2z})`. -/
noncomputable def splitSigmoidC (beta gamma z : ℂ) : ℂ :=
  1 + 4 / (1 + beta * Complex.exp (-z) + gamma * Complex.exp (-2 * z))

/-- Cubic polynomial `P(u) = a₀ + a₁ u + a₂ u² + a₃ u³` and its derivative `P'(u)`. -/
def cubicEval (a0 a1 a2 a3 u : ℂ) : ℂ :=
  a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3

def cubicDerivEval (a1 a2 a3 u : ℂ) : ℂ :=
  a1 + 2 * a2 * u + 3 * a3 * u ^ 2

/-- **Analytic Bridge 1 (Exact Complex `HasDerivAt` of `S_{β,γ}(z)`):**
    Connects the complex exponential sigmoid directly to `sigmoidZSlope`! -/
theorem hasDerivAt_splitSigmoidC (beta gamma z : ℂ)
    (hD : sigmoidDenom beta gamma (Complex.exp (-z)) ≠ 0) :
    HasDerivAt (splitSigmoidC beta gamma)
      (sigmoidZSlope beta gamma (Complex.exp (-z))) z := by
  have hexp1 : HasDerivAt (fun t : ℂ => Complex.exp (-t)) (-Complex.exp (-z)) z := by
    have h := (Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
    simpa [mul_neg, mul_one] using h
  have hlin2 : HasDerivAt (fun t : ℂ => (-2 : ℂ) * t) (-2 : ℂ) z := by
    simpa [mul_one] using (hasDerivAt_id z).const_mul (-2 : ℂ)
  have hexp2 : HasDerivAt (fun t : ℂ => Complex.exp (-2 * t)) (-2 * Complex.exp (-2 * z)) z := by
    have h := (Complex.hasDerivAt_exp (-2 * z)).comp z hlin2
    convert h using 1; ring
  have hden : HasDerivAt
      (fun t : ℂ => 1 + beta * Complex.exp (-t) + gamma * Complex.exp (-2 * t))
      (-(beta * Complex.exp (-z) + 2 * gamma * Complex.exp (-2 * z))) z := by
    have h1 := (hexp1.const_mul beta).const_add (1 : ℂ)
    have h2 := hexp2.const_mul gamma
    convert h1.add h2 using 1; ring
  have hexp_sq : Complex.exp (-2 * z) = Complex.exp (-z) ^ 2 := by
    rw [show (-2 : ℂ) * z = (-z) + (-z) by ring, Complex.exp_add, sq]
  have hD' : 1 + beta * Complex.exp (-z) + gamma * Complex.exp (-2 * z) ≠ 0 := by
    rw [hexp_sq]; exact hD
  have hquot := ((hasDerivAt_const z (4 : ℂ)).div hden hD').const_add (1 : ℂ)
  have hfun : splitSigmoidC beta gamma =
      fun t : ℂ => 1 + 4 / (1 + beta * Complex.exp (-t) + gamma * Complex.exp (-2 * t)) := rfl
  rw [hfun]
  refine hquot.congr_deriv ?_
  unfold sigmoidZSlope sigmoidDenom
  rw [hexp_sq]
  field_simp [hD]
  ring

/-- **Analytic Bridge 2 (Exact Complex `HasDerivAt` & Riccati Log-Derivative of `E_P(z) = exp(P(S(z)))`):** -/
theorem hasDerivAt_exp_cubic_sigmoid (beta gamma a0 a1 a2 a3 z : ℂ)
    (hD : sigmoidDenom beta gamma (Complex.exp (-z)) ≠ 0) :
    let S := splitSigmoidC beta gamma z
    let S' := sigmoidZSlope beta gamma (Complex.exp (-z))
    let E := Complex.exp (cubicEval a0 a1 a2 a3 S)
    HasDerivAt (fun t => Complex.exp (cubicEval a0 a1 a2 a3 (splitSigmoidC beta gamma t)))
      (E * (cubicDerivEval a1 a2 a3 S * S')) z ∧
    (E * (cubicDerivEval a1 a2 a3 S * S')) / E = cubicDerivEval a1 a2 a3 S * S' := by
  intro S S' E
  have hP : HasDerivAt (cubicEval a0 a1 a2 a3) (cubicDerivEval a1 a2 a3 S) S := by
    unfold cubicEval cubicDerivEval
    have h1 : HasDerivAt (fun u : ℂ => a0 + a1 * u) a1 S := by
      simpa [mul_one] using ((hasDerivAt_id S).const_mul a1).const_add a0
    have h2 : HasDerivAt (fun u : ℂ => a2 * u ^ 2) (2 * a2 * S) S := by
      have hp := ((hasDerivAt_id S).pow 2).const_mul a2
      convert hp using 1; simp; ring
    have h3 : HasDerivAt (fun u : ℂ => a3 * u ^ 3) (3 * a3 * S ^ 2) S := by
      have hp := ((hasDerivAt_id S).pow 3).const_mul a3
      convert hp using 1; simp; ring
    convert (h1.add h2).add h3 using 1
  have hS := hasDerivAt_splitSigmoidC beta gamma z hD
  have hcomp : HasDerivAt (fun t => cubicEval a0 a1 a2 a3 (splitSigmoidC beta gamma t))
      (cubicDerivEval a1 a2 a3 S * S') z := hP.comp z hS
  have hE : HasDerivAt (fun t => Complex.exp (cubicEval a0 a1 a2 a3 (splitSigmoidC beta gamma t)))
      (E * (cubicDerivEval a1 a2 a3 S * S')) z := (Complex.hasDerivAt_exp _).comp z hcomp
  refine ⟨hE, ?_⟩
  have hEne : E ≠ 0 := Complex.exp_ne_zero _
  field_simp [hEne]

theorem quadratic_coefficient_reconstruction_unique
    (x₁ x₂ x₃ c₀ c₁ c₂ : ℂ)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (h1 : c₀ + c₁ * x₁ + c₂ * x₁ ^ 2 = 0)
    (h2 : c₀ + c₁ * x₂ + c₂ * x₂ ^ 2 = 0)
    (h3 : c₀ + c₁ * x₃ + c₂ * x₃ ^ 2 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h12prod : (x₁ - x₂) * (c₁ + c₂ * (x₁ + x₂)) = 0 := by linear_combination h1 - h2
  have h13prod : (x₁ - x₃) * (c₁ + c₂ * (x₁ + x₃)) = 0 := by linear_combination h1 - h3
  have h12lin : c₁ + c₂ * (x₁ + x₂) = 0 :=
    (mul_eq_zero.mp h12prod).resolve_left (sub_ne_zero.mpr h12)
  have h13lin : c₁ + c₂ * (x₁ + x₃) = 0 :=
    (mul_eq_zero.mp h13prod).resolve_left (sub_ne_zero.mpr h13)
  have h23prod : c₂ * (x₂ - x₃) = 0 := by linear_combination h12lin - h13lin
  have hc2 : c₂ = 0 := (mul_eq_zero.mp h23prod).resolve_right (sub_ne_zero.mpr h23)
  have hc1 : c₁ = 0 := by rw [hc2, mul_zero, add_zero] at h12lin; exact h12lin
  have hc0 : c₀ = 0 := by rw [hc1, hc2] at h1; simpa using h1
  exact ⟨hc0, hc1, hc2⟩

/-- **Analytic-to-Algebraic Master Uniqueness Theorem (Closes the `hodge259` Bridge):**
    If two cubic polynomials `P₁, P₂` yield identical log-derivatives `E₁'/E₁ = E₂'/E₂`
    at three points `z₁, z₂, z₃` with distinct sigmoid values `S(zᵢ)` and non-vanishing
    slopes `S'(zᵢ) ≠ 0`, then `P₁' = P₂'` identically (`a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃`)! -/
theorem phase_log_deriv_uniquely_determines_cubic_Pprime
    (beta gamma a1 a2 a3 b1 b2 b3 z₁ z₂ z₃ : ℂ)
    (h12 : splitSigmoidC beta gamma z₁ ≠ splitSigmoidC beta gamma z₂)
    (h13 : splitSigmoidC beta gamma z₁ ≠ splitSigmoidC beta gamma z₃)
    (h23 : splitSigmoidC beta gamma z₂ ≠ splitSigmoidC beta gamma z₃)
    (hs1 : sigmoidZSlope beta gamma (Complex.exp (-z₁)) ≠ 0)
    (hs2 : sigmoidZSlope beta gamma (Complex.exp (-z₂)) ≠ 0)
    (hs3 : sigmoidZSlope beta gamma (Complex.exp (-z₃)) ≠ 0)
    (heq1 : cubicDerivEval a1 a2 a3 (splitSigmoidC beta gamma z₁) * sigmoidZSlope beta gamma (Complex.exp (-z₁)) =
            cubicDerivEval b1 b2 b3 (splitSigmoidC beta gamma z₁) * sigmoidZSlope beta gamma (Complex.exp (-z₁)))
    (heq2 : cubicDerivEval a1 a2 a3 (splitSigmoidC beta gamma z₂) * sigmoidZSlope beta gamma (Complex.exp (-z₂)) =
            cubicDerivEval b1 b2 b3 (splitSigmoidC beta gamma z₂) * sigmoidZSlope beta gamma (Complex.exp (-z₂)))
    (heq3 : cubicDerivEval a1 a2 a3 (splitSigmoidC beta gamma z₃) * sigmoidZSlope beta gamma (Complex.exp (-z₃)) =
            cubicDerivEval b1 b2 b3 (splitSigmoidC beta gamma z₃) * sigmoidZSlope beta gamma (Complex.exp (-z₃))) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have hd1 := mul_right_cancel₀ hs1 heq1
  have hd2 := mul_right_cancel₀ hs2 heq2
  have hd3 := mul_right_cancel₀ hs3 heq3
  have hz1 : (a1 - b1) + (2 * (a2 - b2)) * splitSigmoidC beta gamma z₁ +
      (3 * (a3 - b3)) * (splitSigmoidC beta gamma z₁) ^ 2 = 0 := by
    unfold cubicDerivEval at hd1; linear_combination hd1
  have hz2 : (a1 - b1) + (2 * (a2 - b2)) * splitSigmoidC beta gamma z₂ +
      (3 * (a3 - b3)) * (splitSigmoidC beta gamma z₂) ^ 2 = 0 := by
    unfold cubicDerivEval at hd2; linear_combination hd2
  have hz3 : (a1 - b1) + (2 * (a2 - b2)) * splitSigmoidC beta gamma z₃ +
      (3 * (a3 - b3)) * (splitSigmoidC beta gamma z₃) ^ 2 = 0 := by
    unfold cubicDerivEval at hd3; linear_combination hd3
  rcases quadratic_coefficient_reconstruction_unique _ _ _ _ _ _ h12 h13 h23 hz1 hz2 hz3 with ⟨h0, h1, h2⟩
  refine ⟨sub_eq_zero.mp h0, ?_, ?_⟩
  · have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h2ne)
  · have h3ne : (3 : ℂ) ≠ 0 := by norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h3ne)

/-! ========================================================================
    III. THE SPLIT-VORTEX RATIONAL MAP & CONTRACTION (`640/841 < 1`)
    ======================================================================== -/

def splitRationalMap {K : Type*} [Field K] (w : K) : K :=
  1 + 8 / (w ^ 2 + 2 * w + 2)

lemma splitRationalMap_denominator_pos (x : ℝ) : 0 < x ^ 2 + 2 * x + 2 := by
  nlinarith [sq_nonneg (x + 1)]

def splitRationalMapDeriv (x : ℝ) : ℝ :=
  -16 * (x + 1) / (x ^ 2 + 2 * x + 2) ^ 2

theorem hasDerivAt_splitRationalMap (x : ℝ) :
    HasDerivAt splitRationalMap (splitRationalMapDeriv x) x := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1; simp
  have hlin : HasDerivAt (fun t : ℝ => 2 * t + 2) 2 x := by
    convert ((hasDerivAt_id x).const_mul 2).const_add 2 using 1; ring
  have hD : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * t + 2) (2 * x + 2) x := by
    convert hsq.add hlin using 1
  have hDne : x ^ 2 + 2 * x + 2 ≠ 0 := ne_of_gt (splitRationalMap_denominator_pos x)
  have hsum := ((hasDerivAt_const x (8 : ℝ)).div hD hDne).const_add 1
  have hfun : splitRationalMap = fun t : ℝ => 1 + 8 / (t ^ 2 + 2 * t + 2) := rfl
  rw [hfun]
  refine hsum.congr_deriv ?_
  unfold splitRationalMapDeriv
  field_simp [hDne]
  ring

def splitReciprocalChart (t : ℝ) : ℝ :=
  1 + 8 * t ^ 2 / (1 + 2 * t + 2 * t ^ 2)

theorem reciprocal_chart_at_infinity : splitReciprocalChart 0 = 1 := by
  norm_num [splitReciprocalChart]

theorem reciprocal_chart_matches_map {t : ℝ} (ht : t ≠ 0) :
    splitRationalMap t⁻¹ = splitReciprocalChart t := by
  unfold splitRationalMap splitReciprocalChart
  field_simp [ht]; ring

theorem reciprocal_chart_has_quadratic_contact (t : ℝ) :
    splitReciprocalChart t - splitReciprocalChart 0 = 8 * t ^ 2 / (1 + 2 * t + 2 * t ^ 2) := by
  rw [reciprocal_chart_at_infinity]; unfold splitReciprocalChart; ring

theorem finite_critical_point_minus_one : splitRationalMapDeriv (-1) = 0 := by
  norm_num [splitRationalMapDeriv]

theorem critical_orbit_from_infinity_enters_interval :
    (3 / 2 : ℚ) < splitRationalMap (splitRationalMap 1) ∧
    splitRationalMap (splitRationalMap 1) < 211 / 100 := by
  norm_num [splitRationalMap]

theorem critical_orbit_from_minus_one_enters_interval :
    (3 / 2 : ℚ) < splitRationalMap (splitRationalMap (splitRationalMap (splitRationalMap (-1)))) ∧
    splitRationalMap (splitRationalMap (splitRationalMap (splitRationalMap (-1)))) < 211 / 100 := by
  norm_num [splitRationalMap]

theorem splitRationalMap_maps_trapping_interval {x : ℝ}
    (hx : x ∈ Set.Icc (3 / 2 : ℝ) (211 / 100)) :
    splitRationalMap x ∈ Set.Icc (3 / 2 : ℝ) (211 / 100) := by
  have hxlo : (3 / 2 : ℝ) ≤ x := hx.1
  have hxhi : x ≤ (211 / 100 : ℝ) := hx.2
  let d : ℝ := x ^ 2 + 2 * x + 2
  have hdpos : 0 < d := by dsimp [d]; nlinarith [sq_nonneg (x + 1)]
  have hdlo : (29 / 4 : ℝ) ≤ d := by dsimp [d]; nlinarith [sq_nonneg (x - 3 / 2)]
  have hdhi : d ≤ 11 := by
    dsimp [d]
    have hprod : 0 ≤ ((211 / 100 : ℝ) - x) * ((211 / 100 : ℝ) + x) :=
      mul_nonneg (sub_nonneg.mpr hxhi) (by linarith)
    nlinarith [hprod]
  have hlo : (1 / 2 : ℝ) ≤ 8 / d := (le_div_iff₀ hdpos).2 (by nlinarith [hdhi])
  have hhi : 8 / d ≤ (111 / 100 : ℝ) := (div_le_iff₀ hdpos).2 (by nlinarith [hdlo])
  change (3 / 2 : ℝ) ≤ 1 + 8 / d ∧ 1 + 8 / d ≤ 211 / 100
  constructor <;> linarith

theorem splitRationalMap_derivative_contraction_bound {x : ℝ}
    (hx : x ∈ Set.Icc (3 / 2 : ℝ) (211 / 100)) :
    |splitRationalMapDeriv x| ≤ (640 / 841 : ℝ) := by
  have hxlo : (3 / 2 : ℝ) ≤ x := hx.1
  have hxnonneg : 0 ≤ x := by linarith
  have hxplus : 0 < x + 1 := by linarith
  have hdpos : 0 < x ^ 2 + 2 * x + 2 := splitRationalMap_denominator_pos x
  have hpos_val : 0 ≤ 16 * (x + 1) / (x ^ 2 + 2 * x + 2) ^ 2 := by positivity
  have hderiv_nonpos : splitRationalMapDeriv x ≤ 0 := by
    unfold splitRationalMapDeriv
    have heq : -16 * (x + 1) / (x ^ 2 + 2 * x + 2) ^ 2 = -(16 * (x + 1) / (x ^ 2 + 2 * x + 2) ^ 2) := by ring
    rw [heq]; linarith
  rw [abs_of_nonpos hderiv_nonpos]
  have hneg_simp : -splitRationalMapDeriv x = 16 * (x + 1) / (x ^ 2 + 2 * x + 2) ^ 2 := by
    unfold splitRationalMapDeriv; ring
  rw [hneg_simp]
  have hcub : 0 ≤ 20 * x ^ 3 + 110 * x ^ 2 + 325 * x + 227 := by positivity
  have hfactor : 0 ≤ (2 * x - 3) * (20 * x ^ 3 + 110 * x ^ 2 + 325 * x + 227) :=
    mul_nonneg (by linarith) hcub
  have hid : 640 * (x ^ 2 + 2 * x + 2) ^ 2 - 13456 * (x + 1) =
      16 * (2 * x - 3) * (20 * x ^ 3 + 110 * x ^ 2 + 325 * x + 227) := by ring
  have hpoly : 13456 * (x + 1) ≤ 640 * (x ^ 2 + 2 * x + 2) ^ 2 := by linarith [hfactor, hid]
  have hscaled : 16 * (x + 1) ≤ (640 / 841 : ℝ) * (x ^ 2 + 2 * x + 2) ^ 2 := by linarith [hpoly]
  exact (div_le_iff₀ (sq_pos_of_pos hdpos)).2 hscaled

theorem contraction_constant_lt_one : (640 / 841 : ℝ) < 1 := by norm_num

end Hodge259

#print axioms Hodge259.sigmoid_differential_algebraic_identity
#print axioms Hodge259.hasDerivAt_splitSigmoidC
#print axioms Hodge259.hasDerivAt_exp_cubic_sigmoid
#print axioms Hodge259.phase_log_deriv_uniquely_determines_cubic_Pprime
#print axioms Hodge259.critical_orbit_from_infinity_enters_interval
#print axioms Hodge259.critical_orbit_from_minus_one_enters_interval
#print axioms Hodge259.splitRationalMap_maps_trapping_interval
#print axioms Hodge259.splitRationalMap_derivative_contraction_bound
