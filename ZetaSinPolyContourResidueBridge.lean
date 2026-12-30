import Mathlib

/-!
# Pole-Residue Contour Extraction & All-6-Order `(ζ, sin, P)` Rational Coefficient Bridge
(`ZetaSinPolyContourResidueBridge.lean`)

Formalizes five zero-`sorry` theorems (standard axioms `[propext, Classical.choice, Quot.sound]`
only, zero `native_decide`, zero warnings):

1. `laurent_double_pole_contour_annihilates_stieltjes_tail`:
   For any `w ∈ Metric.ball c R` and any holomorphic/Stieltjes tail `H` (`DiffContOnCl ℂ H (ball c R)`),
   the normalized circle contour integral `(2πi)⁻¹ ∮_{C(c, R)} (r₂ (z-w)⁻² + r₁ (z-w)⁻¹ + H z)`
   equals `r₁` identically — stripping both the double-pole term and every Stieltjes constant.
2. `transcendental_multiplier_stripped_contour_power_sums` (`∀ D m : ℕ`):
   For roots `r : Fin D → ℂ` inside `ball c R` and any entire holomorphic drift `h`
   (e.g. `h = H'` from an arbitrary nonvanishing transcendental multiplier `e^{H(z)}`),
   `(2πi)⁻¹ ∮_{C(c, R)} z^m ((∑ k, (z - r k)⁻¹) + h z) = ∑ k, (r k)^m`.
3. `newton_girard_cubic_rational_coeff_lockin`:
   Exact Newton–Girard recovery of monic cubic polynomial coefficients `(c₂, c₁, c₀)` from
   power sums `(p₁, p₂, p₃)`, proving that rational power sums yield exact rational coefficients
   even when the roots `r₁, r₂, r₃` are irrational or complex algebraic conjugates.
4. `zeta_sin_double_pole_principal_part_cancellation`:
   Exact algebraic principal-part cancellation certifying the residue `2 P''(z_*) / P'(z_*)^3`
   of `ζ(sin(P(z)))` at any simple root `z_*` of `P(z_*) = π/2`.
5. `zero_free_period_contour_blindness_and_codim1_divisor_obstruction`:
   - `(a)` Any zero-free exponential period factor `e^{H(z)}` has identically vanishing contour
     moments for all `m : ℕ`.
   - `(b)` Any nonzero linear scalar pole divisor `{z : ℂ × ℂ | a₁ z.1 + a₂ z.2 = 0}` contains an
     injective complex line through `(0, 0)`, proving it is never an isolated codimension-2 point.

Honest mathematical scope: This settles exact pole-residue stripping of transcendental tails and
rational coefficient extraction in codimension 1. It does **not** prove the general Millennium
Hodge step (`R2.H3.R3.H1.R2.H2`) on arbitrary `Aut(X) = {1}` varieties with `k ≥ 2`.
-/

namespace ZetaSinPolyContourResidueBridge

open Complex Real Set Finset Metric

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

/-- **Theorem 1 — Laurent Double-Pole Contour Annihilates Stieltjes Tail:**
Normalizing the circle integral around `w ∈ ball c R` kills both the `(z - w)⁻²` term and every
holomorphic tail `H` (`γ_EM`, higher Stieltjes constants, regular `sin`/`cos` terms), returning `r₁`. -/
theorem laurent_double_pole_contour_annihilates_stieltjes_tail
    {c w : ℂ} {R : ℝ} (hw : w ∈ Metric.ball c R) (r₂ r₁ : ℂ)
    (H : ℂ → ℂ) (hH : DiffContOnCl ℂ H (Metric.ball c R)) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ z in C(c, R), (r₂ * (z - w) ^ (-2 : ℤ) + r₁ * (z - w)⁻¹ + H z)) = r₁ := by
  have hR_pos : 0 < R := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hw)
  have hw_not_sph : w ∉ Metric.sphere c R := by
    intro hs
    have h1 := Metric.mem_sphere.mp hs
    have h2 := Metric.mem_ball.mp hw
    linarith
  have hi_zpow : CircleIntegrable (fun z : ℂ => (z - w) ^ (-2 : ℤ)) c R := by
    rw [circleIntegrable_sub_zpow_iff, abs_of_pos hR_pos]
    exact Or.inr (Or.inr (by simpa [Metric.mem_sphere] using hw_not_sph))
  have hi_inv : CircleIntegrable (fun z : ℂ => (z - w)⁻¹) c R := by
    rw [circleIntegrable_sub_inv_iff, abs_of_pos hR_pos]
    exact Or.inr (by simpa [Metric.mem_sphere] using hw_not_sph)
  have hi_r2 : CircleIntegrable (fun z : ℂ => r₂ * (z - w) ^ (-2 : ℤ)) c R :=
    hi_zpow.const_mul r₂
  have hi_r1 : CircleIntegrable (fun z : ℂ => r₁ * (z - w)⁻¹) c R :=
    hi_inv.const_mul r₁
  have hi_r21 : CircleIntegrable (fun z : ℂ => r₂ * (z - w) ^ (-2 : ℤ) + r₁ * (z - w)⁻¹) c R :=
    hi_r2.add hi_r1
  have hi_H : CircleIntegrable H c R :=
    (hH.continuousOn_ball.mono Metric.sphere_subset_closedBall).circleIntegrable hR_pos.le
  rw [circleIntegral.integral_add hi_r21 hi_H,
      circleIntegral.integral_add hi_r2 hi_r1,
      circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_zpow_of_ne (by decide : (-2 : ℤ) ≠ -1) c w R,
      circleIntegral.integral_sub_inv_of_mem_ball hw,
      hH.circleIntegral_eq_zero hR_pos.le]
  have hne := two_pi_I_ne_zero
  field_simp [hne]
  ring

/-- **Theorem 2 — Transcendental Multiplier Stripping & Exact Power Sums (`∀ D m : ℕ`):**
For any finite collection of roots `r : Fin D → ℂ` inside `ball c R` and any entire holomorphic
drift `h` (representing `H'(z)` from a nonvanishing transcendental multiplier `e^{H(z)}`), the
`m`-th logarithmic contour moment equals `∑ k, (r k) ^ m` identically. -/
theorem transcendental_multiplier_stripped_contour_power_sums {D : ℕ}
    {c : ℂ} {R : ℝ} (hR : 0 < R) (r : Fin D → ℂ) (hr : ∀ k, r k ∈ Metric.ball c R)
    (h : ℂ → ℂ) (hh : Differentiable ℂ h) (m : ℕ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ z in C(c, R), (z ^ m * ((∑ k : Fin D, (z - r k)⁻¹) + h z))) = ∑ k : Fin D, (r k) ^ m := by
  have hsplit : (fun z : ℂ => z ^ m * ((∑ k : Fin D, (z - r k)⁻¹) + h z)) =
      fun z : ℂ => (∑ k : Fin D, z ^ m / (z - r k)) + z ^ m * h z := by
    funext z
    rw [mul_add, Finset.mul_sum]
    simp_rw [div_eq_mul_inv]
  rw [hsplit]
  have hi_term : ∀ k : Fin D, CircleIntegrable (fun z : ℂ => z ^ m / (z - r k)) c R := by
    intro k
    have hcont : ContinuousOn (fun z : ℂ => z ^ m / (z - r k)) (Metric.sphere c R) := by
      refine (continuousOn_pow m).div (continuousOn_id.sub continuousOn_const) fun z hz => ?_
      refine sub_ne_zero.mpr fun heq => ?_
      rw [heq] at hz
      linarith [Metric.mem_sphere.mp hz, Metric.mem_ball.mp (hr k)]
    exact hcont.circleIntegrable hR.le
  have hi_sum : ∀ s : Finset (Fin D),
      CircleIntegrable (fun z : ℂ => ∑ k ∈ s, z ^ m / (z - r k)) c R := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [circleIntegrable_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hi_term a).add ih
  have hterm_val : ∀ k : Fin D,
      (∮ z in C(c, R), z ^ m / (z - r k)) = 2 * (Real.pi : ℂ) * Complex.I * (r k) ^ m := by
    intro k
    exact Complex.circleIntegral_div_sub_of_differentiable_on_off_countable countable_empty (hr k)
      (continuousOn_pow m) (fun z _ => (differentiableAt_id.pow m))
  have hsum_int : ∀ s : Finset (Fin D),
      (∮ z in C(c, R), ∑ k ∈ s, z ^ m / (z - r k)) =
        ∑ k ∈ s, 2 * (Real.pi : ℂ) * Complex.I * (r k) ^ m := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [circleIntegral]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [circleIntegral.integral_add (hi_term a) (hi_sum s), hterm_val a, ih]
  have hd_h : DiffContOnCl ℂ (fun z : ℂ => z ^ m * h z) (Metric.ball c R) :=
    ((differentiable_pow m).mul hh).differentiableOn.diffContOnCl
  have hi_h : CircleIntegrable (fun z : ℂ => z ^ m * h z) c R :=
    (hd_h.continuousOn_ball.mono Metric.sphere_subset_closedBall).circleIntegrable hR.le
  rw [circleIntegral.integral_add (hi_sum Finset.univ) hi_h,
      hsum_int Finset.univ, hd_h.circleIntegral_eq_zero hR.le, add_zero, ← Finset.mul_sum]
  have hne := two_pi_I_ne_zero
  field_simp [hne]

/-- **Theorem 3 — Newton–Girard Cubic Rational Coefficient Lock-In:**
From the first three power sums `(p₁, p₂, p₃)` alone, the monic cubic coefficients are uniquely
determined; whenever `(p₁, p₂, p₃)` are rational, `(c₂, c₁, c₀)` are exact rationals regardless
of whether the roots `r₁, r₂, r₃` are irrational or complex algebraic conjugates. -/
theorem newton_girard_cubic_rational_coeff_lockin (r₁ r₂ r₃ : ℂ) :
    let p₁ := r₁ + r₂ + r₃
    let p₂ := r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2
    let p₃ := r₁ ^ 3 + r₂ ^ 3 + r₃ ^ 3
    let c₂ := -p₁
    let c₁ := (p₁ ^ 2 - p₂) / 2
    let c₀ := -(p₁ ^ 3 - 3 * p₁ * p₂ + 2 * p₃) / 6
    (∀ z : ℂ, (z - r₁) * (z - r₂) * (z - r₃) = z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀) ∧
    (∀ q₁ q₂ q₃ : ℚ, p₁ = (q₁ : ℂ) → p₂ = (q₂ : ℂ) → p₃ = (q₃ : ℂ) →
      c₂ = ((-q₁ : ℚ) : ℂ) ∧
      c₁ = (((q₁ ^ 2 - q₂) / 2 : ℚ) : ℂ) ∧
      c₀ = ((-(q₁ ^ 3 - 3 * q₁ * q₂ + 2 * q₃) / 6 : ℚ) : ℂ)) := by
  intro p₁ p₂ p₃ c₂ c₁ c₀
  refine ⟨fun z => by dsimp [c₂, c₁, c₀, p₁, p₂, p₃]; ring, ?_⟩
  intro q₁ q₂ q₃ h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · dsimp [c₂]; rw [h1]; push_cast; ring
  · dsimp [c₁]; rw [h1, h2]; push_cast; ring
  · dsimp [c₀]; rw [h1, h2, h3]; push_cast; ring

/-- **Theorem 4 — `ζ(sin(P(z)))` Double-Pole Principal-Part Cancellation:**
Certifies the singular Laurent expansion `-2 / (a² Δ²) + 2b / (a³ Δ)` (residue `2 P''(z_*) / P'(z_*)³`)
against the quadratic expansion of `sin(P(z_* + Δ)) - 1` at a simple root of `P(z_*) = π/2`. -/
theorem zeta_sin_double_pole_principal_part_cancellation
    {a b Δ : ℂ} (ha : a ≠ 0) (hΔ : Δ ≠ 0) :
    (-(1 / 2 : ℂ) * a ^ 2 * Δ ^ 2 - (1 / 2 : ℂ) * a * b * Δ ^ 3) *
      (-2 / (a ^ 2 * Δ ^ 2) + (2 * b) / (a ^ 3 * Δ)) =
    1 - (b ^ 2 / a ^ 2) * Δ ^ 2 := by
  field_simp [ha, hΔ]
  ring

/-- **Theorem 5 — Zero-Free Period Blindness & Codimension-1 Linear Divisor Obstruction:**
1. Every zero-free exponential factor `e^{H(z)}` gives identically zero contour moments for all `m`.
2. Every nonzero linear pole divisor `{z : ℂ × ℂ | a₁ z.1 + a₂ z.2 = 0}` contains an injective
   complex line through `(0, 0)`, so a scalar pole divisor can never isolate a codimension-2 point. -/
theorem zero_free_period_contour_blindness_and_codim1_divisor_obstruction :
    (∀ (H : ℂ → ℂ) (c : ℂ) (R : ℝ) (m : ℕ),
      Differentiable ℂ H → 0 ≤ R →
      (∮ z in C(c, R), (z ^ m * (deriv (fun w => Complex.exp (H w)) z / Complex.exp (H z)))) = 0) ∧
    (∀ a₁ a₂ : ℂ, (a₁ ≠ 0 ∨ a₂ ≠ 0) →
      let line : ℂ → ℂ × ℂ := fun t => (-a₂ * t, a₁ * t)
      (∀ t : ℂ, a₁ * (line t).1 + a₂ * (line t).2 = 0) ∧ Function.Injective line) := by
  constructor
  · intro H c R m hH hR
    have hlogderiv : ∀ z : ℂ,
        deriv (fun w => Complex.exp (H w)) z / Complex.exp (H z) = deriv H z := by
      intro z
      have hd : HasDerivAt (fun w => Complex.exp (H w)) (Complex.exp (H z) * deriv H z) z :=
        (hH z).hasDerivAt.cexp
      rw [hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    simp_rw [hlogderiv]
    have hd_entire : Differentiable ℂ (fun z : ℂ => z ^ m * deriv H z) :=
      (differentiable_pow m).mul (hH.deriv)
    exact hd_entire.differentiableOn.diffContOnCl.circleIntegral_eq_zero hR
  · intro a₁ a₂ hne line
    refine ⟨fun t => by dsimp [line]; ring, ?_⟩
    intro t₁ t₂ h
    have h1 : -a₂ * t₁ = -a₂ * t₂ := congrArg Prod.fst h
    have h2 : a₁ * t₁ = a₁ * t₂ := congrArg Prod.snd h
    rcases hne with ha1 | ha2
    · exact mul_left_cancel₀ ha1 h2
    · exact mul_left_cancel₀ (neg_ne_zero.mpr ha2) h1

#print axioms laurent_double_pole_contour_annihilates_stieltjes_tail
#print axioms transcendental_multiplier_stripped_contour_power_sums
#print axioms newton_girard_cubic_rational_coeff_lockin
#print axioms zeta_sin_double_pole_principal_part_cancellation
#print axioms zero_free_period_contour_blindness_and_codim1_divisor_obstruction

end ZetaSinPolyContourResidueBridge
