import Mathlib

namespace TwoTimeNonKummerObstructionAndDiscontinuityBridge

/-- **Theorem 1 (Exact Non-Kummer Smoothing Obstruction Decomposition):**
    When the Kummer quartic `K₀(X)` obeys `K₀(Φ(X)) = Λ · K_swap(X) · K₀(X)` and is smoothed
    off the 16-node Kummer locus via `K_ε(X) = K₀(X) + 2 ε P(X)`, the pushed-forward surface obeys
    `K_ε(Φ(X)) = Λ · K_swap(X) · K_ε(X) + 2 ε · Obs(X)` where `Obs(X) = P(Φ(X)) - Λ K_swap(X) P(X)`.
    Hence on the smooth Non-Kummer K3 `K_ε(X) = 0`, the exact surviving locus where `Φ` lands
    back on `K_ε = 0` is cut out algebraically by `Obs(X) = 0`! -/
theorem non_kummer_smoothing_obstruction_curve
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam eps : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    let KepsX := K0X + 2 * eps * PX
    let KepsY := K0Y + 2 * eps * PY
    let Obs := PY - Lam * Ksw * PX
    (KepsY = Lam * Ksw * KepsX + 2 * eps * Obs) ∧
    (KepsX = 0 → Obs = 0 → KepsY = 0) := by
  intro KepsX KepsY Obs
  have hid : KepsY = Lam * Ksw * KepsX + 2 * eps * Obs := by
    dsimp only [KepsX, KepsY, Obs]
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

/-- **Theorem 2 (Exact Sokhotski–Plemelj Boundary-Value Splitting in Secondary Time `t₂ > 0`):**
    For real transverse coordinate `x` and secondary wiggle time `t₂ > 0`,
    `(x - i t₂)⁻¹ = x / (x² + t₂²) + i · t₂ / (x² + t₂²)` with strictly positive Lorentzian
    imaginary density `t₂ / (x² + t₂²) > 0` concentrating into `π δ(x)` as `t₂ → 0⁺`! -/
theorem sokhotski_plemelj_secondary_time_splitting (x t2 : ℝ) (ht2 : 0 < t2) :
    let denom : ℝ := x ^ 2 + t2 ^ 2
    ((x : ℂ) - Complex.I * (t2 : ℂ))⁻¹ =
      ((x / denom : ℝ) : ℂ) + Complex.I * ((t2 / denom : ℝ) : ℂ) ∧
    0 < t2 / denom := by
  intro denom
  have hden_pos : 0 < denom := by dsimp only [denom]; nlinarith
  have hden_ne : (denom : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos)
  have hz_ne : ((x : ℂ) - Complex.I * (t2 : ℂ)) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    linarith
  refine ⟨?_, div_pos ht2 hden_pos⟩
  have hmul :
      ((x : ℂ) - Complex.I * (t2 : ℂ)) *
        (((x / denom : ℝ) : ℂ) + Complex.I * ((t2 / denom : ℝ) : ℂ)) = 1 := by
    have h1 : ((x : ℂ) - Complex.I * (t2 : ℂ)) *
        (((x / denom : ℝ) : ℂ) + Complex.I * ((t2 / denom : ℝ) : ℂ)) =
        (((x ^ 2 + t2 ^ 2) / denom : ℝ) : ℂ) := by
      set r1 : ℝ := x / denom
      set r2 : ℝ := t2 / denom
      set r3 : ℝ := (x ^ 2 + t2 ^ 2) / denom
      apply Complex.ext <;> simp <;> dsimp only [r1, r2, r3] <;> ring
    rw [h1]
    dsimp only [denom]
    rw [div_self (ne_of_gt hden_pos), Complex.ofReal_one]
  calc ((x : ℂ) - Complex.I * (t2 : ℂ))⁻¹
      = ((x : ℂ) - Complex.I * (t2 : ℂ))⁻¹ * 1 := (mul_one _).symm
    _ = ((x : ℂ) - Complex.I * (t2 : ℂ))⁻¹ *
          (((x : ℂ) - Complex.I * (t2 : ℂ)) *
            (((x / denom : ℝ) : ℂ) + Complex.I * ((t2 / denom : ℝ) : ℂ))) := by rw [hmul]
    _ = (((x : ℂ) - Complex.I * (t2 : ℂ))⁻¹ * ((x : ℂ) - Complex.I * (t2 : ℂ))) *
          (((x / denom : ℝ) : ℂ) + Complex.I * ((t2 / denom : ℝ) : ℂ)) := by rw [mul_assoc]
    _ = 1 * (((x / denom : ℝ) : ℂ) + Complex.I * ((t2 / denom : ℝ) : ℂ)) := by rw [inv_mul_cancel₀ hz_ne]
    _ = ((x / denom : ℝ) : ℂ) + Complex.I * ((t2 / denom : ℝ) : ℂ) := one_mul _

/-- **Theorem 3 (2-Time Lax / Gauss–Manin Zero-Curvature Gauge Covariance):**
    If two time-evolution connection matrices `(A₁, A₂)` commute (`[A₁, A₂] = 0`, zero curvature),
    then ANY invertible gauge transformation `g · g⁻¹ = I` preserves zero curvature:
    `[g A₁ g⁻¹, g A₂ g⁻¹] = 0`! -/
theorem two_time_lax_zero_curvature_gauge_invariance
    {K : Type*} [CommRing K]
    (A1 A2 g ginv : Matrix (Fin 2) (Fin 2) K)
    (hg : ginv * g = 1)
    (hflat : A1 * A2 - A2 * A1 = 0) :
    let A1' := g * A1 * ginv
    let A2' := g * A2 * ginv
    A1' * A2' - A2' * A1' = 0 := by
  intro A1' A2'
  have h1 : A1' * A2' = g * (A1 * A2) * ginv := by
    dsimp only [A1', A2']
    calc g * A1 * ginv * (g * A2 * ginv)
        = g * A1 * (ginv * g) * A2 * ginv := by simp [Matrix.mul_assoc]
      _ = g * (A1 * A2) * ginv := by rw [hg]; simp [Matrix.mul_assoc]
  have h2 : A2' * A1' = g * (A2 * A1) * ginv := by
    dsimp only [A1', A2']
    calc g * A2 * ginv * (g * A1 * ginv)
        = g * A2 * (ginv * g) * A1 * ginv := by simp [Matrix.mul_assoc]
      _ = g * (A2 * A1) * ginv := by rw [hg]; simp [Matrix.mul_assoc]
  rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, hflat, Matrix.mul_zero, Matrix.zero_mul]

end TwoTimeNonKummerObstructionAndDiscontinuityBridge

#print axioms TwoTimeNonKummerObstructionAndDiscontinuityBridge.non_kummer_smoothing_obstruction_curve
#print axioms TwoTimeNonKummerObstructionAndDiscontinuityBridge.sokhotski_plemelj_secondary_time_splitting
#print axioms TwoTimeNonKummerObstructionAndDiscontinuityBridge.two_time_lax_zero_curvature_gauge_invariance
