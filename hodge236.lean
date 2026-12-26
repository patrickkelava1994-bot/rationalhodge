import Mathlib

namespace HamiltonPerelmanCigarSigmoidIsomorphismAnd3DRicciPinching

noncomputable def f1 (x : ℝ) : ℝ := 1 + 4 / (1 + Real.exp (-x))
noncomputable def qKdV (x : ℝ) : ℝ := 2 * Real.exp (-x) / (1 + Real.exp (-x)) ^ 2
noncomputable def gCigar (u : ℝ) : ℝ := 1 / (1 + Real.exp (-2 * u))
noncomputable def RCigar (u : ℝ) : ℝ := 4 / (1 + Real.exp (2 * u))
noncomputable def gCigarFlow (u t : ℝ) : ℝ := gCigar (u - 2 * t)
noncomputable def FCigar (u : ℝ) : ℝ := Real.log (1 + Real.exp (2 * u))

private lemma exp_neg_two (x : ℝ) : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]

private lemma exp_neg_two' (x : ℝ) : Real.exp (-(2 * x)) = (Real.exp (2 * x))⁻¹ :=
  Real.exp_neg (2 * x)

theorem hamilton_cigar_soliton_is_hodge117_sigmoid_gauge (u t : ℝ) :
    (gCigar u = (f1 (2 * u) - 1) / 4 ∧ RCigar u = 5 - f1 (2 * u)) ∧
    (HasDerivAt gCigar (qKdV (2 * u)) u) ∧
    (HasDerivAt (fun τ : ℝ => gCigarFlow u τ) (-RCigar (u - 2 * t) * gCigarFlow u t) t) ∧
    (HasDerivAt FCigar (2 * gCigar u) u ∧
     HasDerivAt (fun x : ℝ => 2 * gCigar x) (2 * qKdV (2 * u)) u ∧
     RCigar u + (1 / gCigar u) * (2 * gCigar u) ^ 2 = 4 ∧
     (1 / gCigar u) * (2 * qKdV (2 * u)) = RCigar u) := by
  have hE : Real.exp (2 * u) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have h1p : 1 + Real.exp (2 * u) ≠ 0 := ne_of_gt (by positivity)
  have h1m : 1 + (Real.exp (2 * u))⁻¹ ≠ 0 := ne_of_gt (by positivity)
  have hg_deriv : ∀ x : ℝ, HasDerivAt gCigar (qKdV (2 * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -2 * y) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => 1 + Real.exp (-2 * y)) (Real.exp (-2 * x) * (-2)) x := by
      simpa using (h1.exp).const_add (1 : ℝ)
    have h3 : HasDerivAt gCigar ((0 * (1 + Real.exp (-2 * x)) - 1 * (Real.exp (-2 * x) * (-2))) /
        (1 + Real.exp (-2 * x)) ^ 2) x := by
      unfold gCigar
      exact (hasDerivAt_const x (1 : ℝ)).div h2 (ne_of_gt (by positivity))
    convert h3 using 1
    unfold qKdV
    rw [exp_neg_two, exp_neg_two']; ring
  refine ⟨⟨?_, ?_⟩, hg_deriv u, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · unfold gCigar f1; rw [exp_neg_two, exp_neg_two']; ring
  · unfold RCigar f1; rw [exp_neg_two']; field_simp [hE, h1p, h1m]; ring
  · have hlin : HasDerivAt (fun τ : ℝ => u - 2 * τ) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub u
    have hcomp : HasDerivAt (gCigar ∘ fun τ : ℝ => u - 2 * τ) (qKdV (2 * (u - 2 * t)) * (-2)) t :=
      (hg_deriv (u - 2 * t)).comp t hlin
    change HasDerivAt (gCigar ∘ fun τ : ℝ => u - 2 * τ) (-RCigar (u - 2 * t) * gCigarFlow u t) t
    convert hcomp using 1
    unfold RCigar gCigarFlow gCigar qKdV
    set ξ : ℝ := u - 2 * t
    have hEξ : Real.exp (2 * ξ) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hp1 : 1 + Real.exp (2 * ξ) ≠ 0 := ne_of_gt (by positivity)
    have hm1 : 1 + (Real.exp (2 * ξ))⁻¹ ≠ 0 := ne_of_gt (by positivity)
    rw [exp_neg_two, exp_neg_two']; field_simp [hEξ, hp1, hm1]; ring
  · have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => 1 + Real.exp (2 * x)) (Real.exp (2 * u) * 2) u := by
      simpa using (h1.exp).const_add (1 : ℝ)
    have h3 : HasDerivAt FCigar ((Real.exp (2 * u) * 2) / (1 + Real.exp (2 * u))) u := by
      unfold FCigar; exact h2.log h1p
    convert h3 using 1
    unfold gCigar; rw [exp_neg_two]; field_simp [hE, h1p, h1m]; ring
  · exact (hg_deriv u).const_mul 2
  · unfold RCigar gCigar; rw [exp_neg_two]; field_simp [hE, h1p, h1m]; ring
  · unfold RCigar gCigar qKdV; rw [exp_neg_two, exp_neg_two']; field_simp [hE, h1p, h1m]; ring

theorem hamilton_ivey_3d_ricci_flow_pinching_algebra (L M N x y : ℝ) :
    let dL := L ^ 2 + M * N
    let dM := M ^ 2 + L * N
    let dN := N ^ 2 + L * M
    (2 * (dL + dM + dN) = (L + M) ^ 2 + (L + N) ^ 2 + (M + N) ^ 2 ∧ 0 ≤ dL + dM + dN) ∧
    (dL - dM = (L - M) * (L + M - N) ∧ dM - dN = (M - N) * (M + N - L)) ∧
    (L * (dM + dN) - (M + N) * dL = (L - N) * M ^ 2 + (L - M) * N ^ 2 ∧
     (N ≤ M → M ≤ L → 0 ≤ L * (dM + dN) - (M + N) * dL)) ∧
    (0 ≤ L → 0 ≤ M → 0 ≤ x →
      0 ≤ x * ((L ^ 2 - M * x) + (M ^ 2 - L * x)) - (L + M + x) * (-(x ^ 2 + L * M))) ∧
    (0 ≤ L → 0 ≤ y → y ≤ x →
      0 ≤ x * ((L ^ 2 + y * x) + (y ^ 2 - L * x)) - (L - y + x) * (-(x ^ 2 - L * y))) := by
  intro dL dM dN
  refine ⟨⟨by dsimp only [dL, dM, dN]; ring,
           by dsimp only [dL, dM, dN]; nlinarith [sq_nonneg (L + M), sq_nonneg (L + N), sq_nonneg (M + N)]⟩,
          ⟨by dsimp only [dL, dM]; ring, by dsimp only [dM, dN]; ring⟩,
          ⟨by dsimp only [dL, dM, dN]; ring,
           fun hNM hML => by dsimp only [dL, dM, dN]; nlinarith [sq_nonneg M, sq_nonneg N]⟩,
          fun hL hM hx => by
            have hid : x * ((L ^ 2 - M * x) + (M ^ 2 - L * x)) - (L + M + x) * (-(x ^ 2 + L * M)) =
                (L ^ 2 + M ^ 2) * x + L * M * (L + M + x) + x ^ 3 := by ring
            rw [hid]; positivity,
          fun hL hy hyx => by
            have hid : x * ((L ^ 2 + y * x) + (y ^ 2 - L * x)) - (L - y + x) * (-(x ^ 2 - L * y)) =
                ((L - y / 2) ^ 2 + 3 / 4 * y ^ 2) * (x - y) + y ^ 3 + x ^ 3 := by ring
            rw [hid]
            have h1 : 0 ≤ (L - y / 2) ^ 2 + 3 / 4 * y ^ 2 := by positivity
            have h2 : 0 ≤ x - y := by linarith
            have h3 : 0 ≤ x := by linarith
            nlinarith [mul_nonneg h1 h2, pow_nonneg hy 3, pow_nonneg h3 3]⟩

theorem punctured_sphere_euler_flip_and_ricci_trichotomy (k : ℤ) :
    ((2 : ℤ) - 0 > 0) ∧ ((2 : ℤ) - 2 = 0) ∧ (3 ≤ k → (2 : ℤ) - k ≤ -1) := by
  omega

end HamiltonPerelmanCigarSigmoidIsomorphismAnd3DRicciPinching

#print axioms HamiltonPerelmanCigarSigmoidIsomorphismAnd3DRicciPinching.hamilton_cigar_soliton_is_hodge117_sigmoid_gauge
#print axioms HamiltonPerelmanCigarSigmoidIsomorphismAnd3DRicciPinching.hamilton_ivey_3d_ricci_flow_pinching_algebra
#print axioms HamiltonPerelmanCigarSigmoidIsomorphismAnd3DRicciPinching.punctured_sphere_euler_flip_and_ricci_trichotomy
