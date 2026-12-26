import Mathlib

/-!
  hodge290.lean (PythagoreanPeriodQuadricFrameAndZZSelfCorrespondenceBridge)
  ---------------------------------------------------------------------------
  Formalizes the Pythagorean metric geometry of Hodge periods and `Z × Z`
  self-correspondences:
    1. **Period Quadric Orthogonal 2-Frame (`Ω = u + i v`):**
       For any symmetric bilinear form `Q` on an integral domain `K` with `2 ≠ 0`
       and `i² = -1`, `(Q(u, u) + i² Q(v, v) = 0 ∧ 2 Q(u, v) = 0)` is equivalent to
       the Pythagorean equal-norm & orthogonality condition `Q(u, u) = Q(v, v) ∧ Q(u, v) = 0`;
    2. **Hodge–Riemann Pythagorean Defect & Saturation:**
       `2 N_- = (N_+ + N_-) - (N_+ - N_-)` and `2 N_+ = (N_+ + N_-) + (N_+ - N_-)`,
       with `N_- = 0 ↔ N_+ + N_- = N_+ - N_-` over `ℝ`;
    3. **`Z × Z` Idempotent Self-Correspondence Projector Bridge:**
       For a `ℚ`-linear projector `P : V →ₗ[ℚ] V` preserving `Alg : Submodule ℚ V`,
       any `x ∈ Alg` with `P x ≠ 0` gives a nonzero projected algebraic class
       `P x ∈ LinearMap.range P ⊓ Alg`.
-/

namespace PythagoreanPeriodQuadricFrameAndZZSelfCorrespondenceBridge

/-- **Theorem 1 (Period Quadric Isotropic Condition ↔ Pythagorean 2-Frame):** -/
theorem period_quadric_isotropic_iff_pythagorean_two_frame
    {K : Type*} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0)
    (Quu Qvv Quv im : K) (him : im ^ 2 = -1) :
    let cRe := Quu + im ^ 2 * Qvv
    let cIm := 2 * Quv
    (cRe = 0 ∧ cIm = 0) ↔ (Quu = Qvv ∧ Quv = 0) := by
  intro cRe cIm
  have hRe : cRe = Quu - Qvv := by
    dsimp only [cRe]; linear_combination Qvv * him
  rw [hRe]
  constructor
  · rintro ⟨h1, h2'⟩
    refine ⟨sub_eq_zero.mp h1, ?_⟩
    rcases mul_eq_zero.mp h2' with htwo | hq
    · exact False.elim (h2 htwo)
    · exact hq
  · rintro ⟨hq, huv⟩
    dsimp only [cIm]
    rw [hq, huv]
    simp

/-- **Theorem 2 (Pythagorean Defect Extraction & Saturation Identity):** -/
theorem pythagorean_defect_and_saturation_identity :
    (∀ {K : Type*} [CommRing K] (Np Nm : K),
      (Np + Nm) - (Np - Nm) = 2 * Nm ∧
      (Np + Nm) + (Np - Nm) = 2 * Np) ∧
    (∀ Np Nm : ℝ,
      (Np + Nm) - (Np - Nm) = 2 * Nm ∧
      (Nm = 0 ↔ Np + Nm = Np - Nm)) := by
  refine ⟨by intro K _ Np Nm; exact ⟨by ring, by ring⟩, ?_⟩
  intro Np Nm
  exact ⟨by ring, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- **Theorem 3 (`Z × Z` Idempotent Self-Correspondence Projected Witness):** -/
theorem zz_idempotent_projector_yields_nonzero_alg_witness
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (P : V →ₗ[ℚ] V) (Alg : Submodule ℚ V)
    (hAlg_P : ∀ {v : V}, v ∈ Alg → P v ∈ Alg)
    (hSeed : ∃ x ∈ Alg, P x ≠ 0) :
    ∃ y ∈ LinearMap.range P ⊓ Alg, y ≠ 0 := by
  obtain ⟨x, hxAlg, hPx⟩ := hSeed
  exact ⟨P x, ⟨⟨x, rfl⟩, hAlg_P hxAlg⟩, hPx⟩

end PythagoreanPeriodQuadricFrameAndZZSelfCorrespondenceBridge

#print axioms PythagoreanPeriodQuadricFrameAndZZSelfCorrespondenceBridge.period_quadric_isotropic_iff_pythagorean_two_frame
#print axioms PythagoreanPeriodQuadricFrameAndZZSelfCorrespondenceBridge.pythagorean_defect_and_saturation_identity
#print axioms PythagoreanPeriodQuadricFrameAndZZSelfCorrespondenceBridge.zz_idempotent_projector_yields_nonzero_alg_witness
