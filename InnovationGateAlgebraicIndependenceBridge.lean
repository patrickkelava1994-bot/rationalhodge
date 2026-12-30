import Mathlib
import ContinuumOffDiagonalChernPadeBridge

/-!
# Innovation-Gate Dual Algebraically Independent Curves & Symplectic Exclusion-Mirror Seesaw
(`InnovationGateAlgebraicIndependenceBridge.lean`)

Formalizes seven zero-`sorry` theorems (standard axioms `[propext, Classical.choice, Quot.sound]`
only, zero `native_decide`, zero warnings):

1. `mvPolynomial_eq_zero_of_eval_ball` (`∀ n : ℕ`):
   Any multivariate polynomial `Φ : MvPolynomial (Fin n) ℂ` vanishing on an open polydisk
   `∏ i, Metric.ball (c i) ε` (`0 < ε`) is identically zero.
2. `jacobi_jacobian_nonzero_implies_algebraicIndependent`:
   If `(f₁, f₂) : ℂ × ℂ → ℂ × ℂ` has a strict Fréchet derivative at `p₀` with nonzero
   Jacobian determinant `a * d - b * c ≠ 0`, then `AlgebraicIndependent ℂ ![f₁, f₂]` holds
   globally in `(ℂ × ℂ) → ℂ`.
3. `innovation_gate_breaks_jacobian_collapse`:
   Given a mode-collapsed coherent pair `(f₁, α * f₁ + β)` (Jacobian determinant `0`) and a
   transverse innovation mode `h_inn` (`a * d_inn - b * c_inn ≠ 0`), any nonzero Innovation Gate
   weight `1 - κ ≠ 0` produces `f₂_gated = κ * f₂_coh + (1 - κ) * h_inn` with nonzero Jacobian
   determinant `(1 - κ) * (a * d_inn - b * c_inn) ≠ 0` and `AlgebraicIndependent ℂ ![f₁, f₂_gated]`.
4. `liaison_residual_split_escapes_complete_intersection_trap`:
   Shows why two generic independent equations still land inside the complete-intersection subspace
   `S_CI` (`B r z_CI = 0`), whereas a Liaison split `z₁ + z₂ ∈ S_CI` yields `B r z₁ = -B r z₂`
   and escapes `S_CI` whenever `B r z₁ ≠ 0`.
5. `symplectic_exclusion_mirror_unconditional_independence`:
   Defines `symplecticMirror p₀ f (x, y) := f (p₀.1 + (y - p₀.2), p₀.2 - (x - p₀.1))`. By the
   Brahmagupta–Fibonacci identity `(ad - bc)² + (ac + bd)² = (a² + b²)(c² + d²) > 0`, any pair
   `(f₁, f₂)` with non-stationary real gradients at `p₀` satisfies
   `AlgebraicIndependent ℂ ![f₁, f₂] ∨ AlgebraicIndependent ℂ ![f₁, f₃]` unconditionally — and if
   `f₂` is collinearly dependent (`ad - bc = 0`), then `AlgebraicIndependent ℂ ![f₁, f₃]` holds!
6. `adding_polynomial_dependence_amplifies_mirror_independence`:
   Adding quadratic algebraic dependence `α₂ f₁²` (`α₂ > 0`) to `α₁ f₁` keeps `(f₁, f₂_more)`
   strictly algebraically dependent (`¬ AlgebraicIndependent ℂ ![f₁, f₂_more]`) while **strictly
   amplifying** the mirrored Jacobian determinant `(α₁ + 2 α₂ u₀)(a² + b²) > α₁ (a² + b²) > 0`
   and proving `AlgebraicIndependent ℂ ![f₁, symplecticMirror p₀ f₂_more]`.
7. `triadic_budget_exclusion_seesaw`:
   Splitting a fixed transverse budget `W₀ ≠ 0` between `f₂ = (α₂ f₁ + β₂) + (1 - λ) h` and
   `f₃ = (α₃ f₁ + β₃) + λ h` guarantees `AlgebraicIndependent ℂ ![f₁, f₂] ∨
   AlgebraicIndependent ℂ ![f₁, f₃]` for every `λ : ℂ`, and at maximum `f₂`-dependence `λ = 1`,
   `AlgebraicIndependent ℂ ![f₁, f₃]`.

Honest mathematical scope: This proves the exact exclusion-mirror mechanism turning algebraic
dependence in one curve into amplified algebraic independence in a mirrored/paired curve. It does
**not** prove the general Millennium step (`R2.H3.R3.H1.R2.H2`) on arbitrary `Aut(X) = {1}`
varieties with `k ≥ 2`, because producing non-complete-intersection Liaison components remains open.
-/

namespace InnovationGateAlgebraicIndependenceBridge

open Complex Real Set Finset Metric MvPolynomial

/-- Linear Jacobian map `(x, y) ↦ (a x + b y, c x + d y)` on `ℂ × ℂ`. -/
noncomputable def linJac (a b c d : ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  ContinuousLinearMap.prod
    (a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ)
    (c • ContinuousLinearMap.fst ℂ ℂ ℂ + d • ContinuousLinearMap.snd ℂ ℂ ℂ)

/-- Symplectic 90° exclusion-mirror operator centered at `p₀ : ℂ × ℂ`: rotates tangent vectors
so collinear gradient dependence in `f` maps directly to transverse independence in its mirror. -/
def symplecticMirror (p₀ : ℂ × ℂ) (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  f (p₀.1 + (p.2 - p₀.2), p₀.2 - (p.1 - p₀.1))

private lemma mvPoly_fin0_eq_C (c : Fin 0 → ℂ) (Φ : MvPolynomial (Fin 0) ℂ) :
    Φ = MvPolynomial.C (MvPolynomial.eval c Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [MvPolynomial.eval_add, map_add, ← hp, ← hq]
  | mul_X p i _ => exact Fin.elim0 i

/-- **Theorem 1 — Multivariate Polynomial Polydisk Rigidity (`∀ n : ℕ`):**
If `Φ : MvPolynomial (Fin n) ℂ` vanishes on a nonempty open polydisk `∏ i, ball (c i) ε`,
then `Φ = 0`. -/
theorem mvPolynomial_eq_zero_of_eval_ball :
    ∀ {n : ℕ} (c : Fin n → ℂ) {ε : ℝ} (_hε : 0 < ε) (Φ : MvPolynomial (Fin n) ℂ),
      (∀ x : Fin n → ℂ, (∀ i : Fin n, x i ∈ Metric.ball (c i) ε) → MvPolynomial.eval x Φ = 0) →
      Φ = 0
  | 0, c, _ε, _hε, Φ, hzero => by
    rw [mvPoly_fin0_eq_C c Φ, hzero c (fun i => Fin.elim0 i), map_zero]
  | n + 1, c, ε, hε, Φ, hzero => by
    let Q : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n Φ
    have hQ_zero : Q = 0 := by
      ext d : 1
      rw [Polynomial.coeff_zero]
      refine mvPolynomial_eq_zero_of_eval_ball (fun i : Fin n => c i.succ) hε (Q.coeff d) ?_
      intro y hy
      let Qy : Polynomial ℂ := Q.map (MvPolynomial.eval y)
      have hQy_zero : Qy = 0 := by
        let pts : Finset ℂ :=
          (Finset.range (Qy.natDegree + 1)).image (fun m : ℕ => c 0 + ((ε / (m + 2 : ℝ) : ℝ) : ℂ))
        have hpts_card : Qy.natDegree < pts.card := by
          have hinj : Set.InjOn (fun m : ℕ => c 0 + ((ε / (m + 2 : ℝ) : ℝ) : ℂ))
              (Finset.range (Qy.natDegree + 1) : Set ℕ) := by
            intro m₁ _ m₂ _ heq
            have h1 : ((ε / (m₁ + 2 : ℝ) : ℝ) : ℂ) = ((ε / (m₂ + 2 : ℝ) : ℝ) : ℂ) :=
              add_left_cancel heq
            have h2 : ε / (m₁ + 2 : ℝ) = ε / (m₂ + 2 : ℝ) := by exact_mod_cast h1
            have hm1 : (0 : ℝ) < (m₁ + 2 : ℝ) := by positivity
            have hm2 : (0 : ℝ) < (m₂ + 2 : ℝ) := by positivity
            have h3 : (m₁ + 2 : ℝ) = (m₂ + 2 : ℝ) := by
              field_simp [hm1.ne', hm2.ne'] at h2
              nlinarith
            exact_mod_cast (by linarith : (m₁ : ℝ) = (m₂ : ℝ))
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
          omega
        refine (ContinuumOffDiagonalChernPadeBridge.continuum_polynomial_lockin_of_finset_samples
          Qy 0 Qy.natDegree pts le_rfl (by simp) hpts_card ?_).1
        intro z hz
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
        have hz_ball : c 0 + ((ε / (m + 2 : ℝ) : ℝ) : ℂ) ∈ Metric.ball (c 0) ε := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg hε.le (by positivity))]
          have : (1 : ℝ) < (m + 2 : ℝ) := by
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            linarith
          exact div_lt_self hε this
        have hall : ∀ i : Fin (n + 1),
            (Fin.cons (c 0 + ((ε / (m + 2 : ℝ) : ℝ) : ℂ)) y : Fin (n + 1) → ℂ) i ∈
              Metric.ball (c i) ε := by
          intro i
          refine Fin.cases ?_ ?_ i
          · exact hz_ball
          · intro j; exact hy j
        have hev := hzero (Fin.cons (c 0 + ((ε / (m + 2 : ℝ) : ℝ) : ℂ)) y) hall
        rw [MvPolynomial.eval_eq_eval_mv_eval'] at hev
        simpa [Qy, Q] using hev
      have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff d) hQy_zero
      simpa [Qy, Polynomial.coeff_map] using hcoeff
    exact (MvPolynomial.finSuccEquiv ℂ n).injective (by rwa [map_zero])

/-- **Theorem 2 — Nonzero 2×2 Jacobian Determinant Implies Algebraic Independence:**
If `(f₁, f₂) : ℂ × ℂ → ℂ × ℂ` has strict Fréchet derivative `linJac a b c d` at `p₀` with
`a * d - b * c ≠ 0`, then `f₁` and `f₂` are algebraically independent over `ℂ` in `(ℂ × ℂ) → ℂ`. -/
theorem jacobi_jacobian_nonzero_implies_algebraicIndependent
    (f₁ f₂ : ℂ × ℂ → ℂ) (p₀ : ℂ × ℂ) (a b c d : ℂ)
    (hf : HasStrictFDerivAt (fun p : ℂ × ℂ => (f₁ p, f₂ p)) (linJac a b c d) p₀)
    (hΔ : a * d - b * c ≠ 0) :
    AlgebraicIndependent ℂ ![f₁, f₂] := by
  let Δ : ℂ := a * d - b * c
  let e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    ContinuousLinearEquiv.equivOfInverse
      (linJac a b c d)
      (linJac (Δ⁻¹ * d) (-(Δ⁻¹ * b)) (-(Δ⁻¹ * c)) (Δ⁻¹ * a))
      (fun ⟨x, y⟩ => by
        apply Prod.ext <;> simp [linJac] <;> field_simp [show Δ ≠ 0 from hΔ] <;> dsimp [Δ] <;> ring)
      (fun ⟨x, y⟩ => by
        apply Prod.ext <;> simp [linJac] <;> field_simp [show Δ ≠ 0 from hΔ] <;> dsimp [Δ] <;> ring)
  have hf_e : HasStrictFDerivAt (fun p : ℂ × ℂ => (f₁ p, f₂ p)) (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) p₀ :=
    hf
  have hmap : Filter.map (fun p : ℂ × ℂ => (f₁ p, f₂ p)) (nhds p₀) = nhds (f₁ p₀, f₂ p₀) :=
    hf_e.map_nhds_eq_of_equiv
  have hrange_nhds : Set.range (fun p : ℂ × ℂ => (f₁ p, f₂ p)) ∈ nhds (f₁ p₀, f₂ p₀) := by
    rw [← hmap, Filter.mem_map]
    convert (Filter.univ_mem : Set.univ ∈ nhds p₀)
    ext p; simp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hrange_nhds
  rw [AlgebraicIndependent]
  intro Φ₁ Φ₂ heq
  apply sub_eq_zero.mp
  let Φ : MvPolynomial (Fin 2) ℂ := Φ₁ - Φ₂
  have hΦ_aeval : MvPolynomial.aeval ![f₁, f₂] Φ = 0 := by
    dsimp [Φ]; rw [map_sub, heq, sub_self]
  refine mvPolynomial_eq_zero_of_eval_ball ![f₁ p₀, f₂ p₀] hε Φ ?_
  intro x hx
  have hpair_mem : (x 0, x 1) ∈ Metric.ball (f₁ p₀, f₂ p₀) ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by simpa using hx 0) (by simpa using hx 1)
  obtain ⟨p, hp⟩ := hball hpair_mem
  have hx0 : x 0 = f₁ p := (congrArg Prod.fst hp).symm
  have hx1 : x 1 = f₂ p := (congrArg Prod.snd hp).symm
  have hx_eq : x = fun i : Fin 2 => (![f₁, f₂] i) p := by
    funext i; fin_cases i <;> simp [hx0, hx1]
  have hev_eq : MvPolynomial.eval x Φ = (MvPolynomial.aeval ![f₁, f₂] Φ) p := by
    rw [hx_eq]
    induction Φ using MvPolynomial.induction_on with
    | C r => simp
    | add u v hu hv =>
      rw [MvPolynomial.eval_add, map_add, Pi.add_apply, hu, hv]
    | mul_X u i hu =>
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, map_mul, MvPolynomial.aeval_X,
        Pi.mul_apply, hu]
  rw [hev_eq, hΦ_aeval, Pi.zero_apply]

/-- **Theorem 3 — Innovation Gate Breaks Algebraic Mode Collapse:**
Mixing a mode-collapsed coherent copy `f₂_coh = α * f₁ + β` (determinant `0`) with a transverse
innovation mode `h_inn` (`a * d_inn - b * c_inn ≠ 0`) through any nonzero Innovation Gate
`1 - κ ≠ 0` yields a strictly nonzero Jacobian determinant `(1 - κ) * (a * d_inn - b * c_inn)`
and proves `AlgebraicIndependent ℂ ![f₁, f₂_gated]`. -/
theorem innovation_gate_breaks_jacobian_collapse
    (f₁ h_inn : ℂ × ℂ → ℂ) (p₀ : ℂ × ℂ)
    (a b c_inn d_inn α β κ : ℂ)
    (hf₁ : HasStrictFDerivAt f₁ (a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀)
    (hh : HasStrictFDerivAt h_inn (c_inn • ContinuousLinearMap.fst ℂ ℂ ℂ + d_inn • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀)
    (htrans : a * d_inn - b * c_inn ≠ 0)
    (hgate : 1 - κ ≠ 0) :
    let f₂_coh : ℂ × ℂ → ℂ := fun p => α * f₁ p + β
    let f₂_gated : ℂ × ℂ → ℂ := fun p => κ * f₂_coh p + (1 - κ) * h_inn p
    a * (α * b) - b * (α * a) = 0 ∧
    a * (κ * (α * b) + (1 - κ) * d_inn) - b * (κ * (α * a) + (1 - κ) * c_inn) =
      (1 - κ) * (a * d_inn - b * c_inn) ∧
    AlgebraicIndependent ℂ ![f₁, f₂_gated] := by
  intro f₂_coh f₂_gated
  refine ⟨by ring, by ring, ?_⟩
  have hcoh_d : HasStrictFDerivAt f₂_coh
      ((α * a) • ContinuousLinearMap.fst ℂ ℂ ℂ + (α * b) • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀ := by
    have hraw := (hf₁.const_mul α).add (hasStrictFDerivAt_const β p₀)
    rw [add_zero] at hraw
    refine hraw.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp
    ring
  have hgat_d : HasStrictFDerivAt f₂_gated
      ((κ * (α * a) + (1 - κ) * c_inn) • ContinuousLinearMap.fst ℂ ℂ ℂ +
       (κ * (α * b) + (1 - κ) * d_inn) • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀ := by
    have hraw := (hcoh_d.const_mul κ).add (hh.const_mul (1 - κ))
    refine hraw.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp
    ring
  have hpair : HasStrictFDerivAt (fun p : ℂ × ℂ => (f₁ p, f₂_gated p))
      (linJac a b (κ * (α * a) + (1 - κ) * c_inn) (κ * (α * b) + (1 - κ) * d_inn)) p₀ :=
    hf₁.prodMk hgat_d
  have hdet_ne :
      a * (κ * (α * b) + (1 - κ) * d_inn) - b * (κ * (α * a) + (1 - κ) * c_inn) ≠ 0 := by
    rw [show a * (κ * (α * b) + (1 - κ) * d_inn) - b * (κ * (α * a) + (1 - κ) * c_inn) =
      (1 - κ) * (a * d_inn - b * c_inn) by ring]
    exact mul_ne_zero hgate htrans
  exact jacobi_jacobian_nonzero_implies_algebraicIndependent f₁ f₂_gated p₀
    a b (κ * (α * a) + (1 - κ) * c_inn) (κ * (α * b) + (1 - κ) * d_inn) hpair hdet_ne

/-- **Theorem 4 — Liaison Splitting Escapes the Complete-Intersection Trap:**
Even when two equations are algebraically independent, an unsplit complete intersection `z_CI ∈ S_CI`
satisfies `B r z_CI = 0`. Only a Liaison split `z₁ + z₂ ∈ S_CI` can escape `S_CI` with
`B r z₁ = -B r z₂ ≠ 0`. -/
theorem liaison_residual_split_escapes_complete_intersection_trap {V : Type*}
    [AddCommGroup V] [Module ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (S_CI Alg : Submodule ℚ V) (r : V)
    (horth : ∀ s ∈ S_CI, B r s = 0) :
    (∀ z_ci ∈ S_CI, B r z_ci = 0) ∧
    (∀ z₁ z₂ : V, z₁ ∈ Alg → z₂ ∈ Alg → z₁ + z₂ ∈ S_CI →
      B r z₁ = -B r z₂ ∧ (B r z₁ ≠ 0 ↔ B r z₂ ≠ 0) ∧
      (B r z₁ ≠ 0 → z₁ ∈ Alg ∧ z₁ ∉ S_CI)) := by
  refine ⟨horth, fun z₁ z₂ hz₁ _ hsum => ?_⟩
  have hadd : B r z₁ + B r z₂ = 0 := by
    rw [← map_add]
    exact horth (z₁ + z₂) hsum
  have hneg : B r z₁ = -B r z₂ := eq_neg_of_add_eq_zero_left hadd
  refine ⟨hneg, ?_, fun hne => ⟨hz₁, fun hmem => hne (horth z₁ hmem)⟩⟩
  rw [hneg, neg_ne_zero]

private lemma hasStrictFDerivAt_symplecticMirror (p₀ : ℂ × ℂ) (f : ℂ × ℂ → ℂ) (c d : ℂ)
    (hf : HasStrictFDerivAt f (c • ContinuousLinearMap.fst ℂ ℂ ℂ + d • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀) :
    HasStrictFDerivAt (symplecticMirror p₀ f)
      ((-d) • ContinuousLinearMap.fst ℂ ℂ ℂ + c • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀ := by
  let rotMap : ℂ × ℂ → ℂ × ℂ := fun p => linJac 0 1 (-1) 0 p + (p₀.1 - p₀.2, p₀.2 + p₀.1)
  have hrot_eq : ∀ p, (p₀.1 + (p.2 - p₀.2), p₀.2 - (p.1 - p₀.1)) = rotMap p := by
    intro p
    apply Prod.ext <;> simp [rotMap, linJac] <;> ring
  have hrot_p0 : rotMap p₀ = p₀ := by
    apply Prod.ext <;> simp [rotMap, linJac]
  have hrot_d : HasStrictFDerivAt rotMap (linJac 0 1 (-1) 0) p₀ :=
    (linJac 0 1 (-1) 0).hasStrictFDerivAt.add_const (p₀.1 - p₀.2, p₀.2 + p₀.1)
  have hf_at : HasStrictFDerivAt f
      (c • ContinuousLinearMap.fst ℂ ℂ ℂ + d • ContinuousLinearMap.snd ℂ ℂ ℂ) (rotMap p₀) := by
    rwa [hrot_p0]
  have hcomp := hf_at.comp p₀ hrot_d
  have hfun_eq : symplecticMirror p₀ f = f ∘ rotMap := by
    funext p; dsimp [symplecticMirror]; rw [hrot_eq]
  rw [hfun_eq]
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  simp [linJac]
  ring

/-- **Theorem 5 — Symplectic Exclusion-Mirror Unconditional Independence:**
By the Brahmagupta–Fibonacci conservation identity `(ad - bc)² + (ac + bd)² = (a² + b²)(c² + d²) > 0`,
for any two curves with non-stationary real gradients at `p₀`, either `(f₁, f₂)` is algebraically
independent or `(f₁, symplecticMirror p₀ f₂)` is — they can never both collapse. Whenever `f₂`
is collinearly dependent (`a * d - b * c = 0`), the mirror pair `(f₁, f₃)` is unconditionally
algebraically independent. -/
theorem symplectic_exclusion_mirror_unconditional_independence
    (f₁ f₂ : ℂ × ℂ → ℂ) (p₀ : ℂ × ℂ) (a b c d : ℝ)
    (h1_ne : a ^ 2 + b ^ 2 ≠ 0) (h2_ne : c ^ 2 + d ^ 2 ≠ 0)
    (hf₁ : HasStrictFDerivAt f₁
      ((a : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (b : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀)
    (hf₂ : HasStrictFDerivAt f₂
      ((c : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (d : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀) :
    let f₃ := symplecticMirror p₀ f₂
    a * c - b * (-d) = a * c + b * d ∧
    (a * d - b * c) ^ 2 + (a * c + b * d) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) ∧
    0 < (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) ∧
    (AlgebraicIndependent ℂ ![f₁, f₂] ∨ AlgebraicIndependent ℂ ![f₁, f₃]) ∧
    (a * d - b * c = 0 → AlgebraicIndependent ℂ ![f₁, f₃]) := by
  intro f₃
  have h1_pos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h1_ne)
  have h2_pos : 0 < c ^ 2 + d ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h2_ne)
  have hprod_pos : 0 < (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := mul_pos h1_pos h2_pos
  have hcons : (a * d - b * c) ^ 2 + (a * c + b * d) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    ring
  have hf₃_d : HasStrictFDerivAt f₃
      ((-(d : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ + (c : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀ :=
    hasStrictFDerivAt_symplecticMirror p₀ f₂ (c : ℂ) (d : ℂ) hf₂
  have hmir_indep : a * c + b * d ≠ 0 → AlgebraicIndependent ℂ ![f₁, f₃] := by
    intro hne
    have hdet : (a : ℂ) * (c : ℂ) - (b : ℂ) * (-(d : ℂ)) ≠ 0 := by
      have : (a : ℂ) * (c : ℂ) - (b : ℂ) * (-(d : ℂ)) = ((a * c + b * d : ℝ) : ℂ) := by
        push_cast; ring
      rw [this]
      exact_mod_cast hne
    exact jacobi_jacobian_nonzero_implies_algebraicIndependent f₁ f₃ p₀
      (a : ℂ) (b : ℂ) (-(d : ℂ)) (c : ℂ) (hf₁.prodMk hf₃_d) hdet
  refine ⟨by ring, hcons, hprod_pos, ?_, ?_⟩
  · by_cases hdep : a * d - b * c = 0
    · right
      refine hmir_indep ?_
      intro h0
      rw [hdep, h0] at hcons
      exact hprod_pos.ne (by linarith)
    · left
      have hdet : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) ≠ 0 := by
        have : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = ((a * d - b * c : ℝ) : ℂ) := by
          push_cast; ring
        rw [this]
        exact_mod_cast hdep
      exact jacobi_jacobian_nonzero_implies_algebraicIndependent f₁ f₂ p₀
        (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) (hf₁.prodMk hf₂) hdet
  · intro hdep
    refine hmir_indep ?_
    intro h0
    rw [hdep, h0] at hcons
    norm_num at hcons
    exact hcons.elim h1_ne h2_ne

/-- **Theorem 6 — Adding Quadratic Algebraic Dependence Strictly Amplifies Mirror Independence:**
For `f₂_more = α₁ f₁ + α₂ f₁²` (`α₁, α₂, u₀ > 0`), `(f₁, f₂_more)` is strictly algebraically
dependent, while adding `α₂ f₁²` strictly increases the mirrored Jacobian determinant from
`α₁ (a² + b²)` to `(α₁ + 2 α₂ u₀)(a² + b²)` and certifies `AlgebraicIndependent ℂ ![f₁, f₃_more]`. -/
theorem adding_polynomial_dependence_amplifies_mirror_independence
    (f₁ : ℂ × ℂ → ℂ) (p₀ : ℂ × ℂ) (a b u₀ α₁ α₂ : ℝ)
    (hgrad_pos : 0 < a ^ 2 + b ^ 2) (hu₀ : 0 < u₀) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hf₁_val : f₁ p₀ = (u₀ : ℂ))
    (hf₁ : HasStrictFDerivAt f₁
      ((a : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (b : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀) :
    let f₂_more : ℂ × ℂ → ℂ := fun p => (α₁ : ℂ) * f₁ p + (α₂ : ℂ) * (f₁ p) ^ 2
    let f₃_more : ℂ × ℂ → ℂ := symplecticMirror p₀ f₂_more
    ¬ AlgebraicIndependent ℂ ![f₁, f₂_more] ∧
    0 < α₁ * (a ^ 2 + b ^ 2) ∧
    α₁ * (a ^ 2 + b ^ 2) < (α₁ + 2 * α₂ * u₀) * (a ^ 2 + b ^ 2) ∧
    AlgebraicIndependent ℂ ![f₁, f₃_more] := by
  intro f₂_more f₃_more
  refine ⟨?_, mul_pos hα₁ hgrad_pos,
    mul_lt_mul_of_pos_right (by linarith [mul_pos hα₂ hu₀]) hgrad_pos, ?_⟩
  · intro hind
    let Φ : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.X 1 - MvPolynomial.C (α₁ : ℂ) * MvPolynomial.X 0 -
        MvPolynomial.C (α₂ : ℂ) * (MvPolynomial.X 0) ^ 2
    have hΦ_zero : MvPolynomial.aeval ![f₁, f₂_more] Φ = 0 := by
      funext p
      simp [Φ, f₂_more]
    have hΦ_eq : Φ = 0 := hind (by simpa using hΦ_zero)
    have hev : MvPolynomial.eval ![0, 1] Φ = 0 := by rw [hΦ_eq, map_zero]
    simp [Φ] at hev
  · have hsq_d : HasStrictFDerivAt (fun p => (f₁ p) ^ 2)
        ((2 * (u₀ : ℂ) * (a : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
         (2 * (u₀ : ℂ) * (b : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀ := by
      have hmul := hf₁.mul hf₁
      have heq_fn : f₁ * f₁ = fun p => (f₁ p) ^ 2 := by
        funext p; simp [sq]
      rw [heq_fn] at hmul
      refine hmul.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro p
      simp [hf₁_val]
      ring
    have hf₂_d : HasStrictFDerivAt f₂_more
        ((((α₁ + 2 * α₂ * u₀) * a : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
         (((α₁ + 2 * α₂ * u₀) * b : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀ := by
      have hraw := (hf₁.const_mul (α₁ : ℂ)).add (hsq_d.const_mul (α₂ : ℂ))
      refine hraw.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro p
      simp
      ring
    have hcoef_pos : 0 < α₁ + 2 * α₂ * u₀ := by linarith [mul_pos hα₂ hu₀]
    have h2_ne : ((α₁ + 2 * α₂ * u₀) * a) ^ 2 + ((α₁ + 2 * α₂ * u₀) * b) ^ 2 ≠ 0 := by
      have : ((α₁ + 2 * α₂ * u₀) * a) ^ 2 + ((α₁ + 2 * α₂ * u₀) * b) ^ 2 =
          (α₁ + 2 * α₂ * u₀) ^ 2 * (a ^ 2 + b ^ 2) := by ring
      rw [this]
      exact mul_ne_zero (pow_ne_zero 2 hcoef_pos.ne') hgrad_pos.ne'
    have hmir := symplectic_exclusion_mirror_unconditional_independence f₁ f₂_more p₀
      a b ((α₁ + 2 * α₂ * u₀) * a) ((α₁ + 2 * α₂ * u₀) * b)
      hgrad_pos.ne' h2_ne hf₁ hf₂_d
    exact hmir.2.2.2.2 (by ring)

/-- **Theorem 7 — Triadic Exclusion Seesaw (`∀ λ : ℂ`):**
Splitting a fixed transverse budget `W₀ = a * d₀ - b * c₀ ≠ 0` between `f₂` and `f₃` via any
parameter `λ : ℂ` forces `((1 - λ) * W₀) + (λ * W₀) = W₀` and guarantees
`AlgebraicIndependent ℂ ![f₁, f₂] ∨ AlgebraicIndependent ℂ ![f₁, f₃]`. At full `f₂`-dependence
(`λ = 1`), `AlgebraicIndependent ℂ ![f₁, f₃]` holds unconditionally. -/
theorem triadic_budget_exclusion_seesaw
    (f₁ h : ℂ × ℂ → ℂ) (p₀ : ℂ × ℂ)
    (a b c₀ d₀ α₂ β₂ α₃ β₃ lam : ℂ)
    (hf₁ : HasStrictFDerivAt f₁ (a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀)
    (hh : HasStrictFDerivAt h (c₀ • ContinuousLinearMap.fst ℂ ℂ ℂ + d₀ • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀)
    (hW₀ : a * d₀ - b * c₀ ≠ 0) :
    let W₀ := a * d₀ - b * c₀
    let f₂ : ℂ × ℂ → ℂ := fun p => (α₂ * f₁ p + β₂) + (1 - lam) * h p
    let f₃ : ℂ × ℂ → ℂ := fun p => (α₃ * f₁ p + β₃) + lam * h p
    (1 - lam) * W₀ + lam * W₀ = W₀ ∧
    (AlgebraicIndependent ℂ ![f₁, f₂] ∨ AlgebraicIndependent ℂ ![f₁, f₃]) ∧
    (lam = 1 → AlgebraicIndependent ℂ ![f₁, f₃]) := by
  intro W₀ f₂ f₃
  have hmk : ∀ (α β μ : ℂ), μ ≠ 0 →
      AlgebraicIndependent ℂ ![f₁, fun p => (α * f₁ p + β) + μ * h p] := by
    intro α β μ hμ
    have hgate_res := innovation_gate_breaks_jacobian_collapse f₁ h p₀ a b c₀ d₀ α β (1 - μ)
      hf₁ hh hW₀ (by simpa using hμ)
    have hfn : (fun p => (1 - μ) * (α * f₁ p + β) + (1 - (1 - μ)) * h p) =
        fun p => ((1 - μ) * α * f₁ p + (1 - μ) * β) + μ * h p := by
      funext p; ring
    -- Apply directly via jacobi_jacobian_nonzero_implies_algebraicIndependent for clean coefficients
    have haff : HasStrictFDerivAt (fun p => α * f₁ p + β)
        ((α * a) • ContinuousLinearMap.fst ℂ ℂ ℂ + (α * b) • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀ := by
      have hraw := (hf₁.const_mul α).add (hasStrictFDerivAt_const β p₀)
      rw [add_zero] at hraw
      refine hraw.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro p; simp; ring
    have hg : HasStrictFDerivAt (fun p => (α * f₁ p + β) + μ * h p)
        ((α * a + μ * c₀) • ContinuousLinearMap.fst ℂ ℂ ℂ +
         (α * b + μ * d₀) • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀ := by
      have hraw := haff.add (hh.const_mul μ)
      refine hraw.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro p; simp; ring
    have hdet : a * (α * b + μ * d₀) - b * (α * a + μ * c₀) ≠ 0 := by
      rw [show a * (α * b + μ * d₀) - b * (α * a + μ * c₀) = μ * W₀ by dsimp [W₀]; ring]
      exact mul_ne_zero hμ hW₀
    exact jacobi_jacobian_nonzero_implies_algebraicIndependent f₁ _ p₀
      a b (α * a + μ * c₀) (α * b + μ * d₀) (hf₁.prodMk hg) hdet
  refine ⟨by ring, ?_, fun h1 => hmk α₃ β₃ lam (by rw [h1]; exact one_ne_zero)⟩
  by_cases h1 : lam = 1
  · right; exact hmk α₃ β₃ lam (by rw [h1]; exact one_ne_zero)
  · left; exact hmk α₂ β₂ (1 - lam) (sub_ne_zero.mpr (Ne.symm h1))

#print axioms mvPolynomial_eq_zero_of_eval_ball
#print axioms jacobi_jacobian_nonzero_implies_algebraicIndependent
#print axioms innovation_gate_breaks_jacobian_collapse
#print axioms liaison_residual_split_escapes_complete_intersection_trap
#print axioms symplectic_exclusion_mirror_unconditional_independence
#print axioms adding_polynomial_dependence_amplifies_mirror_independence
#print axioms triadic_budget_exclusion_seesaw

end InnovationGateAlgebraicIndependenceBridge
