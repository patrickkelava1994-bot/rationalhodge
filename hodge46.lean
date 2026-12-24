/-
  hodge46.lean (CriticalLineAndCoxeterD4ZoomCert)

  Self-contained Lean 4 + Mathlib4 formalization applying the Concentric Zoom
  Contraction Bridge of `hodge45.lean` (`concentric_newton_zoom_bridge`) to:

    1. Section 1 — Abstract Reflection-Symmetry Locks (Backward Shell ⇒ Exact Axis Lock):
       - `critical_line_newton_zoom_lock`: For ANY holomorphic/complex-differentiable
         function `g` with vertical reflection root symmetry
           `g z = 0 → g (2 σ₀ - conj z) = 0`,
         passing a single finite backward shell check centered on `z₀.re = σ₀`
         simultaneously certifies:
           (a) the entire implicit forward infinite-depth zoom `T^[n] z₀ ∈ closedBall z* (K^n r₀)`,
           (b) uniform residual decay `‖g (T^[n] z₀)‖ ≤ L (K^n r₀)` for all `n : ℕ`, AND
           (c) EXACT line membership `z*.re = σ₀` (zero oracle jump).
       - `riemann_critical_line_newton_lock`: Specialization to `σ₀ = 1/2`
         (`s ↦ 1 - conj s`), proving that any symmetric contraction ball centered on
         `Re(z₀) = 1/2` forces `Re(z*) = 1/2` identically.
       - `real_axis_conjugate_newton_lock`: Horizontal reflection lock (`z ↦ conj z`)
         forcing `Im(z*) = 0` identically for balls centered on the real axis.

    2. Section 2 — Complexified Coxeter `D₄` Spectral Surface `P₅(z)` (`hodge38.lean`):
       - `P₅(z) = z⁵ + 4 z⁴ + 3 z³ + 4 z² + 4 z + 2` governs the `(+ , triv)` and
         `(- , triv)` Gram eigenvalues `144 t P₅(t)` and `48 t P₅(t)` in `hodge38.lean`.
       - `coxeter_D4_RHP_vortex_certified`: Although `P₅(t) > 0` for all real `t > 0`
         (`hodge38.wannerer_coxeter_D4_ray_hodge_riemann`), `P₅` is NOT Hurwitz-stable:
         we certify a unique right-half-plane degeneracy vortex
           `z* ∈ closedBall (39/128 + 255/256 i) (1/128)` (`K = 1/4`, `L = 15`),
         strictly inside `(19/64, 5/16) × (253/256, 257/256)` (`0 < z*.re`), with
         transversality gap `13 < ‖P₅'(z*)‖`, conjugate vortex `P₅(conj z*) = 0`,
         and all-depth implicit forward zoom envelopes.
       - `coxeter_D4_real_negative_root_locked`: Live instantiation of
         `real_axis_conjugate_newton_lock` on `P₅(z)` at `z₀ = -27/8`, `r₀ = 1/64`
         (`K = 1/8`, `L = 185`), proving `z*.im = 0` identically from complex Banach
         contraction + conjugate reflection symmetry!

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib
import hodge38
import hodge45

open scoped BigOperators
open Filter Topology
open WannererCoxeterD4Ray
open ConcentricScaleResolventBridge

namespace CriticalLineAndCoxeterD4ZoomCert

/-! ============================================================================
    SECTION 1 — ABSTRACT REFLECTION-SYMMETRY LOCKS ON CONCENTRIC ZOOM BALLS
    ============================================================================ -/

section ReflectionSymmetryLocks

/-- Vertical reflection across the line `Re(z) = σ₀`: `z ↦ 2 σ₀ - conj(z)`. -/
noncomputable def reflectVertical (σ0 : ℝ) (z : ℂ) : ℂ :=
  ((2 * σ0 : ℝ) : ℂ) - starRingEnd ℂ z

private lemma reflectVertical_re (σ0 : ℝ) (z : ℂ) :
    (reflectVertical σ0 z).re = 2 * σ0 - z.re := by
  simp [reflectVertical]

private lemma norm_reflectVertical_sub {σ0 : ℝ} {z0 z : ℂ} (hre : z0.re = σ0) :
    ‖reflectVertical σ0 z - z0‖ = ‖z - z0‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    reflectVertical, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, hre]
  ring

private lemma norm_conj_sub {z0 z : ℂ} (him : z0.im = 0) :
    ‖starRingEnd ℂ z - z0‖ = ‖z - z0‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, him]
  ring

/-- **Theorem 1A (Vertical Critical-Line Reflection Lock via Concentric Newton Zoom):**
    Suppose `g` has complex derivative `g'` and root symmetry across `Re(z) = σ₀`:
      `∀ z, g z = 0 → g (2 σ₀ - conj z) = 0`.
    If `g` passes a single finite backward contraction check on `closedBall z0 r0`
    centered on the symmetry line (`z0.re = σ₀`), then:
      1. There exists a unique root `z* ∈ closedBall z0 r0` of `g`;
      2. **Exact symmetry lock:** `z*.re = σ₀` identically (no floating-point slack);
      3. **Implicit forward infinite-depth zoom:** at EVERY `n : ℕ`,
         `T^[n] z0 ∈ closedBall z* (K^n * r0)` and `‖g (T^[n] z0)‖ ≤ L * (K^n * r0)`. -/
theorem critical_line_newton_zoom_lock {g g' : ℂ → ℂ} {z0 A : ℂ} {σ0 r0 K L : ℝ}
    (hA : A ≠ 0) (hr : 0 ≤ r0) (hK0 : 0 ≤ K) (hK1 : K < 1) (hL0 : 0 ≤ L)
    (hz0_re : z0.re = σ0)
    (hg : ∀ w : ℂ, HasDerivAt g (g' w) w)
    (hsym : ∀ z : ℂ, g z = 0 → g (reflectVertical σ0 z) = 0)
    (hg'_ub : ∀ w ∈ Metric.closedBall z0 r0, ‖g' w‖ ≤ L)
    (hT'_ub : ∀ w ∈ Metric.closedBall z0 r0, ‖1 - A * g' w‖ ≤ K)
    (hres0 : ‖A * g z0‖ ≤ (1 - K) * r0) :
    let T : ℂ → ℂ := fun z => z - A * g z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0 r0 ∧ g z_star = 0 ∧
      z_star.re = σ0 ∧
      (∀ n : ℕ, T^[n] z0 ∈ Metric.closedBall z_star (K ^ n * r0)) ∧
      (∀ n : ℕ, ‖g (T^[n] z0)‖ ≤ L * (K ^ n * r0)) := by
  dsimp only
  let T : ℂ → ℂ := fun z => z - A * g z
  have hT_deriv : ∀ w : ℂ, HasDerivAt T (1 - A * g' w) w := fun w =>
    (hasDerivAt_id w).sub ((hg w).const_mul A)
  have hT_lip : ∀ x ∈ Metric.closedBall z0 r0, ∀ y ∈ Metric.closedBall z0 r0,
      ‖T y - T x‖ ≤ K * ‖y - x‖ := fun x hx y hy =>
    concentric_mvt_closedBall hT_deriv hT'_ub hx hy
  obtain ⟨z_star, ⟨hz_mem, hgz, hshells, hres⟩, _⟩ :=
    concentric_newton_zoom_bridge hA hr hK0 hK1 hL0 hg hg'_ub hT'_ub hres0
  have hroot_uniq : ∀ y ∈ Metric.closedBall z0 r0, g y = 0 → y = z_star := by
    intro y hy_mem hgy
    have hTy : T y = y := by dsimp only [T]; rw [hgy, mul_zero, sub_zero]
    have hTz : T z_star = z_star := by dsimp only [T]; rw [hgz, mul_zero, sub_zero]
    have hle : ‖y - z_star‖ ≤ K * ‖y - z_star‖ := by
      have hl := hT_lip z_star hz_mem y hy_mem
      rwa [hTy, hTz] at hl
    have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hz_ref_mem : reflectVertical σ0 z_star ∈ Metric.closedBall z0 r0 := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_reflectVertical_sub hz0_re]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz_mem
  have hz_ref_eq : reflectVertical σ0 z_star = z_star :=
    hroot_uniq (reflectVertical σ0 z_star) hz_ref_mem (hsym z_star hgz)
  have hz_re : z_star.re = σ0 := by
    have h := congrArg Complex.re hz_ref_eq
    rw [reflectVertical_re] at h
    linarith
  refine ⟨z_star, ⟨hz_mem, hgz, hz_re, hshells, hres⟩, ?_⟩
  rintro y ⟨hy_mem, hgy, -, -, -⟩
  exact hroot_uniq y hy_mem hgy

/-- **Theorem 1B (Riemann Critical-Line Specialization `Re(s) = 1/2`):**
    For ANY complex-differentiable function `g` with functional-equation root symmetry
      `g s = 0 → g (1 - conj s) = 0`,
    any concentric Newton contraction ball centered on `Re(z0) = 1/2` forces the unique
    enclosed root `z*` to lie EXACTLY on the critical line `z*.re = 1/2`. -/
theorem riemann_critical_line_newton_lock {g g' : ℂ → ℂ} {z0 A : ℂ} {r0 K L : ℝ}
    (hA : A ≠ 0) (hr : 0 ≤ r0) (hK0 : 0 ≤ K) (hK1 : K < 1) (hL0 : 0 ≤ L)
    (hz0_re : z0.re = (1 / 2 : ℝ))
    (hg : ∀ w : ℂ, HasDerivAt g (g' w) w)
    (hsym : ∀ s : ℂ, g s = 0 → g (1 - starRingEnd ℂ s) = 0)
    (hg'_ub : ∀ w ∈ Metric.closedBall z0 r0, ‖g' w‖ ≤ L)
    (hT'_ub : ∀ w ∈ Metric.closedBall z0 r0, ‖1 - A * g' w‖ ≤ K)
    (hres0 : ‖A * g z0‖ ≤ (1 - K) * r0) :
    let T : ℂ → ℂ := fun z => z - A * g z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0 r0 ∧ g z_star = 0 ∧
      z_star.re = (1 / 2 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0 ∈ Metric.closedBall z_star (K ^ n * r0)) ∧
      (∀ n : ℕ, ‖g (T^[n] z0)‖ ≤ L * (K ^ n * r0)) := by
  have hsym' : ∀ z : ℂ, g z = 0 → g (reflectVertical (1 / 2 : ℝ) z) = 0 := by
    intro z hz
    have heq : reflectVertical (1 / 2 : ℝ) z = 1 - starRingEnd ℂ z := by
      unfold reflectVertical; push_cast; ring
    rw [heq]; exact hsym z hz
  exact critical_line_newton_zoom_lock hA hr hK0 hK1 hL0 hz0_re hg hsym' hg'_ub hT'_ub hres0

/-- **Theorem 1C (Real-Axis Conjugate Reflection Lock `Im(z*) = 0`):**
    For ANY complex-differentiable function `g` with conjugate root symmetry
      `g z = 0 → g (conj z) = 0`,
    any concentric Newton contraction ball centered on the real axis (`z0.im = 0`)
    forces the unique enclosed root `z*` to be strictly real (`z*.im = 0`). -/
theorem real_axis_conjugate_newton_lock {g g' : ℂ → ℂ} {z0 A : ℂ} {r0 K L : ℝ}
    (hA : A ≠ 0) (hr : 0 ≤ r0) (hK0 : 0 ≤ K) (hK1 : K < 1) (hL0 : 0 ≤ L)
    (hz0_im : z0.im = 0)
    (hg : ∀ w : ℂ, HasDerivAt g (g' w) w)
    (hsym : ∀ z : ℂ, g z = 0 → g (starRingEnd ℂ z) = 0)
    (hg'_ub : ∀ w ∈ Metric.closedBall z0 r0, ‖g' w‖ ≤ L)
    (hT'_ub : ∀ w ∈ Metric.closedBall z0 r0, ‖1 - A * g' w‖ ≤ K)
    (hres0 : ‖A * g z0‖ ≤ (1 - K) * r0) :
    let T : ℂ → ℂ := fun z => z - A * g z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0 r0 ∧ g z_star = 0 ∧
      z_star.im = 0 ∧
      (∀ n : ℕ, T^[n] z0 ∈ Metric.closedBall z_star (K ^ n * r0)) ∧
      (∀ n : ℕ, ‖g (T^[n] z0)‖ ≤ L * (K ^ n * r0)) := by
  dsimp only
  let T : ℂ → ℂ := fun z => z - A * g z
  have hT_deriv : ∀ w : ℂ, HasDerivAt T (1 - A * g' w) w := fun w =>
    (hasDerivAt_id w).sub ((hg w).const_mul A)
  have hT_lip : ∀ x ∈ Metric.closedBall z0 r0, ∀ y ∈ Metric.closedBall z0 r0,
      ‖T y - T x‖ ≤ K * ‖y - x‖ := fun x hx y hy =>
    concentric_mvt_closedBall hT_deriv hT'_ub hx hy
  obtain ⟨z_star, ⟨hz_mem, hgz, hshells, hres⟩, _⟩ :=
    concentric_newton_zoom_bridge hA hr hK0 hK1 hL0 hg hg'_ub hT'_ub hres0
  have hroot_uniq : ∀ y ∈ Metric.closedBall z0 r0, g y = 0 → y = z_star := by
    intro y hy_mem hgy
    have hTy : T y = y := by dsimp only [T]; rw [hgy, mul_zero, sub_zero]
    have hTz : T z_star = z_star := by dsimp only [T]; rw [hgz, mul_zero, sub_zero]
    have hle : ‖y - z_star‖ ≤ K * ‖y - z_star‖ := by
      have hl := hT_lip z_star hz_mem y hy_mem
      rwa [hTy, hTz] at hl
    have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hz_conj_mem : starRingEnd ℂ z_star ∈ Metric.closedBall z0 r0 := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_conj_sub hz0_im]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz_mem
  have hz_conj_eq : starRingEnd ℂ z_star = z_star :=
    hroot_uniq (starRingEnd ℂ z_star) hz_conj_mem (hsym z_star hgz)
  have hz_im : z_star.im = 0 := by
    have h := congrArg Complex.im hz_conj_eq
    simp only [Complex.conj_im] at h
    linarith
  refine ⟨z_star, ⟨hz_mem, hgz, hz_im, hshells, hres⟩, ?_⟩
  rintro y ⟨hy_mem, hgy, -, -, -⟩
  exact hroot_uniq y hy_mem hgy

end ReflectionSymmetryLocks

/-! ============================================================================
    SECTION 2 — COMPLEXIFIED COXETER `D₄` SPECTRAL SURFACE `P₅(z)` (`hodge38.lean`)
    ============================================================================ -/

section CoxeterD4SpectralSurface

private noncomputable def cRat (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

/-- Complexified Coxeter `D₄` triality-ray spectral polynomial from `hodge38.lean`:
    `P₅(z) = z⁵ + 4 z⁴ + 3 z³ + 4 z² + 4 z + 2`. -/
noncomputable def P5C (z : ℂ) : ℂ :=
  z ^ 5 + 4 * z ^ 4 + 3 * z ^ 3 + 4 * z ^ 2 + 4 * z + 2

noncomputable def dP5C (z : ℂ) : ℂ :=
  5 * z ^ 4 + 16 * z ^ 3 + 9 * z ^ 2 + 8 * z + 4

noncomputable def d2P5C (z : ℂ) : ℂ :=
  20 * z ^ 3 + 48 * z ^ 2 + 18 * z + 8

noncomputable def d3P5C (z : ℂ) : ℂ :=
  60 * z ^ 2 + 96 * z + 18

noncomputable def d4P5C (z : ℂ) : ℂ :=
  120 * z + 96

noncomputable def d5P5C (_ : ℂ) : ℂ := 120

private lemma hasDerivAt_P5C (z : ℂ) : HasDerivAt P5C (dP5C z) z := by
  have h5 := hasDerivAt_pow 5 z
  have h4 := (hasDerivAt_pow 4 z).const_mul (4 : ℂ)
  have h3 := (hasDerivAt_pow 3 z).const_mul (3 : ℂ)
  have h2 := (hasDerivAt_pow 2 z).const_mul (4 : ℂ)
  have h1 := (hasDerivAt_id z).const_mul (4 : ℂ)
  refine (((((h5.add h4).add h3).add h2).add h1).add_const (2 : ℂ)).congr_deriv ?_
  unfold dP5C; ring

private lemma hasDerivAt_dP5C (z : ℂ) : HasDerivAt dP5C (d2P5C z) z := by
  have h4 := (hasDerivAt_pow 4 z).const_mul (5 : ℂ)
  have h3 := (hasDerivAt_pow 3 z).const_mul (16 : ℂ)
  have h2 := (hasDerivAt_pow 2 z).const_mul (9 : ℂ)
  have h1 := (hasDerivAt_id z).const_mul (8 : ℂ)
  refine ((((h4.add h3).add h2).add h1).add_const (4 : ℂ)).congr_deriv ?_
  unfold d2P5C; ring

private lemma P5C_conj (z : ℂ) : P5C (starRingEnd ℂ z) = starRingEnd ℂ (P5C z) := by
  unfold P5C
  simp only [map_add, map_mul, map_pow, map_ofNat]

private lemma dP5C_taylor_shift (z0 h : ℂ) :
    dP5C (z0 + h) = dP5C z0 + d2P5C z0 * h + (d3P5C z0 / 2) * h ^ 2 +
      (d4P5C z0 / 6) * h ^ 3 + (d5P5C z0 / 24) * h ^ 4 := by
  unfold dP5C d2P5C d3P5C d4P5C d5P5C; ring

private lemma d2P5C_taylor_shift (z0 h : ℂ) :
    d2P5C (z0 + h) = d2P5C z0 + d3P5C z0 * h + (d4P5C z0 / 2) * h ^ 2 +
      (d5P5C z0 / 6) * h ^ 3 := by
  unfold d2P5C d3P5C d4P5C d5P5C; ring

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

private lemma norm_poly3_le {c0 c1 c2 c3 h : ℂ} {u0 u1 u2 u3 r B : ℝ}
    (h0 : ‖c0‖ ≤ u0) (h1 : ‖c1‖ ≤ u1) (h2 : ‖c2‖ ≤ u2) (h3 : ‖c3‖ ≤ u3)
    (hh : ‖h‖ ≤ r) (_hr : 0 ≤ r)
    (hsum : u0 + u1 * r + u2 * r ^ 2 + u3 * r ^ 3 ≤ B) :
    ‖c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3‖ ≤ B := by
  have hp1 : ‖c1 * h‖ ≤ u1 * r := by
    rw [norm_mul]; exact mul_le_mul h1 hh (norm_nonneg _) ((norm_nonneg _).trans h1)
  have hp2 : ‖c2 * h ^ 2‖ ≤ u2 * r ^ 2 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul h2 (by gcongr) (by positivity) ((norm_nonneg _).trans h2)
  have hp3 : ‖c3 * h ^ 3‖ ≤ u3 * r ^ 3 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul h3 (by gcongr) (by positivity) ((norm_nonneg _).trans h3)
  have htri : ‖c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3‖ ≤
      ‖c0‖ + ‖c1 * h‖ + ‖c2 * h ^ 2‖ + ‖c3 * h ^ 3‖ := by
    calc _ ≤ ‖c0 + c1 * h + c2 * h ^ 2‖ + ‖c3 * h ^ 3‖ := norm_add_le _ _
      _ ≤ (‖c0 + c1 * h‖ + ‖c2 * h ^ 2‖) + ‖c3 * h ^ 3‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖c0‖ + ‖c1 * h‖) + ‖c2 * h ^ 2‖) + ‖c3 * h ^ 3‖ := by gcongr; exact norm_add_le _ _
  linarith

private lemma norm_poly4_le {c0 c1 c2 c3 c4 h : ℂ} {u0 u1 u2 u3 u4 r B : ℝ}
    (h0 : ‖c0‖ ≤ u0) (h1 : ‖c1‖ ≤ u1) (h2 : ‖c2‖ ≤ u2) (h3 : ‖c3‖ ≤ u3) (h4 : ‖c4‖ ≤ u4)
    (hh : ‖h‖ ≤ r) (hr : 0 ≤ r)
    (hsum : u0 + u1 * r + u2 * r ^ 2 + u3 * r ^ 3 + u4 * r ^ 4 ≤ B) :
    ‖c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3 + c4 * h ^ 4‖ ≤ B := by
  have h3b := norm_poly3_le h0 h1 h2 h3 hh hr le_rfl
  have hp4 : ‖c4 * h ^ 4‖ ≤ u4 * r ^ 4 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul h4 (by gcongr) (by positivity) ((norm_nonneg _).trans h4)
  have htri := norm_add_le (c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3) (c4 * h ^ 4)
  linarith

/-! ### Part 2A — Right-Half-Plane Hodge–Riemann Degeneracy Vortex of Coxeter `D₄` -/

private noncomputable def z0_D4_vort : ℂ := cRat (39 / 128) (255 / 256)
private noncomputable def A_D4_vort : ℂ := cRat (-9 / 128) (9 / 512)

private lemma z0_D4_pows :
    z0_D4_vort ^ 2 = cRat (-58941 / 65536) (9945 / 16384) ∧
    z0_D4_vort ^ 3 = cRat (-7370649 / 8388608) (-11927115 / 16777216) ∧
    z0_D4_vort ^ 4 = cRat (1891593081 / 4294967296) (-586168245 / 536870912) ∧
    z0_D4_vort ^ 5 = cRat (671663740059 / 549755813888) (116587250775 / 1099511627776) := by
  have hp2 : z0_D4_vort ^ 2 = cRat (-58941 / 65536) (9945 / 16384) := by
    rw [pow_two]; unfold z0_D4_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp3 : z0_D4_vort ^ 3 = cRat (-7370649 / 8388608) (-11927115 / 16777216) := by
    rw [pow_succ, hp2]; unfold z0_D4_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp4 : z0_D4_vort ^ 4 = cRat (1891593081 / 4294967296) (-586168245 / 536870912) := by
    rw [pow_succ, hp3]; unfold z0_D4_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp5 : z0_D4_vort ^ 5 = cRat (671663740059 / 549755813888) (116587250775 / 1099511627776) := by
    rw [pow_succ, hp4]; unfold z0_D4_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
  exact ⟨hp2, hp3, hp4, hp5⟩

private lemma P5C_derivs_at_z0_D4 :
    P5C z0_D4_vort = cRat (-17174411621 / 549755813888) (20188013655 / 1099511627776) ∧
    dP5C z0_D4_vort = cRat (-58038355619 / 4294967296) (-1826434185 / 536870912) ∧
    d2P5C z0_D4_vort = cRat (-99107837 / 2097152) (137771145 / 4194304) ∧
    d3P5C z0_D4_vort = cRat (-109971 / 16384) (540855 / 4096) ∧
    d4P5C z0_D4_vort = cRat (2121 / 16) (3825 / 32) ∧
    d5P5C z0_D4_vort = cRat 120 0 := by
  obtain ⟨hp2, hp3, hp4, hp5⟩ := z0_D4_pows
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold P5C; rw [hp2, hp3, hp4, hp5]; unfold z0_D4_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold dP5C; rw [hp2, hp3, hp4]; unfold z0_D4_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d2P5C; rw [hp2, hp3]; unfold z0_D4_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d3P5C; rw [hp2]; unfold z0_D4_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d4P5C z0_D4_vort; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d5P5C; apply Complex.ext <;> simp [cRat]

private lemma dP5C_and_d2P5C_bounds_D4 (w : ℂ) (hw : w ∈ Metric.closedBall z0_D4_vort (1 / 128 : ℝ)) :
    ‖dP5C w‖ ≤ (15 : ℝ) ∧ ‖d2P5C w‖ ≤ (59 : ℝ) := by
  obtain ⟨-, hv1, hv2, hv3, hv4, hv5⟩ := P5C_derivs_at_z0_D4
  set h : ℂ := w - z0_D4_vort
  have hw_eq : w = z0_D4_vort + h := by dsimp only [h]; ring
  have hh : ‖h‖ ≤ (1 / 128 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, h] using hw
  have hb1 : ‖dP5C z0_D4_vort‖ ≤ (14 : ℝ) := by
    rw [hv1]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb2 : ‖d2P5C z0_D4_vort‖ ≤ (288 / 5 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb3 : ‖d3P5C z0_D4_vort‖ ≤ (1323 / 10 : ℝ) := by
    rw [hv3]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb3_2 : ‖d3P5C z0_D4_vort / 2‖ ≤ (331 / 5 : ℝ) := by
    rw [hv3, show cRat (-109971 / 16384) (540855 / 4096) / (2 : ℂ) = cRat (-109971 / 32768) (540855 / 8192) by
      apply Complex.ext <;> simp [cRat] <;> norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hb4_2 : ‖d4P5C z0_D4_vort / 2‖ ≤ (893 / 10 : ℝ) := by
    rw [hv4, show cRat (2121 / 16) (3825 / 32) / (2 : ℂ) = cRat (2121 / 32) (3825 / 64) by
      apply Complex.ext <;> simp [cRat] <;> norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hb4_6 : ‖d4P5C z0_D4_vort / 6‖ ≤ (149 / 5 : ℝ) := by
    rw [hv4, show cRat (2121 / 16) (3825 / 32) / (6 : ℂ) = cRat (707 / 32) (1275 / 64) by
      apply Complex.ext <;> simp [cRat] <;> norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hb5_6 : ‖d5P5C z0_D4_vort / 6‖ ≤ (201 / 10 : ℝ) := by
    rw [hv5, show cRat 120 0 / (6 : ℂ) = cRat 20 0 by apply Complex.ext <;> simp [cRat]; norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hb5_24 : ‖d5P5C z0_D4_vort / 24‖ ≤ (51 / 10 : ℝ) := by
    rw [hv5, show cRat 120 0 / (24 : ℂ) = cRat 5 0 by apply Complex.ext <;> simp [cRat]; norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hw_eq, dP5C_taylor_shift]
    exact norm_poly4_le hb1 hb2 hb3_2 hb4_6 hb5_24 hh (by norm_num) (by norm_num)
  · rw [hw_eq, d2P5C_taylor_shift]
    exact norm_poly3_le hb2 hb3 hb4_2 hb5_6 hh (by norm_num) (by norm_num)

/-- **Theorem 2A (Coxeter `D₄` Right-Half-Plane Hodge–Riemann Degeneracy Vortex):**
    While `hodge38.wannerer_coxeter_D4_ray_hodge_riemann` proves strict positivity on the
    entire positive real ray `t > 0`, the spectral polynomial `P₅(z)` is NOT Hurwitz-stable.
    Via `hodge45.concentric_newton_zoom_bridge` (`K = 1/4`, `L = 15`), there exists a unique
    complex vortex `z* ∈ closedBall (39/128 + 255/256 i) (1/128)` satisfying:
      1. `P₅(z*) = 0` and complexified `hodge38` Gram eigenvalues `144 z* P₅(z*) = 0`, `48 z* P₅(z*) = 0`;
      2. Strict right-half-plane enclosure `19/64 < z*.re < 5/16` (`0 < z*.re`) and `253/256 < z*.im < 257/256`;
      3. Transversality gap `13 < ‖P₅'(z*)‖`;
      4. Conjugate RHP vortex `P₅(conj z*) = 0` with `0 < (conj z*).re` and `(conj z*).im < 0`;
      5. All-depth implicit forward zoom: `T^[n] z₀ ∈ closedBall z* ((1/4)^n * (1/128))` and
         `‖P₅(T^[n] z₀)‖ ≤ 15 * ((1/4)^n * (1/128))` for EVERY `n : ℕ`. -/
theorem coxeter_D4_RHP_vortex_certified :
    let T : ℂ → ℂ := fun z => z - A_D4_vort * P5C z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0_D4_vort (1 / 128 : ℝ) ∧ P5C z_star = 0 ∧
      (19 / 64 : ℝ) < z_star.re ∧ z_star.re < (5 / 16 : ℝ) ∧
      (253 / 256 : ℝ) < z_star.im ∧ z_star.im < (257 / 256 : ℝ) ∧
      (13 : ℝ) < ‖dP5C z_star‖ ∧
      P5C (starRingEnd ℂ z_star) = 0 ∧
      144 * z_star * P5C z_star = 0 ∧ 48 * z_star * P5C z_star = 0 ∧
      (∀ n : ℕ, T^[n] z0_D4_vort ∈ Metric.closedBall z_star ((1 / 4 : ℝ) ^ n * (1 / 128 : ℝ))) ∧
      (∀ n : ℕ, ‖P5C (T^[n] z0_D4_vort)‖ ≤ (15 : ℝ) * ((1 / 4 : ℝ) ^ n * (1 / 128 : ℝ))) := by
  dsimp only
  obtain ⟨hv0, hv1, -, -, -, -⟩ := P5C_derivs_at_z0_D4
  have hA_ne : A_D4_vort ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [A_D4_vort, cRat] at this
  have hA_ub : ‖A_D4_vort‖ ≤ (2 / 25 : ℝ) := by
    unfold A_D4_vort; exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdP_ub : ‖1 - A_D4_vort * dP5C z0_D4_vort‖ ≤ (11 / 1000 : ℝ) := by
    rw [hv1, show (1 : ℂ) - A_D4_vort * cRat (-58038355619 / 4294967296) (-1826434185 / 536870912) =
        cRat (-5465202013 / 549755813888) (-3667844709 / 2199023255552) by
      unfold A_D4_vort; apply Complex.ext <;> simp [cRat] <;> norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAP0_ub : ‖A_D4_vort * P5C z0_D4_vort‖ ≤ (3 / 1000 : ℝ) := by
    rw [hv0, show A_D4_vort * cRat (-17174411621 / 549755813888) (20188013655 / 1099511627776) =
        cRat (1054865513817 / 562949953421312) (-517953950379 / 281474976710656) by
      unfold A_D4_vort; apply Complex.ext <;> simp [cRat] <;> norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdP_lip : ∀ w ∈ Metric.closedBall z0_D4_vort (1 / 128 : ℝ),
      ‖dP5C w - dP5C z0_D4_vort‖ ≤ (59 : ℝ) * (1 / 128 : ℝ) := by
    intro w hw
    have hmv := concentric_mvt_closedBall hasDerivAt_dP5C
      (fun u hu => (dP5C_and_d2P5C_bounds_D4 u hu).2)
      (Metric.mem_closedBall_self (by norm_num)) hw
    have hw_dist : ‖w - z0_D4_vort‖ ≤ (1 / 128 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hmul : (59 : ℝ) * ‖w - z0_D4_vort‖ ≤ (59 : ℝ) * (1 / 128 : ℝ) := by nlinarith
    linarith
  have hT'_ub : ∀ w ∈ Metric.closedBall z0_D4_vort (1 / 128 : ℝ),
      ‖1 - A_D4_vort * dP5C w‖ ≤ (1 / 4 : ℝ) := by
    intro w hw
    have hsplit : 1 - A_D4_vort * dP5C w =
        (1 - A_D4_vort * dP5C z0_D4_vort) - A_D4_vort * (dP5C w - dP5C z0_D4_vort) := by ring
    rw [hsplit]
    have h2 : ‖A_D4_vort * (dP5C w - dP5C z0_D4_vort)‖ ≤ (2 / 25 : ℝ) * ((59 : ℝ) * (1 / 128 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdP_lip w hw) (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (1 - A_D4_vort * dP5C z0_D4_vort) (A_D4_vort * (dP5C w - dP5C z0_D4_vort))
    linarith
  have hres0 : ‖A_D4_vort * P5C z0_D4_vort‖ ≤ (1 - (1 / 4 : ℝ)) * (1 / 128 : ℝ) := by linarith
  obtain ⟨z_star, ⟨hz_mem, hPz, hshells, hres⟩, _⟩ :=
    concentric_newton_zoom_bridge hA_ne (by norm_num : (0 : ℝ) ≤ 1 / 128) (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 15) hasDerivAt_P5C
      (fun w hw => (dP5C_and_d2P5C_bounds_D4 w hw).1) hT'_ub hres0
  have htight_dist : ‖z_star - z0_D4_vort‖ ≤ (1 / 250 : ℝ) := by
    have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_D4_vort * P5C z) (1 - A_D4_vort * dP5C w) w :=
      fun w => (hasDerivAt_id w).sub ((hasDerivAt_P5C w).const_mul A_D4_vort)
    have hmv := concentric_mvt_closedBall hT_deriv hT'_ub (Metric.mem_closedBall_self (by norm_num)) hz_mem
    have hTz : z_star - A_D4_vort * P5C z_star = z_star := by rw [hPz, mul_zero, sub_zero]
    rw [hTz] at hmv
    have htri : ‖z_star - z0_D4_vort‖ ≤ ‖z_star - (z0_D4_vort - A_D4_vort * P5C z0_D4_vort)‖ + ‖A_D4_vort * P5C z0_D4_vort‖ := by
      have hd : z_star - z0_D4_vort = (z_star - (z0_D4_vort - A_D4_vort * P5C z0_D4_vort)) - A_D4_vort * P5C z0_D4_vort := by ring
      calc ‖z_star - z0_D4_vort‖ = ‖(z_star - (z0_D4_vort - A_D4_vort * P5C z0_D4_vort)) - A_D4_vort * P5C z0_D4_vort‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hre_t := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_D4_vort)).trans htight_dist)
  have him_t := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0_D4_vort)).trans htight_dist)
  have hz0re : z0_D4_vort.re = (39 / 128 : ℝ) := by simp [z0_D4_vort, cRat]
  have hz0im : z0_D4_vort.im = (255 / 256 : ℝ) := by simp [z0_D4_vort, cRat]
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_t him_t
  have hre_lo : (19 / 64 : ℝ) < z_star.re := by linarith
  have hre_hi : z_star.re < (5 / 16 : ℝ) := by linarith
  have him_lo : (253 / 256 : ℝ) < z_star.im := by linarith
  have him_hi : z_star.im < (257 / 256 : ℝ) := by linarith
  have hdP0_lb : (139 / 10 : ℝ) ≤ ‖dP5C z0_D4_vort‖ := by
    rw [hv1]; exact le_norm_cRat (by norm_num)
  have hdP_gap : (13 : ℝ) < ‖dP5C z_star‖ := by
    have htri : ‖dP5C z0_D4_vort‖ ≤ ‖dP5C z_star‖ + ‖dP5C z_star - dP5C z0_D4_vort‖ := by
      have hd : dP5C z0_D4_vort = dP5C z_star - (dP5C z_star - dP5C z0_D4_vort) := by ring
      calc ‖dP5C z0_D4_vort‖ = ‖dP5C z_star - (dP5C z_star - dP5C z0_D4_vort)‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    have hlip_z := hdP_lip z_star hz_mem
    linarith
  have hconj0 : P5C (starRingEnd ℂ z_star) = 0 := by rw [P5C_conj, hPz, map_zero]
  have heig1 : 144 * z_star * P5C z_star = 0 := by rw [hPz, mul_zero]
  have heig2 : 48 * z_star * P5C z_star = 0 := by rw [hPz, mul_zero]
  refine ⟨z_star, ⟨hz_mem, hPz, hre_lo, hre_hi, him_lo, him_hi, hdP_gap, hconj0, heig1, heig2, hshells, hres⟩, ?_⟩
  rintro y ⟨hy_mem, hPy, -, -, -, -, -, -, -, -, -, -⟩
  have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_D4_vort * P5C z) (1 - A_D4_vort * dP5C w) w :=
    fun w => (hasDerivAt_id w).sub ((hasDerivAt_P5C w).const_mul A_D4_vort)
  have hmv := concentric_mvt_closedBall hT_deriv hT'_ub hz_mem hy_mem
  have hTy : y - A_D4_vort * P5C y = y := by rw [hPy, mul_zero, sub_zero]
  have hTz : z_star - A_D4_vort * P5C z_star = z_star := by rw [hPz, mul_zero, sub_zero]
  rw [hTy, hTz] at hmv
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-! ### Part 2B — Real Negative Root of Coxeter `D₄` via Real-Axis Reflection Lock -/

private noncomputable def z0_D4_real : ℂ := cRat (-27 / 8) 0
private noncomputable def A_D4_real : ℂ := cRat (9 / 1024) 0

private lemma P5C_derivs_at_z0_real :
    P5C z0_D4_real = cRat (-5771 / 32768) 0 ∧
    dP5C z0_D4_real = cRat (463477 / 4096) 0 ∧
    d2P5C z0_D4_real = cRat (-35183 / 128) 0 ∧
    d3P5C z0_D4_real = cRat (6039 / 16) 0 ∧
    d4P5C z0_D4_real = cRat (-309) 0 ∧
    d5P5C z0_D4_real = cRat 120 0 := by
  have hp2 : z0_D4_real ^ 2 = cRat (729 / 64) 0 := by
    rw [pow_two]; unfold z0_D4_real; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp3 : z0_D4_real ^ 3 = cRat (-19683 / 512) 0 := by
    rw [pow_succ, hp2]; unfold z0_D4_real; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp4 : z0_D4_real ^ 4 = cRat (531441 / 4096) 0 := by
    rw [pow_succ, hp3]; unfold z0_D4_real; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp5 : z0_D4_real ^ 5 = cRat (-14348907 / 32768) 0 := by
    rw [pow_succ, hp4]; unfold z0_D4_real; apply Complex.ext <;> simp [cRat] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold P5C; rw [hp2, hp3, hp4, hp5]; unfold z0_D4_real; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold dP5C; rw [hp2, hp3, hp4]; unfold z0_D4_real; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d2P5C; rw [hp2, hp3]; unfold z0_D4_real; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d3P5C; rw [hp2]; unfold z0_D4_real; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d4P5C z0_D4_real; apply Complex.ext <;> simp [cRat] <;> norm_num
  · unfold d5P5C; apply Complex.ext <;> simp [cRat]

private lemma dP5C_and_d2P5C_bounds_real (w : ℂ) (hw : w ∈ Metric.closedBall z0_D4_real (1 / 64 : ℝ)) :
    ‖dP5C w‖ ≤ (185 : ℝ) ∧ ‖d2P5C w‖ ≤ (310 : ℝ) := by
  obtain ⟨-, hv1, hv2, hv3, hv4, hv5⟩ := P5C_derivs_at_z0_real
  set h : ℂ := w - z0_D4_real
  have hw_eq : w = z0_D4_real + h := by dsimp only [h]; ring
  have hh : ‖h‖ ≤ (1 / 64 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, h] using hw
  have hb1 : ‖dP5C z0_D4_real‖ ≤ (114 : ℝ) := by
    rw [hv1]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb2 : ‖d2P5C z0_D4_real‖ ≤ (275 : ℝ) := by
    rw [hv2]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb3 : ‖d3P5C z0_D4_real‖ ≤ (378 : ℝ) := by
    rw [hv3]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb3_2 : ‖d3P5C z0_D4_real / 2‖ ≤ (189 : ℝ) := by
    rw [hv3, show cRat (6039 / 16) 0 / (2 : ℂ) = cRat (6039 / 32) 0 by apply Complex.ext <;> simp [cRat]; norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hb4_2 : ‖d4P5C z0_D4_real / 2‖ ≤ (155 : ℝ) := by
    rw [hv4, show cRat (-309) 0 / (2 : ℂ) = cRat (-309 / 2) 0 by apply Complex.ext <;> simp [cRat]; norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hb4_6 : ‖d4P5C z0_D4_real / 6‖ ≤ (52 : ℝ) := by
    rw [hv4, show cRat (-309) 0 / (6 : ℂ) = cRat (-103 / 2) 0 by apply Complex.ext <;> simp [cRat]; norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hb5_6 : ‖d5P5C z0_D4_real / 6‖ ≤ (20 : ℝ) := by
    rw [hv5, show cRat 120 0 / (6 : ℂ) = cRat 20 0 by apply Complex.ext <;> simp [cRat]; norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hb5_24 : ‖d5P5C z0_D4_real / 24‖ ≤ (5 : ℝ) := by
    rw [hv5, show cRat 120 0 / (24 : ℂ) = cRat 5 0 by apply Complex.ext <;> simp [cRat]; norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hw_eq, dP5C_taylor_shift]
    exact norm_poly4_le hb1 hb2 hb3_2 hb4_6 hb5_24 hh (by norm_num) (by norm_num)
  · rw [hw_eq, d2P5C_taylor_shift]
    exact norm_poly3_le hb2 hb3 hb4_2 hb5_6 hh (by norm_num) (by norm_num)

/-- **Theorem 2B (Coxeter `D₄` Real Negative Root — Live Real-Axis Reflection Lock):**
    Applying `real_axis_conjugate_newton_lock` (Theorem 1C) to `P₅(z)` on
    `closedBall (-27/8) (1/64)` (`K = 1/8`, `L = 185`) proves that the unique complex
    root `z*` in the disk has `z*.im = 0` IDENTICALLY (purely from complex contraction
    + conjugate symmetry!), satisfies `-217/64 < z*.re < -215/64`, and obeys all-depth
    implicit forward zoom convergence. -/
theorem coxeter_D4_real_negative_root_locked :
    let T : ℂ → ℂ := fun z => z - A_D4_real * P5C z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0_D4_real (1 / 64 : ℝ) ∧ P5C z_star = 0 ∧
      z_star.im = 0 ∧
      -(217 / 64 : ℝ) < z_star.re ∧ z_star.re < -(215 / 64 : ℝ) ∧
      (∀ n : ℕ, T^[n] z0_D4_real ∈ Metric.closedBall z_star ((1 / 8 : ℝ) ^ n * (1 / 64 : ℝ))) ∧
      (∀ n : ℕ, ‖P5C (T^[n] z0_D4_real)‖ ≤ (185 : ℝ) * ((1 / 8 : ℝ) ^ n * (1 / 64 : ℝ))) := by
  dsimp only
  obtain ⟨hv0, hv1, -, -, -, -⟩ := P5C_derivs_at_z0_real
  have hA_ne : A_D4_real ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [A_D4_real, cRat] at this
  have hA_ub : ‖A_D4_real‖ ≤ (9 / 1024 : ℝ) := by
    unfold A_D4_real; exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdP_ub : ‖1 - A_D4_real * dP5C z0_D4_real‖ ≤ (6 / 1000 : ℝ) := by
    rw [hv1, show (1 : ℂ) - A_D4_real * cRat (463477 / 4096) 0 = cRat (23011 / 4194304) 0 by
      unfold A_D4_real; apply Complex.ext <;> simp [cRat] <;> norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hAP0_ub : ‖A_D4_real * P5C z0_D4_real‖ ≤ (2 / 1000 : ℝ) := by
    rw [hv0, show A_D4_real * cRat (-5771 / 32768) 0 = cRat (-51939 / 33554432) 0 by
      unfold A_D4_real; apply Complex.ext <;> simp [cRat] <;> norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdP_lip : ∀ w ∈ Metric.closedBall z0_D4_real (1 / 64 : ℝ),
      ‖dP5C w - dP5C z0_D4_real‖ ≤ (310 : ℝ) * (1 / 64 : ℝ) := by
    intro w hw
    have hmv := concentric_mvt_closedBall hasDerivAt_dP5C
      (fun u hu => (dP5C_and_d2P5C_bounds_real u hu).2)
      (Metric.mem_closedBall_self (by norm_num)) hw
    have hw_dist : ‖w - z0_D4_real‖ ≤ (1 / 64 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hmul : (310 : ℝ) * ‖w - z0_D4_real‖ ≤ (310 : ℝ) * (1 / 64 : ℝ) := by nlinarith
    linarith
  have hT'_ub : ∀ w ∈ Metric.closedBall z0_D4_real (1 / 64 : ℝ),
      ‖1 - A_D4_real * dP5C w‖ ≤ (1 / 8 : ℝ) := by
    intro w hw
    have hsplit : 1 - A_D4_real * dP5C w =
        (1 - A_D4_real * dP5C z0_D4_real) - A_D4_real * (dP5C w - dP5C z0_D4_real) := by ring
    rw [hsplit]
    have h2 : ‖A_D4_real * (dP5C w - dP5C z0_D4_real)‖ ≤ (9 / 1024 : ℝ) * ((310 : ℝ) * (1 / 64 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdP_lip w hw) (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (1 - A_D4_real * dP5C z0_D4_real) (A_D4_real * (dP5C w - dP5C z0_D4_real))
    linarith
  have hres0 : ‖A_D4_real * P5C z0_D4_real‖ ≤ (1 - (1 / 8 : ℝ)) * (1 / 64 : ℝ) := by linarith
  have hz0_im : z0_D4_real.im = 0 := by simp [z0_D4_real, cRat]
  have hsym : ∀ z : ℂ, P5C z = 0 → P5C (starRingEnd ℂ z) = 0 := fun z hz => by
    rw [P5C_conj, hz, map_zero]
  obtain ⟨z_star, ⟨hz_mem, hPz, hz_im, hshells, hres⟩, _⟩ :=
    real_axis_conjugate_newton_lock hA_ne (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 185) hz0_im hasDerivAt_P5C hsym
      (fun w hw => (dP5C_and_d2P5C_bounds_real w hw).1) hT'_ub hres0
  have htight_dist : ‖z_star - z0_D4_real‖ ≤ (1 / 400 : ℝ) := by
    have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_D4_real * P5C z) (1 - A_D4_real * dP5C w) w :=
      fun w => (hasDerivAt_id w).sub ((hasDerivAt_P5C w).const_mul A_D4_real)
    have hmv := concentric_mvt_closedBall hT_deriv hT'_ub (Metric.mem_closedBall_self (by norm_num)) hz_mem
    have hTz : z_star - A_D4_real * P5C z_star = z_star := by rw [hPz, mul_zero, sub_zero]
    rw [hTz] at hmv
    have htri : ‖z_star - z0_D4_real‖ ≤ ‖z_star - (z0_D4_real - A_D4_real * P5C z0_D4_real)‖ + ‖A_D4_real * P5C z0_D4_real‖ := by
      have hd : z_star - z0_D4_real = (z_star - (z0_D4_real - A_D4_real * P5C z0_D4_real)) - A_D4_real * P5C z0_D4_real := by ring
      calc ‖z_star - z0_D4_real‖ = ‖(z_star - (z0_D4_real - A_D4_real * P5C z0_D4_real)) - A_D4_real * P5C z0_D4_real‖ := by rw [← hd]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hre_t := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0_D4_real)).trans htight_dist)
  have hz0re : z0_D4_real.re = (-27 / 8 : ℝ) := by simp [z0_D4_real, cRat]
  simp only [Complex.sub_re, hz0re] at hre_t
  have hre_lo : -(217 / 64 : ℝ) < z_star.re := by linarith
  have hre_hi : z_star.re < -(215 / 64 : ℝ) := by linarith
  refine ⟨z_star, ⟨hz_mem, hPz, hz_im, hre_lo, hre_hi, hshells, hres⟩, ?_⟩
  rintro y ⟨hy_mem, hPy, -, -, -, -, -⟩
  have hT_deriv : ∀ w : ℂ, HasDerivAt (fun z => z - A_D4_real * P5C z) (1 - A_D4_real * dP5C w) w :=
    fun w => (hasDerivAt_id w).sub ((hasDerivAt_P5C w).const_mul A_D4_real)
  have hmv := concentric_mvt_closedBall hT_deriv hT'_ub hz_mem hy_mem
  have hTy : y - A_D4_real * P5C y = y := by rw [hPy, mul_zero, sub_zero]
  have hTz : z_star - A_D4_real * P5C z_star = z_star := by rw [hPz, mul_zero, sub_zero]
  rw [hTy, hTz] at hmv
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- **Theorem 2C (Unified Hodge–Riemann Real Positivity vs. Complex RHP Vortex Bridge):**
    Combines `hodge38.wannerer_coxeter_D4_ray_hodge_riemann` (strict positivity for ALL real
    `t > 0`) with `coxeter_D4_RHP_vortex_certified` (exact complex zero `P₅(z*) = 0` with
    `0 < z*.re`), certifying the sharp complex stability boundary of Coxeter `D₄`. -/
theorem coxeter_D4_real_positive_but_complex_RHP_vortex :
    (∀ t : ℝ, 0 < t → ∀ v : Fin 10 → ℝ,
      let x : Fin 34 → ℝ := fun a => ∑ i : Fin 10, evalK_D4 t a i * v i
      0 ≤ quadD4 x ∧ (quadD4 x = 0 ↔ x = 0)) ∧
    (∃ z_star : ℂ, 0 < z_star.re ∧ 0 < z_star.im ∧ P5C z_star = 0 ∧ (13 : ℝ) < ‖dP5C z_star‖) := by
  refine ⟨fun t ht v => ?_, ?_⟩
  · have h38 := wannerer_coxeter_D4_ray_hodge_riemann ht v
    exact ⟨h38.2.1, h38.2.2.1⟩
  · obtain ⟨z_star, ⟨-, hPz, hre_lo, -, him_lo, -, hdP, -, -, -, -, -⟩, -⟩ :=
      coxeter_D4_RHP_vortex_certified
    exact ⟨z_star, by linarith, by linarith, hPz, hdP⟩

end CoxeterD4SpectralSurface

end CriticalLineAndCoxeterD4ZoomCert

#print axioms CriticalLineAndCoxeterD4ZoomCert.critical_line_newton_zoom_lock
#print axioms CriticalLineAndCoxeterD4ZoomCert.riemann_critical_line_newton_lock
#print axioms CriticalLineAndCoxeterD4ZoomCert.real_axis_conjugate_newton_lock
#print axioms CriticalLineAndCoxeterD4ZoomCert.coxeter_D4_RHP_vortex_certified
#print axioms CriticalLineAndCoxeterD4ZoomCert.coxeter_D4_real_negative_root_locked
#print axioms CriticalLineAndCoxeterD4ZoomCert.coxeter_D4_real_positive_but_complex_RHP_vortex
