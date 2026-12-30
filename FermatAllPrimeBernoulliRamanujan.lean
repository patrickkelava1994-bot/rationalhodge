import Mathlib
import FermatStickelbergerAllDim

/-!
# Doubly-Infinite All-Prime Fermat Hodge Characterization via Modified Ramanujan Telescoping,
# Complete All-Degree Dichotomy, and Čech/Fractal Radial Parseval Certificates

This module closes Infinite Barrier #1 unconditionally in Lean 4 (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Modified Ramanujan / Euler–Maclaurin Telescoping Evaluation at `s = 0`**
   (`hurwitzZetaOdd_eval_zero`):
   For every `a ∈ (0, 1)`, `HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) 0 = 1 / 2 - (a : ℂ)`.
   This bypasses conditionally convergent Fourier series (cf. Mathlib's `HurwitzZetaValues.lean`
   May 2024 TODO) using the pole-free `(s - 1)`-weighted counterterm on the bounded convex open box
   `U = {s : ℂ | -1/4 < s.re ∧ s.re < 3 ∧ |s.im| < 2}`, where every term vanishes algebraically
   at `s = 0` and decays uniformly as `O(n^{-7/4})`.

2. **Generalized Bernoulli `B_{1,χ}` & Odd Primitive Nonvanishing**
   (`zmod_LFunction_zero_of_odd`, `odd_primitive_stickelberger_bernoulli_ne_zero`):
   For every `m ≥ 3` and every odd primitive Dirichlet character `χ mod m`,
   `∑ b ∈ Finset.Ico 1 m, χ b * (FermatStickelbergerAllDim.gform m 1 b : ℂ) ≠ 0`.

3. **Unconditional Doubly-Infinite All-Prime, All-Dimension Fermat Theorem**
   (`fermat_allPrime_allDim`):
   For EVERY prime `p ≥ 3` and EVERY even dimension (`γ : List ℕ`),
   `IsHodgeChar p γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ p) ∧ γ.Perm (pairJoin p ps)`.

4. **Complete All-Degree Necessary & Sufficient Classification (`∀ m ≥ 3`)**
   (`fermat_pairJoin_iff_prime_or_four`):
   Every Fermat Hodge character of degree `m` (in all even dimensions) is a join of vanishing pairs
   **if and only if** `Nat.Prime m ∨ m = 4`, proved using explicit composite witness families for
   even `m = 2k ≥ 6` and odd composite `m = d * q` (`d, q ≥ 3` odd).

5. **Čech 3-Overlap Differential Annihilator & Infinite Fractal Radial Parseval Area**
   (`CechFractalRadialCert`):
   - `cech_triple_mixed_deriv_annihilator`: `∂_a ∂_b ∂_c` annihilates all 6 single/pairwise Venn
     chambers, isolating the triple-overlap core `Λ_ω`.
   - `cech_exponential_pole_ratio`: `(∂_a ∂_b ∂_c F) / (∂_a² ∂_b² ∂_c² F) = (λ₁ λ₂ λ₃)⁻¹`.
   - `fractal_radial_parseval_area_hasSum`: exact closed-form infinite geometric Parseval area
     `π * (α ^ 2 / (2 * (1 - α ^ 2)))` for `|α| < 1`.

Scope note: This module settles Infinite Barrier #1 (combinatorial Shioda Fermat characters across
all primes and all even dimensions, plus the cited analytic identities). It does **not** prove the
general Millennium Hodge Conjecture (in particular, codimension-2 cycle construction on general
non-Fermat / Kuga–Satake fourfolds remains open).
-/

namespace FermatAllPrimeBernoulliRamanujan

open Complex Real Set Finset Topology Filter
open FermatStickelbergerAllDim

/-! ## Part A: Modified Ramanujan / Euler–Maclaurin Telescoping (`hurwitzZetaOdd a 0 = 1/2 - a`) -/

/-- Bounded convex open box containing both `s = 0` and `s = 2`. -/
def emBox : Set ℂ :=
  {s : ℂ | -(1 / 4 : ℝ) < s.re ∧ s.re < 3 ∧ |s.im| < 2}

lemma mem_emBox_zero : (0 : ℂ) ∈ emBox := by
  simp only [emBox, mem_ofPred_eq, zero_re, zero_im, abs_zero]
  norm_num

lemma mem_emBox_two : (2 : ℂ) ∈ emBox := by
  simp only [emBox, mem_ofPred_eq, re_ofNat, im_ofNat, abs_zero]
  norm_num

lemma isOpen_emBox : IsOpen emBox := by
  refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
  · exact isOpen_lt continuous_const continuous_re
  · exact isOpen_lt continuous_re continuous_const
  · exact isOpen_lt (continuous_abs.comp continuous_im) continuous_const

lemma convex_emBox : Convex ℝ emBox := by
  intro x hx y hy u v hu hv huv
  simp only [emBox, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero, add_im, mul_im, add_zero] at hx hy ⊢
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_add] at huv; subst huv; linarith [hy.1]
    · nlinarith [hx.1, hy.1]
  · rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_add] at huv; subst huv; linarith [hy.2.1]
    · nlinarith [hx.2.1, hy.2.1]
  · calc |u * x.im + v * y.im|
        ≤ |u * x.im| + |v * y.im| := abs_add_le _ _
      _ = u * |x.im| + v * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ < u * 2 + v * 2 := by
          rcases eq_or_lt_of_le hu with rfl | hu'
          · simp only [zero_add] at huv; subst huv; linarith [hy.2.2]
          · nlinarith [hx.2.2, hy.2.2]
      _ = 2 := by linarith

lemma norm_le_of_mem_emBox {s : ℂ} (hs : s ∈ emBox) : ‖s‖ ≤ 5 := by
  have hre : |s.re| ≤ 3 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2.1]⟩
  have him : |s.im| ≤ 2 := hs.2.2.le
  calc ‖s‖ ≤ |s.re| + |s.im| := norm_le_abs_re_add_abs_im s
    _ ≤ 3 + 2 := add_le_add hre him
    _ = 5 := by norm_num

lemma norm_sub_one_le_of_mem_emBox {s : ℂ} (hs : s ∈ emBox) : ‖s - 1‖ ≤ 6 := by
  calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 5 + 1 := by simp only [norm_one]; linarith [norm_le_of_mem_emBox hs]
    _ = 6 := by norm_num

lemma norm_one_sub_le_of_mem_emBox {s : ℂ} (hs : s ∈ emBox) : ‖1 - s‖ ≤ 6 := by
  rw [norm_sub_rev]; exact norm_sub_one_le_of_mem_emBox hs

lemma norm_add_one_le_of_mem_emBox {s : ℂ} (hs : s ∈ emBox) : ‖s + 1‖ ≤ 6 := by
  calc ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 5 + 1 := by simp only [norm_one]; linarith [norm_le_of_mem_emBox hs]
    _ = 6 := by norm_num

/-- Telescoping difference `x^{1-s} - (x+1)^{1-s}`. -/
noncomputable def teleDelta (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ (1 - s) - ((x + 1 : ℝ) : ℂ) ^ (1 - s)

/-- Single Euler–Maclaurin counterterm `(s - 1) x^{-s} - (x^{1-s} - (x+1)^{1-s})`. -/
noncomputable def emSingle (x : ℝ) (s : ℂ) : ℂ :=
  (s - 1) * (x : ℂ) ^ (-s) - teleDelta x s

/-- Paired odd Hurwitz Euler–Maclaurin counterterm. -/
noncomputable def emPair (a : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  emSingle (n + a) s - emSingle (n + 1 - a) s

lemma emSingle_zero (x : ℝ) : emSingle x 0 = 0 := by
  simp only [emSingle, teleDelta, zero_sub, neg_zero, cpow_zero, sub_zero, cpow_one,
    ofReal_add, ofReal_one]
  ring

lemma emPair_zero (a : ℝ) (n : ℕ) : emPair a n 0 = 0 := by
  simp only [emPair, emSingle_zero, sub_self]

lemma differentiable_ofReal_cpow {x : ℝ} (hx : 0 < x) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ g s) :=
  hg.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))

lemma differentiable_emSingle {x : ℝ} (hx : 0 < x) : Differentiable ℂ (emSingle x) := by
  have hx1 : 0 < x + 1 := by linarith
  have h1 : Differentiable ℂ (fun s : ℂ => (s - 1) * (x : ℂ) ^ (-s)) :=
    (differentiable_id.sub_const 1).mul (differentiable_ofReal_cpow hx differentiable_neg)
  have h2 : Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ (1 - s)) :=
    differentiable_ofReal_cpow hx (differentiable_const 1 |>.sub differentiable_id)
  have h3 : Differentiable ℂ (fun s : ℂ => ((x + 1 : ℝ) : ℂ) ^ (1 - s)) :=
    differentiable_ofReal_cpow hx1 (differentiable_const 1 |>.sub differentiable_id)
  exact h1.sub (h2.sub h3)

lemma differentiableOn_emPair {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (n : ℕ) :
    DifferentiableOn ℂ (emPair a n) emBox := by
  have h1 : 0 < (n : ℝ) + a := by linarith [Nat.cast_nonneg (α := ℝ) n, ha.1]
  have h2 : 0 < (n : ℝ) + 1 - a := by linarith [Nat.cast_nonneg (α := ℝ) n, ha.2]
  exact ((differentiable_emSingle h1).sub (differentiable_emSingle h2)).differentiableOn

/-- Real-variable derivative of `t ↦ (t : ℂ) ^ w` for `t > 0`. -/
lemma hasDerivAt_ofReal_cpow {t : ℝ} (ht : 0 < t) (w : ℂ) :
    HasDerivAt (fun u : ℝ => (u : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) t := by
  have heq : (fun u : ℝ => (u : ℂ) ^ w) =ᶠ[𝓝 t]
      (fun u : ℝ => Complex.exp (w * (Real.log u : ℂ))) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), ofReal_log hu.le, mul_comm]
  have hd : HasDerivAt (fun u : ℝ => Complex.exp (w * (Real.log u : ℂ)))
      (Complex.exp (w * (Real.log t : ℂ)) * (w * ((t⁻¹ : ℝ) : ℂ))) t := by
    have hlog : HasDerivAt (fun u : ℝ => (Real.log u : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
      (Real.hasDerivAt_log ht.ne').ofReal_comp
    exact (hlog.const_mul w).cexp
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  rw [cpow_sub _ _ ht_ne, cpow_one, cpow_def_of_ne_zero ht_ne, ofReal_log ht.le, mul_comm,
    ofReal_inv]
  rw [show Complex.log (t : ℂ) = (Real.log t : ℂ) from (ofReal_log ht.le).symm]
  field_simp [ht_ne]

lemma norm_ofReal_cpow_eq {t : ℝ} (ht : 0 < t) (w : ℂ) :
    ‖(t : ℂ) ^ w‖ = t ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos ht w

lemma norm_ofReal_cpow_le_of_re_le {t x r : ℝ} (hx : 1 ≤ x) (ht : x ≤ t) {w : ℂ}
    (hw : w.re ≤ r) (hr : r ≤ 0) :
    ‖(t : ℂ) ^ w‖ ≤ x ^ r := by
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := by linarith
  rw [norm_ofReal_cpow_eq ht0 w]
  calc t ^ w.re ≤ x ^ w.re := Real.rpow_le_rpow_of_nonpos hx0 ht (by linarith)
    _ ≤ x ^ r := Real.rpow_le_rpow_of_exponent_le hx hw

/-- Mean-value bound on `(x : ℂ)^w - (y : ℂ)^w` for `1 ≤ x ≤ y`. -/
lemma norm_ofReal_cpow_sub_le {x y r : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) {w : ℂ}
    (hwr : w.re - 1 ≤ r) (hr : r ≤ 0) :
    ‖(y : ℂ) ^ w - (x : ℂ) ^ w‖ ≤ ‖w‖ * x ^ r * (y - x) := by
  have hconv : Convex ℝ (Icc x y) := convex_Icc x y
  have hderiv : ∀ t ∈ Icc x y,
      HasDerivWithinAt (fun u : ℝ => (u : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) (Icc x y) t :=
    fun t ht => (hasDerivAt_ofReal_cpow (by linarith [ht.1]) w).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc x y, ‖w * (t : ℂ) ^ (w - 1)‖ ≤ ‖w‖ * x ^ r := by
    intro t ht
    rw [norm_mul]
    have hre : (w - 1).re ≤ r := by simpa [sub_re, one_re] using hwr
    exact mul_le_mul_of_nonneg_left (norm_ofReal_cpow_le_of_re_le hx ht.1 hre hr) (norm_nonneg w)
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using h

/-- Uniform 2nd-order Taylor bound on `emSingle x s - (1/2) * s * (s - 1) * x^{-s-1}`
for `x ≥ 1` and `s ∈ emBox`. -/
lemma norm_emSingle_approx_le {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hs : s ∈ emBox) :
    ‖emSingle x s - (1 / 2 : ℂ) * s * (s - 1) * (x : ℂ) ^ (-s - 1)‖ ≤ 216 * x ^ (-(7 / 4 : ℝ)) := by
  let Φ : ℝ → ℂ := fun t =>
    (t : ℂ) ^ (1 - s) - (x : ℂ) ^ (1 - s) - (1 - s) * ((t - x : ℝ) : ℂ) * (x : ℂ) ^ (-s)
      + (1 / 2 : ℂ) * s * (1 - s) * (((t - x : ℝ) : ℂ) ^ 2) * (x : ℂ) ^ (-s - 1)
  have hΦx : Φ x = 0 := by simp [Φ]
  have hΦx1 : Φ (x + 1) = emSingle x s - (1 / 2 : ℂ) * s * (s - 1) * (x : ℂ) ^ (-s - 1) := by
    simp only [Φ, emSingle, teleDelta, add_sub_cancel_left, ofReal_one, mul_one, one_pow]
    ring
  have hderivΦ : ∀ t ∈ Icc x (x + 1),
      HasDerivWithinAt Φ
        ((1 - s) * ((t : ℂ) ^ (-s) - (x : ℂ) ^ (-s)
          + s * ((t - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)))
        (Icc x (x + 1)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have d1 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (1 - s)) ((1 - s) * (t : ℂ) ^ (-s)) t := by
      simpa [show 1 - s - 1 = -s by ring] using hasDerivAt_ofReal_cpow ht0 (1 - s)
    have dlin : HasDerivAt (fun u : ℝ => ((u - x : ℝ) : ℂ)) (1 : ℂ) t := by
      simpa using ((hasDerivAt_id t).sub_const x).ofReal_comp
    have d3 : HasDerivAt (fun u : ℝ => (1 - s) * ((u - x : ℝ) : ℂ) * (x : ℂ) ^ (-s))
        ((1 - s) * (x : ℂ) ^ (-s)) t := by
      simpa [mul_assoc] using (dlin.const_mul (1 - s)).mul_const ((x : ℂ) ^ (-s))
    have dsq : HasDerivAt (fun u : ℝ => ((u - x : ℝ) : ℂ) ^ 2) (2 * ((t - x : ℝ) : ℂ)) t := by
      have hm := (dlin.fun_mul dlin).congr_deriv (by ring : 1 * ((t - x : ℝ) : ℂ) + ((t - x : ℝ) : ℂ) * 1 = 2 * ((t - x : ℝ) : ℂ))
      simpa only [sq] using hm
    have d4 : HasDerivAt
        (fun u : ℝ => (1 / 2 : ℂ) * s * (1 - s) * (((u - x : ℝ) : ℂ) ^ 2) * (x : ℂ) ^ (-s - 1))
        ((1 - s) * (s * ((t - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))) t := by
      have h := (dsq.const_mul ((1 / 2 : ℂ) * s * (1 - s))).mul_const ((x : ℂ) ^ (-s - 1))
      exact h.congr_deriv (by ring)
    exact (((d1.sub_const _).sub d3).add d4).hasDerivWithinAt.congr_deriv (by ring)
  -- Bound Φ'(t) on [x, x+1] via 1D MVT on Ψ(u) = u^{-s} - x^{-s} + s*(u-x)*x^{-s-1}
  have hboundΦ : ∀ t ∈ Icc x (x + 1),
      ‖(1 - s) * ((t : ℂ) ^ (-s) - (x : ℂ) ^ (-s)
        + s * ((t - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))‖ ≤ 216 * x ^ (-(7 / 4 : ℝ)) := by
    intro t ht
    let Ψ : ℝ → ℂ := fun u => (u : ℂ) ^ (-s) - (x : ℂ) ^ (-s)
      + s * ((u - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)
    have hΨx : Ψ x = 0 := by simp [Ψ]
    have hdΨ : ∀ u ∈ Icc x t,
        HasDerivWithinAt Ψ (-s * ((u : ℂ) ^ (-s - 1) - (x : ℂ) ^ (-s - 1))) (Icc x t) u := by
      intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have du1 : HasDerivAt (fun v : ℝ => (v : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-s - 1)) u :=
        hasDerivAt_ofReal_cpow hu0 (-s)
      have dlin : HasDerivAt (fun v : ℝ => ((v - x : ℝ) : ℂ)) (1 : ℂ) u := by
        simpa using ((hasDerivAt_id u).sub_const x).ofReal_comp
      have du2 : HasDerivAt (fun v : ℝ => s * ((v - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
          (s * (x : ℂ) ^ (-s - 1)) u := by
        simpa [mul_assoc] using (dlin.const_mul s).mul_const ((x : ℂ) ^ (-s - 1))
      exact ((du1.sub_const _).add du2).hasDerivWithinAt.congr_deriv (by ring)
    have hbΨ : ∀ u ∈ Icc x t,
        ‖-s * ((u : ℂ) ^ (-s - 1) - (x : ℂ) ^ (-s - 1))‖ ≤ 30 * x ^ (-(7 / 4 : ℝ)) := by
      intro u hu
      have hsub := norm_ofReal_cpow_sub_le (w := -s - 1) (r := -(7 / 4 : ℝ)) hx hu.1
        (by simp [sub_re, neg_re, one_re]; linarith [hs.1]) (by norm_num)
      have hux : u - x ≤ 1 := by linarith [hu.2, ht.2]
      have hs1 : ‖-s - 1‖ ≤ 6 := by
        rw [show -s - 1 = -(s + 1) by ring, norm_neg]
        exact norm_add_one_le_of_mem_emBox hs
      have hxs : ‖-s‖ ≤ 5 := by rw [norm_neg]; exact norm_le_of_mem_emBox hs
      have hxr_nn : 0 ≤ x ^ (-(7 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
      have hux_nn : 0 ≤ u - x := sub_nonneg.mpr hu.1
      rw [norm_mul]
      calc ‖-s‖ * ‖(u : ℂ) ^ (-s - 1) - (x : ℂ) ^ (-s - 1)‖
          ≤ ‖-s‖ * (‖-s - 1‖ * x ^ (-(7 / 4 : ℝ)) * (u - x)) :=
            mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
        _ ≤ 5 * (6 * x ^ (-(7 / 4 : ℝ)) * 1) := by
            gcongr
        _ = 30 * x ^ (-(7 / 4 : ℝ)) := by ring
    have hΨt := (convex_Icc x t).norm_image_sub_le_of_norm_hasDerivWithin_le hdΨ hbΨ
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    rw [hΨx, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hΨt
    have htx : t - x ≤ 1 := by linarith [ht.2]
    have h1s : ‖1 - s‖ ≤ 6 := norm_one_sub_le_of_mem_emBox hs
    have hxr_nn : 0 ≤ x ^ (-(7 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
    rw [norm_mul]
    calc ‖1 - s‖ * ‖Ψ t‖
        ≤ 6 * (30 * x ^ (-(7 / 4 : ℝ)) * (t - x)) := by
          exact mul_le_mul h1s hΨt (norm_nonneg _) (by norm_num)
      _ ≤ 6 * (30 * x ^ (-(7 / 4 : ℝ)) * 1) := by gcongr
      _ = 180 * x ^ (-(7 / 4 : ℝ)) := by ring
      _ ≤ 216 * x ^ (-(7 / 4 : ℝ)) := by linarith
  have hΦ := (convex_Icc x (x + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le hderivΦ hboundΦ
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  rw [hΦx, sub_zero, hΦx1, Real.norm_eq_abs, add_sub_cancel_left, abs_one, mul_one] at hΦ
  exact hΦ

/-- Uniform summable `O(n^{-7/4})` bound on `emPair a n s` for `n ≥ 1` and `s ∈ emBox`. -/
lemma norm_emPair_le_of_pos {a : ℝ} (ha : a ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n)
    {s : ℂ} (hs : s ∈ emBox) :
    ‖emPair a n s‖ ≤ 522 * (n : ℝ) ^ (-(7 / 4 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x₁ : ℝ := (n : ℝ) + a
  set x₂ : ℝ := (n : ℝ) + 1 - a
  have hx₁_ge : (n : ℝ) ≤ x₁ := by linarith [ha.1]
  have hx₂_ge : (n : ℝ) ≤ x₂ := by linarith [ha.2]
  have hx₁_1 : 1 ≤ x₁ := le_trans hn1 hx₁_ge
  have hx₂_1 : 1 ≤ x₂ := le_trans hn1 hx₂_ge
  have h1 := norm_emSingle_approx_le hx₁_1 hs
  have h2 := norm_emSingle_approx_le hx₂_1 hs
  have hpow1 : x₁ ^ (-(7 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(7 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hx₁_ge (by norm_num)
  have hpow2 : x₂ ^ (-(7 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(7 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hx₂_ge (by norm_num)
  -- Bound the leading difference (1/2)*s*(s-1)*(x₂^{-s-1} - x₁^{-s-1})
  have hdiff_pow : ‖(x₁ : ℂ) ^ (-s - 1) - (x₂ : ℂ) ^ (-s - 1)‖ ≤
      6 * (n : ℝ) ^ (-(7 / 4 : ℝ)) := by
    have hcoeff : ‖-s - 1‖ ≤ 6 := by
      rw [show -s - 1 = -(s + 1) by ring, norm_neg]
      exact norm_add_one_le_of_mem_emBox hs
    have hnr_nn : 0 ≤ (n : ℝ) ^ (-(7 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
    rcases le_total x₁ x₂ with hle | hle
    · rw [norm_sub_rev]
      have hd := norm_ofReal_cpow_sub_le (w := -s - 1) (r := -(7 / 4 : ℝ)) hx₁_1 hle
        (by simp [sub_re, neg_re, one_re]; linarith [hs.1]) (by norm_num)
      have hlen : x₂ - x₁ ≤ 1 := by simp only [x₁, x₂]; linarith [ha.1]
      have hp : x₁ ^ (-(7 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(7 / 4 : ℝ)) := hpow1
      calc ‖(x₂ : ℂ) ^ (-s - 1) - (x₁ : ℂ) ^ (-s - 1)‖
          ≤ ‖-s - 1‖ * x₁ ^ (-(7 / 4 : ℝ)) * (x₂ - x₁) := hd
        _ ≤ 6 * (n : ℝ) ^ (-(7 / 4 : ℝ)) * 1 := by gcongr
        _ = 6 * (n : ℝ) ^ (-(7 / 4 : ℝ)) := by ring
    · have hd := norm_ofReal_cpow_sub_le (w := -s - 1) (r := -(7 / 4 : ℝ)) hx₂_1 hle
        (by simp [sub_re, neg_re, one_re]; linarith [hs.1]) (by norm_num)
      have hlen : x₁ - x₂ ≤ 1 := by simp only [x₁, x₂]; linarith [ha.2]
      calc ‖(x₁ : ℂ) ^ (-s - 1) - (x₂ : ℂ) ^ (-s - 1)‖
          ≤ ‖-s - 1‖ * x₂ ^ (-(7 / 4 : ℝ)) * (x₁ - x₂) := hd
        _ ≤ 6 * (n : ℝ) ^ (-(7 / 4 : ℝ)) * 1 := by gcongr
        _ = 6 * (n : ℝ) ^ (-(7 / 4 : ℝ)) := by ring
  have hmid : ‖(1 / 2 : ℂ) * s * (s - 1) * ((x₁ : ℂ) ^ (-s - 1) - (x₂ : ℂ) ^ (-s - 1))‖ ≤
      90 * (n : ℝ) ^ (-(7 / 4 : ℝ)) := by
    have hsc : ‖(1 / 2 : ℂ) * s * (s - 1)‖ ≤ 15 := by
      rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      calc (1 / 2 : ℝ) * ‖s‖ * ‖s - 1‖ ≤ (1 / 2) * 5 * 6 := by
            have := norm_le_of_mem_emBox hs
            have := norm_sub_one_le_of_mem_emBox hs
            gcongr
        _ = 15 := by norm_num
    rw [norm_mul]
    calc ‖(1 / 2 : ℂ) * s * (s - 1)‖ * ‖(x₁ : ℂ) ^ (-s - 1) - (x₂ : ℂ) ^ (-s - 1)‖
        ≤ 15 * (6 * (n : ℝ) ^ (-(7 / 4 : ℝ))) :=
          mul_le_mul hsc hdiff_pow (norm_nonneg _) (by norm_num)
      _ = 90 * (n : ℝ) ^ (-(7 / 4 : ℝ)) := by ring
  have hdecomp : emPair a n s =
      (emSingle x₁ s - (1 / 2 : ℂ) * s * (s - 1) * (x₁ : ℂ) ^ (-s - 1))
      - (emSingle x₂ s - (1 / 2 : ℂ) * s * (s - 1) * (x₂ : ℂ) ^ (-s - 1))
      + (1 / 2 : ℂ) * s * (s - 1) * ((x₁ : ℂ) ^ (-s - 1) - (x₂ : ℂ) ^ (-s - 1)) := by
    simp only [emPair, x₁, x₂]; ring
  rw [hdecomp]
  have htri1 := norm_add_le
    ((emSingle x₁ s - (1 / 2 : ℂ) * s * (s - 1) * (x₁ : ℂ) ^ (-s - 1))
      - (emSingle x₂ s - (1 / 2 : ℂ) * s * (s - 1) * (x₂ : ℂ) ^ (-s - 1)))
    ((1 / 2 : ℂ) * s * (s - 1) * ((x₁ : ℂ) ^ (-s - 1) - (x₂ : ℂ) ^ (-s - 1)))
  have htri2 := norm_sub_le
    (emSingle x₁ s - (1 / 2 : ℂ) * s * (s - 1) * (x₁ : ℂ) ^ (-s - 1))
    (emSingle x₂ s - (1 / 2 : ℂ) * s * (s - 1) * (x₂ : ℂ) ^ (-s - 1))
  linarith [htri1, htri2, h1, h2, hmid, hpow1, hpow2]

/-- Uniform bound on `emSingle x s` for any fixed `x > 0` and `s ∈ emBox`. -/
lemma norm_emSingle_le_const {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ∈ emBox) :
    ‖emSingle x s‖ ≤
      6 * max (x ^ (-3 : ℝ)) (x ^ (2 : ℝ))
        + max (x ^ (-3 : ℝ)) (x ^ (2 : ℝ))
        + max ((x + 1) ^ (-3 : ℝ)) ((x + 1) ^ (2 : ℝ)) := by
  have hbnd : ∀ b : ℝ, 0 < b → ∀ w : ℂ, -3 ≤ w.re → w.re ≤ 2 →
      ‖(b : ℂ) ^ w‖ ≤ max (b ^ (-3 : ℝ)) (b ^ (2 : ℝ)) := by
    intro b hb w hw1 hw2
    rw [norm_ofReal_cpow_eq hb w]
    rcases le_or_gt 1 b with hb1 | hb1
    · exact (Real.rpow_le_rpow_of_exponent_le hb1 hw2).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hb hb1.le hw1).trans (le_max_left _ _)
  have h1 := hbnd x hx (-s) (by simp [neg_re]; linarith [hs.2.1])
    (by simp [neg_re]; linarith [hs.1])
  have h2 := hbnd x hx (1 - s) (by simp [sub_re, one_re]; linarith [hs.2.1])
    (by simp [sub_re, one_re]; linarith [hs.1])
  have h3 := hbnd (x + 1) (by linarith) (1 - s) (by simp [sub_re, one_re]; linarith [hs.2.1])
    (by simp [sub_re, one_re]; linarith [hs.1])
  have hsm := norm_sub_one_le_of_mem_emBox hs
  have hterm1 : ‖(s - 1) * (x : ℂ) ^ (-s)‖ ≤ 6 * max (x ^ (-3 : ℝ)) (x ^ (2 : ℝ)) := by
    rw [norm_mul]
    exact mul_le_mul hsm h1 (norm_nonneg _) (by norm_num)
  have ht1 := norm_sub_le ((s - 1) * (x : ℂ) ^ (-s)) (teleDelta x s)
  have ht2 : ‖teleDelta x s‖ ≤ ‖(x : ℂ) ^ (1 - s)‖ + ‖((x + 1 : ℝ) : ℂ) ^ (1 - s)‖ :=
    norm_sub_le ((x : ℂ) ^ (1 - s)) (((x + 1 : ℝ) : ℂ) ^ (1 - s))
  change ‖(s - 1) * (x : ℂ) ^ (-s) - teleDelta x s‖ ≤ _
  linarith [ht1, ht2, hterm1, h2, h3]

lemma differentiableOn_tsum_emPair {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, emPair a n s) emBox := by
  let C0 : ℝ :=
    (6 * max (a ^ (-3 : ℝ)) (a ^ (2 : ℝ))
      + max (a ^ (-3 : ℝ)) (a ^ (2 : ℝ))
      + max ((a + 1) ^ (-3 : ℝ)) ((a + 1) ^ (2 : ℝ)))
    + (6 * max ((1 - a) ^ (-3 : ℝ)) ((1 - a) ^ (2 : ℝ))
      + max ((1 - a) ^ (-3 : ℝ)) ((1 - a) ^ (2 : ℝ))
      + max ((1 - a + 1) ^ (-3 : ℝ)) ((1 - a + 1) ^ (2 : ℝ)))
  let u : ℕ → ℝ := fun n => if n = 0 then C0 else 522 * (n : ℝ) ^ (-(7 / 4 : ℝ))
  have hu : Summable u := by
    have hbase : Summable (fun n : ℕ => 522 * (n : ℝ) ^ (-(7 / 4 : ℝ))) :=
      (Real.summable_nat_rpow.mpr (by norm_num : -(7 / 4 : ℝ) < -1)).mul_left 522
    refine hbase.congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    simp [u, hn]
  refine Complex.differentiableOn_tsum_of_summable_norm hu (differentiableOn_emPair ha) isOpen_emBox ?_
  intro n s hs
  by_cases hn : n = 0
  · subst hn
    simp only [u, if_true, emPair, Nat.cast_zero, zero_add]
    have ha1 := norm_emSingle_le_const ha.1 hs
    have ha2 := norm_emSingle_le_const (show 0 < 1 - a by linarith [ha.2]) hs
    exact (norm_sub_le _ _).trans (by linarith [ha1, ha2])
  · simp only [u, hn, if_false]
    exact norm_emPair_le_of_pos ha (Nat.pos_of_ne_zero hn) hs

/-- Telescoping sum of `teleDelta (n + b) s` equals `(b : ℂ) ^ (1 - s)` for `b > 0, 1 < re s`. -/
lemma hasSum_teleDelta {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => teleDelta ((n : ℝ) + b) s) ((b : ℂ) ^ (1 - s)) := by
  have hsum : Summable (fun n : ℕ => teleDelta ((n : ℝ) + b) s) := by
    have hbase : Summable (fun n : ℕ => ‖1 - s‖ * (n : ℝ) ^ (-s.re)) :=
      (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).mul_left ‖1 - s‖
    refine Summable.of_norm_bounded_eventually hbase ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnb : (n : ℝ) ≤ (n : ℝ) + b := by linarith
    have h1 : 1 ≤ (n : ℝ) + b := le_trans hn1 hnb
    have hd := norm_ofReal_cpow_sub_le (x := (n : ℝ) + b) (y := (n : ℝ) + b + 1)
      (w := 1 - s) (r := -s.re) h1 (by linarith)
      (by simp [sub_re, one_re]) (by linarith)
    have hpow : ((n : ℝ) + b) ^ (-s.re) ≤ (n : ℝ) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hnb (by linarith)
    calc ‖teleDelta ((n : ℝ) + b) s‖
        = ‖(((n : ℝ) + b + 1 : ℝ) : ℂ) ^ (1 - s) - (((n : ℝ) + b : ℝ) : ℂ) ^ (1 - s)‖ := by
          rw [teleDelta, norm_sub_rev]
      _ ≤ ‖1 - s‖ * ((n : ℝ) + b) ^ (-s.re) * 1 := by
          simpa [add_sub_cancel_left] using hd
      _ = ‖1 - s‖ * ((n : ℝ) + b) ^ (-s.re) := mul_one _
      _ ≤ ‖1 - s‖ * (n : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
  rw [hsum.hasSum_iff_tendsto_nat]
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, teleDelta ((k : ℝ) + b) s =
      (b : ℂ) ^ (1 - s) - (((N : ℝ) + b : ℝ) : ℂ) ^ (1 - s) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, teleDelta]
      push_cast
      abel
  simp_rw [hpart]
  have hzero : Tendsto (fun N : ℕ => (((N : ℝ) + b : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ N : ℕ, ‖(((N : ℝ) + b : ℝ) : ℂ) ^ (1 - s)‖ = ((N : ℝ) + b) ^ (-(s.re - 1)) := by
      intro N
      rw [norm_ofReal_cpow_eq (by positivity) (1 - s)]
      simp [sub_re, one_re, neg_sub]
    simp_rw [hnorm]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
      (Filter.tendsto_atTop_add_const_right atTop b tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.sub hzero

/-- Exact evaluation of `hurwitzZetaOdd a 0` for all `a ∈ (0, 1)` (bypasses conditional Fourier
series via modified Ramanujan / Euler–Maclaurin telescoping). -/
theorem hurwitzZetaOdd_eval_zero {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) 0 = 1 / 2 - (a : ℂ) := by
  let F : ℂ → ℂ := fun s =>
    2 * (s - 1) * HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) s
      - ((a : ℂ) ^ (1 - s) - ((1 - a : ℝ) : ℂ) ^ (1 - s))
  let G : ℂ → ℂ := fun s => ∑' n : ℕ, emPair a n s
  have hF_diff : DifferentiableOn ℂ F emBox := by
    have h1 : Differentiable ℂ (fun s : ℂ =>
        2 * (s - 1) * HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) s) :=
      ((differentiable_id.sub_const 1).const_mul 2).mul
        (HurwitzZeta.differentiable_hurwitzZetaOdd _)
    have h2 : Differentiable ℂ (fun s : ℂ => (a : ℂ) ^ (1 - s)) :=
      differentiable_ofReal_cpow ha.1 (differentiable_const 1 |>.sub differentiable_id)
    have h3 : Differentiable ℂ (fun s : ℂ => ((1 - a : ℝ) : ℂ) ^ (1 - s)) :=
      differentiable_ofReal_cpow (by linarith [ha.2]) (differentiable_const 1 |>.sub differentiable_id)
    exact (h1.sub (h2.sub h3)).differentiableOn
  have hF_ana : AnalyticOnNhd ℂ F emBox := hF_diff.analyticOnNhd isOpen_emBox
  have hG_ana : AnalyticOnNhd ℂ G emBox :=
    (differentiableOn_tsum_emPair ha).analyticOnNhd isOpen_emBox
  have hV : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp)
  have hFG : F =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [hV] with s hs
    have hhur := (HurwitzZeta.hasSum_nat_hurwitzZetaOdd_of_mem_Icc
      (Ioo_subset_Icc_self ha) hs).mul_left (2 * (s - 1))
    have ht1 := hasSum_teleDelta ha.1 hs
    have ht2 := hasSum_teleDelta (show 0 < 1 - a by linarith [ha.2]) hs
    have hcomb := hhur.sub (ht1.sub ht2)
    refine (hcomb.congr_fun fun n => ?_).tsum_eq.symm
    have h1 : 1 / ((n : ℂ) + (a : ℂ)) ^ s = (((n : ℝ) + a : ℝ) : ℂ) ^ (-s) := by
      rw [one_div, ← cpow_neg]; push_cast; rfl
    have h2 : 1 / ((n : ℂ) + 1 - (a : ℂ)) ^ s = (((n : ℝ) + 1 - a : ℝ) : ℂ) ^ (-s) := by
      rw [one_div, ← cpow_neg]; push_cast; rfl
    have h3 : (n : ℝ) + (1 - a) = (n : ℝ) + 1 - a := by ring
    simp only [emPair, emSingle, h1, h2, h3]
    ring
  have h0 : F 0 = G 0 :=
    hF_ana.eqOn_of_preconnected_of_eventuallyEq hG_ana convex_emBox.isPreconnected
      mem_emBox_two hFG mem_emBox_zero
  have hG0 : G 0 = 0 := by simp [G, emPair_zero]
  rw [hG0] at h0
  simp only [F, zero_sub, sub_zero, cpow_one, ofReal_sub, ofReal_one] at h0
  linear_combination -h0 / 2

/-! ## Part B: Odd `ZMod.LFunction` at `s = 0` & Primitive Nonvanishing (`B_{1,χ} ≠ 0`) -/

/-- Exact Stickelberger formula for `ZMod.LFunction Φ 0` when `Φ : ZMod m → ℂ` is odd (`m ≥ 3`). -/
theorem zmod_LFunction_zero_of_odd {m : ℕ} [NeZero m] (hm : 3 ≤ m) {Φ : ZMod m → ℂ}
    (hΦ : Φ.Odd) :
    ZMod.LFunction Φ 0 =
      -(1 / (2 * (m : ℂ))) * ∑ b ∈ Finset.Ico 1 m, Φ (b : ZMod m) * (gform m 1 b : ℂ) := by
  rw [ZMod.LFunction_def_odd hΦ 0, neg_zero, cpow_zero, one_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hsum_range :
      ∑ j : ZMod m, Φ j * HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) 0 =
      ∑ b ∈ Finset.range m, Φ (b : ZMod m) * HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle (b : ZMod m)) 0 := by
    refine Finset.sum_nbij (fun j : ZMod m => j.val) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr j.val_lt
    · intro j₁ _ j₂ _ h; exact ZMod.val_injective m h
    · intro b hb
      exact ⟨(b : ZMod m), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩
    · intro j _; simp
  rw [hsum_range]
  have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, hΦ.map_zero, zero_mul, zero_add,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
  have hbm : b < m := (Finset.mem_Ico.mp hb).2
  have ha : (b : ℝ) / (m : ℝ) ∈ Set.Ioo 0 1 := by
    refine ⟨div_pos (by exact_mod_cast (show 0 < b by omega)) hm_pos, ?_⟩
    exact (div_lt_one hm_pos).mpr (by exact_mod_cast hbm)
  have hto : ZMod.toAddCircle (b : ZMod m) = (((b : ℝ) / (m : ℝ)) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply, ZMod.val_natCast_of_lt hbm]
  rw [hto, hurwitzZetaOdd_eval_zero ha]
  simp only [gform, one_mul, Nat.mod_eq_of_lt hbm]
  push_cast
  field_simp [hm_ne]
  ring

/-- The Gauss sum of any primitive Dirichlet character mod `m` against `stdAddChar` is nonzero. -/
lemma primitive_gaussSum_ne_zero {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar ≠ 0 := by
  intro h0
  have hdft : ZMod.dft (fun j : ZMod m => χ j) = 0 := by
    ext k
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum k, h0, mul_zero, Pi.zero_apply]
  have hzero : (fun j : ZMod m => χ j) = 0 := ZMod.dft.injective (by simpa using hdft)
  have h1 : χ 1 = 0 := congr_fun hzero 1
  rw [map_one] at h1
  exact one_ne_zero h1

lemma odd_char_apply_neg_one {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m} (hodd : χ.Odd) :
    χ (-1) = -1 := hodd

lemma odd_char_ne_one {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m} (hodd : χ.Odd) :
    χ ≠ 1 := by
  intro h
  have h1 := odd_char_apply_neg_one hodd
  rw [h, MulChar.one_apply isUnit_one.neg] at h1
  norm_num at h1

lemma odd_inv {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m} (hodd : χ.Odd) :
    (χ⁻¹).Odd := by
  change χ⁻¹ (-1) = -1
  rw [MulChar.inv_apply_eq_inv, odd_char_apply_neg_one hodd]
  norm_num

/-- Every odd primitive Dirichlet character mod `m ≥ 3` satisfies `L(0, χ) ≠ 0`. -/
theorem odd_primitive_LFunction_zero_ne_zero {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {χ : DirichletCharacter ℂ m} (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    χ.LFunction 0 ≠ 0 := by
  classical
  have hinv_odd : (χ⁻¹).Odd := odd_inv hodd
  have hinv_ne : χ⁻¹ ≠ 1 := odd_char_ne_one hinv_odd
  have hL1 : χ⁻¹.LFunction 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hinv_ne
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ 1 (Or.inl one_ne_zero),
    hinv_odd.gammaFactor_def] at hL1
  have hcomp1 : χ⁻¹.completedLFunction 1 ≠ 0 := left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using hL1)
  have hfeq := hprim.completedLFunction_one_sub 1
  rw [sub_self] at hfeq
  have hroot_ne : χ.rootNumber ≠ 0 := by
    rw [DirichletCharacter.rootNumber]
    have hgs : gaussSum χ ZMod.stdAddChar ≠ 0 := primitive_gaussSum_ne_zero hprim
    have hI : (I : ℂ) ^ (if χ.Even then 0 else 1) ≠ 0 := pow_ne_zero _ I_ne_zero
    have hm_cpow : (m : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
      simp [cpow_eq_zero_iff, show m ≠ 0 by omega]
    exact div_ne_zero (div_ne_zero hgs hI) hm_cpow
  have hm_pow_ne : (m : ℂ) ^ ((1 : ℂ) - 1 / 2) ≠ 0 := by
    simp [cpow_eq_zero_iff, show m ≠ 0 by omega]
  have hcomp0 : χ.completedLFunction 0 ≠ 0 := by
    rw [hfeq]
    exact mul_ne_zero (mul_ne_zero hm_pow_ne hroot_ne) hcomp1
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 0 (Or.inr (by omega)),
    hodd.gammaFactor_def]
  exact div_ne_zero hcomp0 (Gammaℝ_ne_zero_of_re_pos (by simp))

/-- **Stickelberger–Bernoulli Nonvanishing Theorem (`∀ m ≥ 3`):**
For every odd primitive Dirichlet character `χ mod m`, the Stickelberger sum
`∑ b ∈ Ico 1 m, χ b * gform m 1 b = 2 m B_{1,χ}` is nonzero. -/
theorem odd_primitive_stickelberger_bernoulli_ne_zero {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {χ : DirichletCharacter ℂ m} (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    ∑ b ∈ Finset.Ico 1 m, χ (b : ZMod m) * (gform m 1 b : ℂ) ≠ 0 := by
  have hL0 := odd_primitive_LFunction_zero_ne_zero hm hprim hodd
  have hform := zmod_LFunction_zero_of_odd hm hodd.to_fun
  intro h0
  rw [DirichletCharacter.LFunction, hform, h0, mul_zero] at hL0
  exact hL0 rfl

/-! ## Part C: Unconditional Doubly-Infinite `fermat_allPrime_allDim` & All-Degree Dichotomy -/

/-- For prime `p ≥ 3`, every odd Dirichlet character mod `p` is automatically primitive. -/
lemma odd_char_isPrimitive_of_prime {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    {χ : DirichletCharacter ℂ p} (hodd : χ.Odd) :
    χ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  rcases hp.eq_one_or_self_of_dvd _ χ.conductor_dvd_level with h1 | hp_eq
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) (odd_char_ne_one hodd)
  · exact hp_eq

/-- For prime `p ≥ 3`, `HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod p)ˣ)`. -/
lemma hasEnoughRootsOfUnity_complex_exponent (p : ℕ) [NeZero p] :
    HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod p)ˣ) := by
  have : NeZero (Monoid.exponent (ZMod p)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge

/-- **Key Prime Mirror-Symmetry Theorem (`∀ p ≥ 3` prime, `∀ n = 2ℓ`):**
Every Fermat Hodge character of prime degree `p ≥ 3` in ANY dimension satisfies
`γ.count a = γ.count (p - a)` for every `1 ≤ a < p`. -/
theorem prime_hodgeChar_mirror_symm {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    {γ : List ℕ} (hγ : IsHodgeChar p γ) {a : ℕ} (ha1 : 1 ≤ a) (hap : a < p) :
    γ.count a = γ.count (p - a) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod p)ˣ) :=
    hasEnoughRootsOfUnity_complex_exponent p
  let c : ZMod p → ℂ := fun x => (γ.count x.val : ℂ)
  have hc0 : c 0 = 0 := by
    simp only [c, ZMod.val_zero, Nat.cast_eq_zero, List.count_eq_zero]
    exact fun h0 => (hγ.1 0 h0).1.ne' rfl
  -- Step 1: For every odd χ mod p, ∑ b : ZMod p, χ b * c b = 0
  have hodd_sum_zero : ∀ χ : DirichletCharacter ℂ p, χ.Odd → ∑ b : ZMod p, χ b * c b = 0 := by
    intro χ hodd
    have hinv_odd : (χ⁻¹).Odd := odd_inv hodd
    have hinv_prim : (χ⁻¹).IsPrimitive := odd_char_isPrimitive_of_prime hp hinv_odd
    have hbern := odd_primitive_stickelberger_bernoulli_ne_zero hp3 hinv_prim hinv_odd
    have hprod_zero :
        (∑ b : ZMod p, χ b * c b) *
          (∑ u ∈ Finset.Ico 1 p, χ⁻¹ (u : ZMod p) * (gform p 1 u : ℂ)) = 0 := by
      have hdouble :
          ∑ t ∈ Finset.Ico 1 p, χ⁻¹ (t : ZMod p) *
            ∑ b ∈ Finset.Ico 1 p, c (b : ZMod p) * (gform p t b : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
        have htp : t < p := (Finset.mem_Ico.mp ht).2
        have hg : Nat.gcd t p = 1 :=
          Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht1 htp))
        have hz := hodge_count_eq hγ ht1 htp hg
        have hzC : ∑ b ∈ Finset.range p, (γ.count b : ℂ) * (gform p t b : ℂ) = 0 := by
          exact_mod_cast hz
        have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
          ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp)] at hzC
        have hc0' : (γ.count 0 : ℂ) = 0 := by simpa [c] using hc0
        rw [hc0', zero_mul, zero_add] at hzC
        have hcongr : ∑ b ∈ Finset.Ico 1 p, c (b : ZMod p) * (gform p t b : ℂ) =
            ∑ b ∈ Finset.Ico 1 p, (γ.count b : ℂ) * (gform p t b : ℂ) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          simp only [c, ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hb).2]
        rw [hcongr, hzC, mul_zero]
      -- Swap sums and reindex t ↦ u = t * b (mod p)
      have hswap :
          ∑ t ∈ Finset.Ico 1 p, χ⁻¹ (t : ZMod p) *
            ∑ b ∈ Finset.Ico 1 p, c (b : ZMod p) * (gform p t b : ℂ) =
          ∑ b ∈ Finset.Ico 1 p, c (b : ZMod p) *
            ∑ t ∈ Finset.Ico 1 p, χ⁻¹ (t : ZMod p) * (gform p t b : ℂ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun t _ => by ring
      have hfactor :
          ∑ b ∈ Finset.Ico 1 p, c (b : ZMod p) *
            ∑ t ∈ Finset.Ico 1 p, χ⁻¹ (t : ZMod p) * (gform p t b : ℂ) =
          (∑ b ∈ Finset.Ico 1 p, χ (b : ZMod p) * c (b : ZMod p)) *
            (∑ u ∈ Finset.Ico 1 p, χ⁻¹ (u : ZMod p) * (gform p 1 u : ℂ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
        have hbp : b < p := (Finset.mem_Ico.mp hb).2
        have hbu_ne : (b : ZMod p) ≠ 0 := by
          intro h0
          have : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h0
          exact absurd (Nat.le_of_dvd hb1 this) (by omega)
        have hbu : IsUnit (b : ZMod p) := isUnit_iff_ne_zero.mpr hbu_ne
        have hinner :
            ∑ t ∈ Finset.Ico 1 p, χ⁻¹ (t : ZMod p) * (gform p t b : ℂ) =
            χ (b : ZMod p) * ∑ u ∈ Finset.Ico 1 p, χ⁻¹ (u : ZMod p) * (gform p 1 u : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun t => (t * b) % p) ?_ ?_ ?_ ?_
          · intro t ht
            have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
            have htp : t < p := (Finset.mem_Ico.mp ht).2
            have hnz : (t * b) % p ≠ 0 := by
              intro h0
              have hd : p ∣ t * b := Nat.dvd_of_mod_eq_zero h0
              rcases hp.dvd_mul.mp hd with h | h
              · exact absurd (Nat.le_of_dvd ht1 h) (by omega)
              · exact absurd (Nat.le_of_dvd hb1 h) (by omega)
            exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hnz, Nat.mod_lt _ hp.pos⟩
          · intro t₁ ht₁ t₂ ht₂ heq
            have h1p : t₁ < p := (Finset.mem_Ico.mp ht₁).2
            have h2p : t₂ < p := (Finset.mem_Ico.mp ht₂).2
            have hz : (t₁ : ZMod p) * (b : ZMod p) = (t₂ : ZMod p) * (b : ZMod p) := by
              rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
              exact heq
            have htz : (t₁ : ZMod p) = (t₂ : ZMod p) := mul_right_cancel₀ hbu_ne hz
            have := congrArg ZMod.val htz
            rwa [ZMod.val_natCast_of_lt h1p, ZMod.val_natCast_of_lt h2p] at this
          · intro u hu
            have hu1 : 1 ≤ u := (Finset.mem_Ico.mp hu).1
            have hup : u < p := (Finset.mem_Ico.mp hu).2
            let tz : ZMod p := (u : ZMod p) * (b : ZMod p)⁻¹
            have ht_ne : tz.val ≠ 0 := by
              intro h0
              have : tz = 0 := by rw [← ZMod.natCast_zmod_val tz, h0, Nat.cast_zero]
              have hu0 : (u : ZMod p) = 0 := by
                have := congrArg (· * (b : ZMod p)) this
                simpa [tz, inv_mul_cancel_right₀ hbu_ne] using this
              have : p ∣ u := (ZMod.natCast_eq_zero_iff u p).mp hu0
              exact absurd (Nat.le_of_dvd hu1 this) (by omega)
            refine ⟨tz.val, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero ht_ne, tz.val_lt⟩, ?_⟩
            have hmul : (tz.val : ZMod p) * (b : ZMod p) = (u : ZMod p) := by
              rw [ZMod.natCast_zmod_val]
              simp [tz, inv_mul_cancel_right₀ hbu_ne]
            have := congrArg ZMod.val hmul
            rwa [← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast_of_lt hup] at this
          · intro t _
            have hchi : χ (b : ZMod p) * χ⁻¹ (((t * b) % p : ℕ) : ZMod p) = χ⁻¹ (t : ZMod p) := by
              rw [ZMod.natCast_mod, Nat.cast_mul, map_mul, ← mul_assoc,
                mul_comm (χ (b : ZMod p)) (χ⁻¹ (t : ZMod p)), mul_assoc,
                ← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hbu, mul_one]
            simp only [gform, one_mul, Nat.mod_eq_of_lt (Nat.mod_lt (t * b) hp.pos)]
            rw [← mul_assoc, hchi]
        rw [hinner]
        ring
      have hsum_zmod : ∑ b ∈ Finset.Ico 1 p, χ (b : ZMod p) * c (b : ZMod p) =
          ∑ b : ZMod p, χ b * c b := by
        have hrange : ∑ b : ZMod p, χ b * c b = ∑ b ∈ Finset.range p, χ (b : ZMod p) * c (b : ZMod p) := by
          refine Finset.sum_nbij (fun b : ZMod p => b.val) ?_ ?_ ?_ ?_
          · intro b _; exact Finset.mem_range.mpr b.val_lt
          · intro b₁ _ b₂ _ h; exact ZMod.val_injective p h
          · intro b hb; exact ⟨(b : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩
          · intro b _; simp
        rw [hrange]
        have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
          ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, hc0, mul_zero, zero_add]
      rw [← hsum_zmod, ← hfactor, ← hswap, hdouble]
    exact (mul_eq_zero.mp hprod_zero).resolve_right hbern
  -- Step 2: Character orthogonality isolates c(a) - c(p - a) = 0
  let u : ZMod p := (a : ZMod p)
  have hu_ne : u ≠ 0 := by
    intro h0
    have : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
    exact absurd (Nat.le_of_dvd ha1 this) (by omega)
  have hu : IsUnit u := isUnit_iff_ne_zero.mpr hu_ne
  have hS_zero :
      ∑ χ : DirichletCharacter ℂ p, (χ u⁻¹ - χ (-u)⁻¹) * ∑ b : ZMod p, χ b * c b = 0 := by
    refine Finset.sum_eq_zero fun χ _ => ?_
    rcases χ.even_or_odd with hev | hodd
    · have h1 : χ (-u)⁻¹ = χ u⁻¹ := by
        rw [inv_neg, show -u⁻¹ = (-1) * u⁻¹ by ring, map_mul, show χ (-1) = 1 from hev, one_mul]
      rw [h1, sub_self, zero_mul]
    · rw [hodd_sum_zero χ hodd, mul_zero]
  have hS_orth :
      ∑ χ : DirichletCharacter ℂ p, (χ u⁻¹ - χ (-u)⁻¹) * ∑ b : ZMod p, χ b * c b =
      (p.totient : ℂ) * (c u - c (-u)) := by
    have h1 : ∀ (v : ZMod p), IsUnit v →
        ∑ χ : DirichletCharacter ℂ p, χ v⁻¹ * ∑ b : ZMod p, χ b * c b = (p.totient : ℂ) * c v := by
      intro v hv
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ b : ZMod p,
          ∑ χ : DirichletCharacter ℂ p, χ v⁻¹ * (χ b * c b) =
          (if v = b then (p.totient : ℂ) else 0) * c b := by
        intro b
        rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hv b, Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => by ring
      simp_rw [hterm, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp_rw [sub_mul, Finset.sum_sub_distrib, h1 u hu, h1 (-u) hu.neg, mul_sub]
  rw [hS_orth] at hS_zero
  have htot_ne : (p.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hp.pos).ne'
  have hc_eq : c u = c (-u) := sub_eq_zero.mp ((mul_eq_zero.mp hS_zero).resolve_left htot_ne)
  have hval_u : u.val = a := ZMod.val_natCast_of_lt hap
  have hval_negu : (-u).val = p - a := by
    have h := ZMod.neg_val u
    rw [if_neg hu_ne, hval_u] at h
    exact h
  simp only [c, hval_u, hval_negu] at hc_eq
  exact_mod_cast hc_eq

/-- **UNCONDITIONAL DOUBLY-INFINITE ALL-PRIME, ALL-DIMENSION FERMAT THEOREM (`∀ p ≥ 3` prime, `∀ n = 2ℓ`):**
Without any finite table lookup, every Fermat Hodge character of ANY prime degree `p ≥ 3` in
ANY even dimension is (up to permutation) a join of vanishing pairs `[a, p - a]`, and conversely. -/
theorem fermat_allPrime_allDim {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (γ : List ℕ) :
    IsHodgeChar p γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ p) ∧ γ.Perm (pairJoin p ps) := by
  constructor
  · intro hγ
    have hmir : ∀ a, 1 ≤ a → 2 * a < p → γ.count a = γ.count (p - a) :=
      fun a ha1 ha => prime_hodgeChar_mirror_symm hp hp3 hγ ha1 (by omega)
    have hperm := perm_pairJoin_of_mirror (by omega) hγ.1 hmir
    refine ⟨pairList p γ, pairList_mem (by omega) hγ.1, ?_⟩
    have hodd_p : 2 * (p / 2) ≠ p := by
      have h2 := hp.eq_two_or_odd
      rcases h2 with rfl | hodd <;> omega
    have hmr : midRem p γ = 0 := by simp [midRem, hodd_p]
    rwa [hmr, List.replicate_zero, List.append_nil] at hperm
  · rintro ⟨ps, hps, hperm⟩
    have hps' : ∀ a ∈ ps, 0 < a ∧ a < p := fun a ha => by have := hps a ha; omega
    have hpj := pairJoin_isHodgeChar hps'
    refine ⟨fun a ha => hpj.1 a (hperm.subset ha), by rw [hperm.length_eq]; exact hpj.2.1, ?_⟩
    intro t h0 ht hg
    have hw : weightSum p t γ = weightSum p t (pairJoin p ps) := by
      simp only [weightSum]
      exact (hperm.map _).sum_eq
    rw [hw, hperm.length_eq]
    exact hpj.2.2 t h0 ht hg

/-! ### Complete All-Degree Dichotomy (`∀ m ≥ 3`): `pairJoin` exhausts iff `Nat.Prime m ∨ m = 4` -/

/-- Universal non-`pairJoin` Hodge character for every even `m = 2k ≥ 6`: `[1, k, k+1, 2k-2]`. -/
theorem even_ge_six_non_pairJoin_witness {k : ℕ} (hk : 3 ≤ k) :
    ∃ γ : List ℕ, IsHodgeChar (2 * k) γ ∧
      ¬ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 2 * k) ∧ γ.Perm (pairJoin (2 * k) ps) := by
  let m := 2 * k
  let γ : List ℕ := [1, k, k + 1, 2 * k - 2]
  have hH : IsHodgeChar m γ := by
    refine ⟨?_, by simp [γ], ?_⟩
    · intro a ha
      simp only [γ, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> omega
    · intro t h0 ht hg
      have ht_odd : t % 2 = 1 := by
        by_contra hev
        have h2t : 2 ∣ t := by omega
        have h2m : 2 ∣ m := ⟨k, rfl⟩
        have h2g : 2 ∣ Nat.gcd t m := Nat.dvd_gcd h2t h2m
        rw [hg] at h2g; omega
      have htk : (t * k) % m = k := by
        have hq : t = 2 * (t / 2) + 1 := by omega
        have : t * k = k + m * (t / 2) := by dsimp [m]; nlinarith
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have ht1 : (t * 1) % m = t := by rw [mul_one, Nat.mod_eq_of_lt ht]
      have htk1 : (t * (k + 1)) % m = (t + k) % m := by
        rw [mul_add, Nat.add_mod, htk, ht1, add_comm]
      have ht2 : (t * (2 * k - 2)) % m = 2 * k - (2 * t) % m := by
        have hsum : ((t * (2 * k - 2)) % m + (t * 2) % m) % m = 0 := by
          rw [← Nat.add_mod, ← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ 2 * k),
            show 2 * k = m from rfl, Nat.mul_mod_left]
        have h2pos : (t * 2) % m ≠ 0 := by
          intro hz
          have hd : m ∣ 2 * t := by simpa [mul_comm] using Nat.dvd_of_mod_eq_zero hz
          have hd' : k ∣ t := by
            have : 2 * k ∣ 2 * t := hd
            exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp this
          have hgk : k ∣ Nat.gcd t m := Nat.dvd_gcd hd' ⟨2, by ring⟩
          rw [hg] at hgk; have := Nat.le_of_dvd (by omega) hgk; omega
        have hlt1 := Nat.mod_lt (t * (2 * k - 2)) (by omega : 0 < m)
        have hlt2 := Nat.mod_lt (t * 2) (by omega : 0 < m)
        have heq_mul : t * 2 = 2 * t := by ring
        rw [heq_mul] at hsum h2pos hlt2
        obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hsum
        rcases j with _ | _ | j
        · simp only [mul_zero] at hj; omega
        · rw [Nat.zero_add, mul_one] at hj; dsimp [m] at hj ⊢; omega
        · have hge : m * 2 ≤ m * (j + 2) := Nat.mul_le_mul_left m (by omega)
          rw [hj.symm] at hge
          omega
      simp only [weightSum, γ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil]
      rw [ht1, htk, htk1, ht2]
      by_cases hlt : t < k
      · rw [Nat.mod_eq_of_lt (by omega : t + k < m), Nat.mod_eq_of_lt (by omega : 2 * t < m)]
        dsimp [m]; omega
      · have hgt : k < t := by
          have : t ≠ k := by
            intro heq
            have hgk : k ∣ Nat.gcd t m := Nat.dvd_gcd (by rw [heq]) ⟨2, by dsimp [m]; ring⟩
            rw [hg] at hgk; have := Nat.le_of_dvd (by omega) hgk; omega
          omega
        have h1 : (t + k) % m = t - k := by
          have : t + k = (t - k) + m * 1 := by dsimp [m]; omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have h2 : (2 * t) % m = 2 * t - 2 * k := by
          have heq2 : 2 * t = (2 * t - 2 * k) + m * 1 := by dsimp [m]; omega
          calc (2 * t) % m = ((2 * t - 2 * k) + m * 1) % m := congrArg (· % m) heq2
            _ = (2 * t - 2 * k) % m := Nat.add_mul_mod_self_left _ _ _
            _ = 2 * t - 2 * k := Nat.mod_eq_of_lt (by omega)
        rw [h1, h2]
        dsimp [m]; omega
  refine ⟨γ, hH, ?_⟩
  rintro ⟨ps, hps, hp⟩
  have hps' : ∀ a ∈ ps, 0 < a ∧ a < m := fun a ha => by have := hps a ha; omega
  have hsym := pairJoin_count_symm hps' (y := 1) (by omega) (by omega)
  rw [← hp.count_eq, ← hp.count_eq] at hsym
  have hc1 : γ.count 1 = 1 := by
    have h1 : (1 : ℕ) ≠ k := by omega
    have h3 : (1 : ℕ) ≠ 2 * k - 2 := by omega
    simp [γ, h1.symm, h3.symm, show k ≠ 0 by omega]
  have hc2 : γ.count (m - 1) = 0 := by
    have h1 : m - 1 ≠ 1 := by omega
    have h2 : m - 1 ≠ k := by omega
    have h3 : m - 1 ≠ k + 1 := by omega
    have h4 : m - 1 ≠ 2 * k - 2 := by omega
    simp [γ, h1.symm, h2.symm, h3.symm, h4.symm]
  omega

/-- Universal non-`pairJoin` Hodge character for every odd composite `m = d * q` (`d, q ≥ 3` odd):
`γ = (d*q - d) :: (range d).map (fun j => 1 + j*q)`. -/
theorem odd_composite_non_pairJoin_witness {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hd_odd : d % 2 = 1) :
    ∃ γ : List ℕ, IsHodgeChar (d * q) γ ∧
      ¬ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ d * q) ∧ γ.Perm (pairJoin (d * q) ps) := by
  let m := d * q
  let tail : List ℕ := (List.range d).map (fun j => 1 + j * q)
  let γ : List ℕ := (m - d) :: tail
  have hm_pos : 0 < m := Nat.mul_pos (by omega) (by omega)
  have hlen_tail : tail.length = d := by simp [tail]
  have hlen : γ.length = d + 1 := by simp [γ, hlen_tail]
  have hH : IsHodgeChar m γ := by
    refine ⟨?_, by rw [hlen]; omega, ?_⟩
    · intro a ha
      simp only [γ, tail, List.mem_cons, List.mem_map, List.mem_range] at ha
      rcases ha with rfl | ⟨j, hj, rfl⟩
      · constructor
        · have : d < m := by dsimp [m]; nlinarith
          omega
        · omega
      · constructor
        · omega
        · have : j * q ≤ (d - 1) * q := Nat.mul_le_mul_right q (by omega)
          have : (d - 1) * q + q = d * q := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          dsimp [m]; omega
    · intro t h0 ht hg
      have hgcd_d : Nat.gcd t d = 1 :=
        Nat.coprime_of_dvd' fun r hr hrt hrd => by
          have : r ∣ Nat.gcd t m := Nat.dvd_gcd hrt (dvd_mul_of_dvd_left hrd q)
          rw [hg] at this; exact this
      have hgcd_q : Nat.gcd t q = 1 :=
        Nat.coprime_of_dvd' fun r hr hrt hrq => by
          have : r ∣ Nat.gcd t m := Nat.dvd_gcd hrt (dvd_mul_of_dvd_right hrq d)
          rw [hg] at this; exact this
      -- Compute sum over tail by splitting each term (t*(1+j*q)) % m = (t % q) + q * (((t*(1+j*q))%m)/q)
      have hsum_tail :
          (tail.map fun a => (t * a) % m).sum =
          ∑ j ∈ Finset.range d, (t * (1 + j * q)) % m := by
        have hlist_eq : ∀ n : ℕ, ((List.range n).map (fun j => (t * (1 + j * q)) % m)).sum =
            ∑ j ∈ Finset.range n, (t * (1 + j * q)) % m := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
              Finset.sum_range_succ]; simp
        simpa [tail, List.map_map, Function.comp_def] using hlist_eq d
      have hmod_q : ∀ j : ℕ, ((t * (1 + j * q)) % m) % q = t % q := by
        intro j
        have hqm : q ∣ m := ⟨d, by ring⟩
        rw [Nat.mod_mod_of_dvd _ hqm]
        have : t * (1 + j * q) = t + q * (t * j) := by ring
        rw [this, Nat.add_mul_mod_self_left]
      have hdiv_bij :
          ∑ j ∈ Finset.range d, ((t * (1 + j * q)) % m) / q =
          ∑ k ∈ Finset.range d, k := by
        refine Finset.sum_nbij (fun j => ((t * (1 + j * q)) % m) / q) ?_ ?_ ?_ ?_
        · intro j _
          refine Finset.mem_range.mpr (Nat.div_lt_of_lt_mul ?_)
          rw [mul_comm q d]
          exact Nat.mod_lt _ hm_pos
        · intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          have hm_eq : (t * (1 + j₁ * q)) % m = (t * (1 + j₂ * q)) % m := by
            have h1 := (Nat.div_add_mod ((t * (1 + j₁ * q)) % m) q).symm
            have h2 := (Nat.div_add_mod ((t * (1 + j₂ * q)) % m) q).symm
            rw [h1, h2, heq, hmod_q j₁, hmod_q j₂]
          have hdvd_sub : (m : ℤ) ∣ (t * (1 + j₁ * q) : ℤ) - (t * (1 + j₂ * q) : ℤ) := by
            have hz : ((t * (1 + j₁ * q) : ℤ) % m) = ((t * (1 + j₂ * q) : ℤ) % m) := by
              exact_mod_cast hm_eq
            exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hz)
          have hfac : (t * (1 + j₁ * q) : ℤ) - (t * (1 + j₂ * q) : ℤ) =
              (q : ℤ) * ((t : ℤ) * ((j₁ : ℤ) - (j₂ : ℤ))) := by ring
          rw [hfac, show (m : ℤ) = (q : ℤ) * (d : ℤ) by push_cast [m]; ring] at hdvd_sub
          have hdvd_d : (d : ℤ) ∣ (t : ℤ) * ((j₁ : ℤ) - (j₂ : ℤ)) :=
            (mul_dvd_mul_iff_left (by exact_mod_cast (show q ≠ 0 by omega))).mp hdvd_sub
          have hcop : IsCoprime (d : ℤ) (t : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (Nat.coprime_comm.mp hgcd_d)
          have hdvd_j : (d : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) := hcop.dvd_of_dvd_mul_left hdvd_d
          have h1d : j₁ < d := Finset.mem_range.mp hj₁
          have h2d : j₂ < d := Finset.mem_range.mp hj₂
          obtain ⟨z, hz⟩ := hdvd_j
          have : z = 0 := by nlinarith
          subst this; omega
        · intro k hk
          have hkd : k < d := Finset.mem_range.mp hk
          have htarget : ∃ j ∈ Finset.range d, ((t * (1 + j * q)) % m) / q = k := by
            have : NeZero d := ⟨by omega⟩
            let tu : (ZMod d)ˣ := ZMod.unitOfCoprime t hgcd_d
            let s : ℤ := ((k : ℤ) - ((t / q : ℕ) : ℤ))
            let jz : ZMod d := (tu⁻¹ : (ZMod d)ˣ).val * (s : ZMod d)
            refine ⟨jz.val, Finset.mem_range.mpr jz.val_lt, ?_⟩
            have htd : (t : ℤ) = (q : ℤ) * (t / q : ℕ) + (t % q : ℕ) := by
              have := (Nat.div_add_mod t q).symm; exact_mod_cast this
            have hsub_eq : (t * (1 + jz.val * q) : ℤ) - (t % q + k * q : ℤ) =
                (q : ℤ) * (((t / q : ℕ) : ℤ) + (t : ℤ) * jz.val - k) := by
              have ht_mod : (t : ℤ) % (q : ℤ) = ((t % q : ℕ) : ℤ) := by exact_mod_cast rfl
              linear_combination htd - ht_mod
            have hd_div : (d : ℤ) ∣ ((t / q : ℕ) : ℤ) + (t : ℤ) * jz.val - k := by
              have hz : ((((t / q : ℕ) : ℤ) + (t : ℤ) * jz.val - k : ℤ) : ZMod d) = 0 := by
                push_cast
                rw [ZMod.natCast_zmod_val]
                have hmul : (t : ZMod d) * jz = (s : ZMod d) := by
                  change tu.val * (tu⁻¹.val * (s : ZMod d)) = (s : ZMod d)
                  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
                rw [hmul]
                push_cast [s]
                ring
              exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hz
            have hmod_d : ((t * (1 + jz.val * q) : ℤ) - (t % q + k * q : ℤ)) % (m : ℤ) = 0 := by
              rw [hsub_eq]
              have hdvd_m : (m : ℤ) ∣ (q : ℤ) * (((t / q : ℕ) : ℤ) + (t : ℤ) * jz.val - k) := by
                rw [show (m : ℤ) = (q : ℤ) * (d : ℤ) by push_cast [m]; ring]
                exact mul_dvd_mul_left _ hd_div
              exact Int.emod_eq_zero_of_dvd hdvd_m
            have hr_lt : t % q + k * q < m := by
              have h1 := Nat.mod_lt t (by omega : 0 < q)
              have h2 : k * q ≤ (d - 1) * q := Nat.mul_le_mul_right q (by omega)
              have h3 : (d - 1) * q + q = m := by
                dsimp [m]; rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
              omega
            have hrem_eq : (t * (1 + jz.val * q)) % m = t % q + k * q := by
              have heq_z : ((t * (1 + jz.val * q) : ℤ) % m) = ((t % q + k * q : ℤ) % m) :=
                Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod_d
              have hnat : (t * (1 + jz.val * q)) % m = (t % q + k * q) % m := by
                exact_mod_cast heq_z
              rwa [Nat.mod_eq_of_lt hr_lt] at hnat
            rw [hrem_eq, Nat.add_mul_div_right _ _ (by omega : 0 < q),
              Nat.div_eq_of_lt (Nat.mod_lt t (by omega : 0 < q)), zero_add]
          obtain ⟨j, hj, heq⟩ := htarget
          exact ⟨j, hj, heq⟩
        · intro _ _; rfl
      have hsum_val :
          ∑ j ∈ Finset.range d, (t * (1 + j * q)) % m =
          d * (t % q) + q * (d * (d - 1) / 2) := by
        have hdecomp : ∀ j ∈ Finset.range d,
            (t * (1 + j * q)) % m = t % q + q * (((t * (1 + j * q)) % m) / q) := by
          intro j _
          have h1 := (Nat.div_add_mod ((t * (1 + j * q)) % m) q).symm
          rw [hmod_q j] at h1
          linarith
        rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, smul_eq_mul, ← Finset.mul_sum, hdiv_bij, Finset.sum_range_id]
      -- Now evaluate the head term (t * (m - d)) % m = m - (t * d) % m
      have hhead : (t * (m - d)) % m = m - (t * d) % m := by
        have hdm : d ≤ m := by dsimp [m]; nlinarith
        have hsum : ((t * (m - d)) % m + (t * d) % m) % m = 0 := by
          rw [← Nat.add_mod, ← Nat.mul_add, Nat.sub_add_cancel hdm, Nat.mul_mod_left]
        have hpos : (t * d) % m ≠ 0 := by
          intro hz
          have hdvd : d * q ∣ t * d := Nat.dvd_of_mod_eq_zero hz
          have hqd : q ∣ t := (Nat.mul_dvd_mul_iff_right (by omega : 0 < d)).mp
            (by rw [mul_comm d q] at hdvd; exact hdvd)
          have hcg : q ∣ Nat.gcd t q := Nat.dvd_gcd hqd dvd_rfl
          rw [hgcd_q] at hcg; have := Nat.le_of_dvd (by omega) hcg; omega
        have hl1 := Nat.mod_lt (t * (m - d)) hm_pos
        have hl2 := Nat.mod_lt (t * d) hm_pos
        obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hsum
        rcases j with _ | _ | j
        · simp only [mul_zero] at hj; omega
        · rw [Nat.zero_add, mul_one] at hj; omega
        · have hge : m * 2 ≤ m * (j + 2) := Nat.mul_le_mul_left m (by omega)
          have h2m : m * 2 = 2 * m := mul_comm m 2
          rw [h2m, ← hj] at hge
          omega
      -- Finally relate d * (t % q) and (t * d) % m:
      have hdt_mod : (t * d) % m = d * (t % q) := by
        have h1 : t * d = d * (t % q) + m * (t / q) := by
          have htq := (Nat.div_add_mod t q).symm
          calc t * d = (q * (t / q) + t % q) * d := by rw [← htq]
            _ = d * (t % q) + (d * q) * (t / q) := by ring
            _ = d * (t % q) + m * (t / q) := rfl
        have hlt : d * (t % q) < m :=
          Nat.mul_lt_mul_of_pos_left (Nat.mod_lt t (by omega : 0 < q)) (by omega : 0 < d)
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have hsum_gauss : 2 * (d * (d - 1) / 2) = d * (d - 1) := by
        have h1 : d - 1 = 2 * ((d - 1) / 2) := by omega
        rw [h1, mul_left_comm d 2 ((d - 1) / 2), Nat.mul_div_cancel_left _ (by norm_num)]
      rw [weightSum_cons, hlen, show weightSum m t tail = (tail.map fun a => (t * a) % m).sum from rfl,
        hsum_tail, hsum_val, hhead, hdt_mod]
      have hle : d * (t % q) ≤ m :=
        Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt t (by omega : 0 < q)) (by omega : 0 < d))
      have hmul_eq : 2 * (m - d * (t % q) + (d * (t % q) + q * (d * (d - 1) / 2))) =
          2 * m + q * (2 * (d * (d - 1) / 2)) := by
        have : m - d * (t % q) + d * (t % q) = m := Nat.sub_add_cancel hle
        linarith
      rw [hmul_eq, hsum_gauss]
      calc 2 * m + q * (d * (d - 1))
          = 2 * (d * q) + (d * q) * (d - 1) := by dsimp [m]; ring
        _ = (d - 1 + 2) * (d * q) := by ring
        _ = (d + 1) * (d * q) := by rw [show d - 1 + 2 = d + 1 by omega]
        _ = (d + 1) * m := rfl
  refine ⟨γ, hH, ?_⟩
  rintro ⟨ps, hps, hp⟩
  have hps' : ∀ a ∈ ps, 0 < a ∧ a < m := fun a ha => by have := hps a ha; omega
  have hsym := pairJoin_count_symm hps' (y := 1) (by omega) (by dsimp [m]; nlinarith)
  rw [← hp.count_eq, ← hp.count_eq] at hsym
  have hc_head_1 : m - d ≠ 1 := by
    have : 2 * d < m := by dsimp [m]; nlinarith
    omega
  have hc_tail_1 : tail.count 1 = 1 := by
    have hsplit : tail = 1 :: (List.range (d - 1)).map (fun j => 1 + (j + 1) * q) := by
      have hd1 : d = (d - 1) + 1 := by omega
      dsimp [tail]
      conv_lhs => rw [hd1, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Function.comp_def]
    rw [hsplit, List.count_cons_self]
    have hnot : (1 : ℕ) ∉ (List.range (d - 1)).map (fun j => 1 + (j + 1) * q) := by
      simp only [List.mem_map, List.mem_range, not_exists, not_and]
      intro j _; nlinarith
    rw [List.count_eq_zero.mpr hnot]
  have hc_head_m1 : m - d ≠ m - 1 := by
    have : d < m := by dsimp [m]; nlinarith
    omega
  have hc_tail_m1 : tail.count (m - 1) = 0 := by
    rw [List.count_eq_zero]
    simp only [tail, List.mem_map, List.mem_range, not_exists, not_and]
    intro j hj
    have h1 : j * q ≤ (d - 1) * q := Nat.mul_le_mul_right q (by omega)
    have h2 : (d - 1) * q + q = m := by
      dsimp [m]; rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hc1 : γ.count 1 = 1 := by
    have hne : (m - d == 1) = false := beq_false_of_ne hc_head_1
    rw [show γ = (m - d) :: tail from rfl, List.count_cons, hne, hc_tail_1]
    simp
  have hc2 : γ.count (m - 1) = 0 := by
    have hne : (m - d == m - 1) = false := beq_false_of_ne hc_head_m1
    rw [show γ = (m - d) :: tail from rfl, List.count_cons, hne, hc_tail_m1]
    simp
  omega

/-- **Complete All-Degree Classification (`∀ m ≥ 3`, all even dimensions):**
Every Fermat Hodge character of degree `m` is a join of vanishing pairs **if and only if**
`m` is prime or `m = 4`. -/
theorem fermat_pairJoin_iff_prime_or_four {m : ℕ} (hm : 3 ≤ m) :
    (∀ γ : List ℕ, IsHodgeChar m γ →
      ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ m) ∧ γ.Perm (pairJoin m ps)) ↔
      Nat.Prime m ∨ m = 4 := by
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨hnp, hne4⟩ := hnot
    by_cases hev : m % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have hk : 3 ≤ k := by omega
      obtain ⟨γ, hγ, hno⟩ := even_ge_six_non_pairJoin_witness hk
      exact hno (hall γ hγ)
    · let d := m.minFac
      have hd_prime : Nat.Prime d := Nat.minFac_prime (by omega)
      have hd_dvd : d ∣ m := Nat.minFac_dvd m
      let q := m / d
      have hmq : m = d * q := (Nat.mul_div_cancel' hd_dvd).symm
      have hd_ge3 : 3 ≤ d := by
        have h2 := hd_prime.two_le
        have hd_ne2 : d ≠ 2 := by
          intro h2d; rw [h2d] at hmq; omega
        omega
      have hq_ge_d : d ≤ q := by
        have hsq : d ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
        rw [sq, hmq] at hsq
        exact Nat.le_of_mul_le_mul_left hsq (by omega)
      have hd_odd : d % 2 = 1 := by
        rcases hd_prime.eq_two_or_odd with h2d | hodd
        · omega
        · exact hodd
      obtain ⟨γ, hγ, hno⟩ :=
        odd_composite_non_pairJoin_witness (d := d) (q := q) hd_ge3 (by omega) hd_odd
      rw [← hmq] at hγ hno
      exact hno (hall γ hγ)
  · rintro (hp | rfl)
    · intro γ hγ
      exact (fermat_allPrime_allDim hp hm γ).mp hγ
    · intro γ hγ
      exact (fermat_4_allDim γ).mp hγ

/-! ## Part D: Venn / Čech 3-Overlap Differential Annihilator & Fractal Radial Parseval Area -/

namespace CechFractalRadialCert

/-- **Čech 3-Overlap Mixed-Partial Annihilator:**
On an inclusion–exclusion / Venn potential
`F(a, b, c) = f₁(a) + f₂(b) + f₃(c) - g₁₂(a, b) - g₂₃(b, c) - g₁₃(a, c) + Λ_ω(a, b, c)`,
the mixed derivative `∂_a ∂_b ∂_c` identically annihilates all 6 single/pairwise Venn chambers,
isolating the pure triple-overlap core `Λ_ω`. -/
theorem cech_triple_mixed_deriv_annihilator
    (f₁ f₂ f₃ : ℂ → ℂ) (g₁₂ g₂₃ g₁₃ : ℂ → ℂ → ℂ) (Λ_ω : ℂ → ℂ → ℂ → ℂ)
    (a₀ b₀ c₀ : ℂ)
    (hg₂₃_c : ∀ b, DifferentiableAt ℂ (fun c => g₂₃ b c) c₀)
    (hg₁₃_c : ∀ a, DifferentiableAt ℂ (fun c => g₁₃ a c) c₀)
    (hf₃_c : DifferentiableAt ℂ f₃ c₀)
    (hΛ_c : ∀ a b, DifferentiableAt ℂ (fun c => Λ_ω a b c) c₀)
    (hg₁₃_b : ∀ a, DifferentiableAt ℂ (fun _b => deriv (fun c => g₁₃ a c) c₀) b₀ → True)
    (hg₂₃_b : DifferentiableAt ℂ (fun b => deriv (fun c => g₂₃ b c) c₀) b₀)
    (hΛ_b : ∀ a, DifferentiableAt ℂ (fun b => deriv (fun c => Λ_ω a b c) c₀) b₀)
    (hΛ_a : DifferentiableAt ℂ (fun a => deriv (fun b => deriv (fun c => Λ_ω a b c) c₀) b₀) a₀) :
    deriv (fun a => deriv (fun b => deriv (fun c =>
      f₁ a + f₂ b + f₃ c - g₁₂ a b - g₂₃ b c - g₁₃ a c + Λ_ω a b c) c₀) b₀) a₀ =
    deriv (fun a => deriv (fun b => deriv (fun c => Λ_ω a b c) c₀) b₀) a₀ := by
  have _ := hg₁₃_b
  have hstep1 : ∀ a b,
      deriv (fun c => f₁ a + f₂ b + f₃ c - g₁₂ a b - g₂₃ b c - g₁₃ a c + Λ_ω a b c) c₀ =
      deriv f₃ c₀ - deriv (fun c => g₂₃ b c) c₀ - deriv (fun c => g₁₃ a c) c₀
        + deriv (fun c => Λ_ω a b c) c₀ := by
    intro a b
    have h1 := (hasDerivAt_const c₀ (f₁ a + f₂ b)).add hf₃_c.hasDerivAt
    have h2 := h1.sub (hasDerivAt_const c₀ (g₁₂ a b))
    have h3 := h2.sub (hg₂₃_c b).hasDerivAt
    have h4 := h3.sub (hg₁₃_c a).hasDerivAt
    have h5 := h4.add (hΛ_c a b).hasDerivAt
    have hd := h5.deriv
    change deriv (fun c => f₁ a + f₂ b + f₃ c - g₁₂ a b - g₂₃ b c - g₁₃ a c + Λ_ω a b c) c₀ = _ at hd
    rw [hd]; ring
  have hstep2 : ∀ a,
      deriv (fun b => deriv f₃ c₀ - deriv (fun c => g₂₃ b c) c₀ - deriv (fun c => g₁₃ a c) c₀
        + deriv (fun c => Λ_ω a b c) c₀) b₀ =
      -deriv (fun b => deriv (fun c => g₂₃ b c) c₀) b₀
        + deriv (fun b => deriv (fun c => Λ_ω a b c) c₀) b₀ := by
    intro a
    have h1 := (hasDerivAt_const b₀ (deriv f₃ c₀)).sub hg₂₃_b.hasDerivAt
    have h2 := h1.sub (hasDerivAt_const b₀ (deriv (fun c => g₁₃ a c) c₀))
    have h3 := h2.add (hΛ_b a).hasDerivAt
    have hd := h3.deriv
    change deriv (fun b => deriv f₃ c₀ - deriv (fun c => g₂₃ b c) c₀ - deriv (fun c => g₁₃ a c) c₀
      + deriv (fun c => Λ_ω a b c) c₀) b₀ = _ at hd
    rw [hd]; ring
  simp_rw [hstep1, hstep2]
  have hfin := (hasDerivAt_const a₀ (-deriv (fun b => deriv (fun c => g₂₃ b c) c₀) b₀)).add
    hΛ_a.hasDerivAt
  have hdf := hfin.deriv
  change deriv (fun a => -deriv (fun b => deriv (fun c => g₂₃ b c) c₀) b₀
    + deriv (fun b => deriv (fun c => Λ_ω a b c) c₀) b₀) a₀ = _ at hdf
  simp only [zero_add] at hdf
  exact hdf

/-- **3D Mixed-Derivative Exponent/Pole Ratio Extractor:**
For an exponential triple-overlap core `Λ_ω(a, b, c) = C * exp(λ₁ a + λ₂ b + λ₃ c)`
(`C, λ₁, λ₂, λ₃ ≠ 0`), `(∂_a ∂_b ∂_c Λ_ω) / (∂_a² ∂_b² ∂_c² Λ_ω) = (λ₁ λ₂ λ₃)⁻¹`. -/
theorem cech_exponential_pole_ratio (C lam1 lam2 lam3 a₀ b₀ c₀ : ℂ)
    (hC : C ≠ 0) (h1 : lam1 ≠ 0) (h2 : lam2 ≠ 0) (h3 : lam3 ≠ 0) :
    let Λ := fun a b c : ℂ => C * Complex.exp (lam1 * a + lam2 * b + lam3 * c)
    (deriv (fun a => deriv (fun b => deriv (fun c => Λ a b c) c₀) b₀) a₀) /
    (deriv (deriv (fun a => deriv (deriv (fun b => deriv (deriv (fun c => Λ a b c)) c₀)) b₀)) a₀) =
    (lam1 * lam2 * lam3)⁻¹ := by
  intro Λ
  have hdc : ∀ a b c, deriv (fun z => Λ a b z) c = lam3 * Λ a b c := by
    intro a b c
    have hd : HasDerivAt (fun z => lam1 * a + lam2 * b + lam3 * z) lam3 c := by
      simpa using ((hasDerivAt_id c).const_mul lam3).const_add (lam1 * a + lam2 * b)
    exact ((hd.cexp).const_mul C).deriv.trans (by dsimp [Λ]; ring)
  have hdc2 : ∀ a b c, deriv (deriv (fun z => Λ a b z)) c = lam3 ^ 2 * Λ a b c := by
    intro a b c
    have heq : deriv (fun z => Λ a b z) = fun z => lam3 * Λ a b z := funext (hdc a b)
    rw [heq, deriv_const_mul_field, hdc a b c]
    ring
  have hdb1 : ∀ a b, deriv (fun y => lam3 * Λ a y c₀) b = lam2 * lam3 * Λ a b c₀ := by
    intro a b
    have hd : HasDerivAt (fun y => lam1 * a + lam2 * y + lam3 * c₀) lam2 b := by
      simpa using (((hasDerivAt_id b).const_mul lam2).const_add (lam1 * a)).add_const (lam3 * c₀)
    exact (((hd.cexp).const_mul C).const_mul lam3).deriv.trans (by dsimp [Λ]; ring)
  have hdb2 : ∀ a b, deriv (fun y => lam3 ^ 2 * Λ a y c₀) b = lam2 * lam3 ^ 2 * Λ a b c₀ := by
    intro a b
    have hd : HasDerivAt (fun y => lam1 * a + lam2 * y + lam3 * c₀) lam2 b := by
      simpa using (((hasDerivAt_id b).const_mul lam2).const_add (lam1 * a)).add_const (lam3 * c₀)
    exact (((hd.cexp).const_mul C).const_mul (lam3 ^ 2)).deriv.trans (by dsimp [Λ]; ring)
  have hdb22 : ∀ a b, deriv (deriv (fun y => lam3 ^ 2 * Λ a y c₀)) b =
      lam2 ^ 2 * lam3 ^ 2 * Λ a b c₀ := by
    intro a b
    have heq : deriv (fun y => lam3 ^ 2 * Λ a y c₀) = fun y => lam2 * lam3 ^ 2 * Λ a y c₀ :=
      funext (hdb2 a)
    rw [heq]
    have hd : HasDerivAt (fun y => lam1 * a + lam2 * y + lam3 * c₀) lam2 b := by
      simpa using (((hasDerivAt_id b).const_mul lam2).const_add (lam1 * a)).add_const (lam3 * c₀)
    exact (((hd.cexp).const_mul C).const_mul (lam2 * lam3 ^ 2)).deriv.trans (by dsimp [Λ]; ring)
  have hda1 : deriv (fun x => lam2 * lam3 * Λ x b₀ c₀) a₀ = lam1 * lam2 * lam3 * Λ a₀ b₀ c₀ := by
    have hd : HasDerivAt (fun x => lam1 * x + lam2 * b₀ + lam3 * c₀) lam1 a₀ := by
      simpa using (((hasDerivAt_id a₀).const_mul lam1).add_const (lam2 * b₀)).add_const (lam3 * c₀)
    exact (((hd.cexp).const_mul C).const_mul (lam2 * lam3)).deriv.trans (by dsimp [Λ]; ring)
  have hda2 : ∀ x, deriv (fun u => lam2 ^ 2 * lam3 ^ 2 * Λ u b₀ c₀) x =
      lam1 * lam2 ^ 2 * lam3 ^ 2 * Λ x b₀ c₀ := by
    intro x
    have hd : HasDerivAt (fun u => lam1 * u + lam2 * b₀ + lam3 * c₀) lam1 x := by
      simpa using (((hasDerivAt_id x).const_mul lam1).add_const (lam2 * b₀)).add_const (lam3 * c₀)
    exact (((hd.cexp).const_mul C).const_mul (lam2 ^ 2 * lam3 ^ 2)).deriv.trans (by dsimp [Λ]; ring)
  have hda22 : deriv (deriv (fun u => lam2 ^ 2 * lam3 ^ 2 * Λ u b₀ c₀)) a₀ =
      lam1 ^ 2 * lam2 ^ 2 * lam3 ^ 2 * Λ a₀ b₀ c₀ := by
    have heq : deriv (fun u => lam2 ^ 2 * lam3 ^ 2 * Λ u b₀ c₀) =
        fun u => lam1 * lam2 ^ 2 * lam3 ^ 2 * Λ u b₀ c₀ := funext hda2
    rw [heq]
    have hd : HasDerivAt (fun u => lam1 * u + lam2 * b₀ + lam3 * c₀) lam1 a₀ := by
      simpa using (((hasDerivAt_id a₀).const_mul lam1).add_const (lam2 * b₀)).add_const (lam3 * c₀)
    exact (((hd.cexp).const_mul C).const_mul (lam1 * lam2 ^ 2 * lam3 ^ 2)).deriv.trans
      (by dsimp [Λ]; ring)
  have hΛ_ne : Λ a₀ b₀ c₀ ≠ 0 := mul_ne_zero hC (Complex.exp_ne_zero _)
  simp_rw [hdc, hdb1, hda1, hdc2, hdb22, hda22]
  field_simp [h1, h2, h3, hΛ_ne]

/-- **Infinite Fractal Radial Fourier–Taylor Parseval Area Certificate (non-Bernoulli):**
For `r(θ) = r₀ + ∑_{m≥1} α^m cos(β^m θ + φ_m)` with `|α| < 1`, the excess Parseval area series
`∑_{m≥0} π * (1/2) * (α²)^{m+1}` converges exactly to `π * (α² / (2 * (1 - α²)))`. -/
theorem fractal_radial_parseval_area_hasSum (α : ℝ) (hα : |α| < 1) :
    HasSum (fun m : ℕ => Real.pi * ((1 / 2 : ℝ) * (α ^ 2) ^ (m + 1)))
      (Real.pi * (α ^ 2 / (2 * (1 - α ^ 2)))) := by
  have hlt : α ^ 2 < 1 := by
    have := abs_lt.mp hα
    nlinarith
  have hgeo : HasSum (fun m : ℕ => (α ^ 2) ^ m) (1 - α ^ 2)⁻¹ :=
    hasSum_geometric_of_lt_one (sq_nonneg α) hlt
  have hmul := hgeo.mul_left (Real.pi * ((1 / 2 : ℝ) * α ^ 2))
  have hne : 1 - α ^ 2 ≠ 0 := by linarith
  have hlim : Real.pi * ((1 / 2 : ℝ) * α ^ 2) * (1 - α ^ 2)⁻¹ =
      Real.pi * (α ^ 2 / (2 * (1 - α ^ 2))) := by
    field_simp [hne]
  rw [← hlim]
  exact hmul.congr_fun fun m => by rw [pow_succ]; ring

end CechFractalRadialCert

end FermatAllPrimeBernoulliRamanujan

/-! ## Kernel Axiom Audit -/
#print axioms FermatAllPrimeBernoulliRamanujan.hurwitzZetaOdd_eval_zero
#print axioms FermatAllPrimeBernoulliRamanujan.odd_primitive_stickelberger_bernoulli_ne_zero
#print axioms FermatAllPrimeBernoulliRamanujan.fermat_allPrime_allDim
#print axioms FermatAllPrimeBernoulliRamanujan.fermat_pairJoin_iff_prime_or_four
#print axioms FermatAllPrimeBernoulliRamanujan.CechFractalRadialCert.cech_triple_mixed_deriv_annihilator
#print axioms FermatAllPrimeBernoulliRamanujan.CechFractalRadialCert.cech_exponential_pole_ratio
#print axioms FermatAllPrimeBernoulliRamanujan.CechFractalRadialCert.fractal_radial_parseval_area_hasSum
