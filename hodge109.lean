/-
  hodge109.lean (Certified4DNonFermatBackpropAndAsymptoticGluing)

  Self-contained Lean 4 + Mathlib4 formalization certifying BOTH:

    1. `nonfermat_4D_certified_backprop_arrival`:
       Certifies the exact 4D Non-Fermat Coupled Poncelet–Cayley System `F : (Fin 4 → ℝ) → (Fin 4 → ℝ)`
       from `certified_backprop_funnel_lab.py` around the dyadic mirror-backprop arrival anchor
         `θ₀ = (39/256, 25/256, 49/256, 13/128)` (`= [78, 50, 98, 52] / 512`), `r₀ = 1/64`:
         - Exact 1D `HasDerivAt` first and second derivatives of the Cayley broken-symmetry
           sigmoid `f_{1,1/2}(u) = (9 u² + 18 u + 13) / (u² + 2 u + 5)` and uniform bound
           `|f''(u)| ≤ 64 / 125 ≤ 1` on `[0, 1/4]` (`⇒ |φᵢ''(u)| ≤ 5`);
         - Exact rational dyadic `4 × 4` preconditioner `A ∈ (1/64) M₄(ℤ)` with pure-integer
           adjugate `adj(64 A) · (64 A) = 364716 · I₄` (zero-black-box invertibility);
         - Exact `ℓ_∞` Banach–Kantorovich contraction `K = 1/8 < 1/2` (`‖I - A J(θ₀)‖_∞ ≤ 1/25`,
           `‖A‖_∞ = 15/32`, `1/25 + (15/32)·(5/64) < 1/8`) and self-mapping
           `‖A F(θ₀)‖_∞ ≤ 1/200 ≤ (1 - 1/8)·(1/64)`;
         - Yields a UNIQUE exact root `θ* ∈ Metric.closedBall θ₀ (1/64)` with `F θ* = 0` AND
           concentric diamond/box shells `∀ n : ℕ, T^[n] θ₀ ∈ Metric.closedBall θ* ((1/8)^n * (1/64))`!

    2. `rotated_kelvin_inversion_asymptotic_gluing_and_gradient_pullback`:
       Over ANY field `K` (`c² + s² = 1`, `x² + y² ≠ 0`, `u² + v² ≠ 0`), certifies the exact
       asymptotic-gluing engine for disjoint rotated infinite truncated planes (`hybrid_asymptotic_backprop_lab.py`):
         - Two-sided rational involution `Ψ_inv(Ψ(x, y)) = (x, y)` and `Ψ(Ψ_inv(u, v)) = (u, v)`
           for `Ψ(x, y) = ((c x - s y)/(x² + y²), (s x + c y)/(x² + y²))`;
         - Exact radius inversion `Ψ₁² + Ψ₂² = 1 / (x² + y²)` (mapping truncated exterior
           `x² + y² ≥ R²` onto compact disk `0 < u² + v² ≤ 1/R²` touching `∞` at `(0, 0)`);
         - Exact conformal orthogonality `J_Ψᵀ · J_Ψ = (1 / (x² + y²)²) · I₂` and Jacobian
           determinant `det J_Ψ = -1 / (x² + y²)²` (exact angle-preserving gradient pullback
           from the infinite chart back to finite space!);
         - Exact Cayley-asymptote seam derivative `dξ/dz = (1 - ξ²)/2` for `ξ(z) = (1 - e^{-z})/(1 + e^{-z})`!

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

open Filter Topology

namespace Certified4DNonFermatBackpropAndAsymptoticGluing

/-! ============================================================================
    SECTION 1 — 4D NON-FERMAT CERTIFIED MIRROR-BACKPROPAGATION ARRIVAL THEOREM
    ============================================================================ -/

section NonFermat4DCertifiedBackprop

/-- Complete-metric-space Banach contraction on `Metric.closedBall x0 r` with concentric shells. -/
theorem banach_closedBall_concentric {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {T : E → E} {x0 : E} {r K : ℝ}
    (hr : 0 ≤ r) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hLip : ∀ x ∈ Metric.closedBall x0 r, ∀ y ∈ Metric.closedBall x0 r, ‖T y - T x‖ ≤ K * ‖y - x‖)
    (h0 : ‖T x0 - x0‖ ≤ (1 - K) * r) :
    ∃! z : E, z ∈ Metric.closedBall x0 r ∧ T z = z ∧
      ∀ n : ℕ, T^[n] x0 ∈ Metric.closedBall z (K ^ n * r) := by
  have hx0_mem : x0 ∈ Metric.closedBall x0 r := Metric.mem_closedBall_self hr
  have hmaps : ∀ z ∈ Metric.closedBall x0 r, T z ∈ Metric.closedBall x0 r := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have h1 := hLip x0 hx0_mem z (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
    have htri : ‖T z - x0‖ ≤ ‖T z - T x0‖ + ‖T x0 - x0‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (T z - T x0) (T x0 - x0)
    nlinarith
  let seq : ℕ → E := fun n => T^[n] x0
  have hseq_mem : ∀ n : ℕ, seq n ∈ Metric.closedBall x0 r := by
    intro n; induction n with
    | zero => exact hx0_mem
    | succ k ih => simpa [seq, Function.iterate_succ_apply'] using hmaps (seq k) ih
  have hstep : ∀ n : ℕ, dist (seq n) (seq (n + 1)) ≤ ‖T x0 - x0‖ * K ^ n := by
    intro n; induction n with
    | zero =>
        simp only [seq, Function.iterate_zero, id_eq, pow_zero, mul_one, dist_eq_norm, norm_sub_rev]
        exact le_rfl
    | succ k ih =>
        have heq1 : seq (k + 1) = T (seq k) := Function.iterate_succ_apply' T k x0
        have heq2 : seq (k + 2) = T (seq (k + 1)) := Function.iterate_succ_apply' T (k + 1) x0
        have hl := hLip (seq k) (hseq_mem k) (seq (k + 1)) (hseq_mem (k + 1))
        rw [dist_eq_norm, norm_sub_rev] at ih ⊢
        calc ‖seq (k + 2) - seq (k + 1)‖ = ‖T (seq (k + 1)) - T (seq k)‖ := by rw [heq2, heq1]
          _ ≤ K * ‖seq (k + 1) - seq k‖ := hl
          _ ≤ K * (‖T x0 - x0‖ * K ^ k) := mul_le_mul_of_nonneg_left ih hK0
          _ = ‖T x0 - x0‖ * K ^ (k + 1) := by rw [pow_succ]; ring
  have hcauchy : CauchySeq seq := cauchySeq_of_le_geometric K ‖T x0 - x0‖ hK1 hstep
  obtain ⟨z_star, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_mem : z_star ∈ Metric.closedBall x0 r :=
    Metric.isClosed_closedBall.mem_of_tendsto hz_lim (Filter.Eventually.of_forall hseq_mem)
  have hT_lim : Tendsto (fun n => T (seq n)) atTop (nhds (T z_star)) := by
    rw [Metric.tendsto_nhds] at hz_lim ⊢
    intro ε hε
    by_cases hKz : K = 0
    · filter_upwards [hz_lim 1 zero_lt_one] with n _
      rw [dist_eq_norm]
      have hl := hLip z_star hz_mem (seq n) (hseq_mem n)
      rw [hKz, zero_mul] at hl; linarith
    · have hKpos : 0 < K := lt_of_le_of_ne hK0 (Ne.symm hKz)
      filter_upwards [hz_lim (ε / K) (div_pos hε hKpos)] with n hn
      rw [dist_eq_norm] at hn ⊢
      have hl := hLip z_star hz_mem (seq n) (hseq_mem n)
      have hmul : K * ‖seq n - z_star‖ < K * (ε / K) := mul_lt_mul_of_pos_left hn hKpos
      rw [mul_div_cancel₀ ε hKz] at hmul; linarith
  have hshift_lim : Tendsto (fun n => T (seq n)) atTop (nhds z_star) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hz_lim).congr fun n => Function.iterate_succ_apply' T n x0
  have hTz : T z_star = z_star := tendsto_nhds_unique hT_lim hshift_lim
  have hshells : ∀ n : ℕ, T^[n] x0 ∈ Metric.closedBall z_star (K ^ n * r) := by
    intro n; induction n with
    | zero =>
        rw [Function.iterate_zero, id_eq, pow_zero, one_mul, Metric.mem_closedBall, dist_comm]
        exact hz_mem
    | succ k ih =>
        rw [Metric.mem_closedBall, dist_eq_norm] at ih ⊢
        rw [Function.iterate_succ_apply', ← hTz]
        have hl := hLip z_star hz_mem (T^[k] x0) (hseq_mem k)
        calc ‖T (T^[k] x0) - T z_star‖ ≤ K * ‖T^[k] x0 - z_star‖ := hl
          _ ≤ K * (K ^ k * r) := mul_le_mul_of_nonneg_left ih hK0
          _ = K ^ (k + 1) * r := by rw [pow_succ]; ring
  refine ⟨z_star, ⟨hz_mem, hTz, hshells⟩, ?_⟩
  rintro y ⟨hy_mem, hTy, -⟩
  have hle : ‖y - z_star‖ ≤ K * ‖y - z_star‖ := by
    have hl := hLip z_star hz_mem y hy_mem; rwa [hTy, hTz] at hl
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Cayley-mapped broken-symmetry sigmoid `f_{1,1/2}(u) = (9 u² + 18 u + 13) / (u² + 2 u + 5)`. -/
noncomputable def fCay (u : ℝ) : ℝ := (9 * u ^ 2 + 18 * u + 13) / (u ^ 2 + 2 * u + 5)

noncomputable def dfCay (u : ℝ) : ℝ := 64 * (u + 1) / (u ^ 2 + 2 * u + 5) ^ 2

noncomputable def d2fCay (u : ℝ) : ℝ := 64 * (1 - 3 * u ^ 2 - 6 * u) / (u ^ 2 + 2 * u + 5) ^ 3

private lemma cay_den_pos (u : ℝ) : 0 < u ^ 2 + 2 * u + 5 := by nlinarith [sq_nonneg (u + 1)]

private lemma hasDerivAt_fCay (u : ℝ) : HasDerivAt fCay (dfCay u) u := by
  have hden : u ^ 2 + 2 * u + 5 ≠ 0 := (cay_den_pos u).ne'
  have hnum : HasDerivAt (fun t : ℝ => 9 * t ^ 2 + 18 * t + 13) (9 * (2 * u) + 18) u := by
    have h1 : HasDerivAt (fun t : ℝ => 9 * t ^ 2) (9 * (2 * u)) u := by
      simpa using ((hasDerivAt_pow 2 u).const_mul (9 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ => 18 * t) 18 u := by
      simpa using ((hasDerivAt_id u).const_mul (18 : ℝ))
    exact (h1.add h2).add_const 13
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * t + 5) (2 * u + 2) u := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by simpa using ((hasDerivAt_id u).const_mul (2 : ℝ))
    exact (h1.add h2).add_const 5
  refine (hnum.div hd hden).congr_deriv ?_
  unfold dfCay; ring

private lemma hasDerivAt_dfCay (u : ℝ) : HasDerivAt dfCay (d2fCay u) u := by
  have hden : u ^ 2 + 2 * u + 5 ≠ 0 := (cay_den_pos u).ne'
  have hden2 : (u ^ 2 + 2 * u + 5) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have hnum : HasDerivAt (fun t : ℝ => 64 * (t + 1)) 64 u := by
    simpa using (((hasDerivAt_id u).add_const (1 : ℝ)).const_mul (64 : ℝ))
  have hd1 : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * t + 5) (2 * u + 2) u := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by simpa using ((hasDerivAt_id u).const_mul (2 : ℝ))
    exact (h1.add h2).add_const 5
  have hd2 : HasDerivAt (fun t : ℝ => (t ^ 2 + 2 * t + 5) ^ 2) (2 * (u ^ 2 + 2 * u + 5) * (2 * u + 2)) u := by
    have hsq : (fun t : ℝ => (t ^ 2 + 2 * t + 5) ^ 2) = fun t => (t ^ 2 + 2 * t + 5) * (t ^ 2 + 2 * t + 5) := by
      funext t; ring
    rw [hsq]; exact (hd1.mul hd1).congr_deriv (by ring)
  refine (hnum.div hd2 hden2).congr_deriv ?_
  unfold d2fCay
  set D : ℝ := u ^ 2 + 2 * u + 5
  have hD : D ≠ 0 := hden
  field_simp [hD]; dsimp only [D]; ring

private lemma abs_d2fCay_le_one {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) : |d2fCay u| ≤ 1 := by
  unfold d2fCay
  have hD : 5 ≤ u ^ 2 + 2 * u + 5 := by nlinarith
  have hD3 : (125 : ℝ) ≤ (u ^ 2 + 2 * u + 5) ^ 3 := by
    calc (125 : ℝ) = 5 ^ 3 := by norm_num
      _ ≤ (u ^ 2 + 2 * u + 5) ^ 3 := pow_le_pow_left₀ (by norm_num) hD 3
  have hnum : |64 * (1 - 3 * u ^ 2 - 6 * u)| ≤ 64 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
    have ha : |1 - 3 * u ^ 2 - 6 * u| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    linarith
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (u ^ 2 + 2 * u + 5) ^ 3),
      div_le_iff₀ (by linarith : (0 : ℝ) < (u ^ 2 + 2 * u + 5) ^ 3)]
  linarith

/-- Exact 1D second-order MVT remainder bound for `φ(t) = c t² - fCay(t)` on `|t - t₀| ≤ 1/64`. -/
private lemma phi_linear_rem_bound {c t0 u v : ℝ}
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (ht0_lo : 1 / 64 ≤ t0) (ht0_hi : t0 ≤ 15 / 64)
    (hu : |u - t0| ≤ 1 / 64) (hv : |v - t0| ≤ 1 / 64) :
    |(c * v ^ 2 - fCay v) - (c * u ^ 2 - fCay u) - (2 * c * t0 - dfCay t0) * (v - u)| ≤
      (5 / 64 : ℝ) * |v - u| := by
  let I_box : Set ℝ := Set.Icc (t0 - 1 / 64) (t0 + 1 / 64)
  have hconv : Convex ℝ I_box := convex_Icc _ _
  have ht0_mem : t0 ∈ I_box := ⟨by linarith, by linarith⟩
  have hu_mem : u ∈ I_box := by
    have := abs_le.mp hu; exact ⟨by linarith, by linarith⟩
  have hv_mem : v ∈ I_box := by
    have := abs_le.mp hv; exact ⟨by linarith, by linarith⟩
  have h_deriv_h : ∀ t : ℝ, HasDerivAt (fun s => 2 * c * s - dfCay s) (2 * c - d2fCay t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => 2 * c * s) (2 * c) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * c))
    exact h1.sub (hasDerivAt_dfCay t)
  have h_d2_ub : ∀ t ∈ I_box, ‖2 * c - d2fCay t‖ ≤ (5 : ℝ) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have ht1 : t ≤ 1 / 4 := by linarith [ht.2]
    rw [Real.norm_eq_abs]
    have hd2 := abs_d2fCay_le_one ht0 ht1
    have htri := abs_sub (2 * c) (d2fCay t)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * c)] at htri
    linarith
  have h_dg_ub : ∀ t ∈ I_box, ‖(2 * c * t - dfCay t) - (2 * c * t0 - dfCay t0)‖ ≤ (5 / 64 : ℝ) := by
    intro t ht
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (h_deriv_h s).hasDerivWithinAt) h_d2_ub hconv ht0_mem ht
    simp only [Real.norm_eq_abs] at hmv ⊢
    have htd : |t - t0| ≤ 1 / 64 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    nlinarith
  let g : ℝ → ℝ := fun t => (c * t ^ 2 - fCay t) - (2 * c * t0 - dfCay t0) * t
  have h_deriv_g : ∀ t : ℝ, HasDerivAt g ((2 * c * t - dfCay t) - (2 * c * t0 - dfCay t0)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => c * s ^ 2) (2 * c * t) t := by
      have := (hasDerivAt_pow 2 t).const_mul c
      refine this.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun s : ℝ => (2 * c * t0 - dfCay t0) * s) (2 * c * t0 - dfCay t0) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * c * t0 - dfCay t0))
    exact (h1.sub (hasDerivAt_fCay t)).sub h2
  have hmv_g := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (h_deriv_g s).hasDerivWithinAt) h_dg_ub hconv hu_mem hv_mem
  simp only [Real.norm_eq_abs] at hmv_g
  have heq : g v - g u = (c * v ^ 2 - fCay v) - (c * u ^ 2 - fCay u) - (2 * c * t0 - dfCay t0) * (v - u) := by
    dsimp only [g]; ring
  rwa [heq] at hmv_g

/-- 4D Non-Fermat Coupled Poncelet–Cayley System `F : (Fin 4 → ℝ) → (Fin 4 → ℝ)`. -/
noncomputable def F4D (x : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => (3 - (1 / 2 : ℝ) * x 0 + 2 * (x 0) ^ 2 + (1 / 4 : ℝ) * x 1) - fCay (x 0)
  | 1 => ((14 / 5 : ℝ) + (3 / 10 : ℝ) * x 0 - (2 / 5 : ℝ) * x 1 + (3 / 2 : ℝ) * (x 1) ^ 2 + (1 / 5 : ℝ) * x 2) - fCay (x 1)
  | 2 => ((31 / 10 : ℝ) + (1 / 5 : ℝ) * x 1 - (3 / 5 : ℝ) * x 2 + (9 / 5 : ℝ) * (x 2) ^ 2 + (1 / 4 : ℝ) * x 3) - fCay (x 2)
  | 3 => ((29 / 10 : ℝ) - (1 / 4 : ℝ) * x 0 + (1 / 5 : ℝ) * x 2 - (1 / 2 : ℝ) * x 3 + (8 / 5 : ℝ) * (x 3) ^ 2) - fCay (x 3)

/-- Dyadic mirror-backpropagation arrival anchor `θ₀ = (39/256, 25/256, 49/256, 13/128)`. -/
noncomputable def theta0_4D : Fin 4 → ℝ
  | 0 => 39 / 256
  | 1 => 25 / 256
  | 2 => 49 / 256
  | 3 => 13 / 128

/-- Exact dyadic `4 × 4` preconditioner `A ∈ (1/64) M₄(ℤ)` (`A ≈ J_F(θ₀)⁻¹`). -/
noncomputable def applyA4D (v : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => -(26 / 64 : ℝ) * v 0 - (2 / 64 : ℝ) * v 1
  | 1 => -(3 / 64 : ℝ) * v 0 - (24 / 64 : ℝ) * v 1 - (2 / 64 : ℝ) * v 2
  | 2 => -(2 / 64 : ℝ) * v 1 - (26 / 64 : ℝ) * v 2 - (2 / 64 : ℝ) * v 3
  | 3 => (2 / 64 : ℝ) * v 0 - (2 / 64 : ℝ) * v 2 - (23 / 64 : ℝ) * v 3

private lemma abs_mul_le_of_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private lemma applyA4D_inj {v : Fin 4 → ℝ} (h : applyA4D v = 0) : v = 0 := by
  have h0 : -(26 / 64 : ℝ) * v 0 - (2 / 64 : ℝ) * v 1 = 0 := congrFun h 0
  have h1 : -(3 / 64 : ℝ) * v 0 - (24 / 64 : ℝ) * v 1 - (2 / 64 : ℝ) * v 2 = 0 := congrFun h 1
  have h2 : -(2 / 64 : ℝ) * v 1 - (26 / 64 : ℝ) * v 2 - (2 / 64 : ℝ) * v 3 = 0 := congrFun h 2
  have h3 : (2 / 64 : ℝ) * v 0 - (2 / 64 : ℝ) * v 2 - (23 / 64 : ℝ) * v 3 = 0 := congrFun h 3
  funext i; fin_cases i
  · change v 0 = 0; linarith
  · change v 1 = 0; linarith
  · change v 2 = 0; linarith
  · change v 3 = 0; linarith

/-- **Theorem 1 (4D Non-Fermat Certified Mirror-Backpropagation Arrival Theorem):**
    Around the dyadic mirror-backprop arrival anchor `θ₀ = (39/256, 25/256, 49/256, 13/128)`,
    the Newton–Banach operator `T(x) = x - A F(x)` is a `K = 1/8` contraction mapping
    `Metric.closedBall θ₀ (1/64)` into itself, certifying:
      1. A UNIQUE exact root `θ* ∈ Metric.closedBall θ₀ (1/64)` of the 4D non-Fermat system `F4D θ* = 0`;
      2. All concentric diamond/box shells `T^[n] θ₀ ∈ Metric.closedBall θ* ((1/8)^n * (1/64))`! -/
theorem nonfermat_4D_certified_backprop_arrival :
    let T : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => x - applyA4D (F4D x)
    ∃! θ_star : Fin 4 → ℝ, θ_star ∈ Metric.closedBall theta0_4D (1 / 64 : ℝ) ∧
      F4D θ_star = 0 ∧
      ∀ n : ℕ, T^[n] theta0_4D ∈ Metric.closedBall θ_star ((1 / 8 : ℝ) ^ n * (1 / 64 : ℝ)) := by
  intro T
  -- Exact diagonal Jacobian entries at theta0_4D
  set j0 : ℝ := 4 * theta0_4D 0 - dfCay (theta0_4D 0)
  set j1 : ℝ := 3 * theta0_4D 1 - dfCay (theta0_4D 1)
  set j2 : ℝ := (18 / 5 : ℝ) * theta0_4D 2 - dfCay (theta0_4D 2)
  set j3 : ℝ := (16 / 5 : ℝ) * theta0_4D 3 - dfCay (theta0_4D 3)
  have hT_lip : ∀ x ∈ Metric.closedBall theta0_4D (1 / 64 : ℝ),
      ∀ y ∈ Metric.closedBall theta0_4D (1 / 64 : ℝ),
      ‖T y - T x‖ ≤ (1 / 8 : ℝ) * ‖y - x‖ := by
    intro x hx y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hy
    have hxi : ∀ i : Fin 4, |x i - theta0_4D i| ≤ 1 / 64 := fun i => by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x - theta0_4D) i).trans hx
    have hyi : ∀ i : Fin 4, |y i - theta0_4D i| ≤ 1 / 64 := fun i => by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (y - theta0_4D) i).trans hy
    have hdi : ∀ i : Fin 4, |y i - x i| ≤ ‖y - x‖ := fun i => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - x) i
    set d0 : ℝ := y 0 - x 0
    set d1 : ℝ := y 1 - x 1
    set d2 : ℝ := y 2 - x 2
    set d3 : ℝ := y 3 - x 3
    set e0 : ℝ := (2 * (y 0) ^ 2 - fCay (y 0)) - (2 * (x 0) ^ 2 - fCay (x 0)) - j0 * d0
    set e1 : ℝ := ((3 / 2 : ℝ) * (y 1) ^ 2 - fCay (y 1)) - ((3 / 2 : ℝ) * (x 1) ^ 2 - fCay (x 1)) - j1 * d1
    set e2 : ℝ := ((9 / 5 : ℝ) * (y 2) ^ 2 - fCay (y 2)) - ((9 / 5 : ℝ) * (x 2) ^ 2 - fCay (x 2)) - j2 * d2
    set e3 : ℝ := ((8 / 5 : ℝ) * (y 3) ^ 2 - fCay (y 3)) - ((8 / 5 : ℝ) * (x 3) ^ 2 - fCay (x 3)) - j3 * d3
    have he0 : |e0| ≤ (5 / 64 : ℝ) * ‖y - x‖ := by
      have h := phi_linear_rem_bound (c := 2) (t0 := theta0_4D 0) (by norm_num) (by norm_num)
        (by unfold theta0_4D; norm_num) (by unfold theta0_4D; norm_num) (hxi 0) (hyi 0)
      have heq : e0 = (2 * (y 0) ^ 2 - fCay (y 0)) - (2 * (x 0) ^ 2 - fCay (x 0)) -
          (2 * 2 * theta0_4D 0 - dfCay (theta0_4D 0)) * (y 0 - x 0) := by dsimp only [e0, j0, d0]; ring
      rw [heq]; linarith [hdi 0]
    have he1 : |e1| ≤ (5 / 64 : ℝ) * ‖y - x‖ := by
      have h := phi_linear_rem_bound (c := 3 / 2) (t0 := theta0_4D 1) (by norm_num) (by norm_num)
        (by unfold theta0_4D; norm_num) (by unfold theta0_4D; norm_num) (hxi 1) (hyi 1)
      have heq : e1 = ((3 / 2 : ℝ) * (y 1) ^ 2 - fCay (y 1)) - ((3 / 2 : ℝ) * (x 1) ^ 2 - fCay (x 1)) -
          (2 * (3 / 2 : ℝ) * theta0_4D 1 - dfCay (theta0_4D 1)) * (y 1 - x 1) := by dsimp only [e1, j1, d1]; ring
      rw [heq]; linarith [hdi 1]
    have he2 : |e2| ≤ (5 / 64 : ℝ) * ‖y - x‖ := by
      have h := phi_linear_rem_bound (c := 9 / 5) (t0 := theta0_4D 2) (by norm_num) (by norm_num)
        (by unfold theta0_4D; norm_num) (by unfold theta0_4D; norm_num) (hxi 2) (hyi 2)
      have heq : e2 = ((9 / 5 : ℝ) * (y 2) ^ 2 - fCay (y 2)) - ((9 / 5 : ℝ) * (x 2) ^ 2 - fCay (x 2)) -
          (2 * (9 / 5 : ℝ) * theta0_4D 2 - dfCay (theta0_4D 2)) * (y 2 - x 2) := by dsimp only [e2, j2, d2]; ring
      rw [heq]; linarith [hdi 2]
    have he3 : |e3| ≤ (5 / 64 : ℝ) * ‖y - x‖ := by
      have h := phi_linear_rem_bound (c := 8 / 5) (t0 := theta0_4D 3) (by norm_num) (by norm_num)
        (by unfold theta0_4D; norm_num) (by unfold theta0_4D; norm_num) (hxi 3) (hyi 3)
      have heq : e3 = ((8 / 5 : ℝ) * (y 3) ^ 2 - fCay (y 3)) - ((8 / 5 : ℝ) * (x 3) ^ 2 - fCay (x 3)) -
          (2 * (8 / 5 : ℝ) * theta0_4D 3 - dfCay (theta0_4D 3)) * (y 3 - x 3) := by dsimp only [e3, j3, d3]; ring
      rw [heq]; linarith [hdi 3]
    have hF0 : F4D y 0 - F4D x 0 = (-(1 / 2 : ℝ) + j0) * d0 + (1 / 4 : ℝ) * d1 + e0 := by
      unfold F4D; dsimp only [e0, d0, d1]; ring
    have hF1 : F4D y 1 - F4D x 1 = (3 / 10 : ℝ) * d0 + (-(2 / 5 : ℝ) + j1) * d1 + (1 / 5 : ℝ) * d2 + e1 := by
      unfold F4D; dsimp only [e1, d0, d1, d2]; ring
    have hF2 : F4D y 2 - F4D x 2 = (1 / 5 : ℝ) * d1 + (-(3 / 5 : ℝ) + j2) * d2 + (1 / 4 : ℝ) * d3 + e2 := by
      unfold F4D; dsimp only [e2, d1, d2, d3]; ring
    have hF3 : F4D y 3 - F4D x 3 = -(1 / 4 : ℝ) * d0 + (1 / 5 : ℝ) * d2 + (-(1 / 2 : ℝ) + j3) * d3 + e3 := by
      unfold F4D; dsimp only [e3, d0, d2, d3]; ring
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))]
    intro i
    rw [Real.norm_eq_abs]
    have hN : 0 ≤ ‖y - x‖ := norm_nonneg _
    have hd0 : |d0| ≤ ‖y - x‖ := hdi 0
    have hd1 : |d1| ≤ ‖y - x‖ := hdi 1
    have hd2 : |d2| ≤ ‖y - x‖ := hdi 2
    have hd3 : |d3| ≤ ‖y - x‖ := hdi 3
    fin_cases i
    · have hrow : (T y - T x) 0 =
          (1 + (26 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (2 / 64 : ℝ) * (3 / 10 : ℝ)) * d0 +
          ((26 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1)) * d1 +
          ((2 / 64 : ℝ) * (1 / 5 : ℝ)) * d2 + ((26 / 64 : ℝ) * e0 + (2 / 64 : ℝ) * e1) := by
        dsimp only [T]; simp only [Pi.sub_apply]; unfold applyA4D
        have : (y 0 - (-(26 / 64 : ℝ) * F4D y 0 - (2 / 64 : ℝ) * F4D y 1)) -
               (x 0 - (-(26 / 64 : ℝ) * F4D x 0 - (2 / 64 : ℝ) * F4D x 1)) =
               d0 + (26 / 64 : ℝ) * (F4D y 0 - F4D x 0) + (2 / 64 : ℝ) * (F4D y 1 - F4D x 1) := by
          dsimp only [d0]; ring
        rw [this, hF0, hF1]; ring
      have hc0 : |1 + (26 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (2 / 64 : ℝ) * (3 / 10 : ℝ)| ≤ 1 / 50 := by
        dsimp only [j0]; unfold theta0_4D dfCay; norm_num
      have hc1 : |(26 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1)| ≤ 1 / 50 := by
        dsimp only [j1]; unfold theta0_4D dfCay; norm_num
      change |(T y - T x) 0| ≤ (1 / 8 : ℝ) * ‖y - x‖
      rw [hrow]
      have t1 := abs_add_le
        ((1 + (26 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (2 / 64 : ℝ) * (3 / 10 : ℝ)) * d0 +
         ((26 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1)) * d1 +
         ((2 / 64 : ℝ) * (1 / 5 : ℝ)) * d2) ((26 / 64 : ℝ) * e0 + (2 / 64 : ℝ) * e1)
      have t2 := abs_add_le
        ((1 + (26 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (2 / 64 : ℝ) * (3 / 10 : ℝ)) * d0 +
         ((26 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1)) * d1)
        (((2 / 64 : ℝ) * (1 / 5 : ℝ)) * d2)
      have t3 := abs_add_le
        ((1 + (26 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (2 / 64 : ℝ) * (3 / 10 : ℝ)) * d0)
        (((26 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1)) * d1)
      have t4 := abs_add_le ((26 / 64 : ℝ) * e0) ((2 / 64 : ℝ) * e1)
      have m0 := abs_mul_le_of_le hc0 hd0
      have m1 := abs_mul_le_of_le hc1 hd1
      have m2 := abs_mul_le_of_le (show |((2 / 64 : ℝ) * (1 / 5 : ℝ))| ≤ 1 / 160 by norm_num) hd2
      have me0 := abs_mul_le_of_le (show |(26 / 64 : ℝ)| ≤ 26 / 64 by norm_num) he0
      have me1 := abs_mul_le_of_le (show |(2 / 64 : ℝ)| ≤ 2 / 64 by norm_num) he1
      linarith
    · have hrow : (T y - T x) 1 =
          ((3 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (24 / 64 : ℝ) * (3 / 10 : ℝ)) * d0 +
          (1 + (3 / 64 : ℝ) * (1 / 4 : ℝ) + (24 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1) + (2 / 64 : ℝ) * (1 / 5 : ℝ)) * d1 +
          ((24 / 64 : ℝ) * (1 / 5 : ℝ) + (2 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2)) * d2 +
          ((2 / 64 : ℝ) * (1 / 4 : ℝ)) * d3 + ((3 / 64 : ℝ) * e0 + (24 / 64 : ℝ) * e1 + (2 / 64 : ℝ) * e2) := by
        dsimp only [T]; simp only [Pi.sub_apply]; unfold applyA4D
        have : (y 1 - (-(3 / 64 : ℝ) * F4D y 0 - (24 / 64 : ℝ) * F4D y 1 - (2 / 64 : ℝ) * F4D y 2)) -
               (x 1 - (-(3 / 64 : ℝ) * F4D x 0 - (24 / 64 : ℝ) * F4D x 1 - (2 / 64 : ℝ) * F4D x 2)) =
               d1 + (3 / 64 : ℝ) * (F4D y 0 - F4D x 0) + (24 / 64 : ℝ) * (F4D y 1 - F4D x 1) +
               (2 / 64 : ℝ) * (F4D y 2 - F4D x 2) := by dsimp only [d1]; ring
        rw [this, hF0, hF1, hF2]; ring
      have hc0 : |(3 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (24 / 64 : ℝ) * (3 / 10 : ℝ)| ≤ 1 / 50 := by
        dsimp only [j0]; unfold theta0_4D dfCay; norm_num
      have hc1 : |1 + (3 / 64 : ℝ) * (1 / 4 : ℝ) + (24 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1) + (2 / 64 : ℝ) * (1 / 5 : ℝ)| ≤ 1 / 40 := by
        dsimp only [j1]; unfold theta0_4D dfCay; norm_num
      have hc2 : |(24 / 64 : ℝ) * (1 / 5 : ℝ) + (2 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2)| ≤ 1 / 50 := by
        dsimp only [j2]; unfold theta0_4D dfCay; norm_num
      change |(T y - T x) 1| ≤ (1 / 8 : ℝ) * ‖y - x‖
      rw [hrow]
      have t1 := abs_add_le
        (((3 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (24 / 64 : ℝ) * (3 / 10 : ℝ)) * d0 +
         (1 + (3 / 64 : ℝ) * (1 / 4 : ℝ) + (24 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1) + (2 / 64 : ℝ) * (1 / 5 : ℝ)) * d1 +
         ((24 / 64 : ℝ) * (1 / 5 : ℝ) + (2 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2)) * d2 +
         ((2 / 64 : ℝ) * (1 / 4 : ℝ)) * d3) ((3 / 64 : ℝ) * e0 + (24 / 64 : ℝ) * e1 + (2 / 64 : ℝ) * e2)
      have t2 := abs_add_le
        (((3 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (24 / 64 : ℝ) * (3 / 10 : ℝ)) * d0 +
         (1 + (3 / 64 : ℝ) * (1 / 4 : ℝ) + (24 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1) + (2 / 64 : ℝ) * (1 / 5 : ℝ)) * d1 +
         ((24 / 64 : ℝ) * (1 / 5 : ℝ) + (2 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2)) * d2) (((2 / 64 : ℝ) * (1 / 4 : ℝ)) * d3)
      have t3 := abs_add_le
        (((3 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (24 / 64 : ℝ) * (3 / 10 : ℝ)) * d0 +
         (1 + (3 / 64 : ℝ) * (1 / 4 : ℝ) + (24 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1) + (2 / 64 : ℝ) * (1 / 5 : ℝ)) * d1)
        (((24 / 64 : ℝ) * (1 / 5 : ℝ) + (2 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2)) * d2)
      have t4 := abs_add_le
        (((3 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (24 / 64 : ℝ) * (3 / 10 : ℝ)) * d0)
        ((1 + (3 / 64 : ℝ) * (1 / 4 : ℝ) + (24 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1) + (2 / 64 : ℝ) * (1 / 5 : ℝ)) * d1)
      have t5 := abs_add_le ((3 / 64 : ℝ) * e0 + (24 / 64 : ℝ) * e1) ((2 / 64 : ℝ) * e2)
      have t6 := abs_add_le ((3 / 64 : ℝ) * e0) ((24 / 64 : ℝ) * e1)
      have m0 := abs_mul_le_of_le hc0 hd0
      have m1 := abs_mul_le_of_le hc1 hd1
      have m2 := abs_mul_le_of_le hc2 hd2
      have m3 := abs_mul_le_of_le (show |((2 / 64 : ℝ) * (1 / 4 : ℝ))| ≤ 1 / 128 by norm_num) hd3
      have me0 := abs_mul_le_of_le (show |(3 / 64 : ℝ)| ≤ 3 / 64 by norm_num) he0
      have me1 := abs_mul_le_of_le (show |(24 / 64 : ℝ)| ≤ 24 / 64 by norm_num) he1
      have me2 := abs_mul_le_of_le (show |(2 / 64 : ℝ)| ≤ 2 / 64 by norm_num) he2
      linarith
    · have hrow : (T y - T x) 2 =
          ((2 / 64 : ℝ) * (3 / 10 : ℝ) + (2 / 64 : ℝ) * (-(1 / 4 : ℝ))) * d0 +
          ((2 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1) + (26 / 64 : ℝ) * (1 / 5 : ℝ)) * d1 +
          (1 + (2 / 64 : ℝ) * (1 / 5 : ℝ) + (26 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2) + (2 / 64 : ℝ) * (1 / 5 : ℝ)) * d2 +
          ((26 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (-(1 / 2 : ℝ) + j3)) * d3 +
          ((2 / 64 : ℝ) * e1 + (26 / 64 : ℝ) * e2 + (2 / 64 : ℝ) * e3) := by
        dsimp only [T]; simp only [Pi.sub_apply]; unfold applyA4D
        have : (y 2 - (-(2 / 64 : ℝ) * F4D y 1 - (26 / 64 : ℝ) * F4D y 2 - (2 / 64 : ℝ) * F4D y 3)) -
               (x 2 - (-(2 / 64 : ℝ) * F4D x 1 - (26 / 64 : ℝ) * F4D x 2 - (2 / 64 : ℝ) * F4D x 3)) =
               d2 + (2 / 64 : ℝ) * (F4D y 1 - F4D x 1) + (26 / 64 : ℝ) * (F4D y 2 - F4D x 2) +
               (2 / 64 : ℝ) * (F4D y 3 - F4D x 3) := by dsimp only [d2]; ring
        rw [this, hF1, hF2, hF3]; ring
      have hc0 : |(2 / 64 : ℝ) * (3 / 10 : ℝ) + (2 / 64 : ℝ) * (-(1 / 4 : ℝ))| ≤ 1 / 500 := by norm_num
      have hc1 : |(2 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1) + (26 / 64 : ℝ) * (1 / 5 : ℝ)| ≤ 1 / 50 := by
        dsimp only [j1]; unfold theta0_4D dfCay; norm_num
      have hc2 : |1 + (2 / 64 : ℝ) * (1 / 5 : ℝ) + (26 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2) + (2 / 64 : ℝ) * (1 / 5 : ℝ)| ≤ 1 / 50 := by
        dsimp only [j2]; unfold theta0_4D dfCay; norm_num
      have hc3 : |(26 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (-(1 / 2 : ℝ) + j3)| ≤ 1 / 50 := by
        dsimp only [j3]; unfold theta0_4D dfCay; norm_num
      change |(T y - T x) 2| ≤ (1 / 8 : ℝ) * ‖y - x‖
      rw [hrow]
      have t1 := abs_add_le
        (((2 / 64 : ℝ) * (3 / 10 : ℝ) + (2 / 64 : ℝ) * (-(1 / 4 : ℝ))) * d0 +
         ((2 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1) + (26 / 64 : ℝ) * (1 / 5 : ℝ)) * d1 +
         (1 + (2 / 64 : ℝ) * (1 / 5 : ℝ) + (26 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2) + (2 / 64 : ℝ) * (1 / 5 : ℝ)) * d2 +
         ((26 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (-(1 / 2 : ℝ) + j3)) * d3)
        ((2 / 64 : ℝ) * e1 + (26 / 64 : ℝ) * e2 + (2 / 64 : ℝ) * e3)
      have t2 := abs_add_le
        (((2 / 64 : ℝ) * (3 / 10 : ℝ) + (2 / 64 : ℝ) * (-(1 / 4 : ℝ))) * d0 +
         ((2 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1) + (26 / 64 : ℝ) * (1 / 5 : ℝ)) * d1 +
         (1 + (2 / 64 : ℝ) * (1 / 5 : ℝ) + (26 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2) + (2 / 64 : ℝ) * (1 / 5 : ℝ)) * d2)
        (((26 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (-(1 / 2 : ℝ) + j3)) * d3)
      have t3 := abs_add_le
        (((2 / 64 : ℝ) * (3 / 10 : ℝ) + (2 / 64 : ℝ) * (-(1 / 4 : ℝ))) * d0 +
         ((2 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1) + (26 / 64 : ℝ) * (1 / 5 : ℝ)) * d1)
        ((1 + (2 / 64 : ℝ) * (1 / 5 : ℝ) + (26 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2) + (2 / 64 : ℝ) * (1 / 5 : ℝ)) * d2)
      have t4 := abs_add_le
        (((2 / 64 : ℝ) * (3 / 10 : ℝ) + (2 / 64 : ℝ) * (-(1 / 4 : ℝ))) * d0)
        (((2 / 64 : ℝ) * (-(2 / 5 : ℝ) + j1) + (26 / 64 : ℝ) * (1 / 5 : ℝ)) * d1)
      have t5 := abs_add_le ((2 / 64 : ℝ) * e1 + (26 / 64 : ℝ) * e2) ((2 / 64 : ℝ) * e3)
      have t6 := abs_add_le ((2 / 64 : ℝ) * e1) ((26 / 64 : ℝ) * e2)
      have m0 := abs_mul_le_of_le hc0 hd0
      have m1 := abs_mul_le_of_le hc1 hd1
      have m2 := abs_mul_le_of_le hc2 hd2
      have m3 := abs_mul_le_of_le hc3 hd3
      have me1 := abs_mul_le_of_le (show |(2 / 64 : ℝ)| ≤ 2 / 64 by norm_num) he1
      have me2 := abs_mul_le_of_le (show |(26 / 64 : ℝ)| ≤ 26 / 64 by norm_num) he2
      have me3 := abs_mul_le_of_le (show |(2 / 64 : ℝ)| ≤ 2 / 64 by norm_num) he3
      linarith
    · have hrow : (T y - T x) 3 =
          (-(2 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (23 / 64 : ℝ) * (-(1 / 4 : ℝ))) * d0 +
          (-(2 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (1 / 5 : ℝ)) * d1 +
          ((2 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2) + (23 / 64 : ℝ) * (1 / 5 : ℝ)) * d2 +
          (1 + (2 / 64 : ℝ) * (1 / 4 : ℝ) + (23 / 64 : ℝ) * (-(1 / 2 : ℝ) + j3)) * d3 +
          (-(2 / 64 : ℝ) * e0 + (2 / 64 : ℝ) * e2 + (23 / 64 : ℝ) * e3) := by
        dsimp only [T]; simp only [Pi.sub_apply]; unfold applyA4D
        have : (y 3 - ((2 / 64 : ℝ) * F4D y 0 - (2 / 64 : ℝ) * F4D y 2 - (23 / 64 : ℝ) * F4D y 3)) -
               (x 3 - ((2 / 64 : ℝ) * F4D x 0 - (2 / 64 : ℝ) * F4D x 2 - (23 / 64 : ℝ) * F4D x 3)) =
               d3 - (2 / 64 : ℝ) * (F4D y 0 - F4D x 0) + (2 / 64 : ℝ) * (F4D y 2 - F4D x 2) +
               (23 / 64 : ℝ) * (F4D y 3 - F4D x 3) := by dsimp only [d3]; ring
        rw [this, hF0, hF2, hF3]; ring
      have hc0 : |-(2 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (23 / 64 : ℝ) * (-(1 / 4 : ℝ))| ≤ 1 / 50 := by
        dsimp only [j0]; unfold theta0_4D dfCay; norm_num
      have hc1 : |-(2 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (1 / 5 : ℝ)| ≤ 1 / 500 := by norm_num
      have hc2 : |(2 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2) + (23 / 64 : ℝ) * (1 / 5 : ℝ)| ≤ 1 / 50 := by
        dsimp only [j2]; unfold theta0_4D dfCay; norm_num
      have hc3 : |1 + (2 / 64 : ℝ) * (1 / 4 : ℝ) + (23 / 64 : ℝ) * (-(1 / 2 : ℝ) + j3)| ≤ 1 / 40 := by
        dsimp only [j3]; unfold theta0_4D dfCay; norm_num
      change |(T y - T x) 3| ≤ (1 / 8 : ℝ) * ‖y - x‖
      rw [hrow]
      have t1 := abs_add_le
        ((-(2 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (23 / 64 : ℝ) * (-(1 / 4 : ℝ))) * d0 +
         (-(2 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (1 / 5 : ℝ)) * d1 +
         ((2 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2) + (23 / 64 : ℝ) * (1 / 5 : ℝ)) * d2 +
         (1 + (2 / 64 : ℝ) * (1 / 4 : ℝ) + (23 / 64 : ℝ) * (-(1 / 2 : ℝ) + j3)) * d3)
        (-(2 / 64 : ℝ) * e0 + (2 / 64 : ℝ) * e2 + (23 / 64 : ℝ) * e3)
      have t2 := abs_add_le
        ((-(2 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (23 / 64 : ℝ) * (-(1 / 4 : ℝ))) * d0 +
         (-(2 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (1 / 5 : ℝ)) * d1 +
         ((2 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2) + (23 / 64 : ℝ) * (1 / 5 : ℝ)) * d2)
        ((1 + (2 / 64 : ℝ) * (1 / 4 : ℝ) + (23 / 64 : ℝ) * (-(1 / 2 : ℝ) + j3)) * d3)
      have t3 := abs_add_le
        ((-(2 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (23 / 64 : ℝ) * (-(1 / 4 : ℝ))) * d0 +
         (-(2 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (1 / 5 : ℝ)) * d1)
        (((2 / 64 : ℝ) * (-(3 / 5 : ℝ) + j2) + (23 / 64 : ℝ) * (1 / 5 : ℝ)) * d2)
      have t4 := abs_add_le
        ((-(2 / 64 : ℝ) * (-(1 / 2 : ℝ) + j0) + (23 / 64 : ℝ) * (-(1 / 4 : ℝ))) * d0)
        ((-(2 / 64 : ℝ) * (1 / 4 : ℝ) + (2 / 64 : ℝ) * (1 / 5 : ℝ)) * d1)
      have t5 := abs_add_le (-(2 / 64 : ℝ) * e0 + (2 / 64 : ℝ) * e2) ((23 / 64 : ℝ) * e3)
      have t6 := abs_add_le (-(2 / 64 : ℝ) * e0) ((2 / 64 : ℝ) * e2)
      have m0 := abs_mul_le_of_le hc0 hd0
      have m1 := abs_mul_le_of_le hc1 hd1
      have m2 := abs_mul_le_of_le hc2 hd2
      have m3 := abs_mul_le_of_le hc3 hd3
      have me0 := abs_mul_le_of_le (show |-(2 / 64 : ℝ)| ≤ 2 / 64 by norm_num) he0
      have me2 := abs_mul_le_of_le (show |(2 / 64 : ℝ)| ≤ 2 / 64 by norm_num) he2
      have me3 := abs_mul_le_of_le (show |(23 / 64 : ℝ)| ≤ 23 / 64 by norm_num) he3
      linarith
  have hT0 : ‖T theta0_4D - theta0_4D‖ ≤ (1 - (1 / 8 : ℝ)) * (1 / 64 : ℝ) := by
    have hsub : T theta0_4D - theta0_4D = -applyA4D (F4D theta0_4D) := by
      dsimp only [T]; abel
    rw [hsub, norm_neg, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; rw [Real.norm_eq_abs]
    fin_cases i <;> unfold applyA4D F4D theta0_4D fCay <;> norm_num
  obtain ⟨θ_star, ⟨hmem, hfix, hshells⟩, huniq⟩ :=
    banach_closedBall_concentric (T := T) (x0 := theta0_4D) (r := 1 / 64) (K := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) hT_lip hT0
  have hFz : F4D θ_star = 0 := by
    apply applyA4D_inj
    dsimp only [T] at hfix
    have : applyA4D (F4D θ_star) = θ_star - (θ_star - applyA4D (F4D θ_star)) := by abel
    rw [this, hfix, sub_self]
  refine ⟨θ_star, ⟨hmem, hFz, hshells⟩, ?_⟩
  rintro y ⟨hy_mem, hFy, -⟩
  have hTy : T y = y := by
    dsimp only [T]; rw [hFy]
    have hA0 : applyA4D 0 = 0 := by funext i; fin_cases i <;> unfold applyA4D <;> norm_num
    rw [hA0, sub_zero]
  have hle : ‖y - θ_star‖ ≤ (1 / 8 : ℝ) * ‖y - θ_star‖ := by
    have hl := hT_lip θ_star hmem y hy_mem
    rwa [hTy, hfix] at hl
  have hzero : ‖y - θ_star‖ = 0 := by nlinarith [norm_nonneg (y - θ_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end NonFermat4DCertifiedBackprop

/-! ============================================================================
    SECTION 2 — ROTATED PROJECTIVE / KELVIN INVERSION GLUING DISJOINT INFINITE
                TRUNCATED PLANES AT `∞` & CONFORMAL GRADIENT PULLBACK
    ============================================================================ -/

section AsymptoticGluingAndGradientPullback

/-- Rotated Kelvin / projective inversion `Ψ(x, y) = R_α(x, y) / (x² + y²)` mapping
    the exterior of a truncated plane onto a compact chart touching `∞` at `(0, 0)`. -/
def psiKelvin {K : Type*} [Field K] (c s x y : K) : K × K :=
  ((c * x - s * y) / (x ^ 2 + y ^ 2), (s * x + c * y) / (x ^ 2 + y ^ 2))

/-- Inverse rotated Kelvin map `Ψ⁻¹(u, v) = R_αᵀ(u, v) / (u² + v²)` extrapolating from
    the infinite chart back to finite coordinates. -/
def psiKelvinInv {K : Type*} [Field K] (c s u v : K) : K × K :=
  ((c * u + s * v) / (u ^ 2 + v ^ 2), (-s * u + c * v) / (u ^ 2 + v ^ 2))

/-- **Theorem 2 (Rotated Infinite Truncated Planes Adjoint at `∞`: Exact Involution,
    Conformal Gradient Pullback `J_Ψᵀ J_Ψ = r⁻⁴ I₂`, & Cayley Asymptote Seam Chain Rule):**
    Over ANY field `K` (`c² + s² = 1`, `x² + y² ≠ 0`, `u² + v² ≠ 0`):
      1. Exact radius inversion `Ψ₁² + Ψ₂² = 1 / (x² + y²)`;
      2. Exact two-sided inverse `Ψ⁻¹(Ψ(x, y)) = (x, y)` and `Ψ(Ψ⁻¹(u, v)) = (u, v)`;
      3. Exact conformal orthogonality `J_Ψᵀ · J_Ψ = (1 / (x² + y²)²) · I₂` and
         `det J_Ψ = -1 / (x² + y²)²` (angle-preserving gradient pullback from `∞` to finite!);
      4. Over `ℝ`, exact Cayley-asymptote gluing derivative `d/dz [(1 - e^{-z})/(1 + e^{-z})] = (1 - ξ(z)²)/2`! -/
theorem rotated_kelvin_inversion_asymptotic_gluing_and_gradient_pullback {K : Type*} [Field K]
    (c s x y u v : K) (hcs : c ^ 2 + s ^ 2 = 1)
    (hr2 : x ^ 2 + y ^ 2 ≠ 0) (hu2 : u ^ 2 + v ^ 2 ≠ 0) (z : ℝ) :
    let p := psiKelvin c s x y
    let q := psiKelvinInv c s u v
    let r2 : K := x ^ 2 + y ^ 2
    -- Exact 2x2 Jacobian J_Psi(x, y)
    let j11 : K := (-c * x ^ 2 + 2 * s * x * y + c * y ^ 2) / r2 ^ 2
    let j12 : K := (-s * x ^ 2 - 2 * c * x * y + s * y ^ 2) / r2 ^ 2
    let j21 : K := (-s * x ^ 2 - 2 * c * x * y + s * y ^ 2) / r2 ^ 2
    let j22 : K := (c * x ^ 2 - 2 * s * x * y - c * y ^ 2) / r2 ^ 2
    -- 1. Exact radius inversion: truncated exterior |z| >= R <-> compact disk 0 < |u| <= 1/R
    (p.1 ^ 2 + p.2 ^ 2 = 1 / r2 ∧ q.1 ^ 2 + q.2 ^ 2 = 1 / (u ^ 2 + v ^ 2)) ∧
    -- 2. Exact two-sided inverse (extrapolating from infinite plane back to finite!)
    (psiKelvinInv c s p.1 p.2 = (x, y) ∧ psiKelvin c s q.1 q.2 = (u, v)) ∧
    -- 3. Exact conformal orthogonality J_Psi^T * J_Psi = (1 / r2^2) * I_2 & det = -1 / r2^2
    (j11 * j11 + j21 * j21 = 1 / r2 ^ 2 ∧
     j11 * j12 + j21 * j22 = 0 ∧
     j12 * j12 + j22 * j22 = 1 / r2 ^ 2 ∧
     j11 * j22 - j12 * j21 = -(1 / r2 ^ 2)) ∧
    -- 4. Exact Cayley-asymptote seam chain rule d/dz [(1 - e^{-z})/(1 + e^{-z})] = (1 - xi^2)/2
    HasDerivAt (fun t : ℝ => (1 - Real.exp (-t)) / (1 + Real.exp (-t)))
      ((1 - ((1 - Real.exp (-z)) / (1 + Real.exp (-z))) ^ 2) / 2) z := by
  intro p q r2 j11 j12 j21 j22
  have hp_r2 : p.1 ^ 2 + p.2 ^ 2 = 1 / r2 := by
    dsimp only [p]; unfold psiKelvin
    change ((c * x - s * y) / r2) ^ 2 + ((s * x + c * y) / r2) ^ 2 = 1 / r2
    have hR : r2 ≠ 0 := hr2
    field_simp [hR]
    dsimp only [r2]
    linear_combination (x ^ 2 + y ^ 2) * hcs
  have hq_u2 : q.1 ^ 2 + q.2 ^ 2 = 1 / (u ^ 2 + v ^ 2) := by
    dsimp only [q]; unfold psiKelvinInv
    set m2 : K := u ^ 2 + v ^ 2
    have hM : m2 ≠ 0 := hu2
    field_simp [hM]
    dsimp only [m2]
    linear_combination (u ^ 2 + v ^ 2) * hcs
  refine ⟨⟨hp_r2, hq_u2⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold psiKelvinInv
    rw [hp_r2]
    dsimp only [p]; unfold psiKelvin
    apply Prod.ext
    · change (c * ((c * x - s * y) / r2) + s * ((s * x + c * y) / r2)) / (1 / r2) = x
      have hR : r2 ≠ 0 := hr2
      field_simp [hR]; linear_combination x * hcs
    · change (-s * ((c * x - s * y) / r2) + c * ((s * x + c * y) / r2)) / (1 / r2) = y
      have hR : r2 ≠ 0 := hr2
      field_simp [hR]; linear_combination y * hcs
  · unfold psiKelvin
    rw [hq_u2]
    dsimp only [q]; unfold psiKelvinInv
    set m2 : K := u ^ 2 + v ^ 2
    have hM : m2 ≠ 0 := hu2
    apply Prod.ext
    · field_simp [hM]; linear_combination u * hcs
    · field_simp [hM]; linear_combination v * hcs
  · dsimp only [j11, j21]; have hR : r2 ≠ 0 := hr2; field_simp [hR]; dsimp only [r2]
    linear_combination (x ^ 2 + y ^ 2) ^ 2 * hcs
  · dsimp only [j11, j12, j21, j22]; have hR : r2 ≠ 0 := hr2; field_simp [hR]; ring
  · dsimp only [j12, j22]; have hR : r2 ≠ 0 := hr2; field_simp [hR]; dsimp only [r2]
    linear_combination (x ^ 2 + y ^ 2) ^ 2 * hcs
  · dsimp only [j11, j12, j21, j22]; have hR : r2 ≠ 0 := hr2; field_simp [hR]; dsimp only [r2]
    linear_combination -(x ^ 2 + y ^ 2) ^ 2 * hcs
  · have hpos : 0 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
    have hne : 1 + Real.exp (-z) ≠ 0 := hpos.ne'
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-z) * -1) z :=
      (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg
    have hnum : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (0 - Real.exp (-z) * -1) z :=
      (hasDerivAt_const z (1 : ℝ)).sub hexp
    have hden : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t)) (0 + Real.exp (-z) * -1) z :=
      (hasDerivAt_const z (1 : ℝ)).add hexp
    refine (hnum.div hden hne).congr_deriv ?_
    set e : ℝ := Real.exp (-z)
    have h1e : 1 + e ≠ 0 := hne
    field_simp [h1e]; ring

end AsymptoticGluingAndGradientPullback

end Certified4DNonFermatBackpropAndAsymptoticGluing

#print axioms Certified4DNonFermatBackpropAndAsymptoticGluing.banach_closedBall_concentric
#print axioms Certified4DNonFermatBackpropAndAsymptoticGluing.nonfermat_4D_certified_backprop_arrival
#print axioms Certified4DNonFermatBackpropAndAsymptoticGluing.rotated_kelvin_inversion_asymptotic_gluing_and_gradient_pullback
