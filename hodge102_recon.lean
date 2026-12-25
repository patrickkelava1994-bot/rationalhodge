/-
  hodge102_swiss_rouche.lean (CayleyTaylorAsymptoteConvergenceAndSwissCheeseRouche)

  Self-contained Lean 4 + Mathlib4 formalization for Sigmoid Hunter 2.0 (Path A,
  companion to `swiss_cheese_rouche_hunter.py`):

    1. `cayley_taylor_all_order_remainder_exact`:
       Proves for ALL truncation orders `N : ℕ` and ALL `ξ ∈ ℂ` away from the two
       Gaussian poles `ξ = -1 ± 2i` (`ξ + 1 - 2i ≠ 0`, `ξ + 1 + 2i ≠ 0`):
         `f_{1,1/2}(ξ) - T_N(ξ) = (8i / (ξ + 1 - 2i)) · (-ξ / (1 - 2i))^(N+1)
                                 - (8i / (ξ + 1 + 2i)) · (-ξ / (1 + 2i))^(N+1)`.

    2. `cayley_taylor_uniform_disk_and_asymptote_convergence`:
       Proves that because `‖1 ± 2i‖ = √5 > 11/5 > 1`, the ordinary Taylor series `T_N(ξ)`
       converges EXPONENTIALLY across the ENTIRE closed unit disk `‖ξ‖ ≤ 1` (covering
       BOTH asymptotes `z = -∞ ↦ ξ = -1` and `z = +∞ ↦ ξ = +1` simultaneously!):
         * `∀ N, ∀ r ∈ [0, 1], ∀ ξ, ‖ξ‖ ≤ r → ‖f_{1,1/2}(ξ) - T_N(ξ)‖ ≤ (40/3) · (r / √5)^(N+1)`;
         * At `r = 1, N = 11`: `‖f_{1,1/2}(ξ) - T₁₁(ξ)‖ ≤ 8 / 9375 < 1 / 1000` on ALL `‖ξ‖ ≤ 1`;
         * At `r = 1/4, N = 5`: `‖f_{1,1/2}(ξ) - T₅(ξ)‖ ≤ 1 / 38400` on ALL `‖ξ‖ ≤ 1/4`!

    3. `rouche_homotopy_nonvanishing` & `concrete_rouche_transfer_and_swiss_cheese_exclusion`:
       * **Abstract Rouché Homotopy Transfer:** if `ε < ‖P ξ - T ξ‖` and `‖f ξ - T ξ‖ ≤ ε`,
         then the linear Rouché homotopy `H_t(ξ) = (P ξ - T ξ) - t · (f ξ - T ξ)` is
         strictly nonvanishing for ALL `t ∈ [0, 1]` (hence identical zero count inside the disk
         for both the polynomial Taylor surrogate `P - T` and the true/perturbed sigmoid `P - f`!);
       * **Concrete Uncountable-Circle Rouché Proof:** for `P(ξ) = 3 - (1/2)ξ + 2ξ²` and
         the explicit real degree-5 Taylor polynomial `T₅(ξ)`, proves at EVERY point of the
         continuous circle `‖ξ - 9/64‖ = 1/16`:
           `1 / 8 < ‖P ξ - T₅ ξ‖`  while  `‖f_{1,1/2}(ξ) - T₅ ξ‖ ≤ 1 / 38400`
         (> 4800× rigorous Rouché margin, locking nonvanishing homotopy for all `t ∈ [0, 1]`!),
         PLUS non-adjacent left-skirt exclusion `∀ ξ, ‖ξ + 1‖ ≤ 1/2 → P ξ ≠ f_{1,1/2}(ξ)`!

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

open scoped BigOperators

namespace CayleyTaylorAsymptoteConvergenceAndSwissCheeseRouche

/-! ============================================================================
    SECTION 1 — EXACT ALL-ORDER CAYLEY TAYLOR REMAINDER IDENTITY
    ============================================================================ -/

section CayleyTaylorExact

/-- Cayley-mapped split-vortex sigmoid `f_{1, 1/2}(ξ) = (9 ξ² + 18 ξ + 13) / (ξ² + 2 ξ + 5)`. -/
noncomputable def fCayleyHalf (ξ : ℂ) : ℂ :=
  (9 * ξ ^ 2 + 18 * ξ + 13) / (ξ ^ 2 + 2 * ξ + 5)

/-- Exact degree-`N` Cayley Taylor polynomial `T_N(ξ)` around `ξ = 0`. -/
noncomputable def cayleyTaylor (N : ℕ) (ξ : ℂ) : ℂ :=
  9 + ∑ k ∈ Finset.range (N + 1),
    ((8 * Complex.I / (1 - 2 * Complex.I)) * (-ξ / (1 - 2 * Complex.I)) ^ k -
     (8 * Complex.I / (1 + 2 * Complex.I)) * (-ξ / (1 + 2 * Complex.I)) ^ k)

private lemma a1_ne : (1 : ℂ) - 2 * Complex.I ≠ 0 := by
  intro h; have := congrArg Complex.re h; norm_num at this

private lemma a2_ne : (1 : ℂ) + 2 * Complex.I ≠ 0 := by
  intro h; have := congrArg Complex.re h; norm_num at this

private lemma inv_a1 : (1 : ℂ) / (1 - 2 * Complex.I) = (1 + 2 * Complex.I) / 5 := by
  rw [div_eq_div_iff a1_ne (by norm_num : (5 : ℂ) ≠ 0)]
  ring_nf; rw [Complex.I_sq]; ring

private lemma inv_a2 : (1 : ℂ) / (1 + 2 * Complex.I) = (1 - 2 * Complex.I) / 5 := by
  rw [div_eq_div_iff a2_ne (by norm_num : (5 : ℂ) ≠ 0)]
  ring_nf; rw [Complex.I_sq]; ring

private lemma geom_partial_fraction_rem (a ξ : ℂ) (ha : a ≠ 0) (hxa : ξ + a ≠ 0) (N : ℕ) :
    1 / (ξ + a) - ∑ k ∈ Finset.range (N + 1), (1 / a) * (-ξ / a) ^ k =
      (1 / (ξ + a)) * (-ξ / a) ^ (N + 1) := by
  have hbase : 1 / (ξ + a) - 1 / a = (1 / (ξ + a)) * (-ξ / a) := by
    apply mul_right_cancel₀ (mul_ne_zero hxa ha)
    have h1 : (1 / (ξ + a)) * ((ξ + a) * a) = a := by
      calc (1 / (ξ + a)) * ((ξ + a) * a) = (1 / (ξ + a) * (ξ + a)) * a := by ring
        _ = 1 * a := by rw [div_mul_cancel₀ _ hxa]
        _ = a := one_mul a
    have h2 : (1 / a) * ((ξ + a) * a) = ξ + a := by
      calc (1 / a) * ((ξ + a) * a) = (ξ + a) * (1 / a * a) := by ring
        _ = (ξ + a) * 1 := by rw [div_mul_cancel₀ _ ha]
        _ = ξ + a := mul_one _
    have h3 : (1 / (ξ + a)) * (-ξ / a) * ((ξ + a) * a) = -ξ := by
      calc (1 / (ξ + a)) * (-ξ / a) * ((ξ + a) * a)
          = (1 / (ξ + a) * (ξ + a)) * (-ξ / a * a) := by ring
        _ = 1 * (-ξ) := by rw [div_mul_cancel₀ _ hxa, div_mul_cancel₀ _ ha]
        _ = -ξ := one_mul _
    rw [sub_mul, h1, h2, h3]; ring
  induction N with
  | zero =>
      simp only [Finset.sum_range_one, pow_zero, mul_one, pow_one]
      exact hbase
  | succ n ih =>
      rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
      have hfac :
          (1 / (ξ + a)) * (-ξ / a) ^ (n + 1) - (1 / a) * (-ξ / a) ^ (n + 1) =
          (1 / (ξ + a) - 1 / a) * (-ξ / a) ^ (n + 1) := by ring
      rw [hfac, hbase, pow_succ]
      ring

private lemma fCayleyHalf_partial_fractions (ξ : ℂ)
    (h1 : ξ + (1 - 2 * Complex.I) ≠ 0) (h2 : ξ + (1 + 2 * Complex.I) ≠ 0) :
    ξ ^ 2 + 2 * ξ + 5 ≠ 0 ∧
    fCayleyHalf ξ = 9 + 8 * Complex.I / (ξ + (1 - 2 * Complex.I)) -
                        8 * Complex.I / (ξ + (1 + 2 * Complex.I)) := by
  have hprod : (ξ + (1 - 2 * Complex.I)) * (ξ + (1 + 2 * Complex.I)) = ξ ^ 2 + 2 * ξ + 5 := by
    ring_nf; rw [Complex.I_sq]; ring
  have hD : ξ ^ 2 + 2 * ξ + 5 ≠ 0 := by rw [← hprod]; exact mul_ne_zero h1 h2
  refine ⟨hD, ?_⟩
  unfold fCayleyHalf
  apply mul_right_cancel₀ hD
  rw [div_mul_cancel₀ _ hD, ← hprod]
  have hc1 : (8 * Complex.I / (ξ + (1 - 2 * Complex.I))) *
      ((ξ + (1 - 2 * Complex.I)) * (ξ + (1 + 2 * Complex.I))) =
      8 * Complex.I * (ξ + (1 + 2 * Complex.I)) := by
    calc _ = (8 * Complex.I / (ξ + (1 - 2 * Complex.I)) * (ξ + (1 - 2 * Complex.I))) *
               (ξ + (1 + 2 * Complex.I)) := by ring
      _ = 8 * Complex.I * (ξ + (1 + 2 * Complex.I)) := by rw [div_mul_cancel₀ _ h1]
  have hc2 : (8 * Complex.I / (ξ + (1 + 2 * Complex.I))) *
      ((ξ + (1 - 2 * Complex.I)) * (ξ + (1 + 2 * Complex.I))) =
      8 * Complex.I * (ξ + (1 - 2 * Complex.I)) := by
    calc _ = (ξ + (1 - 2 * Complex.I)) *
               (8 * Complex.I / (ξ + (1 + 2 * Complex.I)) * (ξ + (1 + 2 * Complex.I))) := by ring
      _ = (ξ + (1 - 2 * Complex.I)) * (8 * Complex.I) := by rw [div_mul_cancel₀ _ h2]
      _ = 8 * Complex.I * (ξ + (1 - 2 * Complex.I)) := by ring
  rw [sub_mul, add_mul, hc1, hc2]
  ring_nf; rw [Complex.I_sq]; ring

/-- **Theorem 1 (Exact All-Order Cayley Taylor Remainder Identity):**
    For EVERY truncation order `N : ℕ` and EVERY `ξ ∈ ℂ` away from the two Gaussian poles
    `-1 ± 2i`, `f_{1,1/2}(ξ) - T_N(ξ)` equals the exact 2-term closed-form geometric tail! -/
theorem cayley_taylor_all_order_remainder_exact (N : ℕ) (ξ : ℂ)
    (h1 : ξ + (1 - 2 * Complex.I) ≠ 0) (h2 : ξ + (1 + 2 * Complex.I) ≠ 0) :
    fCayleyHalf ξ - cayleyTaylor N ξ =
      (8 * Complex.I / (ξ + (1 - 2 * Complex.I))) * (-ξ / (1 - 2 * Complex.I)) ^ (N + 1) -
      (8 * Complex.I / (ξ + (1 + 2 * Complex.I))) * (-ξ / (1 + 2 * Complex.I)) ^ (N + 1) := by
  rw [(fCayleyHalf_partial_fractions ξ h1 h2).2]
  unfold cayleyTaylor
  rw [Finset.sum_sub_distrib]
  have hr1 := geom_partial_fraction_rem (1 - 2 * Complex.I) ξ a1_ne h1 N
  have hr2 := geom_partial_fraction_rem (1 + 2 * Complex.I) ξ a2_ne h2 N
  have hs1 : (∑ k ∈ Finset.range (N + 1),
      (8 * Complex.I / (1 - 2 * Complex.I)) * (-ξ / (1 - 2 * Complex.I)) ^ k) =
      8 * Complex.I * ∑ k ∈ Finset.range (N + 1),
        (1 / (1 - 2 * Complex.I)) * (-ξ / (1 - 2 * Complex.I)) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hs2 : (∑ k ∈ Finset.range (N + 1),
      (8 * Complex.I / (1 + 2 * Complex.I)) * (-ξ / (1 + 2 * Complex.I)) ^ k) =
      8 * Complex.I * ∑ k ∈ Finset.range (N + 1),
        (1 / (1 + 2 * Complex.I)) * (-ξ / (1 + 2 * Complex.I)) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hs1, hs2]
  have hm1 := congrArg (fun t => 8 * Complex.I * t) hr1
  have hm2 := congrArg (fun t => 8 * Complex.I * t) hr2
  dsimp only at hm1 hm2
  have heq :
      (9 + 8 * Complex.I / (ξ + (1 - 2 * Complex.I)) - 8 * Complex.I / (ξ + (1 + 2 * Complex.I))) -
        (9 + (8 * Complex.I * ∑ k ∈ Finset.range (N + 1), (1 / (1 - 2 * Complex.I)) * (-ξ / (1 - 2 * Complex.I)) ^ k -
              8 * Complex.I * ∑ k ∈ Finset.range (N + 1), (1 / (1 + 2 * Complex.I)) * (-ξ / (1 + 2 * Complex.I)) ^ k)) =
      8 * Complex.I * (1 / (ξ + (1 - 2 * Complex.I)) -
          ∑ k ∈ Finset.range (N + 1), (1 / (1 - 2 * Complex.I)) * (-ξ / (1 - 2 * Complex.I)) ^ k) -
      8 * Complex.I * (1 / (ξ + (1 + 2 * Complex.I)) -
          ∑ k ∈ Finset.range (N + 1), (1 / (1 + 2 * Complex.I)) * (-ξ / (1 + 2 * Complex.I)) ^ k) := by ring
  rw [heq, hm1, hm2]; ring

end CayleyTaylorExact

/-! ============================================================================
    SECTION 2 — UNIFORM UNIT-DISK CONVERGENCE COVERING BOTH ASYMPTOTES `z = ±∞`
    ============================================================================ -/

section UniformAsymptoteConvergence

private lemma norm_a1_eq : ‖(1 : ℂ) - 2 * Complex.I‖ = Real.sqrt 5 := by
  rw [Complex.norm_def]; congr 1; simp [Complex.normSq_apply]; norm_num

private lemma norm_a2_eq : ‖(1 : ℂ) + 2 * Complex.I‖ = Real.sqrt 5 := by
  rw [Complex.norm_def]; congr 1; simp [Complex.normSq_apply]; norm_num

private lemma sqrt5_gt : (11 / 5 : ℝ) < Real.sqrt 5 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 5)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Theorem 2 (Uniform Exponential Convergence Across `‖ξ‖ ≤ r ≤ 1`, Including `z = ±∞`):**
    For ALL `N : ℕ`, ALL `r ∈ [0, 1]`, and ALL `ξ ∈ ℂ` with `‖ξ‖ ≤ r`:
      1. `ξ² + 2 ξ + 5 ≠ 0` and `‖f_{1,1/2}(ξ) - T_N(ξ)‖ ≤ (40 / 3) · (r / √5)^(N + 1)`;
      2. Across the ENTIRE closed unit disk `‖ξ‖ ≤ 1` (covering BOTH asymptotes `z = ±∞`)
         at `N = 11`: `‖f_{1,1/2}(ξ) - T₁₁(ξ)‖ ≤ 8 / 9375 < 1 / 1000`;
      3. Across `‖ξ‖ ≤ 1 / 4` at `N = 5`: `‖f_{1,1/2}(ξ) - T₅(ξ)‖ ≤ 1 / 38400`! -/
theorem cayley_taylor_uniform_disk_and_asymptote_convergence :
    (∀ (N : ℕ) (r : ℝ) (ξ : ℂ), 0 ≤ r → r ≤ 1 → ‖ξ‖ ≤ r →
      ξ ^ 2 + 2 * ξ + 5 ≠ 0 ∧
      ‖fCayleyHalf ξ - cayleyTaylor N ξ‖ ≤ (40 / 3 : ℝ) * (r / Real.sqrt 5) ^ (N + 1)) ∧
    (∀ ξ : ℂ, ‖ξ‖ ≤ 1 → ‖fCayleyHalf ξ - cayleyTaylor 11 ξ‖ ≤ (8 / 9375 : ℝ) ∧
                        ‖fCayleyHalf ξ - cayleyTaylor 11 ξ‖ < (1 / 1000 : ℝ)) ∧
    (∀ ξ : ℂ, ‖ξ‖ ≤ (1 / 4 : ℝ) → ‖fCayleyHalf ξ - cayleyTaylor 5 ξ‖ ≤ (1 / 38400 : ℝ)) := by
  have hmain : ∀ (N : ℕ) (r : ℝ) (ξ : ℂ), 0 ≤ r → r ≤ 1 → ‖ξ‖ ≤ r →
      ξ ^ 2 + 2 * ξ + 5 ≠ 0 ∧
      ‖fCayleyHalf ξ - cayleyTaylor N ξ‖ ≤ (40 / 3 : ℝ) * (r / Real.sqrt 5) ^ (N + 1) := by
    intro N r ξ hr0 hr1 hξ
    have hs5_pos : (0 : ℝ) < Real.sqrt 5 := by linarith [sqrt5_gt]
    have hd1_lb : (6 / 5 : ℝ) < ‖ξ + (1 - 2 * Complex.I)‖ := by
      have htri : ‖(1 : ℂ) - 2 * Complex.I‖ ≤ ‖ξ + (1 - 2 * Complex.I)‖ + ‖ξ‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (ξ + (1 - 2 * Complex.I)) ξ
      rw [norm_a1_eq] at htri; linarith [sqrt5_gt]
    have hd2_lb : (6 / 5 : ℝ) < ‖ξ + (1 + 2 * Complex.I)‖ := by
      have htri : ‖(1 : ℂ) + 2 * Complex.I‖ ≤ ‖ξ + (1 + 2 * Complex.I)‖ + ‖ξ‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (ξ + (1 + 2 * Complex.I)) ξ
      rw [norm_a2_eq] at htri; linarith [sqrt5_gt]
    have h1_ne : ξ + (1 - 2 * Complex.I) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hd1_lb; linarith
    have h2_ne : ξ + (1 + 2 * Complex.I) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hd2_lb; linarith
    refine ⟨(fCayleyHalf_partial_fractions ξ h1_ne h2_ne).1, ?_⟩
    rw [cayley_taylor_all_order_remainder_exact N ξ h1_ne h2_ne]
    have h8I : ‖(8 : ℂ) * Complex.I‖ = 8 := by
      rw [norm_mul, Complex.norm_I, mul_one]; norm_num
    have hq_le : ‖ξ‖ / Real.sqrt 5 ≤ r / Real.sqrt 5 :=
      div_le_div_of_nonneg_right hξ hs5_pos.le
    have hpow_le : (‖ξ‖ / Real.sqrt 5) ^ (N + 1) ≤ (r / Real.sqrt 5) ^ (N + 1) :=
      pow_le_pow_left₀ (div_nonneg (norm_nonneg ξ) hs5_pos.le) hq_le (N + 1)
    have ht1 : ‖(8 * Complex.I / (ξ + (1 - 2 * Complex.I))) * (-ξ / (1 - 2 * Complex.I)) ^ (N + 1)‖ ≤
        (20 / 3 : ℝ) * (r / Real.sqrt 5) ^ (N + 1) := by
      rw [norm_mul, norm_div, h8I, norm_pow, norm_div, norm_neg, norm_a1_eq]
      have hdiv : (8 : ℝ) / ‖ξ + (1 - 2 * Complex.I)‖ ≤ 20 / 3 := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖ξ + (1 - 2 * Complex.I)‖)]; linarith
      exact mul_le_mul hdiv hpow_le (pow_nonneg (div_nonneg (norm_nonneg ξ) hs5_pos.le) _) (by norm_num)
    have ht2 : ‖(8 * Complex.I / (ξ + (1 + 2 * Complex.I))) * (-ξ / (1 + 2 * Complex.I)) ^ (N + 1)‖ ≤
        (20 / 3 : ℝ) * (r / Real.sqrt 5) ^ (N + 1) := by
      rw [norm_mul, norm_div, h8I, norm_pow, norm_div, norm_neg, norm_a2_eq]
      have hdiv : (8 : ℝ) / ‖ξ + (1 + 2 * Complex.I)‖ ≤ 20 / 3 := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖ξ + (1 + 2 * Complex.I)‖)]; linarith
      exact mul_le_mul hdiv hpow_le (pow_nonneg (div_nonneg (norm_nonneg ξ) hs5_pos.le) _) (by norm_num)
    have htri := norm_sub_le
      ((8 * Complex.I / (ξ + (1 - 2 * Complex.I))) * (-ξ / (1 - 2 * Complex.I)) ^ (N + 1))
      ((8 * Complex.I / (ξ + (1 + 2 * Complex.I))) * (-ξ / (1 + 2 * Complex.I)) ^ (N + 1))
    linarith
  refine ⟨hmain, ?_, ?_⟩
  · intro ξ hξ
    have hb := (hmain 11 1 ξ (by norm_num) (by norm_num) hξ).2
    have hpow12 : ((1 : ℝ) / Real.sqrt 5) ^ 12 = 1 / 15625 := by
      rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    rw [hpow12] at hb
    exact ⟨by linarith, by linarith⟩
  · intro ξ hξ
    have hb := (hmain 5 (1 / 4) ξ (by norm_num) (by norm_num) hξ).2
    have hpow6 : ((1 / 4 : ℝ) / Real.sqrt 5) ^ 6 = 1 / 512000 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, div_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    rw [hpow6] at hb
    linarith

end UniformAsymptoteConvergence

/-! ============================================================================
    SECTION 3 — ROUCHÉ HOMOTOPY ROOT-TRANSFER & CONCRETE SWISS-CHEESE CERT
    ============================================================================ -/

section RoucheAndSwissCheese

/-- **Theorem 3A (Abstract Rouché Homotopy Non-Vanishing Transfer):**
    If the polynomial surrogate satisfies `ε < ‖P ξ - T ξ‖` while the Taylor tail satisfies
    `‖f ξ - T ξ‖ ≤ ε`, then for EVERY `t ∈ [0, 1]` the linear Rouché homotopy
    `H_t(ξ) = (P ξ - T ξ) - t · (f ξ - T ξ)` is strictly nonvanishing! -/
theorem rouche_homotopy_nonvanishing (P T f : ℂ → ℂ) (ξ : ℂ) (ε : ℝ)
    (hsurr : ε < ‖P ξ - T ξ‖) (htail : ‖f ξ - T ξ‖ ≤ ε) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      0 < ‖(P ξ - T ξ) - (t : ℂ) * (f ξ - T ξ)‖ ∧
      (P ξ - T ξ) - (t : ℂ) * (f ξ - T ξ) ≠ 0 := by
  intro t ht0 ht1
  have htm : ‖(t : ℂ) * (f ξ - T ξ)‖ ≤ ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    nlinarith [norm_nonneg (f ξ - T ξ)]
  have htri : ‖P ξ - T ξ‖ ≤ ‖(P ξ - T ξ) - (t : ℂ) * (f ξ - T ξ)‖ + ‖(t : ℂ) * (f ξ - T ξ)‖ := by
    simpa [sub_add_cancel] using
      norm_add_le ((P ξ - T ξ) - (t : ℂ) * (f ξ - T ξ)) ((t : ℂ) * (f ξ - T ξ))
  have hpos : 0 < ‖(P ξ - T ξ) - (t : ℂ) * (f ξ - T ξ)‖ := by linarith
  refine ⟨hpos, fun h0 => ?_⟩
  rw [h0, norm_zero] at hpos; linarith

/-- Explicit pure-real degree-5 Cayley Taylor polynomial `T₅(ξ)`. -/
def T5_real (ξ : ℂ) : ℂ :=
  (704 / 15625 : ℂ) * ξ ^ 5 + (608 / 3125 : ℂ) * ξ ^ 4 - (384 / 625 : ℂ) * ξ ^ 3 +
  (32 / 125 : ℂ) * ξ ^ 2 + (64 / 25 : ℂ) * ξ + (13 / 5 : ℂ)

private lemma cayleyTaylor_5_eq_real (ξ : ℂ) : cayleyTaylor 5 ξ = T5_real ξ := by
  unfold cayleyTaylor T5_real
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
             pow_zero, pow_one, mul_one]
  have h1 : ∀ z : ℂ, z / (1 - 2 * Complex.I) = z * ((1 + 2 * Complex.I) / 5) := fun z => by
    rw [div_eq_mul_one_div, inv_a1]
  have h2 : ∀ z : ℂ, z / (1 + 2 * Complex.I) = z * ((1 - 2 * Complex.I) / 5) := fun z => by
    rw [div_eq_mul_one_div, inv_a2]
  simp only [h1, h2]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Test polynomial `P(ξ) = 3 - (1/2)ξ + 2ξ²`. -/
def P_test (ξ : ℂ) : ℂ := 3 - (1 / 2 : ℂ) * ξ + 2 * ξ ^ 2

/-- **Theorem 3B (Concrete Uncountable-Circle Rouché Transfer + Left-Skirt Exclusion):**
    For `P(ξ) = 3 - (1/2)ξ + 2ξ²` vs `f_{1,1/2}(ξ)`:
      1. At EVERY point of the continuous complex circle `‖ξ - 9/64‖ = 1/16`:
           `1 / 8 < ‖P ξ - T₅ ξ‖` while `‖f_{1,1/2}(ξ) - T₅ ξ‖ ≤ 1 / 38400`,
         locking strict Rouché homotopy nonvanishing for ALL `t ∈ [0, 1]` (> 4800× safety ratio!);
      2. On the non-adjacent left asymptotic skirt `‖ξ + 1‖ ≤ 1/2`:
           `‖P ξ - 1‖ ≥ 7/4 > 8/15 ≥ ‖f_{1,1/2}(ξ) - 1‖ ⇒ P ξ ≠ f_{1,1/2}(ξ)`! -/
theorem concrete_rouche_transfer_and_swiss_cheese_exclusion :
    (∀ ξ : ℂ, ‖ξ - (9 / 64 : ℂ)‖ = (1 / 16 : ℝ) →
      (1 / 8 : ℝ) < ‖P_test ξ - cayleyTaylor 5 ξ‖ ∧
      ‖fCayleyHalf ξ - cayleyTaylor 5 ξ‖ ≤ (1 / 38400 : ℝ) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (P_test ξ - cayleyTaylor 5 ξ) - (t : ℂ) * (fCayleyHalf ξ - cayleyTaylor 5 ξ) ≠ 0) ∧
    (∀ ξ : ℂ, ‖ξ + 1‖ ≤ (1 / 2 : ℝ) → P_test ξ ≠ fCayleyHalf ξ) := by
  constructor
  · intro ξ hcirc
    set h : ℂ := ξ - (9 / 64 : ℂ)
    have hh : ‖h‖ = (1 / 16 : ℝ) := hcirc
    have hξ_le : ‖ξ‖ ≤ (1 / 4 : ℝ) := by
      have htri : ‖ξ‖ ≤ ‖(9 / 64 : ℂ)‖ + ‖h‖ := by
        simpa [add_sub_cancel] using norm_add_le (9 / 64 : ℂ) h
      have h9 : ‖(9 / 64 : ℂ)‖ = (9 / 64 : ℝ) := by norm_num
      linarith
    have htail : ‖fCayleyHalf ξ - cayleyTaylor 5 ξ‖ ≤ (1 / 38400 : ℝ) :=
      cayley_taylor_uniform_disk_and_asymptote_convergence.2.2 ξ hξ_le
    have hexp : P_test ξ - cayleyTaylor 5 ξ =
        ((1521958621 / 262144000000 : ℝ) : ℂ) +
        ((-2076919659 / 819200000 : ℝ) : ℂ) * h +
        ((12664717 / 6400000 : ℝ) : ℂ) * h ^ 2 +
        ((9921 / 20000 : ℝ) : ℂ) * h ^ 3 +
        ((-707 / 3125 : ℝ) : ℂ) * h ^ 4 +
        ((-704 / 15625 : ℝ) : ℂ) * h ^ 5 := by
      rw [cayleyTaylor_5_eq_real]
      unfold P_test T5_real
      have hξ_eq : ξ = (9 / 64 : ℂ) + h := by dsimp only [h]; ring
      rw [hξ_eq]; push_cast; ring
    have hlin : ‖((-2076919659 / 819200000 : ℝ) : ℂ) * h‖ = (2076919659 / 13107200000 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hh]; norm_num
    have h0 : ‖((1521958621 / 262144000000 : ℝ) : ℂ)‖ = (1521958621 / 262144000000 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
    have h2 : ‖((12664717 / 6400000 : ℝ) : ℂ) * h ^ 2‖ = (12664717 / 1638400000 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hh]; norm_num
    have h3 : ‖((9921 / 20000 : ℝ) : ℂ) * h ^ 3‖ = (9921 / 81920000 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hh]; norm_num
    have h4 : ‖((-707 / 3125 : ℝ) : ℂ) * h ^ 4‖ = (707 / 204800000 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hh]; norm_num
    have h5 : ‖((-704 / 15625 : ℝ) : ℂ) * h ^ 5‖ = (704 / 16384000000 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hh]; norm_num
    set rem : ℂ := ((1521958621 / 262144000000 : ℝ) : ℂ) +
        ((12664717 / 6400000 : ℝ) : ℂ) * h ^ 2 + ((9921 / 20000 : ℝ) : ℂ) * h ^ 3 +
        ((-707 / 3125 : ℝ) : ℂ) * h ^ 4 + ((-704 / 15625 : ℝ) : ℂ) * h ^ 5
    have hrem_ub : ‖rem‖ ≤ (14 / 1000 : ℝ) := by
      dsimp only [rem]
      have t1 := norm_add_le
        (((1521958621 / 262144000000 : ℝ) : ℂ) + ((12664717 / 6400000 : ℝ) : ℂ) * h ^ 2 +
         ((9921 / 20000 : ℝ) : ℂ) * h ^ 3 + ((-707 / 3125 : ℝ) : ℂ) * h ^ 4)
        (((-704 / 15625 : ℝ) : ℂ) * h ^ 5)
      have t2 := norm_add_le
        (((1521958621 / 262144000000 : ℝ) : ℂ) + ((12664717 / 6400000 : ℝ) : ℂ) * h ^ 2 +
         ((9921 / 20000 : ℝ) : ℂ) * h ^ 3)
        (((-707 / 3125 : ℝ) : ℂ) * h ^ 4)
      have t3 := norm_add_le
        (((1521958621 / 262144000000 : ℝ) : ℂ) + ((12664717 / 6400000 : ℝ) : ℂ) * h ^ 2)
        (((9921 / 20000 : ℝ) : ℂ) * h ^ 3)
      have t4 := norm_add_le
        ((1521958621 / 262144000000 : ℝ) : ℂ)
        (((12664717 / 6400000 : ℝ) : ℂ) * h ^ 2)
      linarith
    have hsurr : (1 / 8 : ℝ) < ‖P_test ξ - cayleyTaylor 5 ξ‖ := by
      have hdecomp : ((-2076919659 / 819200000 : ℝ) : ℂ) * h =
          (P_test ξ - cayleyTaylor 5 ξ) - rem := by rw [hexp]; dsimp only [rem]; ring
      have htri : ‖((-2076919659 / 819200000 : ℝ) : ℂ) * h‖ ≤
          ‖P_test ξ - cayleyTaylor 5 ξ‖ + ‖rem‖ := by
        rw [hdecomp]; exact norm_sub_le _ _
      linarith
    refine ⟨hsurr, htail, fun t ht0 ht1 => ?_⟩
    exact (rouche_homotopy_nonvanishing P_test (cayleyTaylor 5) fCayleyHalf ξ (1 / 38400)
      (by linarith) htail t ht0 ht1).2
  · intro ξ hξ
    set h : ℂ := ξ + 1
    have hh2 : ‖h ^ 2‖ ≤ (1 / 4 : ℝ) := by rw [norm_pow]; nlinarith [norm_nonneg h]
    -- Lower bound on |P_test ξ - 1| = |9/2 - (9/2)h + 2h^2| >= 7/4
    have hP_eq : P_test ξ - 1 = (9 / 2 : ℂ) - ((9 / 2 : ℂ) * h - 2 * h ^ 2) := by
      unfold P_test; dsimp only [h]; ring
    have hP_pert : ‖(9 / 2 : ℂ) * h - 2 * h ^ 2‖ ≤ (11 / 4 : ℝ) := by
      have htri := norm_sub_le ((9 / 2 : ℂ) * h) (2 * h ^ 2)
      rw [norm_mul, norm_mul, show ‖(9 / 2 : ℂ)‖ = 9 / 2 by norm_num,
          show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
      linarith
    have hP_lb : (7 / 4 : ℝ) ≤ ‖P_test ξ - 1‖ := by
      have h92 : (9 / 2 : ℂ) = (P_test ξ - 1) + ((9 / 2 : ℂ) * h - 2 * h ^ 2) := by rw [hP_eq]; ring
      have htri : ‖(9 / 2 : ℂ)‖ ≤ ‖P_test ξ - 1‖ + ‖(9 / 2 : ℂ) * h - 2 * h ^ 2‖ := by
        rw [h92]; exact norm_add_le _ _
      rw [show ‖(9 / 2 : ℂ)‖ = 9 / 2 by norm_num] at htri
      linarith
    -- Upper bound on |fCayleyHalf ξ - 1| <= 8/15
    have hden_eq : ξ ^ 2 + 2 * ξ + 5 = 4 + h ^ 2 := by dsimp only [h]; ring
    have hden_lb : (15 / 4 : ℝ) ≤ ‖ξ ^ 2 + 2 * ξ + 5‖ := by
      have h4 : (4 : ℂ) = (ξ ^ 2 + 2 * ξ + 5) - h ^ 2 := by rw [hden_eq]; ring
      have htri : ‖(4 : ℂ)‖ ≤ ‖ξ ^ 2 + 2 * ξ + 5‖ + ‖h ^ 2‖ := by rw [h4]; exact norm_sub_le _ _
      rw [show ‖(4 : ℂ)‖ = 4 by norm_num] at htri; linarith
    have hden_ne : ξ ^ 2 + 2 * ξ + 5 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hden_lb; linarith
    have hf_eq : fCayleyHalf ξ - 1 = 8 * h ^ 2 / (ξ ^ 2 + 2 * ξ + 5) := by
      unfold fCayleyHalf; dsimp only [h]; rw [eq_div_iff hden_ne, sub_mul, div_mul_cancel₀ _ hden_ne]; ring
    have hf_ub : ‖fCayleyHalf ξ - 1‖ ≤ (8 / 15 : ℝ) := by
      rw [hf_eq, norm_div, norm_mul, show ‖(8 : ℂ)‖ = 8 by norm_num,
          div_le_iff₀ (by linarith : (0 : ℝ) < ‖ξ ^ 2 + 2 * ξ + 5‖)]
      nlinarith
    intro heq
    rw [heq] at hP_lb
    linarith

end RoucheAndSwissCheese

end CayleyTaylorAsymptoteConvergenceAndSwissCheeseRouche

#print axioms CayleyTaylorAsymptoteConvergenceAndSwissCheeseRouche.cayley_taylor_all_order_remainder_exact
#print axioms CayleyTaylorAsymptoteConvergenceAndSwissCheeseRouche.cayley_taylor_uniform_disk_and_asymptote_convergence
#print axioms CayleyTaylorAsymptoteConvergenceAndSwissCheeseRouche.rouche_homotopy_nonvanishing
#print axioms CayleyTaylorAsymptoteConvergenceAndSwissCheeseRouche.concrete_rouche_transfer_and_swiss_cheese_exclusion
