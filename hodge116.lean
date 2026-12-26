/-
  hodge116.lean (UniversalAllMShiodaQuadsInfiniteNonFermatLoopAndConjunctiveLockIn)

  Self-contained Lean 4 + Mathlib4 formalization advancing BOTH infinite-family GHC
  continuation to `m → ∞` AND the Conjunctive Fuzzy-Bracket Feedback Architecture:

    1. `universal_U1_even_shioda_quad_all_k_a`:
       For EVERY `k, a, t : ℕ` (`0 < a < k`, `Nat.Coprime t (2 * k)`), proves WITHOUT
       any finite degree ceiling that `[a, k, k + a, 2 k - 2 a]` is 100% pure Hodge `(1, 1)`
       on the Fermat surface `X_{2k}²`:
         `(t * a) % (2 * k) + (t * k) % (2 * k) + (t * (k + a)) % (2 * k) + (t * (2 * k - 2 * a)) % (2 * k) = 4 * k`!

    2. `universal_U2_mult3_shioda_quad_all_k_a`:
       For EVERY `k, a, t : ℕ` (`0 < a < k`, `Nat.Coprime t (3 * k)`), proves WITHOUT
       any finite degree ceiling that `[a, k + a, 2 k + a, 3 k - 3 a]` is 100% pure Hodge `(1, 1)`
       on the Fermat surface `X_{3k}²`:
         `(t * a) % (3 * k) + (t * (k + a)) % (3 * k) + (t * (2 * k + a)) % (3 * k) + (t * (3 * k - 3 * a)) % (3 * k) = 6 * k`!

    3. `universal_nonfermat_Zloop_covering_all_k`:
       Over ANY field `K` (`y₀, y₁ ≠ 0`) and EVERY `n : ℕ` (`k = n + 1`), certifies the
       all-`k` Shioda–Delsarte Fermat covering `X_{4(n+1)n}³ ⇢ Z_loop(n + 1)` for the
       infinite non-Fermat 2-loop family
         `x₀^{2n+1} x₁ + x₁^{2n+1} x₀ + x₂^{n+1} + x₃^{n+1} + x₄² = 0` in `ℙ(1, 1, 2, 2, n + 1)`!

    4. `conjunctive_fuzzy_bracket_discrete_separation_lock_in`:
       Over `ℝ`, certifies the exact Conjunctive Fuzzy-Bracket Feedback Theorem:
         - Floating-point tolerance: `|r_i - x*| ≤ ε_fp < w_blur ⇒ x* ∈ [r_i - w_blur, r_i + w_blur]`;
         - Conjunctive intersection `[L_∩, U_∩] = [sup L_i, inf U_i]` encloses `x*` and tightens
           `U_∩ - L_∩ ≤ min_i (U_i - L_i)`;
         - Discrete-separation infinite-bit lock-in: if `x* = p / D`, `q₀ = p₀ / D` both lie in
           `[L_∩, U_∩]` with `U_∩ - L_∩ < 1 / D`, then `p = p₀ ∧ x* = q₀` EXACTLY;
         - Monotone Cayley-sigmoid rational feedback `g(u) = 1 + 4 u / (u + 1)` preserves order
           and multiplicative group law `g(u₁ u₂) = g(u₁) ⊕_f g(u₂)`!

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

namespace UniversalAllMShiodaQuadsInfiniteNonFermatLoopAndConjunctiveLockIn

/-! ============================================================================
    SECTION 1 — UNIVERSAL ALL-`m` PURE-`(1, 1)` SHIODA QUAD FAMILIES `U₁` & `U₂`
    ============================================================================ -/

section UniversalAllMShiodaQuads

/-- **Theorem 1 (Universal All-Even-`m` Pure-`(1, 1)` Shioda Quad Family `U₁(2k, a)`):**
    For EVERY `k, a, t : ℕ` with `0 < a < k` and `Nat.Coprime t (2 * k)`, the quad
    `[a, k, k + a, 2 k - 2 a]` satisfies Shioda's pure Hodge-`(1, 1)` weight equation
    `W_{2k}(t) = 4 k` identically! -/
theorem universal_U1_even_shioda_quad_all_k_a (k a t : ℕ)
    (ha0 : 0 < a) (hak : a < k) (hcop : Nat.Coprime t (2 * k)) :
    (t * a) % (2 * k) + (t * k) % (2 * k) +
      (t * (k + a)) % (2 * k) + (t * (2 * k - 2 * a)) % (2 * k) = 4 * k := by
  have hk0 : 0 < k := lt_trans ha0 hak
  have ht_odd : t % 2 = 1 := by
    by_contra h
    have h2t : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    have h2m : 2 ∣ 2 * k := dvd_mul_right 2 k
    have h21 : 2 ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h2t h2m
    omega
  have htk : (t * k) % (2 * k) = k := by
    have hdecomp : t * k = (2 * k) * (t / 2) + k := by
      have ht2 : t = 2 * (t / 2) + 1 := by omega
      calc t * k = (2 * (t / 2) + 1) * k := by rw [← ht2]
        _ = (2 * k) * (t / 2) + k := by ring
    rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hndvd_k : ¬ (k ∣ t * a) := fun h => by
    obtain ⟨c, hc⟩ := h
    have h2ka : 2 * k ∣ t * (2 * a) := ⟨c, by linarith⟩
    have hdiv : 2 * k ∣ 2 * a := hcop.symm.dvd_of_dvd_mul_left h2ka
    have hle : 2 * k ≤ 2 * a := Nat.le_of_dvd (by omega) hdiv
    omega
  set m : ℕ := 2 * k
  set r : ℕ := (t * a) % m
  set q : ℕ := (t * a) / m
  have hdiv_ta : m * q + r = t * a := Nat.div_add_mod (t * a) m
  have hr_lt : r < m := Nat.mod_lt (t * a) (by omega)
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 =>
    hndvd_k ⟨2 * q, by dsimp only [m] at hdiv_ta; linarith⟩
  have hr_nek : r ≠ k := fun heq =>
    hndvd_k ⟨2 * q + 1, by dsimp only [m] at hdiv_ta; linarith⟩
  have hta_mod : (t * (k + a)) % m = (k + r) % m := by
    rw [Nat.mul_add, Nat.add_mod, htk]
  -- Exact complement formula for (t * (2*k - 2*a)) % (2*k):
  have hcomp_sum : t * (2 * k - 2 * a) + 2 * (t * a) = m * t := by
    have h1 : t * (2 * k - 2 * a) + t * (2 * a) = t * (2 * k) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    dsimp only [m]; linarith
  have h2a_pos : 0 < t * (2 * k - 2 * a) := by
    have ht0 : 0 < t := by omega
    exact Nat.mul_pos ht0 (by omega)
  by_cases hrk : r < k
  · have hka : (t * (k + a)) % m = k + r := by
      rw [hta_mod, Nat.mod_eq_of_lt (by omega)]
    have h2q_lt : 2 * q + 1 ≤ t := by
      by_contra h
      have hle : t ≤ 2 * q := by omega
      have hmul : m * t ≤ m * (2 * q) := Nat.mul_le_mul_left m hle
      have h2mq : m * (2 * q) = 2 * (m * q) := by ring
      omega
    have hsplit : t * (2 * k - 2 * a) = m * (t - 2 * q - 1) + (m - 2 * r) := by
      have h1 : m * (t - 2 * q - 1) + m * (2 * q + 1) = m * t := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : m * (2 * q + 1) = 2 * (m * q) + m := by ring
      omega
    have h2ka : (t * (2 * k - 2 * a)) % m = m - 2 * r := by
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [htk, hka, h2ka]; omega
  · have hka : (t * (k + a)) % m = r - k := by
      rw [hta_mod]
      have h1 : k + r = m * 1 + (r - k) := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h2q_lt : 2 * q + 2 ≤ t := by
      by_contra h
      have hle : t ≤ 2 * q + 1 := by omega
      have hmul : m * t ≤ m * (2 * q + 1) := Nat.mul_le_mul_left m hle
      have h2 : m * (2 * q + 1) = 2 * (m * q) + m := by ring
      omega
    have hsplit : t * (2 * k - 2 * a) = m * (t - 2 * q - 2) + (2 * m - 2 * r) := by
      have h1 : m * (t - 2 * q - 2) + m * (2 * q + 2) = m * t := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : m * (2 * q + 2) = 2 * (m * q) + 2 * m := by ring
      omega
    have h2ka : (t * (2 * k - 2 * a)) % m = 2 * m - 2 * r := by
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [htk, hka, h2ka]; omega

/-- **Theorem 2 (Universal All-Multiple-of-3 Pure-`(1, 1)` Shioda Quad Family `U₂(3k, a)`):**
    For EVERY `k, a, t : ℕ` with `0 < a < k` and `Nat.Coprime t (3 * k)`, the quad
    `[a, k + a, 2 k + a, 3 k - 3 a]` satisfies Shioda's pure Hodge-`(1, 1)` weight equation
    `W_{3k}(t) = 6 k` identically! -/
theorem universal_U2_mult3_shioda_quad_all_k_a (k a t : ℕ)
    (ha0 : 0 < a) (hak : a < k) (hcop : Nat.Coprime t (3 * k)) :
    (t * a) % (3 * k) + (t * (k + a)) % (3 * k) +
      (t * (2 * k + a)) % (3 * k) + (t * (3 * k - 3 * a)) % (3 * k) = 6 * k := by
  have hk0 : 0 < k := lt_trans ha0 hak
  have ht_mod3 : t % 3 = 1 ∨ t % 3 = 2 := by
    by_contra h
    have h3t : 3 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    have h3m : 3 ∣ 3 * k := dvd_mul_right 3 k
    have h31 : 3 ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h3t h3m
    omega
  have hndvd_k : ¬ (k ∣ t * a) := fun h => by
    obtain ⟨c, hc⟩ := h
    have h3ka : 3 * k ∣ t * (3 * a) := ⟨c, by linarith⟩
    have hdiv : 3 * k ∣ 3 * a := hcop.symm.dvd_of_dvd_mul_left h3ka
    have hle : 3 * k ≤ 3 * a := Nat.le_of_dvd (by omega) hdiv
    omega
  set m : ℕ := 3 * k
  set r : ℕ := (t * a) % m
  set q : ℕ := (t * a) / m
  have hdiv_ta : m * q + r = t * a := Nat.div_add_mod (t * a) m
  have hr_lt : r < m := Nat.mod_lt (t * a) (by omega)
  set r0 : ℕ := r % k
  set q0 : ℕ := r / k
  have hdiv_r : k * q0 + r0 = r := Nat.div_add_mod r k
  have hr0_lt : r0 < k := Nat.mod_lt r hk0
  have hr0_pos : 0 < r0 := Nat.pos_of_ne_zero fun h0 =>
    hndvd_k ⟨3 * q + q0, by dsimp only [m] at hdiv_ta; linarith⟩
  have hq0_le : q0 < 3 := by
    by_contra h
    have hle : 3 ≤ q0 := by omega
    have hmul : k * 3 ≤ k * q0 := Nat.mul_le_mul_left k hle
    omega
  -- Exact complement formula: (t * (3k - 3a)) % (3k) = 3k - 3*r0
  have hcomp_sum : t * (3 * k - 3 * a) + 3 * (t * a) = m * t := by
    have h1 : t * (3 * k - 3 * a) + t * (3 * a) = t * (3 * k) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    dsimp only [m]; linarith
  have h3a_pos : 0 < t * (3 * k - 3 * a) := by
    have ht0 : 0 < t := by omega
    exact Nat.mul_pos ht0 (by omega)
  have h3q_le : 3 * q + q0 + 1 ≤ t := by
    by_contra h
    have hle : t ≤ 3 * q + q0 := by omega
    have hmul : m * t ≤ m * (3 * q + q0) := Nat.mul_le_mul_left m hle
    have h3r : 3 * (t * a) = m * (3 * q + q0) + 3 * r0 := by
      calc 3 * (t * a) = 3 * (m * q + (k * q0 + r0)) := by rw [hdiv_r, hdiv_ta]
        _ = m * (3 * q + q0) + 3 * r0 := by dsimp only [m]; ring
    omega
  have hsplit3 : t * (3 * k - 3 * a) = m * (t - (3 * q + q0) - 1) + (m - 3 * r0) := by
    have h1 : m * (t - (3 * q + q0) - 1) + m * (3 * q + q0 + 1) = m * t := by
      rw [← Nat.mul_add]; congr 1; omega
    have h3r : 3 * (t * a) = m * (3 * q + q0) + 3 * r0 := by
      calc 3 * (t * a) = 3 * (m * q + (k * q0 + r0)) := by rw [hdiv_r, hdiv_ta]
        _ = m * (3 * q + q0) + 3 * r0 := by dsimp only [m]; ring
    have h2 : m * (3 * q + q0 + 1) = m * (3 * q + q0) + m := by ring
    omega
  have h3ka : (t * (3 * k - 3 * a)) % m = m - 3 * r0 := by
    rw [hsplit3, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  -- Compute (t * k) % m and (t * (2 * k)) % m depending on t % 3 ∈ {1, 2}
  have hka_eq : (t * (k + a)) % m = ((t * k) % m + r) % m := by
    rw [Nat.mul_add, Nat.add_mod]
  have h2ka_eq : (t * (2 * k + a)) % m = ((t * (2 * k)) % m + r) % m := by
    rw [Nat.mul_add, Nat.add_mod]
  have hsum3 : r + (t * (k + a)) % m + (t * (2 * k + a)) % m = m + 3 * r0 := by
    rcases ht_mod3 with ht1 | ht2
    · have htk : (t * k) % m = k := by
        have h1 : t * k = m * (t / 3) + k := by
          have : t = 3 * (t / 3) + 1 := by omega
          calc t * k = (3 * (t / 3) + 1) * k := by rw [← this]
            _ = m * (t / 3) + k := by dsimp only [m]; ring
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have ht2k : (t * (2 * k)) % m = 2 * k := by
        have h1 : t * (2 * k) = m * (2 * (t / 3)) + 2 * k := by
          have : t = 3 * (t / 3) + 1 := by omega
          calc t * (2 * k) = (3 * (t / 3) + 1) * (2 * k) := by rw [← this]
            _ = m * (2 * (t / 3)) + 2 * k := by dsimp only [m]; ring
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hka_eq, h2ka_eq, htk, ht2k]
      interval_cases q0
      · have h1 : k + r < m := by omega
        have h2 : 2 * k + r < m := by omega
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
      · have h1 : k + r < m := by omega
        have h2 : 2 * k + r = m * 1 + r0 := by omega
        rw [Nat.mod_eq_of_lt h1, h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
      · have h1 : k + r = m * 1 + r0 := by omega
        have h2 : 2 * k + r = m * 1 + (k + r0) := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
            h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    · have htk : (t * k) % m = 2 * k := by
        have h1 : t * k = m * (t / 3) + 2 * k := by
          have : t = 3 * (t / 3) + 2 := by omega
          calc t * k = (3 * (t / 3) + 2) * k := by rw [← this]
            _ = m * (t / 3) + 2 * k := by dsimp only [m]; ring
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have ht2k : (t * (2 * k)) % m = k := by
        have h1 : t * (2 * k) = m * (2 * (t / 3) + 1) + k := by
          have : t = 3 * (t / 3) + 2 := by omega
          calc t * (2 * k) = (3 * (t / 3) + 2) * (2 * k) := by rw [← this]
            _ = m * (2 * (t / 3) + 1) + k := by dsimp only [m]; ring
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hka_eq, h2ka_eq, htk, ht2k]
      interval_cases q0
      · have h1 : 2 * k + r < m := by omega
        have h2 : k + r < m := by omega
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
      · have h1 : 2 * k + r = m * 1 + r0 := by omega
        have h2 : k + r < m := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2]; omega
      · have h1 : 2 * k + r = m * 1 + (k + r0) := by omega
        have h2 : k + r = m * 1 + r0 := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
            h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
  rw [h3ka]; omega

end UniversalAllMShiodaQuads

/-! ============================================================================
    SECTION 2 — ALL-`k` NON-FERMAT 2-LOOP WEIGHTED THREEFOLD COVERING
                `X_{4(n+1)n}³ ⇢ Z_loop(n + 1)` IN `ℙ(1, 1, 2, 2, n + 1)`
    ============================================================================ -/

section UniversalNonFermatLoopFamily

private lemma loop2_fermat_identity {K : Type*} [Field K] (n : ℕ) (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (a ^ (2 * n + 1) / b) ^ (2 * n + 1) * (b ^ (2 * n + 1) / a) = a ^ (4 * (n + 1) * n) := by
  rw [div_pow, ← pow_mul]
  have hexp : (2 * n + 1) * (2 * n + 1) = 4 * (n + 1) * n + 1 := by ring
  rw [hexp, pow_succ]
  have hbn : b ^ (2 * n + 1) ≠ 0 := pow_ne_zero (2 * n + 1) hb
  field_simp [ha, hbn]

/-- **Theorem 3 (Universal All-`k` Non-Fermat 2-Loop Weighted Threefold Covering):**
    Over ANY field `K` (`y₀, y₁ ≠ 0`) and EVERY `n : ℕ` (`k = n + 1`), certifies the exact
    Shioda–Delsarte Fermat covering `X_{4(n+1)n}³ ⇢ Z_loop(n + 1)` for the infinite family
      `x₀^{2n+1} x₁ + x₁^{2n+1} x₀ + x₂^{n+1} + x₃^{n+1} + x₄² = 0` in `ℙ(1, 1, 2, 2, n + 1)`! -/
theorem universal_nonfermat_Zloop_covering_all_k {K : Type*} [Field K]
    (n : ℕ) (y0 y1 y2 y3 y4 : K) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    (y0 ^ (2 * n + 1) / y1) ^ (2 * n + 1) * (y1 ^ (2 * n + 1) / y0) +
    (y1 ^ (2 * n + 1) / y0) ^ (2 * n + 1) * (y0 ^ (2 * n + 1) / y1) +
    (y2 ^ (4 * n)) ^ (n + 1) +
    (y3 ^ (4 * n)) ^ (n + 1) +
    (y4 ^ (2 * (n + 1) * n)) ^ 2 =
      y0 ^ (4 * (n + 1) * n) + y1 ^ (4 * (n + 1) * n) +
      y2 ^ (4 * (n + 1) * n) + y3 ^ (4 * (n + 1) * n) + y4 ^ (4 * (n + 1) * n) := by
  have h2 : (y2 ^ (4 * n)) ^ (n + 1) = y2 ^ (4 * (n + 1) * n) := by
    rw [← pow_mul]; congr 1; ring
  have h3 : (y3 ^ (4 * n)) ^ (n + 1) = y3 ^ (4 * (n + 1) * n) := by
    rw [← pow_mul]; congr 1; ring
  have h4 : (y4 ^ (2 * (n + 1) * n)) ^ 2 = y4 ^ (4 * (n + 1) * n) := by
    rw [← pow_mul]; congr 1; ring
  rw [loop2_fermat_identity n y0 y1 hy0 hy1,
      loop2_fermat_identity n y1 y0 hy1 hy0, h2, h3, h4]

end UniversalNonFermatLoopFamily

/-! ============================================================================
    SECTION 3 — CONJUNCTIVE FUZZY-BRACKET DISCRETE-SEPARATION LOCK-IN &
                CAYLEY-SIGMOID MONOTONE RATIONAL FEEDBACK THEOREM
    ============================================================================ -/

section ConjunctiveFuzzyBracketLockIn

/-- Cayley-sigmoid multiplicative lift `g(u) = 1 + 4 u / (u + 1)` on `(0, ∞)`. -/
noncomputable def gCayley (u : ℝ) : ℝ := 1 + 4 * u / (u + 1)

/-- Induced rational group law `a ⊕_f b` on `(1, 5)`. -/
noncomputable def oplusF (a b : ℝ) : ℝ :=
  1 + 4 * (a - 1) * (b - 1) / ((a - 1) * (b - 1) + (5 - a) * (5 - b))

/-- **Theorem 4 (Conjunctive Fuzzy-Bracket Infinite-Bit Lock-In & Cayley-Sigmoid Feedback):**
    Over `ℝ`, certifies:
      1. **Floating-Point Tolerance:** if `|r_i - x*| ≤ ε_fp ≤ w_blur`, then `x* ∈ [r_i - w_blur, r_i + w_blur]`;
      2. **Conjunctive Bracket Tightening:** for any nonempty finite family `s` of valid brackets
         `[L i, U i]` containing `x*`, their conjunctive intersection `[sup' L, inf' U]` encloses `x*`
         and has width `≤ U i - L i` for every `i ∈ s`;
      3. **Discrete-Separation Infinite-Bit Lock-In:** if `x* = p / D` and `q₀ = p₀ / D` (`p, p₀ : ℤ`, `D > 0`)
         BOTH lie inside `[L_∩, U_∩]` with `U_∩ - L_∩ < 1 / D`, then `p = p₀` AND `x* = q₀` EXACTLY;
      4. **Monotone Cayley-Sigmoid Rational Feedback:** `gCayley` is strictly monotone on `(0, ∞)`
         and converts multiplication into `⊕_f` (`gCayley (u₁ * u₂) = oplusF (gCayley u₁) (gCayley u₂)`)! -/
theorem conjunctive_fuzzy_bracket_discrete_separation_lock_in
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (L U : ι → ℝ)
    (x_star r_fp eps_fp w_blur D u1 u2 : ℝ) (p p0 : ℤ)
    (hD : 0 < D) (hu1 : 0 < u1) (hu2 : 0 < u2) :
    let L_cap : ℝ := s.sup' hs L
    let U_cap : ℝ := s.inf' hs U
    -- 1. Floating-point inaccuracy absorbed cleanly when eps_fp <= w_blur
    (|r_fp - x_star| ≤ eps_fp → eps_fp ≤ w_blur →
      r_fp - w_blur ≤ x_star ∧ x_star ≤ r_fp + w_blur) ∧
    -- 2. Conjunctive intersection encloses x_star and tightens against every component bracket
    ((∀ i ∈ s, L i ≤ x_star ∧ x_star ≤ U i) →
      L_cap ≤ x_star ∧ x_star ≤ U_cap ∧ ∀ i ∈ s, U_cap - L_cap ≤ U i - L i) ∧
    -- 3. Discrete-separation infinite-bit lock-in (+0 Turing jumps!)
    (x_star = (p : ℝ) / D → L_cap ≤ x_star → x_star ≤ U_cap →
      L_cap ≤ (p0 : ℝ) / D → (p0 : ℝ) / D ≤ U_cap →
      U_cap - L_cap < 1 / D → p = p0 ∧ x_star = (p0 : ℝ) / D) ∧
    -- 4. Monotone Cayley-sigmoid rational feedback & multiplicative group law
    ((u1 ≤ u2 → gCayley u1 ≤ gCayley u2) ∧
     gCayley (u1 * u2) = oplusF (gCayley u1) (gCayley u2)) := by
  intro L_cap U_cap
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro hfp hw
    have hab := abs_le.mp hfp
    exact ⟨by linarith, by linarith⟩
  · intro hmem
    have hL : L_cap ≤ x_star := Finset.sup'_le hs L fun i hi => (hmem i hi).1
    have hU : x_star ≤ U_cap := Finset.le_inf' hs U fun i hi => (hmem i hi).2
    refine ⟨hL, hU, fun i hi => ?_⟩
    have h1 : L i ≤ L_cap := Finset.le_sup' L hi
    have h2 : U_cap ≤ U i := Finset.inf'_le U hi
    linarith
  · intro hx hLx hxU hLq hqU hgap
    have hdiff : |(p : ℝ) - (p0 : ℝ)| < 1 := by
      have hsub1 : (p : ℝ) / D - (p0 : ℝ) / D < 1 / D := by linarith
      have hsub2 : (p0 : ℝ) / D - (p : ℝ) / D < 1 / D := by linarith
      have hmul1 : ((p : ℝ) / D - (p0 : ℝ) / D) * D < (1 / D) * D :=
        mul_lt_mul_of_pos_right hsub1 hD
      have hmul2 : ((p0 : ℝ) / D - (p : ℝ) / D) * D < (1 / D) * D :=
        mul_lt_mul_of_pos_right hsub2 hD
      rw [sub_mul, div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne', one_div_mul_cancel hD.ne'] at hmul1 hmul2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hp_eq : p = p0 := by
      have hcast : ((p - p0 : ℤ) : ℝ) = (p : ℝ) - (p0 : ℝ) := by push_cast; ring
      rw [← hcast, ← Int.cast_abs] at hdiff
      have hlt1 : |(p - p0 : ℤ)| < 1 := by exact_mod_cast hdiff
      have hlt1' := abs_lt.mp hlt1
      omega
    exact ⟨hp_eq, by rw [hx, hp_eq]⟩
  · intro hle
    unfold gCayley
    have h1 : (0 : ℝ) < u1 + 1 := by linarith
    have h2 : (0 : ℝ) < u2 + 1 := by linarith
    have hdiv : 4 * u1 / (u1 + 1) ≤ 4 * u2 / (u2 + 1) := by
      rw [div_le_div_iff₀ h1 h2]; nlinarith
    linarith
  · unfold gCayley oplusF
    have h1 : u1 + 1 ≠ 0 := by linarith
    have h2 : u2 + 1 ≠ 0 := by linarith
    have h12 : u1 * u2 + 1 ≠ 0 := by nlinarith
    have ha1 : 1 + 4 * u1 / (u1 + 1) - 1 = 4 * u1 / (u1 + 1) := by ring
    have hb1 : 1 + 4 * u2 / (u2 + 1) - 1 = 4 * u2 / (u2 + 1) := by ring
    have ha5 : 5 - (1 + 4 * u1 / (u1 + 1)) = 4 / (u1 + 1) := by field_simp [h1]; ring
    have hb5 : 5 - (1 + 4 * u2 / (u2 + 1)) = 4 / (u2 + 1) := by field_simp [h2]; ring
    rw [ha1, hb1, ha5, hb5]
    field_simp [h1, h2, h12]

end ConjunctiveFuzzyBracketLockIn

end UniversalAllMShiodaQuadsInfiniteNonFermatLoopAndConjunctiveLockIn

#print axioms UniversalAllMShiodaQuadsInfiniteNonFermatLoopAndConjunctiveLockIn.universal_U1_even_shioda_quad_all_k_a
#print axioms UniversalAllMShiodaQuadsInfiniteNonFermatLoopAndConjunctiveLockIn.universal_U2_mult3_shioda_quad_all_k_a
#print axioms UniversalAllMShiodaQuadsInfiniteNonFermatLoopAndConjunctiveLockIn.universal_nonfermat_Zloop_covering_all_k
#print axioms UniversalAllMShiodaQuadsInfiniteNonFermatLoopAndConjunctiveLockIn.conjunctive_fuzzy_bracket_discrete_separation_lock_in
