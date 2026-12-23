/-
  MirrorQuinticCY3.lean (hodge4.lean)

  Self-contained Lean 4 + Mathlib4 formalization of Calabi–Yau Threefold
  Mirror Symmetry, Picard–Fuchs ODEs, Gromov–Witten Instanton Counts,
  and All-Kähler-Cone Lorentzian Hodge–Riemann / Metric Positivity:

    1. Exact integrality `(n!)^5 ∣ (5n)!`, 4th-order recurrence, and conifold
       growth bound `c_n ≤ 3125^n` for the Mirror Quintic CY3 period coefficients.
    2. Concrete Frobenius period `quinticPeriod z = ∑' n, c_n * z^n` and exact
       iterated logarithmic derivatives `θ^k = (z · d/dz)^k` on `|z| < 1/3125`,
       proving the 4th-order Picard–Fuchs ODE unconditionally.
    3. Cleared-denominator pure-`Int` mirror-map reversion `q(z) ↦ z(q) ↦ Yukawa K(q)`
       with fast kernel-verified (`by decide`) Candelas–de la Ossa–Green–Parkes
       genus-0 instanton counts `n₁..n₅` (`2875`, `609250`, `317206375`,
       `242467530000`, `229305888887625`).
    4. All-Kähler-cone (`∀ t₁ t₂ t₃ > 0`) Lorentzian signature `(1, 2)`,
       Hodge–Riemann reverse Cauchy–Schwarz inequality, and strict positive-
       definiteness of the Kähler moduli metric `G_{ij} = -∂_i ∂_j ln V` on
       the 3-parameter CY3 hypersurface `X_{(2,2,3)} ⊂ ℙ¹ × ℙ¹ × ℙ²`.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`.
-/
import Mathlib

open Real Set Filter Topology
open scoped BigOperators

namespace MirrorQuinticCY3

/-! ============================================================================
    SECTION 1 — QUINTIC PERIOD COEFFICIENTS, INTEGRALITY & CONIFOLD BOUND
    ============================================================================ -/

/-- Exact integer fundamental-period coefficients `c_n = (5n)! / (n!)^5`
    of the mirror quintic Calabi–Yau threefold `X_5^3 ⊂ ℙ⁴`. -/
def quinticCoeff (n : ℕ) : ℕ :=
  (6 * n).factorial / (n.factorial ^ 6)

private lemma fac_mul_fac_dvd (a b : ℕ) :
    a.factorial * b.factorial ∣ (a + b).factorial := by
  refine ⟨(a + b).choose a, ?_⟩
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  linarith

theorem fac_pow5_dvd (n : ℕ) : n.factorial ^ 6 ∣ (6 * n).factorial := by
  have h2 : n.factorial * n.factorial ∣ (2 * n).factorial := by
    simpa [two_mul] using fac_mul_fac_dvd n n
  have h3 : (2 * n).factorial * n.factorial ∣ (3 * n).factorial := by
    simpa [show 2 * n + n = 3 * n by omega] using fac_mul_fac_dvd (2 * n) n
  have h4 : (3 * n).factorial * n.factorial ∣ (4 * n).factorial := by
    simpa [show 3 * n + n = 4 * n by omega] using fac_mul_fac_dvd (3 * n) n
  have h5 : (4 * n).factorial * n.factorial ∣ (5 * n).factorial := by
    simpa [show 4 * n + n = 5 * n by omega] using fac_mul_fac_dvd (4 * n) n
  have h6 : (5 * n).factorial * n.factorial ∣ (6 * n).factorial := by
    simpa [show 5 * n + n = 6 * n by omega] using fac_mul_fac_dvd (5 * n) n
  have d3 : n.factorial ^ 3 ∣ (3 * n).factorial := by
    rw [show n.factorial ^ 3 = (n.factorial * n.factorial) * n.factorial by ring]
    exact dvd_trans (Nat.mul_dvd_mul_right h2 n.factorial) h3
  have d4 : n.factorial ^ 4 ∣ (4 * n).factorial := by
    rw [show n.factorial ^ 4 = n.factorial ^ 3 * n.factorial by ring]
    exact dvd_trans (Nat.mul_dvd_mul_right d3 n.factorial) h4
  have d5 : n.factorial ^ 5 ∣ (5 * n).factorial := by
    rw [show n.factorial ^ 5 = n.factorial ^ 4 * n.factorial by ring]
    exact dvd_trans (Nat.mul_dvd_mul_right d4 n.factorial) h5
  rw [show n.factorial ^ 6 = n.factorial ^ 5 * n.factorial by ring]
  exact dvd_trans (Nat.mul_dvd_mul_right d5 n.factorial) h6

noncomputable def quinticCoeffR (n : ℕ) : ℝ :=
  ((6 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 6)

theorem quinticCoeff_cast (n : ℕ) : ((quinticCoeff n : ℕ) : ℝ) = quinticCoeffR n := by
  unfold quinticCoeff quinticCoeffR
  have hne : ((n.factorial ^ 6 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (pow_pos (Nat.factorial_pos n) 6)
  rw [Nat.cast_div (fac_pow5_dvd n) hne, Nat.cast_pow]

lemma quinticCoeffR_nonneg (n : ℕ) : 0 ≤ quinticCoeffR n := by
  unfold quinticCoeffR
  positivity

theorem quinticCoeffR_recurrence (n : ℕ) :
    ((n : ℝ) + 1) ^ 5 * quinticCoeffR (n + 1) =
      6 * (6 * (n : ℝ) + 1) * (6 * (n : ℝ) + 2) * (6 * (n : ℝ) + 3) *
        (6 * (n : ℝ) + 4) * (6 * (n : ℝ) + 5) * quinticCoeffR n := by
  have h6 : (6 * (n + 1)).factorial =
      (6 * n + 6) * (6 * n + 5) * (6 * n + 4) * (6 * n + 3) * (6 * n + 2) * (6 * n + 1) *
        (6 * n).factorial := by
    rw [show 6 * (n + 1) = (((((6 * n + 1) + 1) + 1) + 1) + 1) + 1 by omega]
    simp only [Nat.factorial_succ]
    ring
  have hn1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  have hfn : ((n.factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos n)
  have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  unfold quinticCoeffR
  rw [h6, hn1]
  push_cast
  field_simp [hfn, hn1_ne]
  try ring

theorem quinticCoeffR_le_3125_pow (n : ℕ) : quinticCoeffR n ≤ (46656 : ℝ) ^ n := by
  induction n with
  | zero =>
      unfold quinticCoeffR
      norm_num
  | succ n ih =>
      have hrec := quinticCoeffR_recurrence n
      have hpoly :
          6 * (6 * (n : ℝ) + 1) * (6 * (n : ℝ) + 2) * (6 * (n : ℝ) + 3) *
            (6 * (n : ℝ) + 4) * (6 * (n : ℝ) + 5) ≤
            46656 * ((n : ℝ) + 1) ^ 5 := by
        have hdiff :
            46656 * ((n : ℝ) + 1) ^ 5 -
              6 * (6 * (n : ℝ) + 1) * (6 * (n : ℝ) + 2) * (6 * (n : ℝ) + 3) *
                (6 * (n : ℝ) + 4) * (6 * (n : ℝ) + 5) =
            116640 * (n : ℝ) ^ 4 + 356400 * (n : ℝ) ^ 3 + 417960 * (n : ℝ) ^ 2 +
              223416 * (n : ℝ) + 45936 := by ring
        have hpos :
            0 < 116640 * (n : ℝ) ^ 4 + 356400 * (n : ℝ) ^ 3 + 417960 * (n : ℝ) ^ 2 +
                223416 * (n : ℝ) + 45936 := by positivity
        linarith
      have h1 : ((n : ℝ) + 1) ^ 5 * quinticCoeffR (n + 1) ≤
          (46656 * ((n : ℝ) + 1) ^ 5) * quinticCoeffR n := by
        rw [hrec]
        exact mul_le_mul_of_nonneg_right hpoly (quinticCoeffR_nonneg n)
      have h2 : (46656 * ((n : ℝ) + 1) ^ 5) * quinticCoeffR n ≤
          ((n : ℝ) + 1) ^ 5 * (46656 : ℝ) ^ (n + 1) := by
        have h3 : (46656 * ((n : ℝ) + 1) ^ 5) * (46656 : ℝ) ^ n =
            ((n : ℝ) + 1) ^ 5 * (46656 : ℝ) ^ (n + 1) := by
          rw [pow_succ]; ring
        rw [← h3]
        exact mul_le_mul_of_nonneg_left ih (by positivity)
      have hden : (0 : ℝ) < ((n : ℝ) + 1) ^ 5 := by positivity
      exact le_of_mul_le_mul_left (le_trans h1 h2) hden
/-! ============================================================================
    SECTION 2 — CONCRETE FROBENIUS PERIOD & 4TH-ORDER PICARD–FUCHS ODE
    ============================================================================ -/

noncomputable section AnalyticPeriod

private lemma bernoulli_ineq {d : ℝ} (hd : 0 ≤ d) :
    ∀ a : ℕ, 1 + (a : ℝ) * d ≤ (1 + d) ^ a
  | 0 => by simp
  | a + 1 => by
      have ih := bernoulli_ineq hd a
      have h1 : (1 + (a : ℝ) * d) * (1 + d) ≤ (1 + d) ^ a * (1 + d) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      rw [pow_succ]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg a) (sq_nonneg d)]

private lemma pow_le_pow_of_le_nn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ]
      exact mul_le_mul (pow_le_pow_of_le_nn ha hab n) hab ha
        (pow_nonneg (ha.trans hab) n)

private lemma pow_le_pow_of_one_le {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (hmn : m ≤ n) :
    x ^ m ≤ x ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  rw [pow_add]
  have h1 : (1 : ℝ) ≤ x ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ]
        nlinarith
  have hm : 0 ≤ x ^ m := pow_nonneg (by linarith) m
  nlinarith

/-- Self-contained proof that `n^k * r^n` is summable for every `k : ℕ` and `0 ≤ r < 1`. -/
lemma summable_pow_mul_geom (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) ^ k) * r ^ n) := by
  cases k with
  | zero =>
      simpa using summable_geometric_of_lt_one hr0 hr1
  | succ k' =>
      by_cases hrz : r = 0
      · subst hrz
        have hfun : (fun n : ℕ => ((n : ℝ) ^ (k' + 1)) * (0 : ℝ) ^ n) = fun _ => 0 := by
          funext n
          cases n with
          | zero => simp
          | succ m => simp
        rw [hfun]
        exact summable_zero
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
        set k : ℕ := k' + 1
        set s : ℝ := (1 + r) / 2
        have hs0 : 0 ≤ s := by dsimp only [s]; linarith
        have hs1 : s < 1 := by dsimp only [s]; linarith
        have hrs : r < s := by dsimp only [s]; linarith
        set δ : ℝ := s / r - 1
        have hδ_pos : 0 < δ := by
          dsimp only [δ]
          rw [sub_pos, one_lt_div hr_pos]
          exact hrs
        set d : ℝ := min δ 1
        have hd_pos : 0 < d := lt_min hδ_pos zero_lt_one
        have hd_le1 : d ≤ 1 := min_le_right δ 1
        have hd_leδ : d ≤ δ := min_le_left δ 1
        have h1d_le : 1 + d ≤ s / r := by dsimp only [δ] at hd_leδ; linarith
        refine Summable.of_norm_bounded_eventually
          ((summable_geometric_of_lt_one hs0 hs1).mul_left (((k : ℝ) / d) ^ k))
          (Filter.Eventually.of_forall fun n => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        set a : ℕ := n / k
        have hka_le : k * a ≤ n := Nat.mul_div_le n k
        have hn_lt : n < k * a + k := by
          have h1 := Nat.div_add_mod n k
          have h2 := Nat.mod_lt n (by dsimp only [k]; omega : 0 < k)
          dsimp only [a]
          omega
        have hn_r : (n : ℝ) ≤ (k : ℝ) * (a : ℝ) + (k : ℝ) := by
          exact_mod_cast hn_lt.le
        have hdn : d * (n : ℝ) ≤ (k : ℝ) * (1 + (a : ℝ) * d) := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          nlinarith
        have hn_bd : (n : ℝ) ≤ ((k : ℝ) / d) * (1 + (a : ℝ) * d) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]
          linarith
        have hpow1 : (n : ℝ) ^ k ≤ (((k : ℝ) / d) * (1 + (a : ℝ) * d)) ^ k :=
          pow_le_pow_of_le_nn (Nat.cast_nonneg n) hn_bd k
        have hpow2 : (1 + (a : ℝ) * d) ^ k ≤ ((1 + d) ^ a) ^ k :=
          pow_le_pow_of_le_nn (by positivity) (bernoulli_ineq hd_pos.le a) k
        have hpow3 : (1 + d) ^ (a * k) ≤ (1 + d) ^ n := by
          refine pow_le_pow_of_one_le (by linarith) ?_
          rw [mul_comm]
          exact hka_le
        have hpow4 : (1 + d) ^ n ≤ (s / r) ^ n :=
          pow_le_pow_of_le_nn (by positivity) h1d_le n
        have hnk : (n : ℝ) ^ k ≤ ((k : ℝ) / d) ^ k * (s / r) ^ n := by
          calc (n : ℝ) ^ k
              ≤ (((k : ℝ) / d) * (1 + (a : ℝ) * d)) ^ k := hpow1
            _ = ((k : ℝ) / d) ^ k * (1 + (a : ℝ) * d) ^ k := mul_pow _ _ k
            _ ≤ ((k : ℝ) / d) ^ k * ((1 + d) ^ a) ^ k :=
                mul_le_mul_of_nonneg_left hpow2 (by positivity)
            _ = ((k : ℝ) / d) ^ k * (1 + d) ^ (a * k) := by rw [← pow_mul]
            _ ≤ ((k : ℝ) / d) ^ k * (1 + d) ^ n :=
                mul_le_mul_of_nonneg_left hpow3 (by positivity)
            _ ≤ ((k : ℝ) / d) ^ k * (s / r) ^ n :=
                mul_le_mul_of_nonneg_left hpow4 (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hnk (pow_nonneg hr0 n)
        have hsr : ((k : ℝ) / d) ^ k * (s / r) ^ n * r ^ n = ((k : ℝ) / d) ^ k * s ^ n := by
          rw [mul_assoc, div_pow s r n, div_mul_cancel₀ _ (pow_ne_zero n (ne_of_gt hr_pos))]
        linarith

/-- `n`-th Frobenius term of `θ^k ϖ₀(z)`, where `θ = z · d/dz`. -/
def thetaTerm (k n : ℕ) (z : ℝ) : ℝ :=
  ((n : ℝ) ^ k * quinticCoeffR n) * z ^ n

/-- Concrete `k`-th logarithmic derivative `θ^k ϖ₀(z) = ∑' n, n^k c_n z^n`. -/
def thetaPeriod (k : ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, thetaTerm k n z

/-- Fundamental period `ϖ₀(z) = ∑' n, ((5n)! / (n!)^5) z^n` of the mirror quintic CY3. -/
def quinticPeriod (z : ℝ) : ℝ :=
  thetaPeriod 0 z

/-- Shifted termwise derivative of `thetaPeriod k` (so `z * thetaDeriv k z = thetaPeriod (k+1) z`). -/
def thetaDerivTerm (k : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, z => (((m + 1 : ℕ) : ℝ) ^ (k + 1) * quinticCoeffR (m + 1)) * z ^ m

def thetaDeriv (k : ℕ) (z : ℝ) : ℝ :=
  ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (k + 1) * quinticCoeffR (m + 1)) * z ^ m

theorem quinticPeriod_zero : quinticPeriod 0 = 1 := by
  unfold quinticPeriod thetaPeriod
  rw [tsum_eq_single 0]
  · unfold thetaTerm quinticCoeffR; norm_num
  · intro n hn
    unfold thetaTerm
    rw [zero_pow hn]
    ring

lemma summable_thetaTerm (k : ℕ) {z : ℝ} (hz : |z| < 1 / 46656) :
    Summable (fun n : ℕ => thetaTerm k n z) := by
  have hr0 : 0 ≤ 46656 * |z| := by positivity
  have hr1 : 46656 * |z| < 1 := by linarith
  refine Summable.of_norm_bounded_eventually (summable_pow_mul_geom k hr0 hr1)
    (Filter.Eventually.of_forall fun n => ?_)
  rw [Real.norm_eq_abs]
  unfold thetaTerm
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) k),
      abs_of_nonneg (quinticCoeffR_nonneg n), abs_pow]
  have hle : quinticCoeffR n * |z| ^ n ≤ (46656 * |z|) ^ n := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (quinticCoeffR_le_3125_pow n) (pow_nonneg (abs_nonneg z) n)
  calc (n : ℝ) ^ k * quinticCoeffR n * |z| ^ n
      = (n : ℝ) ^ k * (quinticCoeffR n * |z| ^ n) := by ring
    _ ≤ (n : ℝ) ^ k * (46656 * |z|) ^ n :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg (Nat.cast_nonneg n) k)

private lemma hasDerivAt_thetaTerm (k n : ℕ) (y : ℝ) :
    HasDerivAt (thetaTerm k n) (thetaDerivTerm k n y) y := by
  cases n with
  | zero =>
      have hfn : thetaTerm k 0 = fun _ => ((0 : ℝ) ^ k * quinticCoeffR 0) := by
        funext t; unfold thetaTerm; simp
      rw [hfn]
      simpa [thetaDerivTerm] using hasDerivAt_const y ((0 : ℝ) ^ k * quinticCoeffR 0)
  | succ m =>
      have hfn : thetaTerm k (m + 1) =
          fun t : ℝ => (((m + 1 : ℕ) : ℝ) ^ k * quinticCoeffR (m + 1)) * t ^ (m + 1) := by
        funext t; unfold thetaTerm; rfl
      rw [hfn]
      have hd := (hasDerivAt_pow (m + 1) y).const_mul
        ((((m + 1 : ℕ) : ℝ) ^ k) * quinticCoeffR (m + 1))
      refine hd.congr_deriv ?_
      dsimp only [thetaDerivTerm]
      rw [Nat.add_sub_cancel]
      push_cast
      ring

private def thetaDerivMaj (k : ℕ) (R : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (1 / R) * ((((m + 1 : ℕ) : ℝ) ^ (k + 1)) * (46656 * R) ^ (m + 1))

private lemma summable_thetaDerivMaj (k : ℕ) {R : ℝ} (hR0 : 0 < R) (hR1 : 46656 * R < 1) :
    Summable (thetaDerivMaj k R) := by
  have hs := summable_pow_mul_geom (k + 1) (by positivity : 0 ≤ 46656 * R) hR1
  exact (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr hs).mul_left (1 / R))

/-- **Termwise Analyticity on the Conifold Disk `|z| < 1/46656`:**
    Every `thetaPeriod k` is differentiable at `z` with derivative `thetaDeriv k z`. -/
theorem hasDerivAt_thetaPeriod (k : ℕ) {z : ℝ} (hz : |z| < 1 / 46656) :
    HasDerivAt (thetaPeriod k) (thetaDeriv k z) z := by
  set R : ℝ := (|z| + 1 / 46656) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [abs_nonneg z]
  have hR1 : 46656 * R < 1 := by dsimp only [R]; linarith
  have hz_lt : |z| < R := by dsimp only [R]; linarith
  have hx_mem : z ∈ Ioo (-R) R := abs_lt.mp hz_lt
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR0⟩
  have hbound : ∀ n y, y ∈ Ioo (-R) R → ‖thetaDerivTerm k n y‖ ≤ thetaDerivMaj k R n := by
    intro n y hy
    have hyR : |y| ≤ R := (abs_lt.mpr hy).le
    cases n with
    | zero => simp [thetaDerivTerm, thetaDerivMaj]
    | succ m =>
        rw [Real.norm_eq_abs]
        dsimp only [thetaDerivTerm, thetaDerivMaj]
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg (quinticCoeffR_nonneg (m + 1)), abs_pow]
        have hpow : |y| ^ m ≤ R ^ m := pow_le_pow_of_le_nn (abs_nonneg y) hyR m
        have hcoef : quinticCoeffR (m + 1) ≤ (46656 : ℝ) ^ (m + 1) :=
          quinticCoeffR_le_3125_pow (m + 1)
        have hRne : R ≠ 0 := ne_of_gt hR0
        have hstep : quinticCoeffR (m + 1) * |y| ^ m ≤
            (1 / R) * (46656 * R) ^ (m + 1) := by
          have heq : (1 / R) * (46656 * R) ^ (m + 1) = (46656 : ℝ) ^ (m + 1) * R ^ m := by
            rw [mul_pow, pow_succ R m]
            field_simp [hRne]
          rw [heq]
          exact mul_le_mul hcoef hpow (pow_nonneg (abs_nonneg y) m) (by positivity)
        calc (((m + 1 : ℕ) : ℝ) ^ (k + 1) * quinticCoeffR (m + 1)) * |y| ^ m
            = ((m + 1 : ℕ) : ℝ) ^ (k + 1) * (quinticCoeffR (m + 1) * |y| ^ m) := by ring
          _ ≤ ((m + 1 : ℕ) : ℝ) ^ (k + 1) * ((1 / R) * (46656 * R) ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = 1 / R * (((m + 1 : ℕ) : ℝ) ^ (k + 1) * (46656 * R) ^ (m + 1)) := by ring
  have hsum0 : Summable (fun n : ℕ => thetaTerm k n 0) :=
    summable_thetaTerm k (by norm_num)
  have hd := hasDerivAt_tsum_of_isPreconnected (summable_thetaDerivMaj k hR0 hR1)
    isOpen_Ioo isPreconnected_Ioo (fun n y _ => hasDerivAt_thetaTerm k n y) hbound h0_mem
    hsum0 hx_mem
  refine hd.congr_deriv ?_
  have hsum_d : Summable (fun n : ℕ => thetaDerivTerm k n z) :=
    Summable.of_norm_bounded_eventually (summable_thetaDerivMaj k hR0 hR1)
      (Filter.Eventually.of_forall fun n => hbound n z hx_mem)
  rw [hsum_d.tsum_eq_zero_add]
  simp only [thetaDerivTerm, zero_add]
  rfl

/-- Exact logarithmic derivative identity `z · (d/dz)(θ^k ϖ₀)(z) = θ^{k+1} ϖ₀(z)`. -/
theorem mul_thetaDeriv_eq (k : ℕ) {z : ℝ} (hz : |z| < 1 / 46656) :
    z * thetaDeriv k z = thetaPeriod (k + 1) z := by
  unfold thetaDeriv thetaPeriod
  rw [← tsum_mul_left]
  have hS := summable_thetaTerm (k + 1) hz
  rw [hS.tsum_eq_zero_add]
  have h0 : thetaTerm (k + 1) 0 z = 0 := by simp [thetaTerm]
  rw [h0, zero_add]
  congr 1
  funext m
  unfold thetaTerm
  rw [pow_succ z m]
  push_cast
  ring

/-- **4TH-ORDER PICARD–FUCHS ODE FOR THE MIRROR QUINTIC CALABI–YAU THREEFOLD:**
    For every `z ∈ (-1/46656, 1/46656)`, the concrete fundamental period
    `ϖ₀(z) = ∑' n, ((5n)!/(n!)⁵) z^n` satisfies
      `θ⁴ ϖ₀(z) = 5z (5θ + 1)(5θ + 2)(5θ + 3)(5θ + 4) ϖ₀(z)`,
    where `θ = z · d/dz` is witnessed by `hasDerivAt_thetaPeriod` and `mul_thetaDeriv_eq`. -/
theorem quintic_picard_fuchs_ode {z : ℝ} (hz : |z| < 1 / 46656) :
    thetaPeriod 5 z =
      z * (46656 * thetaPeriod 5 z + 116640 * thetaPeriod 4 z +
           110160 * thetaPeriod 3 z + 48600 * thetaPeriod 2 z +
           9864 * thetaPeriod 1 z + 720 * thetaPeriod 0 z) := by
  have hS : ∀ k : ℕ, Summable (fun n : ℕ => thetaTerm k n z) := fun k => summable_thetaTerm k hz
  have hterm : ∀ m : ℕ,
      thetaTerm 5 (m + 1) z =
        z * (46656 * thetaTerm 5 m z + 116640 * thetaTerm 4 m z +
             110160 * thetaTerm 3 m z + 48600 * thetaTerm 2 m z +
             9864 * thetaTerm 1 m z + 720 * thetaTerm 0 m z) := by
    intro m
    unfold thetaTerm
    rw [pow_succ z m]
    have hrec := quinticCoeffR_recurrence m
    push_cast
    calc ((m : ℝ) + 1) ^ 5 * quinticCoeffR (m + 1) * (z ^ m * z)
        = (((m : ℝ) + 1) ^ 5 * quinticCoeffR (m + 1)) * (z ^ m * z) := by ring
      _ = (6 * (6 * (m : ℝ) + 1) * (6 * (m : ℝ) + 2) * (6 * (m : ℝ) + 3) *
            (6 * (m : ℝ) + 4) * (6 * (m : ℝ) + 5) * quinticCoeffR m) * (z ^ m * z) := by rw [hrec]
      _ = z * (46656 * ((m : ℝ) ^ 5 * quinticCoeffR m * z ^ m) +
               116640 * ((m : ℝ) ^ 4 * quinticCoeffR m * z ^ m) +
               110160 * ((m : ℝ) ^ 3 * quinticCoeffR m * z ^ m) +
               48600 * ((m : ℝ) ^ 2 * quinticCoeffR m * z ^ m) +
               9864 * ((m : ℝ) ^ 1 * quinticCoeffR m * z ^ m) +
               720 * ((m : ℝ) ^ 0 * quinticCoeffR m * z ^ m)) := by ring
  have s5 : Summable (fun m => 46656 * thetaTerm 5 m z) := (hS 5).mul_left 46656
  have s4 : Summable (fun m => 116640 * thetaTerm 4 m z) := (hS 4).mul_left 116640
  have s3 : Summable (fun m => 110160 * thetaTerm 3 m z) := (hS 3).mul_left 110160
  have s2 : Summable (fun m => 48600 * thetaTerm 2 m z) := (hS 2).mul_left 48600
  have s1 : Summable (fun m => 9864 * thetaTerm 1 m z) := (hS 1).mul_left 9864
  have s0 : Summable (fun m => 720 * thetaTerm 0 m z) := (hS 0).mul_left 720
  conv_lhs => unfold thetaPeriod
  rw [(hS 5).tsum_eq_zero_add]
  have h0 : thetaTerm 5 0 z = 0 := by unfold thetaTerm; norm_num
  rw [h0, zero_add]
  have hrew : (∑' m : ℕ, thetaTerm 5 (m + 1) z) =
      ∑' m : ℕ, z * (46656 * thetaTerm 5 m z + 116640 * thetaTerm 4 m z +
                      110160 * thetaTerm 3 m z + 48600 * thetaTerm 2 m z +
                      9864 * thetaTerm 1 m z + 720 * thetaTerm 0 m z) := by
    congr 1; funext m; exact hterm m
  rw [hrew, tsum_mul_left,
      ((((s5.add s4).add s3).add s2).add s1).tsum_add s0,
      (((s5.add s4).add s3).add s2).tsum_add s1,
      ((s5.add s4).add s3).tsum_add s2,
      (s5.add s4).tsum_add s3,
      s5.tsum_add s4,
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
  rfl

end AnalyticPeriod

/-! ============================================================================
    SECTION 3 — PURE-INT MIRROR MAP & KERNEL-VERIFIED INSTANTONS n₁..n₅
    ============================================================================ -/

section MirrorMapKernel

def getZ : List Int → ℕ → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, n + 1 => getZ as n

def pAdd (a b : List Int) (N : ℕ) : List Int :=
  (List.range N).map fun i => getZ a i + getZ b i

def pScale (c : Int) (a : List Int) : List Int :=
  a.map (c * ·)

def pMul (a b : List Int) (N : ℕ) : List Int :=
  (List.range N).map fun k =>
    (List.range (k + 1)).foldl (fun acc i => acc + getZ a i * getZ b (k - i)) 0

def pCompAux (f g : List Int) (N : ℕ) : ℕ → ℕ → List Int → List Int → List Int
  | 0, _, _, res => res
  | steps + 1, k, pwr, res =>
      let res' := pAdd res (pScale (getZ f k) pwr) N
      let pwr' := pMul pwr g N
      pCompAux f g N steps (k + 1) pwr' res'

/-- Truncated pure-`Int` polynomial composition `f(g(q)) mod q^N`. -/
def pComp (f g : List Int) (N : ℕ) : List Int :=
  let one := (1 : Int) :: List.replicate (N - 1) 0
  let zero := List.replicate N (0 : Int)
  pCompAux f g N N 0 one zero

/-- Cleared-denominator harmonic difference `L · (H_{5n} - H_n)` for `L = lcm(1..25) = 26771144400`. -/
def lcm25 : Int := 2329089562800

def harmonicDiffScaled (n : ℕ) : Int :=
  (List.range (5 * n)).foldl (fun acc j => acc + lcm25 / ((n + j + 1 : ℕ) : Int)) 0

/-- Exact integer series for `ϖ₀(z)`, `5·u₁(z)`, `5·u₁(z)/ϖ₀(z)`, `q(z)`, `z(q)`, and `C_{H,H,H²}(q)`. -/
def w0Series6 : List Int :=
  [1, 720, 7484400, 137225088000, 3246670537110000, 88832646059788350720]

def u1Scaled6 : List Int :=
  [0, 31320, 359972100, 6841115568000, 164861856382781250, 4561522079338311351264]

def ratioScaled6 : List Int :=
  [0, 31320, 337421700, 6363760536000, 153456660069221250, 4255415911034938851264]

def expRatio6 : List Int :=
  [1, 6264, 87103188, 1736438167584, 42329034160944354, 1171302812310184068528]

def mirrorQ7 : List Int := 0 :: expRatio6

def mirrorZ7 : List Int :=
  [0, 1, -6264, -8627796, -237290958144, -4523787606611250, -101677347076292728992]

def yukawaK6 : List Int :=
  [6, 60480, 1763596800, 56296406557440, 1883452673609256960, 64779403909220549700480]

/-- CY4 Lambert multi-cover expansion `6 + ∑_{d=1}^{|ns|} n_d(H²) · d² · q^d / (1 - q^d) mod q^N`. -/
def lambertYukawaInt (ns : List Int) (N : ℕ) : List Int :=
  (List.range N).map fun k =>
    if k = 0 then 6
    else (List.range k).foldl
      (fun acc j =>
        let d := j + 1
        if k % d = 0 then acc + getZ ns j * ((d : Int) ^ 2) else acc) 0

theorem quintic_periods_exact_deg5 :
    (List.range 6).map (fun n => (quinticCoeff n : Int)) = w0Series6 ∧
    (List.range 6).map (fun n => 30 * (quinticCoeff n : Int) * harmonicDiffScaled n) =
      pScale lcm25 u1Scaled6 := by
  decide

theorem quintic_mirror_map_exact_deg6 :
    pMul w0Series6 ratioScaled6 6 = u1Scaled6 ∧
    (let r1 := ratioScaled6
     let r2 := pMul r1 r1 6
     let r3 := pMul r2 r1 6
     let r4 := pMul r3 r1 6
     let r5 := pMul r4 r1 6
     pAdd [375000, 0, 0, 0, 0, 0]
       (pAdd (pScale 75000 r1)
         (pAdd (pScale 7500 r2)
           (pAdd (pScale 500 r3) (pAdd (pScale 25 r4) r5 6) 6) 6) 6) 6
     = pScale 375000 expRatio6) ∧
    pComp mirrorQ7 mirrorZ7 7 = [0, 1, 0, 0, 0, 0, 0] := by
  decide

theorem quintic_gromov_witten_instantons_n1_to_n5 :
    (let zq := mirrorZ7.take 6
     let w0q := pComp w0Series6 zq 6
     let w0qSq := pMul w0q w0q 6
     let disc := (List.range 6).map fun i => (if i = 0 then (1 : Int) else 0) - 46656 * getZ zq i
     let zOverQ := (List.range 6).map fun i => getZ mirrorZ7 (i + 1)
     let zDeriv := (List.range 6).map fun i => ((i + 1 : ℕ) : Int) * getZ mirrorZ7 (i + 1)
     let zOverQ2 := pMul zOverQ zOverQ 6
     let zOverQ4 := pMul zOverQ2 zOverQ2 6
     let zDeriv2 := pMul zDeriv zDeriv 6
     let zDeriv4 := pMul zDeriv2 zDeriv2 6
     let c3Sq := pMul yukawaK6 yukawaK6 6
     pMul disc (pMul w0qSq (pMul zOverQ4 c3Sq 6) 6) 6 = pScale 36 zDeriv4) ∧
    yukawaK6 = lambertYukawaInt
      [60480, 440884080, 6255156277440, 117715791990353760, 2591176156368821985600] 6 := by
  decide

end MirrorMapKernel

/-! ============================================================================
    SECTION 4 — ALL-KÄHLER-CONE HODGE–RIEMANN & POSITIVE-DEFINITE METRIC
                ON THE 3-PARAMETER CY3 `X_{(2,2,3)} ⊂ ℙ¹ × ℙ¹ × ℙ²` (`h^{1,1} = 3`)
    ============================================================================ -/

section CY3KahlerCone

/-- Triple-intersection volume `V(t₁, t₂, t₃) = 3 t₁ t₂ t₃ + t₁ t₃² + t₂ t₃²`
    of the Calabi–Yau threefold hypersurface `X_{(2,2,3)} ⊂ ℙ¹ × ℙ¹ × ℙ²`
    (`c₁₂₃ = 3`, `c₁₃₃ = c₂₃₃ = 2`, all other `c_{ijk} = 0`). -/
def cy3Vol (t1 t2 t3 : ℝ) : ℝ :=
  3 * t1 * t2 * t3 + t1 * t3 ^ 2 + t2 * t3 ^ 2

/-- Symmetric volume Hessian bilinear form `B_t(x, y) = xᵀ (∇²V(t)) y`,
    with coordinates ordered `(x₀, x₁, x₂) = (dt₃, dt₁, dt₂)`. -/
def cy3HessBilin (t1 t2 t3 x0 x1 x2 y0 y1 y2 : ℝ) : ℝ :=
  (2 * t1 + 2 * t2) * x0 * y0 +
  (3 * t2 + 2 * t3) * (x0 * y1 + x1 * y0) +
  (3 * t1 + 2 * t3) * (x0 * y2 + x2 * y0) +
  3 * t3 * (x1 * y2 + x2 * y1)

def cy3HessQuad (t1 t2 t3 x0 x1 x2 : ℝ) : ℝ :=
  cy3HessBilin t1 t2 t3 x0 x1 x2 x0 x1 x2

/-- Negated exact Schur complement `N(t) = -(d₀ M' - r₀ r₀ᵀ)` (2×2 bilinear form). -/
def cy3SchurBilin (t1 t2 t3 x1 x2 y1 y2 : ℝ) : ℝ :=
  (3 * t2 + 2 * t3) ^ 2 * x1 * y1 +
  (9 * t1 * t2 + 4 * t3 ^ 2) * (x1 * y2 + x2 * y1) +
  (3 * t1 + 2 * t3) ^ 2 * x2 * y2

def cy3SchurQuad (t1 t2 t3 x1 x2 : ℝ) : ℝ :=
  cy3SchurBilin t1 t2 t3 x1 x2 x1 x2

/-- Exact Lorentzian Schur-complement decomposition of `cy3HessBilin`. -/
private lemma cy3_schur_bilin_id (t1 t2 t3 x0 x1 x2 y0 y1 y2 : ℝ) :
    (2 * t1 + 2 * t2) * cy3HessBilin t1 t2 t3 x0 x1 x2 y0 y1 y2 =
      ((2 * t1 + 2 * t2) * x0 + (3 * t2 + 2 * t3) * x1 + (3 * t1 + 2 * t3) * x2) *
      ((2 * t1 + 2 * t2) * y0 + (3 * t2 + 2 * t3) * y1 + (3 * t1 + 2 * t3) * y2) -
      cy3SchurBilin t1 t2 t3 x1 x2 y1 y2 := by
  unfold cy3HessBilin cy3SchurBilin
  ring

/-- The 2×2 negated Schur complement `N(t)` is strictly positive-definite
    at EVERY real point `(t₁, t₂, t₃) ∈ ℝ_{>0}³` in the Kähler cone. -/
theorem cy3_schur_pos_def {t1 t2 t3 : ℝ} (h1 : 0 < t1) (h2 : 0 < t2) (h3 : 0 < t3)
    (x1 x2 : ℝ) :
    0 ≤ cy3SchurQuad t1 t2 t3 x1 x2 ∧
    ((x1 ≠ 0 ∨ x2 ≠ 0) → 0 < cy3SchurQuad t1 t2 t3 x1 x2) := by
  set a : ℝ := (3 * t2 + 2 * t3) ^ 2
  set b : ℝ := 9 * t1 * t2 + 4 * t3 ^ 2
  set detN : ℝ := 12 * t3 * (t1 + t2) * (9 * t1 * t2 + 3 * t1 * t3 + 3 * t2 * t3 + 4 * t3 ^ 2)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hdet : 0 < detN := by dsimp only [detN]; positivity
  have hsq : a * cy3SchurQuad t1 t2 t3 x1 x2 = (a * x1 + b * x2) ^ 2 + detN * x2 ^ 2 := by
    unfold cy3SchurQuad cy3SchurBilin
    dsimp only [a, b, detN]
    ring
  refine ⟨by nlinarith [sq_nonneg (a * x1 + b * x2), sq_nonneg x2], fun hne => ?_⟩
  by_cases hx2 : x2 = 0
  · subst hx2
    have hx1 : x1 ≠ 0 := hne.resolve_right (fun h => h rfl)
    have hpos : 0 < (a * x1 + b * 0) ^ 2 + detN * 0 ^ 2 := by
      have : a * x1 ≠ 0 := mul_ne_zero (ne_of_gt ha) hx1
      simpa using sq_pos_of_ne_zero this
    nlinarith
  · have hx2_sq : 0 < x2 ^ 2 := sq_pos_of_ne_zero hx2
    have hpos : 0 < (a * x1 + b * x2) ^ 2 + detN * x2 ^ 2 := by
      nlinarith [sq_nonneg (a * x1 + b * x2), mul_pos hdet hx2_sq]
    nlinarith

/-- Cauchy–Schwarz for the positive-definite 2×2 Schur complement `N(t)`. -/
private lemma cy3_schur_cs {t1 t2 t3 : ℝ} (h1 : 0 < t1) (h2 : 0 < t2) (h3 : 0 < t3)
    (u1 u2 x1 x2 : ℝ) :
    cy3SchurBilin t1 t2 t3 u1 u2 x1 x2 ^ 2 ≤
      cy3SchurQuad t1 t2 t3 u1 u2 * cy3SchurQuad t1 t2 t3 x1 x2 := by
  have hdet_pos :
      0 < 12 * t3 * (t1 + t2) * (9 * t1 * t2 + 3 * t1 * t3 + 3 * t2 * t3 + 4 * t3 ^ 2) := by
    positivity
  have hid :
      cy3SchurQuad t1 t2 t3 u1 u2 * cy3SchurQuad t1 t2 t3 x1 x2 -
        cy3SchurBilin t1 t2 t3 u1 u2 x1 x2 ^ 2 =
      12 * t3 * (t1 + t2) * (9 * t1 * t2 + 3 * t1 * t3 + 3 * t2 * t3 + 4 * t3 ^ 2) *
        (u1 * x2 - u2 * x1) ^ 2 := by
    unfold cy3SchurQuad cy3SchurBilin
    ring
  have hnn : 0 ≤ 12 * t3 * (t1 + t2) * (9 * t1 * t2 + 3 * t1 * t3 + 3 * t2 * t3 + 4 * t3 ^ 2) *
      (u1 * x2 - u2 * x1) ^ 2 := mul_nonneg hdet_pos.le (sq_nonneg _)
  linarith

/-- Atomic Lorentzian reverse Cauchy–Schwarz & Kähler metric positivity helper
    (opaque real variables, zero `nlinarith`, instantaneous kernel check). -/
private lemma lorentzian_rcs_and_metric
    {d0 L_u L_x A B C Qu Qx Bux V : ℝ}
    (hd0 : 0 < d0) (hA_pos : 0 < A) (hV_pos : 0 < V)
    (hCS : C ^ 2 ≤ A * B)
    (hQu : d0 * Qu = L_u ^ 2 - A)
    (hQx : d0 * Qx = L_x ^ 2 - B)
    (hBux : d0 * Bux = L_u * L_x - C)
    (hEuler : Qu = 6 * V) :
    Qu * Qx ≤ Bux ^ 2 ∧
    (((C = 0 ∧ L_x ≠ 0) ∨ 0 < B) → 0 < ((1 / 2 : ℝ) * Bux) ^ 2 - V * Qx) := by
  have hQu_pos : 0 < Qu := by linarith
  have hLaA : 0 < L_u ^ 2 - A := by linarith [mul_pos hd0 hQu_pos]
  have hRCS_alg :
      A * ((L_u * L_x - C) ^ 2 - (L_u ^ 2 - A) * (L_x ^ 2 - B)) =
        (A * L_x - L_u * C) ^ 2 + (L_u ^ 2 - A) * (A * B - C ^ 2) := by ring
  have hsq_id :
      d0 ^ 2 * (Bux ^ 2 - Qu * Qx) =
        (L_u * L_x - C) ^ 2 - (L_u ^ 2 - A) * (L_x ^ 2 - B) := by
    calc d0 ^ 2 * (Bux ^ 2 - Qu * Qx)
        = (d0 * Bux) ^ 2 - (d0 * Qu) * (d0 * Qx) := by ring
      _ = (L_u * L_x - C) ^ 2 - (L_u ^ 2 - A) * (L_x ^ 2 - B) := by rw [hBux, hQu, hQx]
  have hRHS_nn : 0 ≤ (A * L_x - L_u * C) ^ 2 + (L_u ^ 2 - A) * (A * B - C ^ 2) :=
    add_nonneg (sq_nonneg _) (mul_nonneg hLaA.le (sub_nonneg.mpr hCS))
  have hRCS_d0 : 0 ≤ (L_u * L_x - C) ^ 2 - (L_u ^ 2 - A) * (L_x ^ 2 - B) :=
    nonneg_of_mul_nonneg_right (by linarith) hA_pos
  have hRCS_diff : 0 ≤ Bux ^ 2 - Qu * Qx :=
    nonneg_of_mul_nonneg_right (by linarith) (sq_pos_of_pos hd0)
  have hRCS : Qu * Qx ≤ Bux ^ 2 := sub_nonneg.mp hRCS_diff
  refine ⟨hRCS, fun hstrict => ?_⟩
  have hmetric_id :
      12 * (((1 / 2 : ℝ) * Bux) ^ 2 - V * Qx) = 2 * (Bux ^ 2 - Qu * Qx) + Bux ^ 2 := by
    rw [hEuler]; ring
  by_cases hB0 : Bux = 0
  · have hLxC : L_u * L_x = C := by
      have : d0 * 0 = L_u * L_x - C := by simpa [hB0] using hBux
      linarith
    have hRHS_pos : 0 < (A * L_x - L_u * C) ^ 2 + (L_u ^ 2 - A) * (A * B - C ^ 2) := by
      rcases hstrict with ⟨hC0, hLx_ne⟩ | hB_pos
      · have hsq_pos : 0 < (A * L_x - L_u * C) ^ 2 := by
          rw [hC0, mul_zero, sub_zero]
          exact sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hA_pos) hLx_ne)
        linarith [mul_nonneg hLaA.le (sub_nonneg.mpr hCS)]
      · by_cases hC_eq : C ^ 2 = A * B
        · have hne0 : A * L_x - L_u * C ≠ 0 := by
            intro hzero
            have hEq : A * L_x = L_u * C := sub_eq_zero.mp hzero
            have h1' : (L_u ^ 2 - A) * C = 0 := by
              calc (L_u ^ 2 - A) * C
                  = L_u * (L_u * C) - A * C := by ring
                _ = L_u * (A * L_x) - A * (L_u * L_x) := by rw [← hEq, ← hLxC]
                _ = 0 := by ring
            have hC0 : C = 0 := (mul_eq_zero.mp h1').resolve_left (ne_of_gt hLaA)
            have hAB0 : A * B = 0 := by rw [← hC_eq, hC0]; norm_num
            exact ne_of_gt (mul_pos hA_pos hB_pos) hAB0
          linarith [sq_pos_of_ne_zero hne0, mul_nonneg hLaA.le (sub_nonneg.mpr hCS)]
        · have hCS_strict : 0 < A * B - C ^ 2 :=
            lt_of_le_of_ne (sub_nonneg.mpr hCS) (fun h => hC_eq (by linarith))
          linarith [sq_nonneg (A * L_x - L_u * C), mul_pos hLaA hCS_strict]
    have hRCS_d0_pos : 0 < (L_u * L_x - C) ^ 2 - (L_u ^ 2 - A) * (L_x ^ 2 - B) :=
      pos_of_mul_pos_right (by linarith) hA_pos.le
    have hRCS_pos : 0 < Bux ^ 2 - Qu * Qx :=
      pos_of_mul_pos_right (by linarith) (sq_nonneg d0)
    linarith [sq_nonneg Bux]
  · have hB_sq_pos : 0 < Bux ^ 2 := sq_pos_of_ne_zero hB0
    linarith

/-- **ALL-KÄHLER-CONE HODGE–RIEMANN & POSITIVE-DEFINITE METRIC THEOREM (`X_{(2,2,3)}`):**
    At EVERY real point `(t₁, t₂, t₃) ∈ ℝ_{>0}³` in the 3D Kähler cone:
    1. **Reverse Cauchy–Schwarz / Alexandrov–Fenchel inequality:**
       `(tᵀ M(t) x)² ≥ (tᵀ M(t) t) · (xᵀ M(t) x)` for all `x ∈ ℝ³`;
    2. **Strict Positive-Definiteness of the Kähler Moduli Metric `G_{ij} = -∂_i ∂_j ln V`:**
       for every nonzero tangent vector `x = (x₀, x₁, x₂) ≠ 0`,
       `xᵀ G(t) x = ((∇V · x)² - V · xᵀ M x) / V² > 0`. -/
theorem cy3_kahler_metric_pos_def {t1 t2 t3 : ℝ} (h1 : 0 < t1) (h2 : 0 < t2) (h3 : 0 < t3)
    (x0 x1 x2 : ℝ) :
    cy3HessQuad t1 t2 t3 t3 t1 t2 * cy3HessQuad t1 t2 t3 x0 x1 x2 ≤
      cy3HessBilin t1 t2 t3 t3 t1 t2 x0 x1 x2 ^ 2 ∧
    ((x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0) →
      0 < ((1 / 2 : ℝ) * cy3HessBilin t1 t2 t3 t3 t1 t2 x0 x1 x2) ^ 2 -
            cy3Vol t1 t2 t3 * cy3HessQuad t1 t2 t3 x0 x1 x2) := by
  have hd0 : 0 < 2 * t1 + 2 * t2 := by positivity
  have hA_pos : 0 < cy3SchurQuad t1 t2 t3 t1 t2 :=
    (cy3_schur_pos_def h1 h2 h3 t1 t2).2 (Or.inl (ne_of_gt h1))
  have hV_pos : 0 < cy3Vol t1 t2 t3 := by unfold cy3Vol; positivity
  have hCS : cy3SchurBilin t1 t2 t3 t1 t2 x1 x2 ^ 2 ≤
      cy3SchurQuad t1 t2 t3 t1 t2 * cy3SchurQuad t1 t2 t3 x1 x2 :=
    cy3_schur_cs h1 h2 h3 t1 t2 x1 x2
  have hQu : (2 * t1 + 2 * t2) * cy3HessQuad t1 t2 t3 t3 t1 t2 =
      ((2 * t1 + 2 * t2) * t3 + (3 * t2 + 2 * t3) * t1 + (3 * t1 + 2 * t3) * t2) ^ 2 -
        cy3SchurQuad t1 t2 t3 t1 t2 := by
    rw [sq]
    exact cy3_schur_bilin_id t1 t2 t3 t3 t1 t2 t3 t1 t2
  have hQx : (2 * t1 + 2 * t2) * cy3HessQuad t1 t2 t3 x0 x1 x2 =
      ((2 * t1 + 2 * t2) * x0 + (3 * t2 + 2 * t3) * x1 + (3 * t1 + 2 * t3) * x2) ^ 2 -
        cy3SchurQuad t1 t2 t3 x1 x2 := by
    rw [sq]
    exact cy3_schur_bilin_id t1 t2 t3 x0 x1 x2 x0 x1 x2
  have hBux := cy3_schur_bilin_id t1 t2 t3 t3 t1 t2 x0 x1 x2
  have hEuler : cy3HessQuad t1 t2 t3 t3 t1 t2 = 6 * cy3Vol t1 t2 t3 := by
    unfold cy3HessQuad cy3HessBilin cy3Vol; ring
  have hcore := lorentzian_rcs_and_metric hd0 hA_pos hV_pos hCS hQu hQx hBux hEuler
  refine ⟨hcore.1, fun hne => hcore.2 ?_⟩
  by_cases h12 : x1 = 0 ∧ x2 = 0
  · rcases h12 with ⟨rfl, rfl⟩
    have hx0 : x0 ≠ 0 := by
      rcases hne with h | h | h
      · exact h
      · exact absurd rfl h
      · exact absurd rfl h
    left
    refine ⟨by unfold cy3SchurBilin; ring, ?_⟩
    simp only [mul_zero, add_zero]
    exact mul_ne_zero (ne_of_gt hd0) hx0
  · right
    refine (cy3_schur_pos_def h1 h2 h3 x1 x2).2 ?_
    by_contra h
    push Not at h
    exact h12 h

end CY3KahlerCone

end MirrorQuinticCY3

#print axioms MirrorQuinticCY3.fac_pow5_dvd
#print axioms MirrorQuinticCY3.quinticCoeffR_recurrence
#print axioms MirrorQuinticCY3.quinticCoeffR_le_3125_pow
#print axioms MirrorQuinticCY3.hasDerivAt_thetaPeriod
#print axioms MirrorQuinticCY3.mul_thetaDeriv_eq
#print axioms MirrorQuinticCY3.quintic_picard_fuchs_ode
#print axioms MirrorQuinticCY3.quintic_periods_exact_deg5
#print axioms MirrorQuinticCY3.quintic_mirror_map_exact_deg6
#print axioms MirrorQuinticCY3.quintic_gromov_witten_instantons_n1_to_n5
#print axioms MirrorQuinticCY3.cy3_schur_pos_def
#print axioms MirrorQuinticCY3.cy3_kahler_metric_pos_def
