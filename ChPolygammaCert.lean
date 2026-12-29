import Mathlib

/-!
# Polygamma pole-ladder certificates & discharged Section 6 analysis layer

Upgrades `QcrPolygammaCert.lean` into a compiled Lean `v4.36.0` module under
`Proposal.ChPolygammaCert` and discharges the Section 6 infinite-series
obligations (`summable_polygamma`, `polygammaSeries_shift`) using only standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace CycleHesse.Polygamma

def poleLadder (a : ℚ) (ν : ℕ) (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (N + 1), 1 / (a + (k : ℚ)) ^ ν

private lemma range_split (f : ℕ → ℚ) (m n : ℕ) :
    ∑ k ∈ Finset.range (m + n), f k
      = (∑ k ∈ Finset.range m, f k) + ∑ r ∈ Finset.range n, f (m + r) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have e1 : m + (n + 1) = (m + n) + 1 := by omega
      rw [e1, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

theorem telescope (f : ℕ → ℚ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), f k) - (∑ k ∈ Finset.range (N + 1), f (k + 1))
      = f 0 - f (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
      have e1 : ∑ k ∈ Finset.range (n + 1 + 1), f k
          = (∑ k ∈ Finset.range (n + 1), f k) + f (n + 1) :=
        Finset.sum_range_succ f (n + 1)
      have e2 : ∑ k ∈ Finset.range (n + 1 + 1), f (k + 1)
          = (∑ k ∈ Finset.range (n + 1), f (k + 1)) + f (n + 1 + 1) :=
        Finset.sum_range_succ (fun k => f (k + 1)) (n + 1)
      rw [e1, e2]
      linarith

theorem ladder_shift (a : ℚ) (ν : ℕ) (N : ℕ) :
    poleLadder a ν N - poleLadder (a + 1) ν N
      = 1 / a ^ ν - 1 / (a + ((N + 1 : ℕ) : ℚ)) ^ ν := by
  have h2 : poleLadder (a + 1) ν N
      = ∑ k ∈ Finset.range (N + 1), (fun k : ℕ => 1 / (a + (k : ℚ)) ^ ν) (k + 1) := by
    simp only [poleLadder]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.cast_succ]
    ring
  rw [h2]
  simp only [poleLadder]
  simpa using telescope (fun k : ℕ => 1 / (a + (k : ℚ)) ^ ν) N

theorem sextic_dilation (a : ℚ) (ν : ℕ) (N : ℕ) :
    ∑ j ∈ Finset.range 6, poleLadder ((a + (j : ℚ)) / 6) ν N
      = 6 ^ ν * poleLadder a ν (6 * N + 5) := by
  induction N with
  | zero =>
      have e : (6 * 0 + 5 : ℕ) = 5 := by norm_num
      rw [e]
      have h0 : ∀ j ∈ Finset.range 6,
          poleLadder ((a + (j : ℚ)) / 6) ν 0 = 6 ^ ν * (1 / (a + (j : ℚ)) ^ ν) := by
        intro j _
        simp only [poleLadder, zero_add, Finset.range_one, Finset.sum_singleton,
          Nat.cast_zero, add_zero]
        rw [div_pow]
        field_simp
      rw [Finset.sum_congr rfl (fun j hj => h0 j hj), ← Finset.mul_sum]
      rfl
  | succ n ih =>
      have hsplit : ∀ j ∈ Finset.range 6,
          poleLadder ((a + (j : ℚ)) / 6) ν (n + 1)
            = poleLadder ((a + (j : ℚ)) / 6) ν n
              + 6 ^ ν / ((a + ((j + 6 * (n + 1) : ℕ) : ℚ)) ^ ν) := by
        intro j _
        simp only [poleLadder]
        rw [Finset.sum_range_succ]
        have hbase : ((a + (j : ℚ)) / 6 + ((n + 1 : ℕ) : ℚ))
            = (a + ((j + 6 * (n + 1) : ℕ) : ℚ)) / 6 := by
          push_cast; ring
        rw [hbase, div_pow]
        field_simp
      have hL : ∑ j ∈ Finset.range 6, poleLadder ((a + (j : ℚ)) / 6) ν (n + 1)
          = (∑ j ∈ Finset.range 6, poleLadder ((a + (j : ℚ)) / 6) ν n)
            + ∑ j ∈ Finset.range 6, 6 ^ ν / ((a + ((j + 6 * (n + 1) : ℕ) : ℚ)) ^ ν) := by
        rw [Finset.sum_congr rfl (fun j hj => hsplit j hj), Finset.sum_add_distrib]
      have hR : poleLadder a ν (6 * (n + 1) + 5)
          = poleLadder a ν (6 * n + 5)
            + ∑ r ∈ Finset.range 6, 1 / ((a + ((6 * n + 6 + r : ℕ) : ℚ)) ^ ν) := by
        have e0 : (6 * (n + 1) + 5) + 1 = (6 * n + 6) + 6 := by omega
        have e2 : Finset.range (6 * n + 5 + 1) = Finset.range (6 * n + 6) := rfl
        simp only [poleLadder]
        rw [e0, range_split (fun k : ℕ => 1 / (a + (k : ℚ)) ^ ν) (6 * n + 6) 6, e2]
      have hfin : ∑ j ∈ Finset.range 6, 6 ^ ν / ((a + ((j + 6 * (n + 1) : ℕ) : ℚ)) ^ ν)
          = ∑ r ∈ Finset.range 6, 6 ^ ν * (1 / ((a + ((6 * n + 6 + r : ℕ) : ℚ)) ^ ν)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hc : ((r + 6 * (n + 1) : ℕ) : ℚ) = ((6 * n + 6 + r : ℕ) : ℚ) := by
          push_cast; ring
        rw [hc]; ring
      rw [hL, hR, ih, hfin, ← Finset.mul_sum, ← mul_add]

theorem poleLadder_pos (a : ℚ) (N : ℕ) (ha : 0 < a) :
    0 < poleLadder a 2 N := by
  simp only [poleLadder]
  refine Finset.sum_pos (fun k _ => ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have h0 : (0 : ℚ) < a + (k : ℚ) := by
    have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    linarith
  exact div_pos zero_lt_one (pow_pos h0 2)

theorem poleLadder_one_sixth_zero : poleLadder (1 / 6 : ℚ) 2 0 = 36 := by
  simp only [poleLadder, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.cast_zero, add_zero]
  norm_num

theorem poleLadder_one_sixth_one : poleLadder (1 / 6 : ℚ) 2 1 = 36 + 36 / 49 := by
  simp only [poleLadder, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_zero, add_zero, zero_add]
  norm_num

theorem sextic_trigamma_orbit_lock_in
    (x16 x13 x12 x23 x56 pisq : ℚ)
    (h16 : (656514225221589 : ℚ) / 17592186044416 < x16 ∧
      x16 < (656514225221590 : ℚ) / 17592186044416)
    (h13 : (177603622859984 : ℚ) / 17592186044416 < x13 ∧
      x13 < (177603622859985 : ℚ) / 17592186044416)
    (h12 : (86813958404375 : ℚ) / 17592186044416 < x12 ∧
      x12 < (86813958404376 : ℚ) / 17592186044416)
    (h23 : (53900266218349 : ℚ) / 17592186044416 < x23 ∧
      x23 < (53900266218350 : ℚ) / 17592186044416)
    (h56 : (37997442013414 : ℚ) / 17592186044416 < x56 ∧
      x56 < (37997442013415 : ℚ) / 17592186044416)
    (hp : (173627916808750 : ℚ) / 17592186044416 < pisq ∧
      pisq < (173627916808751 : ℚ) / 17592186044416) :
    (-(1 : ℚ) / 68719476736 < x16 + x13 + x12 + x23 + x56 - (35 / 6) * pisq ∧
      x16 + x13 + x12 + x23 + x56 - (35 / 6) * pisq < (1 : ℚ) / 68719476736) := by
  constructor <;> linarith [h16.1, h16.2, h13.1, h13.2, h12.1, h12.2,
    h23.1, h23.2, h56.1, h56.2, hp.1, hp.2]

theorem reflection_pair_lock_in
    (x16 x56 pisq : ℚ)
    (h16 : (656514225221589 : ℚ) / 17592186044416 < x16 ∧
      x16 < (656514225221590 : ℚ) / 17592186044416)
    (h56 : (37997442013414 : ℚ) / 17592186044416 < x56 ∧
      x56 < (37997442013415 : ℚ) / 17592186044416)
    (hp : (173627916808750 : ℚ) / 17592186044416 < pisq ∧
      pisq < (173627916808751 : ℚ) / 17592186044416) :
    (-(1 : ℚ) / 1099511627776 < x16 + x56 - 4 * pisq ∧
      x16 + x56 - 4 * pisq < (1 : ℚ) / 1099511627776) := by
  constructor <;> linarith [h16.1, h16.2, h56.1, h56.2, hp.1, hp.2]

/-- Infinite pole-ladder series `∑' k, 1 / (a + k) ^ (m + 1)`. -/
noncomputable def polygammaSeries (m : ℕ) (a : ℝ) : ℝ :=
  ∑' k : ℕ, 1 / (a + (k : ℝ)) ^ (m + 1)

/-- **Discharged Section 6 Obligation (1):** Summability for `m ≥ 1`, `a > 0`. -/
theorem summable_polygamma (m : ℕ) (hm : 1 ≤ m) (a : ℝ) (ha : 0 < a) :
    Summable (fun k : ℕ => 1 / (a + (k : ℝ)) ^ (m + 1)) := by
  rw [← summable_nat_add_iff 1]
  have hdom : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hdom
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hle : ((k + 1 : ℕ) : ℝ) ≤ a + ((k + 1 : ℕ) : ℝ) := by linarith
  exact one_div_le_one_div_of_le (pow_pos hpos (m + 1)) (pow_le_pow_left₀ hpos.le hle (m + 1))

/-- **Discharged Section 6 Obligation (2):** Exact shift recurrence for `polygammaSeries`. -/
theorem polygammaSeries_shift (m : ℕ) (hm : 1 ≤ m) (a : ℝ) (ha : 0 < a) :
    polygammaSeries m a = 1 / a ^ (m + 1) + polygammaSeries m (a + 1) := by
  unfold polygammaSeries
  rw [Summable.tsum_eq_zero_add (summable_polygamma m hm a ha)]
  simp only [Nat.cast_zero, add_zero]
  congr 1
  refine tsum_congr fun k => ?_
  push_cast
  ring

end CycleHesse.Polygamma

#print axioms CycleHesse.Polygamma.sextic_dilation
#print axioms CycleHesse.Polygamma.sextic_trigamma_orbit_lock_in
#print axioms CycleHesse.Polygamma.summable_polygamma
#print axioms CycleHesse.Polygamma.polygammaSeries_shift
