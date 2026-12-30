import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H2.R1.H1.R1.H1

/-!
# Exact Two-Tate Signed Binomial Inversion

Proves `OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1.H1` unconditionally:
for any `f : ℕ → ℕ` and `m : ℕ` such that the signed binomial transform
`U r = ∑ j ∈ range (r + 1), C(r, j) (-2)^(r - j) f j` is nonnegative for all `r ≤ m`,
we recover `f m = ∑ i ∈ range (m + 1), C(m, i) 2^i U(m - i)` by reindexing the
triangular sum, applying `Nat.choose_mul`, and collapsing `(2 + (-2))^(m - j) = 0`
for all `j < m`.
-/

open scoped BigOperators

theorem OMA.solution :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro f _ U m hpos
  suffices hZ : (f m : ℤ) =
      ∑ i ∈ Finset.range (m + 1),
        ((m.choose i : ℤ) * (2 : ℤ) ^ i * (Int.toNat (U (m - i)) : ℤ)) by
    exact_mod_cast hZ
  have hstrip : ∀ i ∈ Finset.range (m + 1),
      (Int.toNat (U (m - i)) : ℤ) = U (m - i) := by
    intro i _
    exact Int.toNat_of_nonneg (hpos (m - i) (Nat.sub_le m i))
  calc
    (f m : ℤ)
        = ∑ j ∈ Finset.range (m + 1),
            (f j : ℤ) * ((m.choose j : ℤ) * (2 + (-2) : ℤ) ^ (m - j)) := by
          rw [Finset.sum_eq_single m]
          · simp
          · intro j hj hjm
            have hlt : j < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjm
            have hne : m - j ≠ 0 := by omega
            simp [zero_pow hne]
          · intro hm
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
    _ = ∑ j ∈ Finset.range (m + 1),
          ∑ i ∈ Finset.range (m - j + 1),
            (m.choose j : ℤ) * ((m - j).choose i : ℤ) *
              (2 : ℤ) ^ i * (-2 : ℤ) ^ (m - j - i) * (f j : ℤ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [add_pow (2 : ℤ) (-2 : ℤ) (m - j), Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
    _ = ∑ i ∈ Finset.range (m + 1),
          ∑ j ∈ Finset.range (m - i + 1),
            (m.choose i : ℤ) * ((m - i).choose j : ℤ) *
              (2 : ℤ) ^ i * (-2 : ℤ) ^ (m - i - j) * (f j : ℤ) := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_nbij (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
            omega
          · intro p₁ _ p₂ _ h
            cases p₁; cases p₂
            simp only [Sigma.mk.injEq, heq_eq_eq] at h
            cases h.1; cases h.2; rfl
          · intro q hq
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
            refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
            omega
          · intro p hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            have hchoose : m.choose p.1 * (m - p.1).choose p.2 =
                m.choose p.2 * (m - p.2).choose p.1 := by
              have h1 : m.choose (p.1 + p.2) * (p.1 + p.2).choose p.1 =
                  m.choose p.1 * (m - p.1).choose p.2 := by
                simpa only [Nat.add_sub_cancel_left] using
                  (Nat.choose_mul (n := m) (k := p.1 + p.2) (s := p.1) (Nat.le_add_right p.1 p.2))
              have h2 : m.choose (p.1 + p.2) * (p.1 + p.2).choose p.2 =
                  m.choose p.2 * (m - p.2).choose p.1 := by
                simpa only [Nat.add_comm p.2 p.1, Nat.add_sub_cancel_right] using
                  (Nat.choose_mul (n := m) (k := p.2 + p.1) (s := p.2) (Nat.le_add_right p.2 p.1))
              have hsym : (p.1 + p.2).choose p.1 = (p.1 + p.2).choose p.2 := by
                simpa only [Nat.add_sub_cancel_left] using
                  (Nat.choose_symm (n := p.1 + p.2) (Nat.le_add_right p.1 p.2)).symm
              rw [← h1, ← h2, hsym]
            have hchooseZ : (m.choose p.1 : ℤ) * ((m - p.1).choose p.2 : ℤ) =
                (m.choose p.2 : ℤ) * ((m - p.2).choose p.1 : ℤ) := by
              exact_mod_cast hchoose
            have hsub : m - p.1 - p.2 = m - p.2 - p.1 := by omega
            rw [hchooseZ, hsub]
    _ = ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℤ) * (2 : ℤ) ^ i * U (m - i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          change _ = (m.choose i : ℤ) * (2 : ℤ) ^ i *
            ∑ j ∈ Finset.range (m - i + 1),
              ((m - i).choose j : ℤ) * (-2 : ℤ) ^ (m - i - j) * (f j : ℤ)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℤ) * (2 : ℤ) ^ i * (Int.toNat (U (m - i)) : ℤ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hstrip i hi]
