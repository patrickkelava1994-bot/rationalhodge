import Mathlib

/-!
# All-Dimension Composite & Prime-Square Fermat Hodge Certificates via Pivot Remainders

Generalizes `FermatStickelbergerAllDim.lean` from trivial Stickelberger kernel (`rank = 0`)
to **arbitrary kernel rank `r ≥ 1`** using finite exact integer pivot-remainder certificates
`checkPivotCert m ts D pivots lam mu`:

1. **Finite Rational Permission ⇒ Unbounded All-Dimension Exclusion (`pivot_remainder_of_cert`)**:
   If `checkPivotCert m ts D pivots lam mu = true`, then in **every even dimension `n = 2ℓ`**,
   every Fermat Hodge character `γ` satisfies the exact integer locking equations
   `D * asym m γ a = ∑_j μ_{a,j} * asym m γ p_j`.
2. **All-Dimension Surface-Glue Completeness for Composite `m = 6, 8, 9`**:
   Defines `SurfaceGlueDerivable m` (vanishing pairs `[a, m - a]`, length-4 surface Hodge
   characters, Shioda `join`, Shioda `glue`, and permutations), proves soundness, and proves
   unconditionally across **ALL even dimensions**:
   * `fermat_6_allDim_surfaceGlue` (via `[1, 3, 4, 4]`, `[2, 2, 3, 5]`, and glued `[1, 1, 4, 4, 4, 4]`),
   * `fermat_8_allDim_surfaceGlue` (via `[2, 3, 4, 7]`, `[1, 4, 5, 6]`, and glued `[2, 3, 7, 2, 3, 7]`),
   * `fermat_9_allDim_surfaceGlue` (via `[1, 4, 6, 7]` and `[2, 3, 5, 8]`).
3. **Machine-Checked Innovation-Gate Jump at `m = 25 = 5²` and All-Dimension Pivot Reduction
   for `m = 25` and `m = 49 = 7²`**:
   * `m25_surface_mirror_symm`: **every** length-4 Hodge character of `X₂₅²` is mirror-symmetric
     (zero non-pair surface `(1,1)` classes).
   * `m25_fourfold_not_surfaceGlueDerivable`: `[1, 6, 11, 16, 20, 21]` on `X₂₅⁴` is a genuine
     Hodge character that is **provably NOT** `SurfaceGlueDerivable 25` — an irreducible
     Innovation-Gate jump!
   * `fermat_25_allDim_pivot_remainder`: across **every** even dimension, every Hodge character
     of `X₂₅^{2ℓ}` has all 12 mirror asymmetries unimodularly locked (`±1`) to just two pivots
     `(d₁₁, d₁₂)`.
   * `fermat_49_allDim_pivot_remainder`: across **every** even dimension, every Hodge character
     of `X₄₉^{2ℓ}` has all 24 mirror asymmetries unimodularly locked (`±1`) to just three pivots
     `(d₂₂, d₂₃, d₂₄)`.

Zero `sorry`, zero `native_decide`, zero custom axioms (`[propext, Classical.choice, Quot.sound]`).
-/

namespace FermatKalmarRemainderAllDim

open Finset

/-! ## Section 1. Core Definitions & General Pivot-Remainder Certificate Engine -/

def weightSum (m t : ℕ) (γ : List ℕ) : ℕ :=
  (γ.map fun a => (t * a) % m).sum

def IsHodgeChar (m : ℕ) (γ : List ℕ) : Prop :=
  (∀ a ∈ γ, 0 < a ∧ a < m) ∧ γ.length % 2 = 0 ∧
    ∀ t : ℕ, 0 < t → t < m → Nat.gcd t m = 1 → 2 * weightSum m t γ = γ.length * m

/-- Fast decidable checker for `IsHodgeChar m γ` (avoids slow `interval_cases` on large `m`). -/
def checkIsHodgeChar (m : ℕ) (γ : List ℕ) : Bool :=
  γ.all (fun a => decide (0 < a ∧ a < m)) &&
    decide (γ.length % 2 = 0) &&
    (List.range m).all fun t =>
      decide (t = 0) || decide (Nat.gcd t m ≠ 1) || decide (2 * weightSum m t γ = γ.length * m)

lemma isHodgeChar_of_check {m : ℕ} {γ : List ℕ} (h : checkIsHodgeChar m γ = true) :
    IsHodgeChar m γ := by
  simp only [checkIsHodgeChar, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨hmem, hlen⟩, hw⟩ := h
  refine ⟨hmem, hlen, fun t h0 ht hg => ?_⟩
  rcases hw t ht with (ht0 | hng) | hok
  · omega
  · exact absurd hg hng
  · exact hok

def pairJoin (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: ps => a :: (m - a) :: pairJoin m ps

def gform (m t b : ℕ) : ℤ := 2 * (((t * b) % m : ℕ) : ℤ) - m

def asym (m : ℕ) (γ : List ℕ) (a : ℕ) : ℤ := (γ.count a : ℤ) - (γ.count (m - a) : ℤ)

def rowLhs (m : ℕ) (ts : List ℕ) (row : List ℤ) (b : ℕ) : ℤ :=
  ((ts.zip row).map fun p => p.2 * gform m p.1 b).sum

def rowPairTerm (m : ℕ) (coeff : ℤ) (a b : ℕ) : ℤ :=
  coeff * ((if b = a then 1 else 0) - (if b = m - a then 1 else 0))

def rowPivotTarget (m : ℕ) (D : ℤ) (pivots : List ℕ) (muRow : List ℤ) (a b : ℕ) : ℤ :=
  rowPairTerm m D a b - ((pivots.zip muRow).map fun p => rowPairTerm m p.2 p.1 b).sum

def checkPivotRow (m : ℕ) (ts : List ℕ) (D : ℤ) (pivots : List ℕ)
    (lamRow muRow : List ℤ) (a : ℕ) : Bool :=
  (List.range m).all fun b =>
    decide (b = 0) || decide (rowLhs m ts lamRow b = rowPivotTarget m D pivots muRow a b)

def checkPivotCert (m : ℕ) (ts : List ℕ) (D : ℤ) (pivots : List ℕ)
    (lam : List (List ℤ)) (mu : List (List ℤ)) : Bool :=
  decide (D ≠ 0) &&
    ts.all (fun t => decide (0 < t ∧ t < m ∧ Nat.gcd t m = 1)) &&
    pivots.all (fun p => decide (1 ≤ p ∧ 2 * p < m)) &&
    (List.range ((m - 1) / 2)).all fun i =>
      checkPivotRow m ts D pivots (lam.getD i []) (mu.getD i []) (i + 1)

lemma weightSum_cons (m t x : ℕ) (xs : List ℕ) :
    weightSum m t (x :: xs) = (t * x) % m + weightSum m t xs := by
  simp [weightSum]

lemma weightSum_append (m t : ℕ) (xs ys : List ℕ) :
    weightSum m t (xs ++ ys) = weightSum m t xs + weightSum m t ys := by
  simp [weightSum, List.map_append, List.sum_append]

lemma sum_gform (m t : ℕ) (γ : List ℕ) :
    (γ.map (gform m t)).sum = 2 * (weightSum m t γ : ℤ) - (γ.length : ℤ) * m := by
  induction γ with
  | nil => simp [weightSum]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, weightSum_cons, List.length_cons]
    simp only [gform]; push_cast; ring

lemma sum_map_eq_sum_count (f : ℕ → ℤ) (m : ℕ) :
    ∀ γ : List ℕ, (∀ a ∈ γ, a < m) →
      (γ.map f).sum = ∑ b ∈ range m, (γ.count b : ℤ) * f b
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x < m := h x (by simp)
    have ih := sum_map_eq_sum_count f m xs (fun a ha => h a (by simp [ha]))
    rw [List.map_cons, List.sum_cons, ih]
    have hsplit : ∀ b ∈ range m, ((x :: xs).count b : ℤ) * f b =
        (xs.count b : ℤ) * f b + (if x = b then f b else 0) := by
      intro b _
      rw [List.count_cons]
      by_cases hxb : x = b
      · subst hxb; simp; ring
      · simp [hxb]
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_ite_eq, if_pos (mem_range.mpr hx)]; ring

lemma swap_sum_pair (s : Finset ℕ) (c : ℕ → ℤ) (G : ℕ → ℕ → ℤ) (l : List (ℕ × ℤ)) :
    ∑ b ∈ s, c b * (l.map fun p => p.2 * G p.1 b).sum =
      (l.map fun p => p.2 * ∑ b ∈ s, c b * G p.1 b).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih, mul_sum]
    congr 1
    exact sum_congr rfl fun b _ => by ring

lemma sum_rowPairTerm (m : ℕ) (c : ℕ → ℤ) (coeff : ℤ) {a : ℕ} (ha1 : 1 ≤ a) (ha : 2 * a < m) :
    ∑ b ∈ range m, c b * rowPairTerm m coeff a b = coeff * (c a - c (m - a)) := by
  have hne : a ≠ m - a := by omega
  have hsplit : ∀ b ∈ range m, c b * rowPairTerm m coeff a b =
      coeff * (if a = b then c b else 0) - coeff * (if m - a = b then c b else 0) := by
    intro b _
    simp only [rowPairTerm]
    by_cases h1 : b = a
    · subst h1; simp only [if_true, hne, hne.symm, if_false]; ring
    · by_cases h2 : b = m - a
      · subst h2; simp only [if_true, hne, hne.symm, if_false]; ring
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_eq, sum_ite_eq,
    if_pos (mem_range.mpr (by omega)), if_pos (mem_range.mpr (by omega))]
  ring

lemma sum_pivot_terms (m : ℕ) (c : ℕ → ℤ) (l : List (ℕ × ℤ))
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ 2 * p.1 < m) :
    ∑ b ∈ range m, c b * (l.map fun p => rowPairTerm m p.2 p.1 b).sum =
      (l.map fun p => p.2 * (c p.1 - c (m - p.1))).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    have ih' := ih (fun q hq => hl q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih']
    rw [sum_rowPairTerm m c p.2 hp.1 hp.2]

lemma hodge_count_eq {m : ℕ} {γ : List ℕ} (hγ : IsHodgeChar m γ) {t : ℕ} (h0 : 0 < t)
    (ht : t < m) (hg : Nat.gcd t m = 1) :
    ∑ b ∈ range m, (γ.count b : ℤ) * gform m t b = 0 := by
  rw [← sum_map_eq_sum_count _ m γ (fun a ha => (hγ.1 a ha).2), sum_gform]
  have hz : (2 * weightSum m t γ : ℤ) = (γ.length * m : ℕ) := by exact_mod_cast hγ.2.2 t h0 ht hg
  push_cast at hz; linarith

theorem pivot_row_of_cert {m : ℕ} {ts : List ℕ} {D : ℤ} {pivots : List ℕ}
    {lamRow muRow : List ℤ}
    (hts : ts.all (fun t => decide (0 < t ∧ t < m ∧ Nat.gcd t m = 1)) = true)
    (hpivs : pivots.all (fun p => decide (1 ≤ p ∧ 2 * p < m)) = true)
    (_hD : D ≠ 0)
    {a : ℕ} (hrow : checkPivotRow m ts D pivots lamRow muRow a = true)
    {γ : List ℕ} (hγ : IsHodgeChar m γ) (ha1 : 1 ≤ a) (ha : 2 * a < m) :
    D * asym m γ a = ((pivots.zip muRow).map fun p => p.2 * asym m γ p.1).sum := by
  simp only [List.all_eq_true, decide_eq_true_eq] at hts hpivs
  simp only [checkPivotRow, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at hrow
  set c : ℕ → ℤ := fun b => (γ.count b : ℤ)
  have hc0 : c 0 = 0 := by
    simp only [c, Nat.cast_eq_zero, List.count_eq_zero]
    intro h0; exact absurd (hγ.1 0 h0).1 (lt_irrefl 0)
  have hLR : ∑ b ∈ range m, c b * rowLhs m ts lamRow b =
      ∑ b ∈ range m, c b * rowPivotTarget m D pivots muRow a b := by
    refine sum_congr rfl fun b hb => ?_
    rcases hrow b (mem_range.mp hb) with h | h
    · rw [h, hc0]; ring
    · rw [h]
  have hL0 : ∑ b ∈ range m, c b * rowLhs m ts lamRow b = 0 := by
    simp only [rowLhs]
    rw [swap_sum_pair]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t0, ht0, hg0⟩ := hts p.1 (List.of_mem_zip hp).1
    rw [hodge_count_eq hγ t0 ht0 hg0, mul_zero]
  have hR : ∑ b ∈ range m, c b * rowPivotTarget m D pivots muRow a b =
      D * (c a - c (m - a)) -
        ((pivots.zip muRow).map fun p => p.2 * (c p.1 - c (m - p.1))).sum := by
    have hsplit : ∀ b ∈ range m, c b * rowPivotTarget m D pivots muRow a b =
        c b * rowPairTerm m D a b -
          c b * ((pivots.zip muRow).map fun p => rowPairTerm m p.2 p.1 b).sum := by
      intro b _; simp only [rowPivotTarget, mul_sub]
    rw [sum_congr rfl hsplit, sum_sub_distrib, sum_rowPairTerm m c D ha1 ha,
      sum_pivot_terms m c _ (fun p hp => hpivs p.1 (List.of_mem_zip hp).1)]
  rw [hL0, hR] at hLR
  exact sub_eq_zero.mp hLR.symm

/-- **Master General-Rank Pivot-Remainder Theorem.** -/
theorem pivot_remainder_of_cert {m : ℕ} {ts : List ℕ} {D : ℤ} {pivots : List ℕ}
    {lam mu : List (List ℤ)} (hcert : checkPivotCert m ts D pivots lam mu = true)
    {γ : List ℕ} (hγ : IsHodgeChar m γ) {a : ℕ} (ha1 : 1 ≤ a) (ha : 2 * a < m) :
    D * asym m γ a =
      ((pivots.zip (mu.getD (a - 1) [])).map fun p => p.2 * asym m γ p.1).sum := by
  simp only [checkPivotCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hcert
  obtain ⟨⟨⟨hD, hts⟩, hpivs⟩, hrows⟩ := hcert
  have hrow := hrows (a - 1) (by omega)
  have ha' : a - 1 + 1 = a := by omega
  rw [ha'] at hrow
  exact pivot_row_of_cert (List.all_eq_true.mpr fun t ht => decide_eq_true (hts t ht))
    (List.all_eq_true.mpr fun p hp => decide_eq_true (hpivs p hp))
    hD hrow hγ ha1 ha

/-! ## Section 2. Mirror Symmetry ⇒ Pair Join & Shioda Surface-Glue Derivability -/

def pairList (m : ℕ) (γ : List ℕ) : List ℕ :=
  γ.filter (fun x => decide (2 * x < m)) ++
    (if 2 * (m / 2) = m then List.replicate (γ.count (m / 2) / 2) (m / 2) else [])

def midRem (m : ℕ) (γ : List ℕ) : ℕ :=
  if 2 * (m / 2) = m then γ.count (m / 2) % 2 else 0

lemma pairJoin_length (m : ℕ) (ps : List ℕ) : (pairJoin m ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons a ps ih => simp [pairJoin, ih]; ring

lemma pairJoin_mem {m : ℕ} {ps : List ℕ} (hps : ∀ a ∈ ps, 0 < a ∧ a < m) :
    ∀ x ∈ pairJoin m ps, 0 < x ∧ x < m := by
  induction ps with
  | nil => simp [pairJoin]
  | cons a ps ih =>
    have ha := hps a (by simp)
    have ih' := ih (fun x hx => hps x (by simp [hx]))
    intro x hx
    simp only [pairJoin, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ha
    · omega
    · exact ih' x hx

lemma pairJoin_count {m : ℕ} {ps : List ℕ} (hps : ∀ a ∈ ps, 0 < a ∧ a < m) {y : ℕ}
    (_hy0 : 0 < y) (hym : y < m) :
    (pairJoin m ps).count y = ps.count y + ps.count (m - y) := by
  induction ps with
  | nil => simp [pairJoin]
  | cons a ps ih =>
    have ha := hps a (by simp)
    have ih' := ih (fun x hx => hps x (by simp [hx]))
    simp only [pairJoin, List.count_cons, ih', beq_iff_eq]
    split_ifs <;> omega

lemma count_filter_ite (p : ℕ → Bool) (z : ℕ) :
    ∀ l : List ℕ, (l.filter p).count z = if p z then l.count z else 0
  | [] => by simp
  | x :: xs => by
    have ih := count_filter_ite p z xs
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx, List.count_cons, List.count_cons, ih]
      by_cases hxz : x = z
      · subst hxz; simp [hx]
      · simp [hxz]
    · rw [List.filter_cons_of_neg hx, ih, List.count_cons]
      by_cases hxz : x = z
      · subst hxz; simp [hx]
      · simp [hxz]

lemma pairList_mem {m : ℕ} (hm : 2 ≤ m) {γ : List ℕ} (hγ : ∀ a ∈ γ, 0 < a ∧ a < m) :
    ∀ a ∈ pairList m γ, 0 < a ∧ 2 * a ≤ m := by
  intro a ha
  simp only [pairList, List.mem_append, List.mem_filter, decide_eq_true_eq] at ha
  rcases ha with ⟨ha, h2⟩ | ha
  · exact ⟨(hγ a ha).1, h2.le⟩
  · split_ifs at ha with hev
    · have := List.eq_of_mem_replicate ha; omega
    · simp at ha

lemma perm_pairJoin_of_mirror {m : ℕ} (hm : 2 ≤ m) {γ : List ℕ}
    (hγ : IsHodgeChar m γ) (hmir : ∀ a, 1 ≤ a → 2 * a < m → asym m γ a = 0) :
    ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ m) ∧ γ.Perm (pairJoin m ps) := by
  have hmir' : ∀ a, 1 ≤ a → 2 * a < m → γ.count a = γ.count (m - a) := by
    intro a ha1 ha
    have h := hmir a ha1 ha
    dsimp only [asym] at h
    exact_mod_cast sub_eq_zero.mp h
  have hps : ∀ a ∈ pairList m γ, 0 < a ∧ a < m := fun a ha => by
    have := pairList_mem hm hγ.1 a ha; omega
  have hperm : γ.Perm (pairJoin m (pairList m γ) ++ List.replicate (midRem m γ) (m / 2)) := by
    rw [List.perm_iff_count]
    intro y
    rw [List.count_append, List.count_replicate]
    by_cases hy : 0 < y ∧ y < m
    · rw [pairJoin_count hps hy.1 hy.2]
      simp only [pairList, midRem, List.count_append, count_filter_ite, decide_eq_true_eq]
      by_cases hev : 2 * (m / 2) = m
      · simp only [hev, if_true, List.count_replicate, beq_iff_eq]
        by_cases h1 : 2 * y < m
        · have h2 : ¬ 2 * (m - y) < m := by omega
          simp only [h1, h2, if_true, if_false]; split_ifs <;> omega
        · by_cases h3 : 2 * y = m
          · have hk : m / 2 = y := by omega
            have hk' : m - y = y := by omega
            simp only [h1, if_false, hk, hk', if_true]; omega
          · have h2 : 2 * (m - y) < m := by omega
            have hmy := hmir' (m - y) (by omega) h2
            rw [Nat.sub_sub_self hy.2.le] at hmy
            simp only [h1, h2, if_true, if_false]; split_ifs <;> omega
      · simp only [hev, if_false, List.count_nil, add_zero]
        by_cases h1 : 2 * y < m
        · have h2 : ¬ 2 * (m - y) < m := by omega
          simp [h1, h2]
        · have h2 : 2 * (m - y) < m := by omega
          have hmy := hmir' (m - y) (by omega) h2
          rw [Nat.sub_sub_self hy.2.le] at hmy
          simp [h1, h2, hmy]
    · have hγy : γ.count y = 0 := List.count_eq_zero.mpr fun hm' => hy (hγ.1 y hm')
      have hpj : (pairJoin m (pairList m γ)).count y = 0 :=
        List.count_eq_zero.mpr fun hm' => hy (pairJoin_mem hps y hm')
      rw [hγy, hpj]; simp only [midRem, beq_iff_eq]; split_ifs <;> omega
  have hlen := hperm.length_eq
  rw [List.length_append, List.length_replicate, pairJoin_length] at hlen
  have hr : midRem m γ = 0 := by
    have hlt : midRem m γ < 2 := by
      simp only [midRem]; split_ifs
      · exact Nat.mod_lt _ (by norm_num)
      · norm_num
    have := hγ.2.1; omega
  exact ⟨pairList m γ, pairList_mem hm hγ.1, by rwa [hr, List.replicate_zero, List.append_nil] at hperm⟩

lemma pair_weight {m t a : ℕ} (ht : Nat.gcd t m = 1) (ha0 : 0 < a) (ham : a < m) :
    (t * a) % m + (t * (m - a)) % m = m := by
  have hm : 0 < m := by omega
  have h1 : ((t * a) % m + (t * (m - a)) % m) % m = 0 := by
    rw [← Nat.add_mod, ← Nat.mul_add, Nat.add_sub_cancel' ham.le, Nat.mul_mod_left]
  have h2 : (t * a) % m ≠ 0 := by
    intro h0
    have hdvd : m ∣ t * a := Nat.dvd_of_mod_eq_zero h0
    have hcop : Nat.Coprime m t := by rw [Nat.coprime_comm]; exact ht
    exact absurd (Nat.le_of_dvd ha0 (hcop.dvd_of_dvd_mul_left hdvd)) (by omega)
  have hlt1 := Nat.mod_lt (t * a) hm
  have hlt2 := Nat.mod_lt (t * (m - a)) hm
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero h1
  rcases j with _ | _ | j
  · omega
  · omega
  · nlinarith

/-- Shioda derivability from vanishing pairs (`n = 0`) and length-4 surface Hodge classes
    (`n = 2`, algebraic by Lefschetz `(1,1)`), closed under `join`, `glue`, and permutation. -/
inductive SurfaceGlueDerivable (m : ℕ) : List ℕ → Prop
  | nil : SurfaceGlueDerivable m []
  | pair {a : ℕ} (ha0 : 0 < a) (ham : a < m) : SurfaceGlueDerivable m [a, m - a]
  | surface {γ : List ℕ} (hγ : IsHodgeChar m γ) (hlen : γ.length = 4) : SurfaceGlueDerivable m γ
  | join {γ₁ γ₂ : List ℕ} :
      SurfaceGlueDerivable m γ₁ → SurfaceGlueDerivable m γ₂ → SurfaceGlueDerivable m (γ₁ ++ γ₂)
  | glue {a : ℕ} {γ₁ γ₂ : List ℕ} :
      SurfaceGlueDerivable m (a :: γ₁) → SurfaceGlueDerivable m ((m - a) :: γ₂) →
      SurfaceGlueDerivable m (γ₁ ++ γ₂)
  | perm {γ₁ γ₂ : List ℕ} :
      γ₁.Perm γ₂ → SurfaceGlueDerivable m γ₁ → SurfaceGlueDerivable m γ₂

lemma pairJoin_surfaceGlueDerivable {m : ℕ} {ps : List ℕ}
    (hps : ∀ a ∈ ps, 0 < a ∧ 2 * a ≤ m) :
    SurfaceGlueDerivable m (pairJoin m ps) := by
  induction ps with
  | nil => exact .nil
  | cons a ps ih =>
    have ha := hps a (by simp)
    exact .join (.pair ha.1 (by omega)) (ih fun x hx => hps x (by simp [hx]))

/-- Soundness: every `SurfaceGlueDerivable m γ` is a valid Hodge character. -/
theorem isHodgeChar_of_surfaceGlueDerivable {m : ℕ} {γ : List ℕ}
    (h : SurfaceGlueDerivable m γ) : IsHodgeChar m γ := by
  induction h with
  | nil => exact ⟨by simp, by simp, fun _ _ _ _ => by simp [weightSum]⟩
  | @pair a ha0 ham =>
    refine ⟨fun x hx => ?_, by simp, fun t _ _ ht => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · simp only [weightSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil]
      have hw := pair_weight ht ha0 ham; omega
  | surface hγ _ => exact hγ
  | join _ _ ih1 ih2 =>
    refine ⟨fun a ha => ?_, by rw [List.length_append]; have := ih1.2.1; have := ih2.2.1; omega,
      fun t h0 ht hg => ?_⟩
    · rcases List.mem_append.mp ha with h1 | h2
      · exact ih1.1 a h1
      · exact ih2.1 a h2
    · rw [weightSum_append, List.length_append, mul_add, add_mul, ih1.2.2 t h0 ht hg,
        ih2.2.2 t h0 ht hg]
  | @glue a γ₁ γ₂ _ _ ih1 ih2 =>
    have ha : 0 < a ∧ a < m := ih1.1 a (by simp)
    refine ⟨fun x hx => ?_, ?_, fun t h0 ht hg => ?_⟩
    · rcases List.mem_append.mp hx with h1 | h2
      · exact ih1.1 x (by simp [h1])
      · exact ih2.1 x (by simp [h2])
    · have l1 := ih1.2.1; have l2 := ih2.2.1
      simp only [List.length_cons] at l1 l2
      rw [List.length_append]; omega
    · have w1 := ih1.2.2 t h0 ht hg
      have w2 := ih2.2.2 t h0 ht hg
      simp only [weightSum_cons, List.length_cons] at w1 w2
      have hp := pair_weight hg ha.1 ha.2
      rw [weightSum_append, List.length_append]
      nlinarith [w1, w2, hp]
  | perm hp _ ih =>
    refine ⟨fun a ha => ih.1 a (hp.symm.subset ha), by rw [← hp.length_eq]; exact ih.2.1,
      fun t h0 ht hg => ?_⟩
    have hw : weightSum m t _ = weightSum m t _ := (hp.map _).sum_eq
    rw [← hw, ← hp.length_eq]
    exact ih.2.2 t h0 ht hg

/-- Helper: repeat a derivable list `q` times (`List.flatten (List.replicate q w)`). -/
lemma surfaceGlue_replicate_flatten {m : ℕ} {w : List ℕ} (hw : SurfaceGlueDerivable m w) (q : ℕ) :
    SurfaceGlueDerivable m (List.replicate q w).flatten := by
  induction q with
  | zero => exact .nil
  | succ q ih => exact .join hw ih

/-- Helper: peel `q` copies of an atom `w` out of `γ` when `count` allows it. -/
lemma count_flatten_replicate (w : List ℕ) (q y : ℕ) :
    (List.replicate q w).flatten.count y = q * w.count y := by
  induction q with
  | zero => simp
  | succ q ih => simp [List.replicate_succ, List.count_append, ih]; ring

/-- Constructive decomposition: given a list `γ` and a target count vector `target ≤ γ.count`,
    produce a list `rest` with `γ.Perm (prefix ++ rest)` and exact counts. -/
lemma perm_split_of_count_le (γ pref : List ℕ) (h : ∀ y, pref.count y ≤ γ.count y) :
    ∃ rest : List ℕ, γ.Perm (pref ++ rest) := by
  induction pref generalizing γ with
  | nil => exact ⟨γ, by simp⟩
  | cons x xs ih =>
    have hx_cnt : 1 ≤ γ.count x := by
      have := h x; simp at this; omega
    have hx_mem : x ∈ γ := List.count_pos_iff.mp (by omega)
    have hperm_x : γ.Perm (x :: γ.erase x) := List.perm_cons_erase hx_mem
    have hle' : ∀ y, xs.count y ≤ (γ.erase x).count y := by
      intro y
      have hy := h y
      rw [hperm_x.count_eq] at hy
      simp only [List.count_cons, beq_iff_eq] at hy
      split_ifs at hy <;> omega
    obtain ⟨rest, hrest⟩ := ih (γ.erase x) hle'
    exact ⟨rest, hperm_x.trans (List.Perm.cons x hrest)⟩

/-- Helper: `γ.length = ∑ y ∈ range m, γ.count y` whenever all entries lie in `[0, m)`. -/
lemma length_eq_sum_count {m : ℕ} :
    ∀ γ : List ℕ, (∀ a ∈ γ, a < m) → γ.length = ∑ y ∈ range m, γ.count y
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x < m := h x (by simp)
    rw [List.length_cons, length_eq_sum_count xs (fun a ha => h a (by simp [ha]))]
    have hsplit : ∀ y ∈ range m, (x :: xs).count y = xs.count y + if x = y then 1 else 0 := by
      intro y _
      rw [List.count_cons]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_ite_eq, if_pos (mem_range.mpr hx)]

/-! ## Section 3. Machine-Checked Pivot Certificates (`m = 6, 8, 9, 25`) -/

theorem cert_pivot_6 : checkPivotCert 6 [1, 5] 4 [2]
  [
    [-1, 0],
    [0, 0]]
  [
    [-2],
    [4]] = true := by
  decide

theorem cert_pivot_8 : checkPivotCert 8 [1, 3, 5, 7] 16 [3]
  [
    [-2, -2, 0, 0],
    [-1, 3, 0, 0],
    [0, 0, 0, 0]]
  [
    [-16],
    [16],
    [16]] = true := by
  decide

theorem cert_pivot_9 : checkPivotCert 9 [1, 2, 4, 5, 7, 8] 18 [4]
  [
    [-1, -2, -1, 0, 0, 0],
    [-1, 1, 2, 0, 0, 0],
    [-2, 3, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0]]
  [
    [18],
    [-18],
    [-18],
    [18]] = true := by
  decide

theorem cert_pivot_25 : checkPivotCert 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 50 [11, 12]
  [
    [0, 0, 0, -1, -1, -1, 0, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 0, 0, 1, 1, 0, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 0, 1, 0, 0, 1, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, -1, 0, -1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  [
    [50, 0],
    [0, 50],
    [0, -50],
    [-50, 0],
    [-50, 0],
    [50, 0],
    [0, 50],
    [0, -50],
    [-50, 0],
    [0, -50],
    [50, 0],
    [0, 50]] = true := by
  decide

/-! ## Section 4. All-Dimension Locking & Surface-Glue Completeness for `m = 6, 8, 9` -/

theorem fermat_6_asym_lock {γ : List ℕ} (hγ : IsHodgeChar 6 γ) :
    2 * asym 6 γ 1 = -(asym 6 γ 2) := by
  have h := pivot_remainder_of_cert cert_pivot_6 hγ (a := 1) (by norm_num) (by norm_num)
  change (4 : ℤ) * asym 6 γ 1 = -2 * asym 6 γ 2 + 0 at h; omega

theorem fermat_8_asym_lock {γ : List ℕ} (hγ : IsHodgeChar 8 γ) :
    asym 8 γ 1 = -(asym 8 γ 3) ∧ asym 8 γ 2 = asym 8 γ 3 := by
  constructor
  · have h := pivot_remainder_of_cert cert_pivot_8 hγ (a := 1) (by norm_num) (by norm_num)
    change (16 : ℤ) * asym 8 γ 1 = -16 * asym 8 γ 3 + 0 at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_8 hγ (a := 2) (by norm_num) (by norm_num)
    change (16 : ℤ) * asym 8 γ 2 = 16 * asym 8 γ 3 + 0 at h; omega

theorem fermat_9_asym_lock {γ : List ℕ} (hγ : IsHodgeChar 9 γ) :
    asym 9 γ 1 = asym 9 γ 4 ∧ asym 9 γ 2 = -(asym 9 γ 4) ∧ asym 9 γ 3 = -(asym 9 γ 4) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pivot_remainder_of_cert cert_pivot_9 hγ (a := 1) (by norm_num) (by norm_num)
    change (18 : ℤ) * asym 9 γ 1 = 18 * asym 9 γ 4 + 0 at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_9 hγ (a := 2) (by norm_num) (by norm_num)
    change (18 : ℤ) * asym 9 γ 2 = -18 * asym 9 γ 4 + 0 at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_9 hγ (a := 3) (by norm_num) (by norm_num)
    change (18 : ℤ) * asym 9 γ 3 = -18 * asym 9 γ 4 + 0 at h; omega

private lemma isHodgeChar_of_split {m : ℕ} {γ pref rest : List ℕ}
    (hγ : IsHodgeChar m γ) (hpref : IsHodgeChar m pref) (hperm : γ.Perm (pref ++ rest)) :
    IsHodgeChar m rest := by
  refine ⟨fun a ha => hγ.1 a (hperm.symm.subset (List.mem_append_right _ ha)), ?_, fun t h0 ht hg => ?_⟩
  · have hl := hperm.length_eq; rw [List.length_append] at hl
    have := hγ.2.1; have := hpref.2.1; omega
  · have hl := hperm.length_eq; rw [List.length_append] at hl
    have hw : weightSum m t γ = weightSum m t pref + weightSum m t rest := by
      have := (hperm.map (fun a => (t * a) % m)).sum_eq
      rwa [List.map_append, List.sum_append] at this
    have h1 := hγ.2.2 t h0 ht hg
    have h2 := hpref.2.2 t h0 ht hg
    rw [hl, add_mul] at h1
    omega

private lemma s6_pos : SurfaceGlueDerivable 6 [1, 3, 4, 4] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)

private lemma s6_neg : SurfaceGlueDerivable 6 [2, 2, 3, 5] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)

private lemma s6_pos2 : SurfaceGlueDerivable 6 [1, 1, 4, 4, 4, 4] := by
  have h1 : SurfaceGlueDerivable 6 (3 :: [1, 4, 4]) :=
    .perm (by decide : [1, 3, 4, 4].Perm (3 :: [1, 4, 4])) s6_pos
  have h2 : SurfaceGlueDerivable 6 (3 :: [1, 4, 4]) := h1
  exact .perm (by decide : ([1, 4, 4] ++ [1, 4, 4]).Perm [1, 1, 4, 4, 4, 4]) (.glue h1 h2)

private lemma s6_neg2 : SurfaceGlueDerivable 6 [2, 2, 2, 2, 5, 5] := by
  have h1 : SurfaceGlueDerivable 6 (3 :: [2, 2, 5]) :=
    .perm (by decide : [2, 2, 3, 5].Perm (3 :: [2, 2, 5])) s6_neg
  exact .perm (by decide : ([2, 2, 5] ++ [2, 2, 5]).Perm [2, 2, 2, 2, 5, 5]) (.glue h1 h1)

/-- **All-Dimension Completeness, Degree 6:**
    Every Fermat Hodge character of degree `6` in **every even dimension** is derivable from
    vanishing pairs and `X₆²` surface `(1,1)` classes via Shioda `join` and `glue`! -/
theorem fermat_6_allDim_surfaceGlue (γ : List ℕ) :
    IsHodgeChar 6 γ ↔ SurfaceGlueDerivable 6 γ := by
  refine ⟨fun hγ => ?_, isHodgeChar_of_surfaceGlueDerivable⟩
  have hlock := fermat_6_asym_lock hγ
  have hlen_sum : γ.length = γ.count 1 + γ.count 2 + γ.count 3 + γ.count 4 + γ.count 5 := by
    have := length_eq_sum_count γ (fun a ha => (hγ.1 a ha).2)
    have hc0 : γ.count 0 = 0 := List.count_eq_zero.mpr fun h0 => absurd (hγ.1 0 h0).1 (by omega)
    simp [Finset.sum_range_succ, hc0] at this; omega
  have finish : ∀ (pref : List ℕ), SurfaceGlueDerivable 6 pref →
      (∀ y, pref.count y ≤ γ.count y) →
      (∀ a, 1 ≤ a → 2 * a < 6 → asym 6 pref a = asym 6 γ a) →
      SurfaceGlueDerivable 6 γ := by
    intro pref hpref hle hasym
    obtain ⟨rest, hperm⟩ := perm_split_of_count_le γ pref hle
    have hrest_hc := isHodgeChar_of_split hγ (isHodgeChar_of_surfaceGlueDerivable hpref) hperm
    have hrest_mir : ∀ a, 1 ≤ a → 2 * a < 6 → asym 6 rest a = 0 := by
      intro a ha1 ha
      have ha_eq := hasym a ha1 ha
      have hc1 := hperm.count_eq a
      have hc2 := hperm.count_eq (6 - a)
      simp only [List.count_append] at hc1 hc2
      simp only [asym] at ha_eq ⊢; omega
    obtain ⟨ps, hps, hrest_perm⟩ := perm_pairJoin_of_mirror (by norm_num) hrest_hc hrest_mir
    exact .perm hperm.symm (.join hpref (.perm hrest_perm.symm (pairJoin_surfaceGlueDerivable hps)))
  by_cases hpos : 0 ≤ asym 6 γ 1
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = asym 6 γ 1 := ⟨(asym 6 γ 1).toNat, Int.toNat_of_nonneg hpos⟩
    by_cases hpar : k % 2 = 0
    · obtain ⟨q, hk2⟩ : ∃ q : ℕ, k = 2 * q := ⟨k / 2, by omega⟩
      let pref := (List.replicate q [1, 1, 4, 4, 4, 4]).flatten
      have hpref := surfaceGlue_replicate_flatten s6_pos2 q
      refine finish pref hpref (fun y => ?_) (fun a ha1 ha => ?_)
      · rw [count_flatten_replicate]
        by_cases hy : y = 1 ∨ y = 4
        · rcases hy with rfl | rfl <;> (simp [asym] at hk hlock ⊢; omega)
        · have : ([1, 1, 4, 4, 4, 4] : List ℕ).count y = 0 := by
            simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; tauto
          simp [this]
      · have : a ≤ 2 := by omega
        interval_cases a <;> (simp [pref, count_flatten_replicate, asym] at hk hlock ⊢; omega)
    · obtain ⟨q, hk2⟩ : ∃ q : ℕ, k = 2 * q + 1 := ⟨k / 2, by omega⟩
      have h3pos : 1 ≤ γ.count 3 := by
        have hlen_ev := hγ.2.1; dsimp [asym] at hk hlock; norm_num at hk hlock; omega
      let pref := [1, 3, 4, 4] ++ (List.replicate q [1, 1, 4, 4, 4, 4]).flatten
      have hpref := SurfaceGlueDerivable.join s6_pos (surfaceGlue_replicate_flatten s6_pos2 q)
      refine finish pref hpref (fun y => ?_) (fun a ha1 ha => ?_)
      · simp only [pref, List.count_append, count_flatten_replicate]
        by_cases hy : y = 1 ∨ y = 3 ∨ y = 4
        · rcases hy with rfl | rfl | rfl
          · simp [asym] at hk hlock ⊢; omega
          · simpa using h3pos
          · simp [asym] at hk hlock ⊢; omega
        · have h1 : ([1, 3, 4, 4] : List ℕ).count y = 0 := by
            simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; tauto
          have h2 : ([1, 1, 4, 4, 4, 4] : List ℕ).count y = 0 := by
            simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; tauto
          simp [h1, h2]
      · have : a ≤ 2 := by omega
        interval_cases a <;>
          (simp [pref, count_flatten_replicate, asym] at hk hlock ⊢; omega)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = -asym 6 γ 1 := ⟨(-asym 6 γ 1).toNat, Int.toNat_of_nonneg (by omega)⟩
    by_cases hpar : k % 2 = 0
    · obtain ⟨q, hk2⟩ : ∃ q : ℕ, k = 2 * q := ⟨k / 2, by omega⟩
      let pref := (List.replicate q [2, 2, 2, 2, 5, 5]).flatten
      have hpref := surfaceGlue_replicate_flatten s6_neg2 q
      refine finish pref hpref (fun y => ?_) (fun a ha1 ha => ?_)
      · rw [count_flatten_replicate]
        by_cases hy : y = 2 ∨ y = 5
        · rcases hy with rfl | rfl <;> (simp [asym] at hk hlock ⊢; omega)
        · have : ([2, 2, 2, 2, 5, 5] : List ℕ).count y = 0 := by
            simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; tauto
          simp [this]
      · have : a ≤ 2 := by omega
        interval_cases a <;> (simp [pref, count_flatten_replicate, asym] at hk hlock ⊢; omega)
    · obtain ⟨q, hk2⟩ : ∃ q : ℕ, k = 2 * q + 1 := ⟨k / 2, by omega⟩
      have h3pos : 1 ≤ γ.count 3 := by
        have hlen_ev := hγ.2.1; dsimp [asym] at hk hlock; norm_num at hk hlock; omega
      let pref := [2, 2, 3, 5] ++ (List.replicate q [2, 2, 2, 2, 5, 5]).flatten
      have hpref := SurfaceGlueDerivable.join s6_neg (surfaceGlue_replicate_flatten s6_neg2 q)
      refine finish pref hpref (fun y => ?_) (fun a ha1 ha => ?_)
      · simp only [pref, List.count_append, count_flatten_replicate]
        by_cases hy : y = 2 ∨ y = 3 ∨ y = 5
        · rcases hy with rfl | rfl | rfl
          · simp [asym] at hk hlock ⊢; omega
          · simpa using h3pos
          · simp [asym] at hk hlock ⊢; omega
        · have h1 : ([2, 2, 3, 5] : List ℕ).count y = 0 := by
            simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; tauto
          have h2 : ([2, 2, 2, 2, 5, 5] : List ℕ).count y = 0 := by
            simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; tauto
          simp [h1, h2]
      · have : a ≤ 2 := by omega
        interval_cases a <;>
          (simp [pref, count_flatten_replicate, asym] at hk hlock ⊢; omega)

private lemma s8_pos : SurfaceGlueDerivable 8 [2, 3, 4, 7] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)

private lemma s8_neg : SurfaceGlueDerivable 8 [1, 4, 5, 6] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)

private lemma s8_pos2 : SurfaceGlueDerivable 8 [2, 2, 3, 3, 7, 7] := by
  have h1 : SurfaceGlueDerivable 8 (4 :: [2, 3, 7]) :=
    .perm (by decide : [2, 3, 4, 7].Perm (4 :: [2, 3, 7])) s8_pos
  exact .perm (by decide : ([2, 3, 7] ++ [2, 3, 7]).Perm [2, 2, 3, 3, 7, 7]) (.glue h1 h1)

private lemma s8_neg2 : SurfaceGlueDerivable 8 [1, 1, 5, 5, 6, 6] := by
  have h1 : SurfaceGlueDerivable 8 (4 :: [1, 5, 6]) :=
    .perm (by decide : [1, 4, 5, 6].Perm (4 :: [1, 5, 6])) s8_neg
  exact .perm (by decide : ([1, 5, 6] ++ [1, 5, 6]).Perm [1, 1, 5, 5, 6, 6]) (.glue h1 h1)

/-- **All-Dimension Completeness, Degree 8:**
    Every Fermat Hodge character of degree `8` in **every even dimension** is derivable from
    vanishing pairs and `X₈²` surface `(1,1)` classes via Shioda `join` and `glue`! -/
theorem fermat_8_allDim_surfaceGlue (γ : List ℕ) :
    IsHodgeChar 8 γ ↔ SurfaceGlueDerivable 8 γ := by
  refine ⟨fun hγ => ?_, isHodgeChar_of_surfaceGlueDerivable⟩
  obtain ⟨hl1, hl2⟩ := fermat_8_asym_lock hγ
  have hlen_sum : γ.length = γ.count 1 + γ.count 2 + γ.count 3 + γ.count 4 +
      γ.count 5 + γ.count 6 + γ.count 7 := by
    have := length_eq_sum_count γ (fun a ha => (hγ.1 a ha).2)
    have hc0 : γ.count 0 = 0 := List.count_eq_zero.mpr fun h0 => absurd (hγ.1 0 h0).1 (by omega)
    simp [Finset.sum_range_succ, hc0] at this; omega
  have finish : ∀ (pref : List ℕ), SurfaceGlueDerivable 8 pref →
      (∀ y, pref.count y ≤ γ.count y) →
      (∀ a, 1 ≤ a → 2 * a < 8 → asym 8 pref a = asym 8 γ a) →
      SurfaceGlueDerivable 8 γ := by
    intro pref hpref hle hasym
    obtain ⟨rest, hperm⟩ := perm_split_of_count_le γ pref hle
    have hrest_hc := isHodgeChar_of_split hγ (isHodgeChar_of_surfaceGlueDerivable hpref) hperm
    have hrest_mir : ∀ a, 1 ≤ a → 2 * a < 8 → asym 8 rest a = 0 := by
      intro a ha1 ha
      have ha_eq := hasym a ha1 ha
      have hc1 := hperm.count_eq a; have hc2 := hperm.count_eq (8 - a)
      simp only [List.count_append] at hc1 hc2
      simp only [asym] at ha_eq ⊢; omega
    obtain ⟨ps, hps, hrest_perm⟩ := perm_pairJoin_of_mirror (by norm_num) hrest_hc hrest_mir
    exact .perm hperm.symm (.join hpref (.perm hrest_perm.symm (pairJoin_surfaceGlueDerivable hps)))
  by_cases hpos : 0 ≤ asym 8 γ 3
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = asym 8 γ 3 := ⟨(asym 8 γ 3).toNat, Int.toNat_of_nonneg hpos⟩
    by_cases hpar : k % 2 = 0
    · obtain ⟨q, hk2⟩ : ∃ q : ℕ, k = 2 * q := ⟨k / 2, by omega⟩
      let pref := (List.replicate q [2, 2, 3, 3, 7, 7]).flatten
      refine finish pref (surfaceGlue_replicate_flatten s8_pos2 q) (fun y => ?_) (fun a ha1 ha => ?_)
      · rw [count_flatten_replicate]
        by_cases hy : y = 2 ∨ y = 3 ∨ y = 7
        · rcases hy with rfl | rfl | rfl <;> (simp [asym] at hk hl1 hl2 ⊢; omega)
        · have : ([2, 2, 3, 3, 7, 7] : List ℕ).count y = 0 := by
            simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; tauto
          simp [this]
      · have : a ≤ 3 := by omega
        interval_cases a <;> (simp [pref, count_flatten_replicate, asym] at hk hl1 hl2 ⊢; omega)
    · obtain ⟨q, hk2⟩ : ∃ q : ℕ, k = 2 * q + 1 := ⟨k / 2, by omega⟩
      have h4pos : 1 ≤ γ.count 4 := by
        have hlen_ev := hγ.2.1; dsimp [asym] at hk hl1 hl2; norm_num at hk hl1 hl2; omega
      let pref := [2, 3, 4, 7] ++ (List.replicate q [2, 2, 3, 3, 7, 7]).flatten
      refine finish pref (.join s8_pos (surfaceGlue_replicate_flatten s8_pos2 q))
        (fun y => ?_) (fun a ha1 ha => ?_)
      · simp only [pref, List.count_append, count_flatten_replicate]
        by_cases hy : y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 7
        · rcases hy with rfl | rfl | rfl | rfl
          · simp [asym] at hk hl1 hl2 ⊢; omega
          · simp [asym] at hk hl1 hl2 ⊢; omega
          · simpa using h4pos
          · simp [asym] at hk hl1 hl2 ⊢; omega
        · have h1 : ([2, 3, 4, 7] : List ℕ).count y = 0 := by
            simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; tauto
          have h2 : ([2, 2, 3, 3, 7, 7] : List ℕ).count y = 0 := by
            simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; tauto
          simp [h1, h2]
      · have : a ≤ 3 := by omega
        interval_cases a <;>
          (simp [pref, count_flatten_replicate, asym] at hk hl1 hl2 ⊢; omega)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = -asym 8 γ 3 := ⟨(-asym 8 γ 3).toNat, Int.toNat_of_nonneg (by omega)⟩
    by_cases hpar : k % 2 = 0
    · obtain ⟨q, hk2⟩ : ∃ q : ℕ, k = 2 * q := ⟨k / 2, by omega⟩
      let pref := (List.replicate q [1, 1, 5, 5, 6, 6]).flatten
      refine finish pref (surfaceGlue_replicate_flatten s8_neg2 q) (fun y => ?_) (fun a ha1 ha => ?_)
      · rw [count_flatten_replicate]
        by_cases hy : y = 1 ∨ y = 5 ∨ y = 6
        · rcases hy with rfl | rfl | rfl <;> (simp [asym] at hk hl1 hl2 ⊢; omega)
        · have : ([1, 1, 5, 5, 6, 6] : List ℕ).count y = 0 := by
            simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; tauto
          simp [this]
      · have : a ≤ 3 := by omega
        interval_cases a <;> (simp [pref, count_flatten_replicate, asym] at hk hl1 hl2 ⊢; omega)
    · obtain ⟨q, hk2⟩ : ∃ q : ℕ, k = 2 * q + 1 := ⟨k / 2, by omega⟩
      have h4pos : 1 ≤ γ.count 4 := by
        have hlen_ev := hγ.2.1; dsimp [asym] at hk hl1 hl2; norm_num at hk hl1 hl2; omega
      let pref := [1, 4, 5, 6] ++ (List.replicate q [1, 1, 5, 5, 6, 6]).flatten
      refine finish pref (.join s8_neg (surfaceGlue_replicate_flatten s8_neg2 q))
        (fun y => ?_) (fun a ha1 ha => ?_)
      · simp only [pref, List.count_append, count_flatten_replicate]
        by_cases hy : y = 1 ∨ y = 4 ∨ y = 5 ∨ y = 6
        · rcases hy with rfl | rfl | rfl | rfl
          · simp [asym] at hk hl1 hl2 ⊢; omega
          · simpa using h4pos
          · simp [asym] at hk hl1 hl2 ⊢; omega
          · simp [asym] at hk hl1 hl2 ⊢; omega
        · have h1 : ([1, 4, 5, 6] : List ℕ).count y = 0 := by
            simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; tauto
          have h2 : ([1, 1, 5, 5, 6, 6] : List ℕ).count y = 0 := by
            simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; tauto
          simp [h1, h2]
      · have : a ≤ 3 := by omega
        interval_cases a <;>
          (simp [pref, count_flatten_replicate, asym] at hk hl1 hl2 ⊢; omega)

private lemma s9_pos : SurfaceGlueDerivable 9 [1, 4, 6, 7] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)

private lemma s9_neg : SurfaceGlueDerivable 9 [2, 3, 5, 8] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)

/-- **All-Dimension Completeness, Degree 9:**
    Every Fermat Hodge character of degree `9` in **every even dimension** is a permutation of
    vanishing pairs joined with `|d₄|` copies of the single `X₉²` surface class `[1, 4, 6, 7]`
    (or its conjugate `[2, 3, 5, 8]`). -/
theorem fermat_9_allDim_surfaceGlue (γ : List ℕ) :
    IsHodgeChar 9 γ ↔ SurfaceGlueDerivable 9 γ := by
  refine ⟨fun hγ => ?_, isHodgeChar_of_surfaceGlueDerivable⟩
  obtain ⟨hl1, hl2, hl3⟩ := fermat_9_asym_lock hγ
  have finish : ∀ (pref : List ℕ), SurfaceGlueDerivable 9 pref →
      (∀ y, pref.count y ≤ γ.count y) →
      (∀ a, 1 ≤ a → 2 * a < 9 → asym 9 pref a = asym 9 γ a) →
      SurfaceGlueDerivable 9 γ := by
    intro pref hpref hle hasym
    obtain ⟨rest, hperm⟩ := perm_split_of_count_le γ pref hle
    have hrest_hc := isHodgeChar_of_split hγ (isHodgeChar_of_surfaceGlueDerivable hpref) hperm
    have hrest_mir : ∀ a, 1 ≤ a → 2 * a < 9 → asym 9 rest a = 0 := by
      intro a ha1 ha
      have ha_eq := hasym a ha1 ha
      have hc1 := hperm.count_eq a; have hc2 := hperm.count_eq (9 - a)
      simp only [List.count_append] at hc1 hc2
      simp only [asym] at ha_eq ⊢; omega
    obtain ⟨ps, hps, hrest_perm⟩ := perm_pairJoin_of_mirror (by norm_num) hrest_hc hrest_mir
    exact .perm hperm.symm (.join hpref (.perm hrest_perm.symm (pairJoin_surfaceGlueDerivable hps)))
  by_cases hpos : 0 ≤ asym 9 γ 4
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = asym 9 γ 4 := ⟨(asym 9 γ 4).toNat, Int.toNat_of_nonneg hpos⟩
    let pref := (List.replicate k [1, 4, 6, 7]).flatten
    refine finish pref (surfaceGlue_replicate_flatten s9_pos k) (fun y => ?_) (fun a ha1 ha => ?_)
    · rw [count_flatten_replicate]
      by_cases hy : y = 1 ∨ y = 4 ∨ y = 6 ∨ y = 7
      · rcases hy with rfl | rfl | rfl | rfl <;> (simp [asym] at hk hl1 hl2 hl3 ⊢; omega)
      · have : ([1, 4, 6, 7] : List ℕ).count y = 0 := by
          simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; tauto
        simp [this]
    · have : a ≤ 4 := by omega
      interval_cases a <;> (simp [pref, count_flatten_replicate, asym] at hk hl1 hl2 hl3 ⊢; omega)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = -asym 9 γ 4 := ⟨(-asym 9 γ 4).toNat, Int.toNat_of_nonneg (by omega)⟩
    let pref := (List.replicate k [2, 3, 5, 8]).flatten
    refine finish pref (surfaceGlue_replicate_flatten s9_neg k) (fun y => ?_) (fun a ha1 ha => ?_)
    · rw [count_flatten_replicate]
      by_cases hy : y = 2 ∨ y = 3 ∨ y = 5 ∨ y = 8
      · rcases hy with rfl | rfl | rfl | rfl <;> (simp [asym] at hk hl1 hl2 hl3 ⊢; omega)
      · have : ([2, 3, 5, 8] : List ℕ).count y = 0 := by
          simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; tauto
        simp [this]
    · have : a ≤ 4 := by omega
      interval_cases a <;> (simp [pref, count_flatten_replicate, asym] at hk hl1 hl2 hl3 ⊢; omega)

/-! ## Section 5. All-Dimension Pivot Reduction for `m = 25` & Innovation-Gate Obstruction -/

/-- **All-Dimension Pivot-Remainder Theorem for `X₂₅^{2ℓ}`**:
    In **every** even dimension, every Hodge character of degree `25` has all 12 mirror
    asymmetries unimodularly locked (`±1`) to just two pivots `(d₁₁, d₁₂)`. -/
theorem fermat_25_allDim_pivot_remainder {γ : List ℕ} (hγ : IsHodgeChar 25 γ) :
    asym 25 γ 1 = asym 25 γ 11 ∧ asym 25 γ 2 = asym 25 γ 12 ∧
    asym 25 γ 3 = -(asym 25 γ 12) ∧ asym 25 γ 4 = -(asym 25 γ 11) ∧
    asym 25 γ 5 = -(asym 25 γ 11) ∧ asym 25 γ 6 = asym 25 γ 11 ∧
    asym 25 γ 7 = asym 25 γ 12 ∧ asym 25 γ 8 = -(asym 25 γ 12) ∧
    asym 25 γ 9 = -(asym 25 γ 11) ∧ asym 25 γ 10 = -(asym 25 γ 12) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := pivot_remainder_of_cert cert_pivot_25 hγ (a := 1) (by norm_num) (by norm_num)
    change (50 : ℤ) * asym 25 γ 1 = 50 * asym 25 γ 11 + (0 * asym 25 γ 12 + 0) at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_25 hγ (a := 2) (by norm_num) (by norm_num)
    change (50 : ℤ) * asym 25 γ 2 = 0 * asym 25 γ 11 + (50 * asym 25 γ 12 + 0) at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_25 hγ (a := 3) (by norm_num) (by norm_num)
    change (50 : ℤ) * asym 25 γ 3 = 0 * asym 25 γ 11 + (-50 * asym 25 γ 12 + 0) at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_25 hγ (a := 4) (by norm_num) (by norm_num)
    change (50 : ℤ) * asym 25 γ 4 = -50 * asym 25 γ 11 + (0 * asym 25 γ 12 + 0) at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_25 hγ (a := 5) (by norm_num) (by norm_num)
    change (50 : ℤ) * asym 25 γ 5 = -50 * asym 25 γ 11 + (0 * asym 25 γ 12 + 0) at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_25 hγ (a := 6) (by norm_num) (by norm_num)
    change (50 : ℤ) * asym 25 γ 6 = 50 * asym 25 γ 11 + (0 * asym 25 γ 12 + 0) at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_25 hγ (a := 7) (by norm_num) (by norm_num)
    change (50 : ℤ) * asym 25 γ 7 = 0 * asym 25 γ 11 + (50 * asym 25 γ 12 + 0) at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_25 hγ (a := 8) (by norm_num) (by norm_num)
    change (50 : ℤ) * asym 25 γ 8 = 0 * asym 25 γ 11 + (-50 * asym 25 γ 12 + 0) at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_25 hγ (a := 9) (by norm_num) (by norm_num)
    change (50 : ℤ) * asym 25 γ 9 = -50 * asym 25 γ 11 + (0 * asym 25 γ 12 + 0) at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_25 hγ (a := 10) (by norm_num) (by norm_num)
    change (50 : ℤ) * asym 25 γ 10 = 0 * asym 25 γ 11 + (-50 * asym 25 γ 12 + 0) at h; omega

/-- Every length-4 Hodge character of `X₂₅²` is mirror-symmetric (ZERO non-pair surface classes). -/
theorem m25_surface_mirror_symm {γ : List ℕ} (hγ : IsHodgeChar 25 γ) (hlen : γ.length = 4) :
    ∀ a : ℕ, 1 ≤ a → 2 * a < 25 → asym 25 γ a = 0 := by
  have ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10⟩ := fermat_25_allDim_pivot_remainder hγ
  have hsum : ∑ y ∈ range 25, γ.count y = 4 := by
    rw [← length_eq_sum_count γ (fun a ha => (hγ.1 a ha).2), hlen]
  have hexp : γ.count 1 + γ.count 2 + γ.count 3 + γ.count 4 + γ.count 5 + γ.count 6 +
      γ.count 7 + γ.count 8 + γ.count 9 + γ.count 10 + γ.count 11 + γ.count 12 +
      γ.count 13 + γ.count 14 + γ.count 15 + γ.count 16 + γ.count 17 + γ.count 18 +
      γ.count 19 + γ.count 20 + γ.count 21 + γ.count 22 + γ.count 23 + γ.count 24 ≤ 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hsum
    omega
  dsimp only [asym] at hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 ⊢
  norm_num at hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10
  have hd11 : (γ.count 11 : ℤ) - γ.count 14 = 0 := by omega
  have hd12 : (γ.count 12 : ℤ) - γ.count 13 = 0 := by omega
  intro a ha1 ha
  have : a ≤ 12 := by omega
  interval_cases a <;> norm_num <;> omega

/-- Because every length-4 surface class of `X₂₅²` is mirror-symmetric, ALL `SurfaceGlueDerivable 25`
    classes in **every** dimension are mirror-symmetric. -/
theorem m25_surfaceGlue_mirror_invariant {γ : List ℕ} (h : SurfaceGlueDerivable 25 γ) :
    ∀ a : ℕ, 1 ≤ a → 2 * a < 25 → asym 25 γ a = 0 := by
  induction h with
  | nil => intro a _ _; simp [asym]
  | @pair x hx0 hxm =>
    intro a ha1 ha
    simp only [asym, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  | surface hγ hlen => exact m25_surface_mirror_symm hγ hlen
  | join _ _ ih1 ih2 =>
    intro a ha1 ha
    have h1 := ih1 a ha1 ha; have h2 := ih2 a ha1 ha
    simp only [asym, List.count_append] at *; omega
  | @glue x γ₁ γ₂ h1_der _ ih1 ih2 =>
    intro a ha1 ha
    have hx_bd : 0 < x ∧ x < 25 := (isHodgeChar_of_surfaceGlueDerivable h1_der).1 x (by simp)
    have h1 := ih1 a ha1 ha; have h2 := ih2 a ha1 ha
    simp only [asym, List.count_append, List.count_cons, beq_iff_eq] at *
    split_ifs at h1 h2 ⊢ <;> omega
  | perm hp _ ih =>
    intro a ha1 ha
    have h := ih a ha1 ha
    simp only [asym, hp.count_eq] at *
    exact h

/-- **Machine-Checked Innovation-Gate Jump at `m = 25 = 5²`:**
    `[1, 6, 11, 16, 20, 21]` is a genuine Hodge character on the Fermat fourfold `X₂₅⁴`, yet
    it is **strictly NOT derivable** from vanishing pairs and `X₂₅²` surface `(1,1)` classes
    under arbitrary Shioda `join` and `glue`! -/
theorem m25_fourfold_not_surfaceGlueDerivable :
    IsHodgeChar 25 [1, 6, 11, 16, 20, 21] ∧ ¬ SurfaceGlueDerivable 25 [1, 6, 11, 16, 20, 21] := by
  constructor
  · refine ⟨by decide, by decide, fun t h0 ht hg => ?_⟩
    interval_cases t <;> simp_all [weightSum]
  · intro hder
    have h0 := m25_surfaceGlue_mirror_invariant hder 1 (by norm_num) (by norm_num)
    simp [asym] at h0

/-! ## Section 6. All-Dimension Pivot-Remainder Reduction for `X₄₉^{2ℓ}` (`m = 49 = 7²`) -/

def ts49 : List ℕ := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48]
def pivs49 : List ℕ := [22, 23, 24]
theorem ts49_valid : ts49.all (fun t => decide (0 < t ∧ t < 49 ∧ Nat.gcd t 49 = 1)) = true := by decide
theorem pivs49_valid : pivs49.all (fun p => decide (1 ≤ p ∧ 2 * p < 49)) = true := by decide

private theorem row49_1_ok : checkPivotRow 49 ts49 4214 pivs49 [4, -3, 7, -30, -6, -16, 1, -20, -17, -18, 12, -21, -32, 10, -14, 15, -24, 2, -8, -5, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [4214, 0, 0] 1 = true := by decide
private theorem row49_2_ok : checkPivotRow 49 ts49 4214 pivs49 [15, -22, -6, -5, -1, -17, -7, 11, -10, -3, 2, 18, 9, 16, 12, 24, -4, 29, 13, -8, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 4214, 0] 2 = true := by decide
private theorem row49_3_ok : checkPivotRow 49 ts49 4214 pivs49 [-9, -4, -5, 3, -8, -7, -13, 2, 6, 19, 16, 15, 29, -1, 10, -23, 11, -26, -25, 22, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4214] 3 = true := by decide
private theorem row49_4_ok : checkPivotRow 49 ts49 4214 pivs49 [-13, -1, -12, -10, -2, 9, 29, 22, 23, -6, 4, -7, -25, -11, -19, 5, -8, 15, 26, -16, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, -4214] 4 = true := by decide
private theorem row49_5_ok : checkPivotRow 49 ts49 4214 pivs49 [-18, -8, -10, 6, -16, 29, 17, 4, 12, -5, -11, -13, 15, -2, 20, -3, 22, -9, -7, 1, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, -4214, 0] 5 = true := by decide
private theorem row49_6_ok : checkPivotRow 49 ts49 4214 pivs49 [-8, 6, -14, 17, 12, 32, -2, -3, -9, -7, -24, -1, 21, -20, -15, -30, 5, -4, 16, 10, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [-4214, 0, 0] 6 = true := by decide
private theorem row49_7_ok : checkPivotRow 49 ts49 4214 pivs49 [-17, 2, -19, 20, 4, 25, -15, -1, -3, 12, -8, 14, 7, -21, -5, -10, 16, 13, -9, -11, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [-4214, 0, 0] 7 = true := by decide
private theorem row49_8_ok : checkPivotRow 49 ts49 4214 pivs49 [3, -13, 16, -1, 17, -12, -10, -15, -2, 8, 9, -5, -24, 29, 11, 22, -18, -20, -6, 7, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [4214, 0, 0] 8 = true := by decide
private theorem row49_9_ok : checkPivotRow 49 ts49 4214 pivs49 [-5, -7, 2, 16, 29, -23, -12, 25, -11, 1, -15, -6, -3, 9, -4, -8, -13, 19, 10, -26, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 4214, 0] 9 = true := by decide
private theorem row49_10_ok : checkPivotRow 49 ts49 4214 pivs49 [-17, 2, 24, 20, 4, -18, -15, -1, -3, 12, -8, 14, 7, -21, -5, -10, 16, -30, -9, 32, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4214] 10 = true := by decide
private theorem row49_11_ok : checkPivotRow 49 ts49 4214 pivs49 [-9, -4, -5, 3, -8, -7, 30, 2, 6, -24, 16, 15, -14, -1, 10, 20, -32, 17, 18, -21, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, -4214] 11 = true := by decide
private theorem row49_12_ok : checkPivotRow 49 ts49 4214 pivs49 [-12, 9, 22, 4, -25, 5, -3, -26, 8, 11, 7, -23, 10, 13, -1, -2, 29, -6, -19, 15, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, -4214, 0] 12 = true := by decide
private theorem row49_13_ok : checkPivotRow 49 ts49 4214 pivs49 [-24, 18, 1, 8, -7, 10, -6, -9, 16, 22, -29, -3, 20, -17, -2, -4, 15, -12, 5, -13, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [-4214, 0, 0] 13 = true := by decide
private theorem row49_14_ok : checkPivotRow 49 ts49 4214 pivs49 [-16, 12, 15, -9, -19, 21, -4, -6, 25, -14, -5, -2, -1, 3, 13, -17, 10, -8, -11, 20, -7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, -4214, 0] 14 = true := by decide
private theorem row49_15_ok : checkPivotRow 49 ts49 4214 pivs49 [-8, 6, 29, -26, 12, -11, -2, -3, -9, -7, 19, -1, -22, 23, -15, 13, 5, -4, 16, 10, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [4214, 0, 0] 15 = true := by decide
private theorem row49_16_ok : checkPivotRow 49 ts49 4214 pivs49 [5, 7, -2, -16, 14, -20, 12, 18, -32, -1, 15, 6, 3, -9, 4, 8, -30, 24, -10, -17, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 4214, 0] 16 = true := by decide
private theorem row49_17_ok : checkPivotRow 49 ts49 4214 pivs49 [-16, 12, 15, -9, 24, -22, -4, -6, -18, 29, -5, -2, -1, 3, 13, -17, 10, -8, -11, 20, -7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 4214] 17 = true := by decide
private theorem row49_18_ok : checkPivotRow 49 ts49 4214 pivs49 [2, 20, -18, -15, -3, -8, 22, -10, 13, -9, 6, 11, -16, 5, -7, 29, -12, 1, -4, -24, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, -4214] 18 = true := by decide
private theorem row49_19_ok : checkPivotRow 49 ts49 4214 pivs49 [-24, 18, 1, 8, -7, 10, -6, -9, 16, -21, 14, -3, 20, -17, -2, -4, 15, -12, 5, 30, -32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, -4214, 0] 19 = true := by decide
private theorem row49_20_ok : checkPivotRow 49 ts49 4214 pivs49 [-2, 23, -25, 15, 3, 8, -22, 10, -13, 9, -6, -11, 16, -5, 7, -29, 12, -1, 4, -19, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [-4214, 0, 0] 20 = true := by decide
private theorem row49_21_ok : checkPivotRow 49 ts49 4214 pivs49 [-3, 13, -16, 1, -17, 12, 10, 15, 2, -8, -9, 5, -19, 14, -11, 21, -25, 20, 6, -7, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, -4214] 21 = true := by decide

/-- **All-Dimension Pivot-Remainder Theorem for `X₄₉^{2ℓ}`**:
    In **every** even dimension, every Hodge character of degree `49` has all 24 mirror
    asymmetries unimodularly locked (`±1`) to just three pivots `(d₂₂, d₂₃, d₂₄)`. -/
theorem fermat_49_allDim_pivot_remainder {γ : List ℕ} (hγ : IsHodgeChar 49 γ) :
    asym 49 γ 1 = asym 49 γ 22 ∧
    asym 49 γ 2 = asym 49 γ 23 ∧
    asym 49 γ 3 = asym 49 γ 24 ∧
    asym 49 γ 4 = -(asym 49 γ 24) ∧
    asym 49 γ 5 = -(asym 49 γ 23) ∧
    asym 49 γ 6 = -(asym 49 γ 22) ∧
    asym 49 γ 7 = -(asym 49 γ 22) ∧
    asym 49 γ 8 = asym 49 γ 22 ∧
    asym 49 γ 9 = asym 49 γ 23 ∧
    asym 49 γ 10 = asym 49 γ 24 ∧
    asym 49 γ 11 = -(asym 49 γ 24) ∧
    asym 49 γ 12 = -(asym 49 γ 23) ∧
    asym 49 γ 13 = -(asym 49 γ 22) ∧
    asym 49 γ 14 = -(asym 49 γ 23) ∧
    asym 49 γ 15 = asym 49 γ 22 ∧
    asym 49 γ 16 = asym 49 γ 23 ∧
    asym 49 γ 17 = asym 49 γ 24 ∧
    asym 49 γ 18 = -(asym 49 γ 24) ∧
    asym 49 γ 19 = -(asym 49 γ 23) ∧
    asym 49 γ 20 = -(asym 49 γ 22) ∧
    asym 49 γ 21 = -(asym 49 γ 24) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_1_ok hγ (a := 1) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 1 = 4214 * asym 49 γ 22 + (0 * asym 49 γ 23 + (0 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_2_ok hγ (a := 2) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 2 = 0 * asym 49 γ 22 + (4214 * asym 49 γ 23 + (0 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_3_ok hγ (a := 3) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 3 = 0 * asym 49 γ 22 + (0 * asym 49 γ 23 + (4214 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_4_ok hγ (a := 4) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 4 = 0 * asym 49 γ 22 + (0 * asym 49 γ 23 + (-4214 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_5_ok hγ (a := 5) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 5 = 0 * asym 49 γ 22 + (-4214 * asym 49 γ 23 + (0 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_6_ok hγ (a := 6) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 6 = -4214 * asym 49 γ 22 + (0 * asym 49 γ 23 + (0 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_7_ok hγ (a := 7) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 7 = -4214 * asym 49 γ 22 + (0 * asym 49 γ 23 + (0 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_8_ok hγ (a := 8) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 8 = 4214 * asym 49 γ 22 + (0 * asym 49 γ 23 + (0 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_9_ok hγ (a := 9) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 9 = 0 * asym 49 γ 22 + (4214 * asym 49 γ 23 + (0 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_10_ok hγ (a := 10) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 10 = 0 * asym 49 γ 22 + (0 * asym 49 γ 23 + (4214 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_11_ok hγ (a := 11) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 11 = 0 * asym 49 γ 22 + (0 * asym 49 γ 23 + (-4214 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_12_ok hγ (a := 12) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 12 = 0 * asym 49 γ 22 + (-4214 * asym 49 γ 23 + (0 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_13_ok hγ (a := 13) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 13 = -4214 * asym 49 γ 22 + (0 * asym 49 γ 23 + (0 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_14_ok hγ (a := 14) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 14 = 0 * asym 49 γ 22 + (-4214 * asym 49 γ 23 + (0 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_15_ok hγ (a := 15) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 15 = 4214 * asym 49 γ 22 + (0 * asym 49 γ 23 + (0 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_16_ok hγ (a := 16) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 16 = 0 * asym 49 γ 22 + (4214 * asym 49 γ 23 + (0 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_17_ok hγ (a := 17) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 17 = 0 * asym 49 γ 22 + (0 * asym 49 γ 23 + (4214 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_18_ok hγ (a := 18) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 18 = 0 * asym 49 γ 22 + (0 * asym 49 γ 23 + (-4214 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_19_ok hγ (a := 19) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 19 = 0 * asym 49 γ 22 + (-4214 * asym 49 γ 23 + (0 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_20_ok hγ (a := 20) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 20 = -4214 * asym 49 γ 22 + (0 * asym 49 γ 23 + (0 * asym 49 γ 24 + 0)) at h; omega
  · have h := pivot_row_of_cert ts49_valid pivs49_valid (by norm_num) row49_21_ok hγ (a := 21) (by norm_num) (by norm_num)
    change (4214 : ℤ) * asym 49 γ 21 = 0 * asym 49 γ 22 + (0 * asym 49 γ 23 + (-4214 * asym 49 γ 24 + 0)) at h; omega

/-! ## Section 7. All-Dimension Fourfold-Join & Fourfold-Glue Completeness for `m = 25` -/

/-- Shioda derivability from vanishing pairs (`n = 0`) and length-6 fourfold Hodge characters
    (`n = 4`), closed under `join` and permutation. -/
inductive FourfoldJoinDerivable (m : ℕ) : List ℕ → Prop
  | nil : FourfoldJoinDerivable m []
  | pair {a : ℕ} (ha0 : 0 < a) (ham : a < m) : FourfoldJoinDerivable m [a, m - a]
  | fourfold {γ : List ℕ} (hγ : IsHodgeChar m γ) (hlen : γ.length = 6) : FourfoldJoinDerivable m γ
  | join {γ₁ γ₂ : List ℕ} :
      FourfoldJoinDerivable m γ₁ → FourfoldJoinDerivable m γ₂ → FourfoldJoinDerivable m (γ₁ ++ γ₂)
  | perm {γ₁ γ₂ : List ℕ} :
      γ₁.Perm γ₂ → FourfoldJoinDerivable m γ₁ → FourfoldJoinDerivable m γ₂

/-- Shioda derivability from vanishing pairs (`n = 0`), surface Hodge classes (`n = 2`), and
    length-6 fourfold Hodge classes (`n = 4`), closed under `join`, `glue`, and permutation. -/
inductive FourfoldGlueDerivable (m : ℕ) : List ℕ → Prop
  | nil : FourfoldGlueDerivable m []
  | pair {a : ℕ} (ha0 : 0 < a) (ham : a < m) : FourfoldGlueDerivable m [a, m - a]
  | surface {γ : List ℕ} (hγ : IsHodgeChar m γ) (hlen : γ.length = 4) : FourfoldGlueDerivable m γ
  | fourfold {γ : List ℕ} (hγ : IsHodgeChar m γ) (hlen : γ.length = 6) : FourfoldGlueDerivable m γ
  | join {γ₁ γ₂ : List ℕ} :
      FourfoldGlueDerivable m γ₁ → FourfoldGlueDerivable m γ₂ → FourfoldGlueDerivable m (γ₁ ++ γ₂)
  | glue {a : ℕ} {γ₁ γ₂ : List ℕ} :
      FourfoldGlueDerivable m (a :: γ₁) → FourfoldGlueDerivable m ((m - a) :: γ₂) →
      FourfoldGlueDerivable m (γ₁ ++ γ₂)
  | perm {γ₁ γ₂ : List ℕ} :
      γ₁.Perm γ₂ → FourfoldGlueDerivable m γ₁ → FourfoldGlueDerivable m γ₂

theorem isHodgeChar_of_fourfoldJoinDerivable {m : ℕ} {γ : List ℕ}
    (h : FourfoldJoinDerivable m γ) : IsHodgeChar m γ := by
  induction h with
  | nil => exact ⟨by simp, by simp, fun _ _ _ _ => by simp [weightSum]⟩
  | @pair a ha0 ham =>
    refine ⟨fun x hx => ?_, by simp, fun t _ _ ht => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · simp only [weightSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil]
      have hw := pair_weight ht ha0 ham; omega
  | fourfold hγ _ => exact hγ
  | join _ _ ih1 ih2 =>
    refine ⟨fun a ha => ?_, by rw [List.length_append]; have := ih1.2.1; have := ih2.2.1; omega,
      fun t h0 ht hg => ?_⟩
    · rcases List.mem_append.mp ha with h1 | h2
      · exact ih1.1 a h1
      · exact ih2.1 a h2
    · rw [weightSum_append, List.length_append, mul_add, add_mul, ih1.2.2 t h0 ht hg,
        ih2.2.2 t h0 ht hg]
  | perm hp _ ih =>
    refine ⟨fun a ha => ih.1 a (hp.symm.subset ha), by rw [← hp.length_eq]; exact ih.2.1,
      fun t h0 ht hg => ?_⟩
    have hw : weightSum m t _ = weightSum m t _ := (hp.map _).sum_eq
    rw [← hw, ← hp.length_eq]
    exact ih.2.2 t h0 ht hg

theorem isHodgeChar_of_fourfoldGlueDerivable {m : ℕ} {γ : List ℕ}
    (h : FourfoldGlueDerivable m γ) : IsHodgeChar m γ := by
  induction h with
  | nil => exact ⟨by simp, by simp, fun _ _ _ _ => by simp [weightSum]⟩
  | @pair a ha0 ham =>
    refine ⟨fun x hx => ?_, by simp, fun t _ _ ht => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · simp only [weightSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil]
      have hw := pair_weight ht ha0 ham; omega
  | surface hγ _ => exact hγ
  | fourfold hγ _ => exact hγ
  | join _ _ ih1 ih2 =>
    refine ⟨fun a ha => ?_, by rw [List.length_append]; have := ih1.2.1; have := ih2.2.1; omega,
      fun t h0 ht hg => ?_⟩
    · rcases List.mem_append.mp ha with h1 | h2
      · exact ih1.1 a h1
      · exact ih2.1 a h2
    · rw [weightSum_append, List.length_append, mul_add, add_mul, ih1.2.2 t h0 ht hg,
        ih2.2.2 t h0 ht hg]
  | @glue a γ₁ γ₂ _ _ ih1 ih2 =>
    have ha : 0 < a ∧ a < m := ih1.1 a (by simp)
    refine ⟨fun x hx => ?_, ?_, fun t h0 ht hg => ?_⟩
    · rcases List.mem_append.mp hx with h1 | h2
      · exact ih1.1 x (by simp [h1])
      · exact ih2.1 x (by simp [h2])
    · have l1 := ih1.2.1; have l2 := ih2.2.1
      simp only [List.length_cons] at l1 l2
      rw [List.length_append]; omega
    · have w1 := ih1.2.2 t h0 ht hg
      have w2 := ih2.2.2 t h0 ht hg
      simp only [weightSum_cons, List.length_cons] at w1 w2
      have hp := pair_weight hg ha.1 ha.2
      rw [weightSum_append, List.length_append]
      nlinarith [w1, w2, hp]
  | perm hp _ ih =>
    refine ⟨fun a ha => ih.1 a (hp.symm.subset ha), by rw [← hp.length_eq]; exact ih.2.1,
      fun t h0 ht hg => ?_⟩
    have hw : weightSum m t _ = weightSum m t _ := (hp.map _).sum_eq
    rw [← hw, ← hp.length_eq]
    exact ih.2.2 t h0 ht hg

theorem fourfoldJoin_to_fourfoldGlue {m : ℕ} {γ : List ℕ}
    (h : FourfoldJoinDerivable m γ) : FourfoldGlueDerivable m γ := by
  induction h with
  | nil => exact .nil
  | pair ha0 ham => exact .pair ha0 ham
  | fourfold hγ hlen => exact .fourfold hγ hlen
  | join _ _ ih1 ih2 => exact .join ih1 ih2
  | perm hp _ ih => exact .perm hp ih

lemma pairJoin_fourfoldJoinDerivable {m : ℕ} {ps : List ℕ}
    (hps : ∀ a ∈ ps, 0 < a ∧ 2 * a ≤ m) :
    FourfoldJoinDerivable m (pairJoin m ps) := by
  induction ps with
  | nil => exact .nil
  | cons a ps ih =>
    have ha := hps a (by simp)
    exact .join (.pair ha.1 (by omega)) (ih fun x hx => hps x (by simp [hx]))

lemma fourfoldJoin_replicate_flatten {m : ℕ} {w : List ℕ} (hw : FourfoldJoinDerivable m w) (q : ℕ) :
    FourfoldJoinDerivable m (List.replicate q w).flatten := by
  induction q with
  | zero => exact .nil
  | succ q ih => exact .join hw ih

private lemma f25_11_pos : FourfoldJoinDerivable 25 [1, 6, 11, 16, 20, 21] :=
  .fourfold (isHodgeChar_of_check (by decide)) (by decide)

private lemma f25_11_neg : FourfoldJoinDerivable 25 [4, 5, 9, 14, 19, 24] :=
  .fourfold (isHodgeChar_of_check (by decide)) (by decide)

private lemma f25_12_pos : FourfoldJoinDerivable 25 [2, 7, 12, 15, 17, 22] :=
  .fourfold (isHodgeChar_of_check (by decide)) (by decide)

private lemma f25_12_neg : FourfoldJoinDerivable 25 [3, 8, 10, 13, 18, 23] :=
  .fourfold (isHodgeChar_of_check (by decide)) (by decide)

/-- **All-Dimension Fourfold-Join Completeness, Degree `25 = 5²`:**
    Every Fermat Hodge character of degree `25` in **every even dimension** is a permutation of
    vanishing pairs joined with copies of the two disjoint fourfold Innovation-Gate orbits
    `[1, 6, 11, 16, 20, 21]` and `[2, 7, 12, 15, 17, 22]` (or their conjugates). -/
theorem fermat_25_allDim_fourfoldJoin (γ : List ℕ) :
    IsHodgeChar 25 γ ↔ FourfoldJoinDerivable 25 γ := by
  refine ⟨fun hγ => ?_, isHodgeChar_of_fourfoldJoinDerivable⟩
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10⟩ := fermat_25_allDim_pivot_remainder hγ
  dsimp only [asym] at hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10
  norm_num at hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10
  let w₁ : List ℕ := if 0 ≤ asym 25 γ 11 then [1, 6, 11, 16, 20, 21] else [4, 5, 9, 14, 19, 24]
  let k₁ : ℕ := (asym 25 γ 11).natAbs
  let w₂ : List ℕ := if 0 ≤ asym 25 γ 12 then [2, 7, 12, 15, 17, 22] else [3, 8, 10, 13, 18, 23]
  let k₂ : ℕ := (asym 25 γ 12).natAbs
  let pref : List ℕ := (List.replicate k₁ w₁).flatten ++ (List.replicate k₂ w₂).flatten
  have hw₁ : FourfoldJoinDerivable 25 w₁ := by
    dsimp only [w₁]; split_ifs
    · exact f25_11_pos
    · exact f25_11_neg
  have hw₂ : FourfoldJoinDerivable 25 w₂ := by
    dsimp only [w₂]; split_ifs
    · exact f25_12_pos
    · exact f25_12_neg
  have hpref : FourfoldJoinDerivable 25 pref :=
    .join (fourfoldJoin_replicate_flatten hw₁ k₁) (fourfoldJoin_replicate_flatten hw₂ k₂)
  have hdisj : ∀ y : ℕ, w₁.count y = 0 ∨ w₂.count y = 0 := by
    intro y
    by_cases h1 : y = 1 ∨ y = 6 ∨ y = 11 ∨ y = 16 ∨ y = 20 ∨ y = 21 ∨
        y = 4 ∨ y = 5 ∨ y = 9 ∨ y = 14 ∨ y = 19 ∨ y = 24
    · right; dsimp only [w₂]
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (split_ifs <;> rfl)
    · left; dsimp only [w₁]
      split_ifs <;> (simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact h1 (by simp))
  have hle1 : ∀ y : ℕ, k₁ * w₁.count y ≤ γ.count y := by
    intro y
    by_cases hy : y = 1 ∨ y = 6 ∨ y = 11 ∨ y = 16 ∨ y = 20 ∨ y = 21 ∨
        y = 4 ∨ y = 5 ∨ y = 9 ∨ y = 14 ∨ y = 19 ∨ y = 24
    · dsimp only [w₁, k₁]
      by_cases hp : 0 ≤ asym 25 γ 11
      · rw [if_pos hp]; dsimp only [asym] at hp ⊢; norm_num at hp ⊢
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [List.count_cons, List.count_nil, beq_iff_eq]; norm_num; try omega)
      · rw [if_neg hp]; dsimp only [asym] at hp ⊢; norm_num at hp ⊢
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [List.count_cons, List.count_nil, beq_iff_eq]; norm_num; try omega)
    · have h0 : w₁.count y = 0 := by
        dsimp only [w₁]; split_ifs <;>
          (simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp))
      simp [h0]
  have hle2 : ∀ y : ℕ, k₂ * w₂.count y ≤ γ.count y := by
    intro y
    by_cases hy : y = 2 ∨ y = 7 ∨ y = 12 ∨ y = 15 ∨ y = 17 ∨ y = 22 ∨
        y = 3 ∨ y = 8 ∨ y = 10 ∨ y = 13 ∨ y = 18 ∨ y = 23
    · dsimp only [w₂, k₂]
      by_cases hp : 0 ≤ asym 25 γ 12
      · rw [if_pos hp]; dsimp only [asym] at hp ⊢; norm_num at hp ⊢
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [List.count_cons, List.count_nil, beq_iff_eq]; norm_num; try omega)
      · rw [if_neg hp]; dsimp only [asym] at hp ⊢; norm_num at hp ⊢
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [List.count_cons, List.count_nil, beq_iff_eq]; norm_num; try omega)
    · have h0 : w₂.count y = 0 := by
        dsimp only [w₂]; split_ifs <;>
          (simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp))
      simp [h0]
  have hle : ∀ y, pref.count y ≤ γ.count y := by
    intro y
    simp only [pref, List.count_append, count_flatten_replicate]
    rcases hdisj y with h0 | h0
    · rw [h0, mul_zero, zero_add]; exact hle2 y
    · rw [h0, mul_zero, add_zero]; exact hle1 y
  have hasym1 : ∀ a : ℕ, 1 ≤ a → a ≤ 12 →
      (k₁ : ℤ) * ((w₁.count a : ℤ) - (w₁.count (25 - a) : ℤ)) =
        if a = 1 ∨ a = 6 ∨ a = 11 then asym 25 γ 11
        else if a = 4 ∨ a = 5 ∨ a = 9 then -asym 25 γ 11
        else 0 := by
    intro a ha1 ha12
    dsimp only [w₁, k₁]
    by_cases hp : 0 ≤ asym 25 γ 11
    · have hk : ((asym 25 γ 11).natAbs : ℤ) = asym 25 γ 11 := by omega
      rw [if_pos hp, hk]; dsimp only [asym]
      interval_cases a <;> (norm_num; try omega)
    · have hk : ((asym 25 γ 11).natAbs : ℤ) = -asym 25 γ 11 := by omega
      rw [if_neg hp, hk]; dsimp only [asym]
      interval_cases a <;> (norm_num; try omega)
  have hasym2 : ∀ a : ℕ, 1 ≤ a → a ≤ 12 →
      (k₂ : ℤ) * ((w₂.count a : ℤ) - (w₂.count (25 - a) : ℤ)) =
        if a = 2 ∨ a = 7 ∨ a = 12 then asym 25 γ 12
        else if a = 3 ∨ a = 8 ∨ a = 10 then -asym 25 γ 12
        else 0 := by
    intro a ha1 ha12
    dsimp only [w₂, k₂]
    by_cases hp : 0 ≤ asym 25 γ 12
    · have hk : ((asym 25 γ 12).natAbs : ℤ) = asym 25 γ 12 := by omega
      rw [if_pos hp, hk]; dsimp only [asym]
      interval_cases a <;> (norm_num; try omega)
    · have hk : ((asym 25 γ 12).natAbs : ℤ) = -asym 25 γ 12 := by omega
      rw [if_neg hp, hk]; dsimp only [asym]
      interval_cases a <;> (norm_num; try omega)
  have hasym : ∀ a, 1 ≤ a → 2 * a < 25 → asym 25 pref a = asym 25 γ a := by
    intro a ha1 ha
    have ha12 : a ≤ 12 := by omega
    have hsplit : asym 25 pref a =
        (k₁ : ℤ) * ((w₁.count a : ℤ) - (w₁.count (25 - a) : ℤ)) +
        (k₂ : ℤ) * ((w₂.count a : ℤ) - (w₂.count (25 - a) : ℤ)) := by
      simp only [pref, asym, List.count_append, count_flatten_replicate]; push_cast; ring
    rw [hsplit, hasym1 a ha1 ha12, hasym2 a ha1 ha12]
    dsimp only [asym]; norm_num
    interval_cases a <;> norm_num <;> try omega
  obtain ⟨rest, hperm⟩ := perm_split_of_count_le γ pref hle
  have hrest_hc := isHodgeChar_of_split hγ (isHodgeChar_of_fourfoldJoinDerivable hpref) hperm
  have hrest_mir : ∀ a, 1 ≤ a → 2 * a < 25 → asym 25 rest a = 0 := by
    intro a ha1 ha
    have ha_eq := hasym a ha1 ha
    have hc1 := hperm.count_eq a; have hc2 := hperm.count_eq (25 - a)
    simp only [List.count_append] at hc1 hc2
    simp only [asym] at ha_eq ⊢; omega
  obtain ⟨ps, hps, hrest_perm⟩ := perm_pairJoin_of_mirror (by norm_num) hrest_hc hrest_mir
  exact .perm hperm.symm (.join hpref (.perm hrest_perm.symm (pairJoin_fourfoldJoinDerivable hps)))

/-- **All-Dimension Fourfold-Glue Completeness, Degree `25 = 5²`.** -/
theorem fermat_25_allDim_fourfoldGlue (γ : List ℕ) :
    IsHodgeChar 25 γ ↔ FourfoldGlueDerivable 25 γ :=
  ⟨fun hγ => fourfoldJoin_to_fourfoldGlue ((fermat_25_allDim_fourfoldJoin γ).mp hγ),
    isHodgeChar_of_fourfoldGlueDerivable⟩

/-! ## Section 8. Second Innovation-Gate Jump & All-Dimension Sixfold Completeness for `m = 49 = 7²` -/

/-- Every Hodge character of `X₄₉²` (surface, length 4) and `X₄₉⁴` (fourfold, length 6) is
    mirror-symmetric (zero non-pair surface or fourfold classes). -/
theorem m49_surface_and_fourfold_mirror_symm {γ : List ℕ} (hγ : IsHodgeChar 49 γ)
    (hlen : γ.length ≤ 6) :
    ∀ a : ℕ, 1 ≤ a → 2 * a < 49 → asym 49 γ a = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ :=
    fermat_49_allDim_pivot_remainder hγ
  have hsum : ∑ y ∈ range 49, γ.count y ≤ 6 := by
    rw [← length_eq_sum_count γ (fun a ha => (hγ.1 a ha).2)]; exact hlen
  have hsum_le :
      (γ.count 1 + γ.count 8 + γ.count 15 + γ.count 22 + γ.count 29 + γ.count 36 + γ.count 42 + γ.count 43) +
      (γ.count 6 + γ.count 7 + γ.count 13 + γ.count 20 + γ.count 27 + γ.count 34 + γ.count 41 + γ.count 48) +
      (γ.count 2 + γ.count 9 + γ.count 16 + γ.count 23 + γ.count 30 + γ.count 35 + γ.count 37 + γ.count 44) +
      (γ.count 5 + γ.count 12 + γ.count 14 + γ.count 19 + γ.count 26 + γ.count 33 + γ.count 40 + γ.count 47) +
      (γ.count 3 + γ.count 10 + γ.count 17 + γ.count 24 + γ.count 28 + γ.count 31 + γ.count 38 + γ.count 45) +
      (γ.count 4 + γ.count 11 + γ.count 18 + γ.count 21 + γ.count 25 + γ.count 32 + γ.count 39 + γ.count 46) ≤ 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hsum
    linarith
  dsimp only [asym] at *
  norm_num at *
  have hsplit_le : ∀ a b c d e f : ℕ, a + b + c + d + e + f ≤ 6 →
      a ≤ 6 ∧ b ≤ 6 ∧ c ≤ 6 ∧ d ≤ 6 ∧ e ≤ 6 ∧ f ≤ 6 := fun _ _ _ _ _ _ h =>
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hS1p, hS1n, hS2p, hS2n, hS3p, hS3n⟩ := hsplit_le _ _ _ _ _ _ hsum_le
  clear hsum hsum_le hlen hγ
  have hpos_of_eq : ∀ {a b c d : ℕ}, (a : ℤ) - b = (c : ℤ) - d → 1 ≤ (c : ℤ) - d → 1 ≤ a := by
    intro a b c d heq hc; omega
  have hneg_of_eq : ∀ {a b c d : ℕ}, (a : ℤ) - b = (c : ℤ) - d → (c : ℤ) - d ≤ -1 → 1 ≤ b := by
    intro a b c d heq hc; omega
  have hflip_neg : ∀ {a b : ℕ}, 1 ≤ (a : ℤ) - b → (b : ℤ) - a ≤ -1 := fun h => by omega
  have hflip_pos : ∀ {a b : ℕ}, (a : ℤ) - b ≤ -1 → 1 ≤ (b : ℤ) - a := fun h => by omega
  have height_f : ∀ {a b c d e f g h : ℕ},
      1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ e → 1 ≤ f → 1 ≤ g → 1 ≤ h →
      a + b + c + d + e + f + g + h ≤ 6 → False := fun _ _ _ _ _ _ _ _ _ => by omega
  have hd22 : (γ.count 22 : ℤ) - γ.count 27 = 0 := by
    by_contra hne
    rcases (show 1 ≤ (γ.count 22 : ℤ) - γ.count 27 ∨ (γ.count 22 : ℤ) - γ.count 27 ≤ -1 by omega) with hp | hn
    · exact height_f (hpos_of_eq h1 hp) (hpos_of_eq h8 hp) (hpos_of_eq h15 hp)
        (hpos_of_eq rfl hp) (hneg_of_eq h20 (hflip_neg hp))
        (hneg_of_eq h13 (hflip_neg hp)) (hneg_of_eq h7 (hflip_neg hp))
        (hneg_of_eq h6 (hflip_neg hp)) hS1p
    · exact height_f (hpos_of_eq h6 (hflip_pos hn)) (hpos_of_eq h7 (hflip_pos hn))
        (hpos_of_eq h13 (hflip_pos hn)) (hpos_of_eq h20 (hflip_pos hn))
        (hneg_of_eq rfl hn) (hneg_of_eq h15 hn) (hneg_of_eq h8 hn) (hneg_of_eq h1 hn) hS1n
  have hd23 : (γ.count 23 : ℤ) - γ.count 26 = 0 := by
    by_contra hne
    rcases (show 1 ≤ (γ.count 23 : ℤ) - γ.count 26 ∨ (γ.count 23 : ℤ) - γ.count 26 ≤ -1 by omega) with hp | hn
    · exact height_f (hpos_of_eq h2 hp) (hpos_of_eq h9 hp) (hpos_of_eq h16 hp)
        (hpos_of_eq rfl hp) (hneg_of_eq h19 (hflip_neg hp))
        (hneg_of_eq h14 (hflip_neg hp)) (hneg_of_eq h12 (hflip_neg hp))
        (hneg_of_eq h5 (hflip_neg hp)) hS2p
    · exact height_f (hpos_of_eq h5 (hflip_pos hn)) (hpos_of_eq h12 (hflip_pos hn))
        (hpos_of_eq h14 (hflip_pos hn)) (hpos_of_eq h19 (hflip_pos hn))
        (hneg_of_eq rfl hn) (hneg_of_eq h16 hn) (hneg_of_eq h9 hn) (hneg_of_eq h2 hn) hS2n
  have hd24 : (γ.count 24 : ℤ) - γ.count 25 = 0 := by
    by_contra hne
    rcases (show 1 ≤ (γ.count 24 : ℤ) - γ.count 25 ∨ (γ.count 24 : ℤ) - γ.count 25 ≤ -1 by omega) with hp | hn
    · exact height_f (hpos_of_eq h3 hp) (hpos_of_eq h10 hp) (hpos_of_eq h17 hp)
        (hpos_of_eq rfl hp) (hneg_of_eq h21 (hflip_neg hp))
        (hneg_of_eq h18 (hflip_neg hp)) (hneg_of_eq h11 (hflip_neg hp))
        (hneg_of_eq h4 (hflip_neg hp)) hS3p
    · exact height_f (hpos_of_eq h4 (hflip_pos hn)) (hpos_of_eq h11 (hflip_pos hn))
        (hpos_of_eq h18 (hflip_pos hn)) (hpos_of_eq h21 (hflip_pos hn))
        (hneg_of_eq rfl hn) (hneg_of_eq h17 hn) (hneg_of_eq h10 hn) (hneg_of_eq h3 hn) hS3n
  clear hS1p hS1n hS2p hS2n hS3p hS3n hpos_of_eq hneg_of_eq hflip_neg hflip_pos height_f
  intro a ha1 ha
  have : a ≤ 24 := by omega
  interval_cases a <;> norm_num <;>
    first
    | exact hd22 | exact hd23 | exact hd24
    | (linarith only [h1, hd22]) | (linarith only [h2, hd23]) | (linarith only [h3, hd24])
    | (linarith only [h4, hd24]) | (linarith only [h5, hd23]) | (linarith only [h6, hd22])
    | (linarith only [h7, hd22]) | (linarith only [h8, hd22]) | (linarith only [h9, hd23])
    | (linarith only [h10, hd24]) | (linarith only [h11, hd24]) | (linarith only [h12, hd23])
    | (linarith only [h13, hd22]) | (linarith only [h14, hd23]) | (linarith only [h15, hd22])
    | (linarith only [h16, hd23]) | (linarith only [h17, hd24]) | (linarith only [h18, hd24])
    | (linarith only [h19, hd23]) | (linarith only [h20, hd22]) | (linarith only [h21, hd24])

/-- All `FourfoldGlueDerivable 49` classes in **every** dimension are mirror-symmetric. -/
theorem m49_fourfoldGlue_mirror_invariant {γ : List ℕ} (h : FourfoldGlueDerivable 49 γ) :
    ∀ a : ℕ, 1 ≤ a → 2 * a < 49 → asym 49 γ a = 0 := by
  induction h with
  | nil => intro a _ _; simp [asym]
  | @pair x hx0 hxm =>
    intro a ha1 ha
    simp only [asym, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  | surface hγ hlen => exact m49_surface_and_fourfold_mirror_symm hγ (by omega)
  | fourfold hγ hlen => exact m49_surface_and_fourfold_mirror_symm hγ (by omega)
  | join _ _ ih1 ih2 =>
    intro a ha1 ha
    have h1 := ih1 a ha1 ha; have h2 := ih2 a ha1 ha
    simp only [asym, List.count_append] at *; omega
  | @glue x γ₁ γ₂ h1_der _ ih1 ih2 =>
    intro a ha1 ha
    have hx_bd : 0 < x ∧ x < 49 := (isHodgeChar_of_fourfoldGlueDerivable h1_der).1 x (by simp)
    have h1 := ih1 a ha1 ha; have h2 := ih2 a ha1 ha
    simp only [asym, List.count_append, List.count_cons, beq_iff_eq] at *
    split_ifs at h1 h2 ⊢ <;> omega
  | perm hp _ ih =>
    intro a ha1 ha
    have h := ih a ha1 ha
    simp only [asym, hp.count_eq] at *
    exact h

/-- **Second Innovation-Gate Jump at `m = 49 = 7²`:**
    `[1, 8, 15, 22, 29, 36, 42, 43]` is a genuine Hodge character on the Fermat sixfold `X₄₉⁶`,
    yet it is **strictly NOT derivable** from vanishing pairs, surfaces, and fourfolds under
    arbitrary Shioda `join` and `glue`! -/
theorem m49_sixfold_not_fourfoldGlueDerivable :
    IsHodgeChar 49 [1, 8, 15, 22, 29, 36, 42, 43] ∧
      ¬ FourfoldGlueDerivable 49 [1, 8, 15, 22, 29, 36, 42, 43] := by
  constructor
  · exact isHodgeChar_of_check (by decide)
  · intro hder
    have h0 := m49_fourfoldGlue_mirror_invariant hder 1 (by norm_num) (by norm_num)
    simp [asym] at h0

/-- Shioda derivability from vanishing pairs (`n = 0`) and length-8 sixfold Hodge characters
    (`n = 6`), closed under `join` and permutation. -/
inductive SixfoldJoinDerivable (m : ℕ) : List ℕ → Prop
  | nil : SixfoldJoinDerivable m []
  | pair {a : ℕ} (ha0 : 0 < a) (ham : a < m) : SixfoldJoinDerivable m [a, m - a]
  | sixfold {γ : List ℕ} (hγ : IsHodgeChar m γ) (hlen : γ.length = 8) : SixfoldJoinDerivable m γ
  | join {γ₁ γ₂ : List ℕ} :
      SixfoldJoinDerivable m γ₁ → SixfoldJoinDerivable m γ₂ → SixfoldJoinDerivable m (γ₁ ++ γ₂)
  | perm {γ₁ γ₂ : List ℕ} :
      γ₁.Perm γ₂ → SixfoldJoinDerivable m γ₁ → SixfoldJoinDerivable m γ₂

theorem isHodgeChar_of_sixfoldJoinDerivable {m : ℕ} {γ : List ℕ}
    (h : SixfoldJoinDerivable m γ) : IsHodgeChar m γ := by
  induction h with
  | nil => exact ⟨by simp, by simp, fun _ _ _ _ => by simp [weightSum]⟩
  | @pair a ha0 ham =>
    refine ⟨fun x hx => ?_, by simp, fun t _ _ ht => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · simp only [weightSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil]
      have hw := pair_weight ht ha0 ham; omega
  | sixfold hγ _ => exact hγ
  | join _ _ ih1 ih2 =>
    refine ⟨fun a ha => ?_, by rw [List.length_append]; have := ih1.2.1; have := ih2.2.1; omega,
      fun t h0 ht hg => ?_⟩
    · rcases List.mem_append.mp ha with h1 | h2
      · exact ih1.1 a h1
      · exact ih2.1 a h2
    · rw [weightSum_append, List.length_append, mul_add, add_mul, ih1.2.2 t h0 ht hg,
        ih2.2.2 t h0 ht hg]
  | perm hp _ ih =>
    refine ⟨fun a ha => ih.1 a (hp.symm.subset ha), by rw [← hp.length_eq]; exact ih.2.1,
      fun t h0 ht hg => ?_⟩
    have hw : weightSum m t _ = weightSum m t _ := (hp.map _).sum_eq
    rw [← hw, ← hp.length_eq]
    exact ih.2.2 t h0 ht hg

lemma pairJoin_sixfoldJoinDerivable {m : ℕ} {ps : List ℕ}
    (hps : ∀ a ∈ ps, 0 < a ∧ 2 * a ≤ m) :
    SixfoldJoinDerivable m (pairJoin m ps) := by
  induction ps with
  | nil => exact .nil
  | cons a ps ih =>
    have ha := hps a (by simp)
    exact .join (.pair ha.1 (by omega)) (ih fun x hx => hps x (by simp [hx]))

lemma sixfoldJoin_replicate_flatten {m : ℕ} {w : List ℕ} (hw : SixfoldJoinDerivable m w) (q : ℕ) :
    SixfoldJoinDerivable m (List.replicate q w).flatten := by
  induction q with
  | zero => exact .nil
  | succ q ih => exact .join hw ih

private lemma f49_22_pos : SixfoldJoinDerivable 49 [1, 8, 15, 22, 29, 36, 42, 43] :=
  .sixfold (isHodgeChar_of_check (by decide)) (by decide)

private lemma f49_22_neg : SixfoldJoinDerivable 49 [6, 7, 13, 20, 27, 34, 41, 48] :=
  .sixfold (isHodgeChar_of_check (by decide)) (by decide)

private lemma f49_23_pos : SixfoldJoinDerivable 49 [2, 9, 16, 23, 30, 35, 37, 44] :=
  .sixfold (isHodgeChar_of_check (by decide)) (by decide)

private lemma f49_23_neg : SixfoldJoinDerivable 49 [5, 12, 14, 19, 26, 33, 40, 47] :=
  .sixfold (isHodgeChar_of_check (by decide)) (by decide)

private lemma f49_24_pos : SixfoldJoinDerivable 49 [3, 10, 17, 24, 28, 31, 38, 45] :=
  .sixfold (isHodgeChar_of_check (by decide)) (by decide)

private lemma f49_24_neg : SixfoldJoinDerivable 49 [4, 11, 18, 21, 25, 32, 39, 46] :=
  .sixfold (isHodgeChar_of_check (by decide)) (by decide)

set_option maxHeartbeats 800000 in
/-- **All-Dimension Sixfold-Join Completeness, Degree `49 = 7²`:**
    Every Fermat Hodge character of degree `49` in **every even dimension** is a permutation of
    vanishing pairs joined with copies of the three disjoint sixfold Innovation-Gate orbits
    (or their conjugates). -/
theorem fermat_49_allDim_sixfoldJoin (γ : List ℕ) :
    IsHodgeChar 49 γ ↔ SixfoldJoinDerivable 49 γ := by
  refine ⟨fun hγ => ?_, isHodgeChar_of_sixfoldJoinDerivable⟩
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩ :=
    fermat_49_allDim_pivot_remainder hγ
  dsimp only [asym] at hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19 hl20 hl21
  norm_num at hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19 hl20 hl21
  let w₁ : List ℕ := if 0 ≤ asym 49 γ 22 then [1, 8, 15, 22, 29, 36, 42, 43] else [6, 7, 13, 20, 27, 34, 41, 48]
  let k₁ : ℕ := (asym 49 γ 22).natAbs
  let w₂ : List ℕ := if 0 ≤ asym 49 γ 23 then [2, 9, 16, 23, 30, 35, 37, 44] else [5, 12, 14, 19, 26, 33, 40, 47]
  let k₂ : ℕ := (asym 49 γ 23).natAbs
  let w₃ : List ℕ := if 0 ≤ asym 49 γ 24 then [3, 10, 17, 24, 28, 31, 38, 45] else [4, 11, 18, 21, 25, 32, 39, 46]
  let k₃ : ℕ := (asym 49 γ 24).natAbs
  let pref : List ℕ := (List.replicate k₁ w₁).flatten ++ (List.replicate k₂ w₂).flatten ++ (List.replicate k₃ w₃).flatten
  have hw₁ : SixfoldJoinDerivable 49 w₁ := by dsimp only [w₁]; split_ifs <;> [exact f49_22_pos; exact f49_22_neg]
  have hw₂ : SixfoldJoinDerivable 49 w₂ := by dsimp only [w₂]; split_ifs <;> [exact f49_23_pos; exact f49_23_neg]
  have hw₃ : SixfoldJoinDerivable 49 w₃ := by dsimp only [w₃]; split_ifs <;> [exact f49_24_pos; exact f49_24_neg]
  have hpref : SixfoldJoinDerivable 49 pref :=
    .join (.join (sixfoldJoin_replicate_flatten hw₁ k₁) (sixfoldJoin_replicate_flatten hw₂ k₂))
      (sixfoldJoin_replicate_flatten hw₃ k₃)
  have hle1 : ∀ y : ℕ, k₁ * w₁.count y ≤ γ.count y := by
    have hpa : ∀ {a b c d : ℕ}, (a : ℤ) - b = (c : ℤ) - d → 0 ≤ (c : ℤ) - d → ((c : ℤ) - d).natAbs ≤ a := by omega
    have hpb : ∀ {a b c d : ℕ}, (a : ℤ) - b = (c : ℤ) - d → 0 ≤ (d : ℤ) - c → ((d : ℤ) - c).natAbs ≤ b := by omega
    have hna : ∀ {a b c d : ℕ}, (a : ℤ) - b = (c : ℤ) - d → ¬0 ≤ (c : ℤ) - d → ((c : ℤ) - d).natAbs ≤ b := by omega
    have hnb : ∀ {a b c d : ℕ}, (a : ℤ) - b = (c : ℤ) - d → ¬0 ≤ (d : ℤ) - c → ((d : ℤ) - c).natAbs ≤ a := by omega
    have hs1 : ∀ {c d : ℕ}, 0 ≤ (c : ℤ) - d → ((c : ℤ) - d).natAbs ≤ c := by omega
    have hs2 : ∀ {c d : ℕ}, ¬0 ≤ (c : ℤ) - d → ((c : ℤ) - d).natAbs ≤ d := by omega
    intro y
    by_cases hy : y = 1 ∨ y = 8 ∨ y = 15 ∨ y = 22 ∨ y = 29 ∨ y = 36 ∨ y = 42 ∨ y = 43 ∨
        y = 6 ∨ y = 7 ∨ y = 13 ∨ y = 20 ∨ y = 27 ∨ y = 34 ∨ y = 41 ∨ y = 48
    · dsimp only [w₁, k₁]
      by_cases hp : 0 ≤ asym 49 γ 22
      · rw [if_pos hp]; dsimp only [asym] at hp ⊢
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.count_cons, List.count_nil, beq_iff_eq] <;> norm_num <;>
          first | exact hs1 hp | exact hpa hl1 hp | exact hpa hl8 hp | exact hpa hl15 hp | exact hpb hl20 hp | exact hpb hl13 hp | exact hpb hl7 hp | exact hpb hl6 hp
      · rw [if_neg hp]; dsimp only [asym] at hp ⊢
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.count_cons, List.count_nil, beq_iff_eq] <;> norm_num <;>
          first | exact hs2 hp | exact hna hl1 hp | exact hna hl8 hp | exact hna hl15 hp | exact hnb hl20 hp | exact hnb hl13 hp | exact hnb hl7 hp | exact hnb hl6 hp
    · have h0 : w₁.count y = 0 := by
        dsimp only [w₁]; split_ifs <;>
          (simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp))
      simp [h0]
  have hle2 : ∀ y : ℕ, k₂ * w₂.count y ≤ γ.count y := by
    have hpa : ∀ {a b c d : ℕ}, (a : ℤ) - b = (c : ℤ) - d → 0 ≤ (c : ℤ) - d → ((c : ℤ) - d).natAbs ≤ a := by omega
    have hpb : ∀ {a b c d : ℕ}, (a : ℤ) - b = (c : ℤ) - d → 0 ≤ (d : ℤ) - c → ((d : ℤ) - c).natAbs ≤ b := by omega
    have hna : ∀ {a b c d : ℕ}, (a : ℤ) - b = (c : ℤ) - d → ¬0 ≤ (c : ℤ) - d → ((c : ℤ) - d).natAbs ≤ b := by omega
    have hnb : ∀ {a b c d : ℕ}, (a : ℤ) - b = (c : ℤ) - d → ¬0 ≤ (d : ℤ) - c → ((d : ℤ) - c).natAbs ≤ a := by omega
    have hs1 : ∀ {c d : ℕ}, 0 ≤ (c : ℤ) - d → ((c : ℤ) - d).natAbs ≤ c := by omega
    have hs2 : ∀ {c d : ℕ}, ¬0 ≤ (c : ℤ) - d → ((c : ℤ) - d).natAbs ≤ d := by omega
    intro y
    by_cases hy : y = 2 ∨ y = 9 ∨ y = 16 ∨ y = 23 ∨ y = 30 ∨ y = 35 ∨ y = 37 ∨ y = 44 ∨
        y = 5 ∨ y = 12 ∨ y = 14 ∨ y = 19 ∨ y = 26 ∨ y = 33 ∨ y = 40 ∨ y = 47
    · dsimp only [w₂, k₂]
      by_cases hp : 0 ≤ asym 49 γ 23
      · rw [if_pos hp]; dsimp only [asym] at hp ⊢
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.count_cons, List.count_nil, beq_iff_eq] <;> norm_num <;>
          first | exact hs1 hp | exact hpa hl2 hp | exact hpa hl9 hp | exact hpa hl16 hp | exact hpb hl19 hp | exact hpb hl14 hp | exact hpb hl12 hp | exact hpb hl5 hp
      · rw [if_neg hp]; dsimp only [asym] at hp ⊢
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.count_cons, List.count_nil, beq_iff_eq] <;> norm_num <;>
          first | exact hs2 hp | exact hna hl2 hp | exact hna hl9 hp | exact hna hl16 hp | exact hnb hl19 hp | exact hnb hl14 hp | exact hnb hl12 hp | exact hnb hl5 hp
    · have h0 : w₂.count y = 0 := by
        dsimp only [w₂]; split_ifs <;>
          (simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp))
      simp [h0]
  have hle3 : ∀ y : ℕ, k₃ * w₃.count y ≤ γ.count y := by
    have hpa : ∀ {a b c d : ℕ}, (a : ℤ) - b = (c : ℤ) - d → 0 ≤ (c : ℤ) - d → ((c : ℤ) - d).natAbs ≤ a := by omega
    have hpb : ∀ {a b c d : ℕ}, (a : ℤ) - b = (c : ℤ) - d → 0 ≤ (d : ℤ) - c → ((d : ℤ) - c).natAbs ≤ b := by omega
    have hna : ∀ {a b c d : ℕ}, (a : ℤ) - b = (c : ℤ) - d → ¬0 ≤ (c : ℤ) - d → ((c : ℤ) - d).natAbs ≤ b := by omega
    have hnb : ∀ {a b c d : ℕ}, (a : ℤ) - b = (c : ℤ) - d → ¬0 ≤ (d : ℤ) - c → ((d : ℤ) - c).natAbs ≤ a := by omega
    have hs1 : ∀ {c d : ℕ}, 0 ≤ (c : ℤ) - d → ((c : ℤ) - d).natAbs ≤ c := by omega
    have hs2 : ∀ {c d : ℕ}, ¬0 ≤ (c : ℤ) - d → ((c : ℤ) - d).natAbs ≤ d := by omega
    intro y
    by_cases hy : y = 3 ∨ y = 10 ∨ y = 17 ∨ y = 24 ∨ y = 28 ∨ y = 31 ∨ y = 38 ∨ y = 45 ∨
        y = 4 ∨ y = 11 ∨ y = 18 ∨ y = 21 ∨ y = 25 ∨ y = 32 ∨ y = 39 ∨ y = 46
    · dsimp only [w₃, k₃]
      by_cases hp : 0 ≤ asym 49 γ 24
      · rw [if_pos hp]; dsimp only [asym] at hp ⊢
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.count_cons, List.count_nil, beq_iff_eq] <;> norm_num <;>
          first | exact hs1 hp | exact hpa hl3 hp | exact hpa hl10 hp | exact hpa hl17 hp | exact hpb hl21 hp | exact hpb hl18 hp | exact hpb hl11 hp | exact hpb hl4 hp
      · rw [if_neg hp]; dsimp only [asym] at hp ⊢
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.count_cons, List.count_nil, beq_iff_eq] <;> norm_num <;>
          first | exact hs2 hp | exact hna hl3 hp | exact hna hl10 hp | exact hna hl17 hp | exact hnb hl21 hp | exact hnb hl18 hp | exact hnb hl11 hp | exact hnb hl4 hp
    · have h0 : w₃.count y = 0 := by
        dsimp only [w₃]; split_ifs <;>
          (simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp))
      simp [h0]
  have hle : ∀ y, pref.count y ≤ γ.count y := by
    intro y
    simp only [pref, List.count_append, count_flatten_replicate]
    by_cases h1 : y = 1 ∨ y = 8 ∨ y = 15 ∨ y = 22 ∨ y = 29 ∨ y = 36 ∨ y = 42 ∨ y = 43 ∨
        y = 6 ∨ y = 7 ∨ y = 13 ∨ y = 20 ∨ y = 27 ∨ y = 34 ∨ y = 41 ∨ y = 48
    · have h20 : w₂.count y = 0 := by
        dsimp only [w₂]
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (split_ifs <;> rfl)
      have h30 : w₃.count y = 0 := by
        dsimp only [w₃]
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (split_ifs <;> rfl)
      rw [h20, h30, mul_zero, mul_zero, add_zero, add_zero]; exact hle1 y
    · by_cases h2 : y = 2 ∨ y = 9 ∨ y = 16 ∨ y = 23 ∨ y = 30 ∨ y = 35 ∨ y = 37 ∨ y = 44 ∨
          y = 5 ∨ y = 12 ∨ y = 14 ∨ y = 19 ∨ y = 26 ∨ y = 33 ∨ y = 40 ∨ y = 47
      · have h10 : w₁.count y = 0 := by
          dsimp only [w₁]; split_ifs <;>
            (simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact h1 (by simp))
        have h30 : w₃.count y = 0 := by
          dsimp only [w₃]
          rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (split_ifs <;> rfl)
        rw [h10, h30, mul_zero, mul_zero, zero_add, add_zero]; exact hle2 y
      · have h10 : w₁.count y = 0 := by
          dsimp only [w₁]; split_ifs <;>
            (simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact h1 (by simp))
        have h20 : w₂.count y = 0 := by
          dsimp only [w₂]; split_ifs <;>
            (simp only [List.count_eq_zero, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact h2 (by simp))
        rw [h10, h20, mul_zero, mul_zero, zero_add, zero_add]; exact hle3 y
  have h_orb_asym : ∀ (wp wn : List ℕ) (p1 p2 : ℕ → Prop) [DecidablePred p1] [DecidablePred p2],
      (∀ a, 1 ≤ a → a ≤ 24 → (wp.count a : ℤ) - (wp.count (49 - a) : ℤ) =
        if p1 a then 1 else if p2 a then -1 else 0) →
      (∀ a, 1 ≤ a → a ≤ 24 → (wn.count a : ℤ) - (wn.count (49 - a) : ℤ) =
        if p1 a then -1 else if p2 a then 1 else 0) →
      ∀ (d : ℤ) (a : ℕ), 1 ≤ a → a ≤ 24 →
        (d.natAbs : ℤ) * (((if 0 ≤ d then wp else wn).count a : ℤ) -
          ((if 0 ≤ d then wp else wn).count (49 - a) : ℤ)) =
          if p1 a then d else if p2 a then -d else 0 := by
    intro wp wn p1 p2 _ _ hwp hwn d a ha1 ha24
    by_cases hp : 0 ≤ d
    · have hk : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hp
      rw [if_pos hp, hk, hwp a ha1 ha24]; split_ifs <;> ring
    · have hk : (d.natAbs : ℤ) = -d := by omega
      rw [if_neg hp, hk, hwn a ha1 ha24]; split_ifs <;> ring
  have hasym1 : ∀ a : ℕ, 1 ≤ a → a ≤ 24 →
      (k₁ : ℤ) * ((w₁.count a : ℤ) - (w₁.count (49 - a) : ℤ)) =
        if a = 1 ∨ a = 8 ∨ a = 15 ∨ a = 22 then asym 49 γ 22
        else if a = 6 ∨ a = 7 ∨ a = 13 ∨ a = 20 then -asym 49 γ 22
        else 0 :=
    fun a ha1 ha24 => h_orb_asym [1, 8, 15, 22, 29, 36, 42, 43] [6, 7, 13, 20, 27, 34, 41, 48]
      (fun x => x = 1 ∨ x = 8 ∨ x = 15 ∨ x = 22) (fun x => x = 6 ∨ x = 7 ∨ x = 13 ∨ x = 20)
      (by intro x hx1 hx24; interval_cases x <;> decide)
      (by intro x hx1 hx24; interval_cases x <;> decide)
      (asym 49 γ 22) a ha1 ha24
  have hasym2 : ∀ a : ℕ, 1 ≤ a → a ≤ 24 →
      (k₂ : ℤ) * ((w₂.count a : ℤ) - (w₂.count (49 - a) : ℤ)) =
        if a = 2 ∨ a = 9 ∨ a = 16 ∨ a = 23 then asym 49 γ 23
        else if a = 5 ∨ a = 12 ∨ a = 14 ∨ a = 19 then -asym 49 γ 23
        else 0 :=
    fun a ha1 ha24 => h_orb_asym [2, 9, 16, 23, 30, 35, 37, 44] [5, 12, 14, 19, 26, 33, 40, 47]
      (fun x => x = 2 ∨ x = 9 ∨ x = 16 ∨ x = 23) (fun x => x = 5 ∨ x = 12 ∨ x = 14 ∨ x = 19)
      (by intro x hx1 hx24; interval_cases x <;> decide)
      (by intro x hx1 hx24; interval_cases x <;> decide)
      (asym 49 γ 23) a ha1 ha24
  have hasym3 : ∀ a : ℕ, 1 ≤ a → a ≤ 24 →
      (k₃ : ℤ) * ((w₃.count a : ℤ) - (w₃.count (49 - a) : ℤ)) =
        if a = 3 ∨ a = 10 ∨ a = 17 ∨ a = 24 then asym 49 γ 24
        else if a = 4 ∨ a = 11 ∨ a = 18 ∨ a = 21 then -asym 49 γ 24
        else 0 :=
    fun a ha1 ha24 => h_orb_asym [3, 10, 17, 24, 28, 31, 38, 45] [4, 11, 18, 21, 25, 32, 39, 46]
      (fun x => x = 3 ∨ x = 10 ∨ x = 17 ∨ x = 24) (fun x => x = 4 ∨ x = 11 ∨ x = 18 ∨ x = 21)
      (by intro x hx1 hx24; interval_cases x <;> decide)
      (by intro x hx1 hx24; interval_cases x <;> decide)
      (asym 49 γ 24) a ha1 ha24
  have hcomb : ∀ (d1 d2 d3 : ℤ) (a : ℕ), 1 ≤ a → a ≤ 24 →
      (if a = 1 ∨ a = 8 ∨ a = 15 ∨ a = 22 then d1 else if a = 6 ∨ a = 7 ∨ a = 13 ∨ a = 20 then -d1 else 0) +
      (if a = 2 ∨ a = 9 ∨ a = 16 ∨ a = 23 then d2 else if a = 5 ∨ a = 12 ∨ a = 14 ∨ a = 19 then -d2 else 0) +
      (if a = 3 ∨ a = 10 ∨ a = 17 ∨ a = 24 then d3 else if a = 4 ∨ a = 11 ∨ a = 18 ∨ a = 21 then -d3 else 0) =
      if a = 1 ∨ a = 8 ∨ a = 15 ∨ a = 22 then d1
      else if a = 6 ∨ a = 7 ∨ a = 13 ∨ a = 20 then -d1
      else if a = 2 ∨ a = 9 ∨ a = 16 ∨ a = 23 then d2
      else if a = 5 ∨ a = 12 ∨ a = 14 ∨ a = 19 then -d2
      else if a = 3 ∨ a = 10 ∨ a = 17 ∨ a = 24 then d3
      else -d3 := by
    intro d1 d2 d3 a ha1 ha24
    clear hγ hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19 hl20 hl21
    clear hw₁ hw₂ hw₃ hpref hle1 hle2 hle3 hle hasym1 hasym2 hasym3 h_orb_asym w₁ w₂ w₃ pref k₁ k₂ k₃
    interval_cases a <;> simp
  have hasym : ∀ a, 1 ≤ a → 2 * a < 49 → asym 49 pref a = asym 49 γ a := by
    intro a ha1 ha
    have ha24 : a ≤ 24 := by omega
    have hsplit : asym 49 pref a =
        (k₁ : ℤ) * ((w₁.count a : ℤ) - (w₁.count (49 - a) : ℤ)) +
        (k₂ : ℤ) * ((w₂.count a : ℤ) - (w₂.count (49 - a) : ℤ)) +
        (k₃ : ℤ) * ((w₃.count a : ℤ) - (w₃.count (49 - a) : ℤ)) := by
      simp only [pref, asym, List.count_append, count_flatten_replicate]; push_cast; ring
    rw [hsplit, hasym1 a ha1 ha24, hasym2 a ha1 ha24, hasym3 a ha1 ha24, hcomb _ _ _ a ha1 ha24]
    clear hw₁ hw₂ hw₃ hpref hle1 hle2 hle3 hle hasym1 hasym2 hasym3 h_orb_asym hcomb hsplit w₁ w₂ w₃ pref k₁ k₂ k₃
    dsimp only [asym]
    have hl22 : (γ.count 22 : ℤ) - γ.count 27 = (γ.count 22 : ℤ) - γ.count 27 := rfl
    have hl23 : (γ.count 23 : ℤ) - γ.count 26 = (γ.count 23 : ℤ) - γ.count 26 := rfl
    have hl24 : (γ.count 24 : ℤ) - γ.count 25 = (γ.count 24 : ℤ) - γ.count 25 := rfl
    interval_cases a
    · simp; exact hl1.symm
    · simp; exact hl2.symm
    · simp; exact hl3.symm
    · simp; linarith only [hl4]
    · simp; linarith only [hl5]
    · simp; linarith only [hl6]
    · simp; linarith only [hl7]
    · simp; exact hl8.symm
    · simp; exact hl9.symm
    · simp; exact hl10.symm
    · simp; linarith only [hl11]
    · simp; linarith only [hl12]
    · simp; linarith only [hl13]
    · simp; linarith only [hl14]
    · simp; exact hl15.symm
    · simp; exact hl16.symm
    · simp; exact hl17.symm
    · simp; linarith only [hl18]
    · simp; linarith only [hl19]
    · simp; linarith only [hl20]
    · simp; linarith only [hl21]
    · simp
    · simp
    · simp
  obtain ⟨rest, hperm⟩ := perm_split_of_count_le γ pref hle
  have hrest_hc := isHodgeChar_of_split hγ (isHodgeChar_of_sixfoldJoinDerivable hpref) hperm
  have hrest_mir : ∀ a, 1 ≤ a → 2 * a < 49 → asym 49 rest a = 0 := by
    intro a ha1 ha
    have ha_eq := hasym a ha1 ha
    have hc1 := hperm.count_eq a; have hc2 := hperm.count_eq (49 - a)
    simp only [List.count_append] at hc1 hc2
    simp only [asym] at ha_eq ⊢; omega
  obtain ⟨ps, hps, hrest_perm⟩ := perm_pairJoin_of_mirror (by norm_num) hrest_hc hrest_mir
  exact .perm hperm.symm (.join hpref (.perm hrest_perm.symm (pairJoin_sixfoldJoinDerivable hps)))

/-! ## Section 9. General Asymmetry-Norm Induction & Composite Completeness (`m = 10, 15`) -/

def asymNorm (m : ℕ) (γ : List ℕ) : ℕ :=
  ((List.range ((m - 1) / 2)).map fun i => (asym m γ (i + 1)).natAbs).sum

lemma asymNorm_eq_zero_iff (m : ℕ) (γ : List ℕ) :
    asymNorm m γ = 0 ↔ ∀ a, 1 ≤ a → 2 * a < m → asym m γ a = 0 := by
  simp only [asymNorm, List.sum_eq_zero_iff, List.mem_map, List.mem_range]
  constructor
  · intro h a ha1 ha
    have hi : (asym m γ (a - 1 + 1)).natAbs = 0 := h _ ⟨a - 1, by omega, rfl⟩
    rw [show a - 1 + 1 = a by omega] at hi
    exact Int.natAbs_eq_zero.mp hi
  · rintro h _ ⟨i, hi, rfl⟩
    rw [h (i + 1) (by omega) (by omega), Int.natAbs_zero]

/-- **General Peeling Induction for All-Dimension Surface-Glue Completeness.** -/
theorem allDim_surfaceGlue_of_peel {m : ℕ} (hm : 2 ≤ m)
    (hpeel : ∀ γ : List ℕ, IsHodgeChar m γ → 0 < asymNorm m γ →
      ∃ w : List ℕ, SurfaceGlueDerivable m w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range ((m - 1) / 2)).map fun i =>
          (asym m γ (i + 1) - asym m w (i + 1)).natAbs).sum < asymNorm m γ) :
    ∀ γ : List ℕ, IsHodgeChar m γ ↔ SurfaceGlueDerivable m γ := by
  have hind : ∀ N : ℕ, ∀ γ : List ℕ, asymNorm m γ = N → IsHodgeChar m γ →
      SurfaceGlueDerivable m γ := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro γ hN hγ
      by_cases hz : N = 0
      · have hmir := (asymNorm_eq_zero_iff m γ).mp (hN.trans hz)
        obtain ⟨ps, hps, hperm⟩ := perm_pairJoin_of_mirror hm hγ hmir
        exact .perm hperm.symm (pairJoin_surfaceGlueDerivable hps)
      · have hpos : 0 < asymNorm m γ := by omega
        obtain ⟨w, hw_der, hw_le, hw_dec⟩ := hpeel γ hγ hpos
        obtain ⟨rest, hperm⟩ := perm_split_of_count_le γ w hw_le
        have hrest_hc := isHodgeChar_of_split hγ (isHodgeChar_of_surfaceGlueDerivable hw_der) hperm
        have hrest_norm : asymNorm m rest =
            ((List.range ((m - 1) / 2)).map fun i =>
              (asym m γ (i + 1) - asym m w (i + 1)).natAbs).sum := by
          unfold asymNorm
          congr 1
          refine List.map_congr_left fun i _ => ?_
          have hc1 := hperm.count_eq (i + 1)
          have hc2 := hperm.count_eq (m - (i + 1))
          simp only [List.count_append] at hc1 hc2
          have heq : asym m rest (i + 1) = asym m γ (i + 1) - asym m w (i + 1) := by
            dsimp only [asym]; omega
          rw [heq]
        have hlt : asymNorm m rest < N := by omega
        exact .perm hperm.symm (.join hw_der (ih (asymNorm m rest) hlt rest rfl hrest_hc))
  intro γ
  exact ⟨fun hγ => hind (asymNorm m γ) γ rfl hγ, isHodgeChar_of_surfaceGlueDerivable⟩

/-! ### Composite Degree `m = 10 = 2 × 5` -/

theorem cert_pivot_10 : checkPivotCert 10 [1, 3, 7, 9] 20 [3, 4]
  [
    [-1, -3, 0, 0],
    [-2, 4, 0, 0],
    [0, 0, 0, 0],
    [0, 0, 0, 0]]
  [
    [20, -20],
    [-40, 20],
    [20, 0],
    [0, 20]] = true := by
  decide

theorem fermat_10_asym_lock {γ : List ℕ} (hγ : IsHodgeChar 10 γ) :
    asym 10 γ 1 = asym 10 γ 3 - asym 10 γ 4 ∧
      asym 10 γ 2 = -2 * asym 10 γ 3 + asym 10 γ 4 := by
  constructor
  · have h := pivot_remainder_of_cert cert_pivot_10 hγ (a := 1) (by norm_num) (by norm_num)
    change (20 : ℤ) * asym 10 γ 1 = 20 * asym 10 γ 3 + (-20 * asym 10 γ 4 + 0) at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_10 hγ (a := 2) (by norm_num) (by norm_num)
    change (20 : ℤ) * asym 10 γ 2 = -40 * asym 10 γ 3 + (20 * asym 10 γ 4 + 0) at h; omega

private lemma s10_1 : SurfaceGlueDerivable 10 [1, 3, 8, 8] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s10_2 : SurfaceGlueDerivable 10 [2, 2, 7, 9] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s10_3 : SurfaceGlueDerivable 10 [3, 4, 4, 9] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s10_4 : SurfaceGlueDerivable 10 [1, 6, 6, 7] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s10_5 : SurfaceGlueDerivable 10 [1, 5, 6, 8] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s10_6 : SurfaceGlueDerivable 10 [2, 4, 5, 9] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s10_7 : SurfaceGlueDerivable 10 [3, 4, 5, 8] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s10_8 : SurfaceGlueDerivable 10 [2, 5, 6, 7] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)

private lemma g10_1 : SurfaceGlueDerivable 10 [1, 1, 6, 6, 8, 8] := by
  have h1 : SurfaceGlueDerivable 10 (3 :: [1, 8, 8]) := .perm (by decide : [1, 3, 8, 8].Perm (3 :: [1, 8, 8])) s10_1
  have h2 : SurfaceGlueDerivable 10 (7 :: [1, 6, 6]) := .perm (by decide : [1, 6, 6, 7].Perm (7 :: [1, 6, 6])) s10_4
  exact .perm (by decide : ([1, 8, 8] ++ [1, 6, 6]).Perm [1, 1, 6, 6, 8, 8]) (.glue h1 h2)

private lemma g10_2 : SurfaceGlueDerivable 10 [2, 2, 4, 4, 9, 9] := by
  have h1 : SurfaceGlueDerivable 10 (7 :: [2, 2, 9]) := .perm (by decide : [2, 2, 7, 9].Perm (7 :: [2, 2, 9])) s10_2
  have h2 : SurfaceGlueDerivable 10 (3 :: [4, 4, 9]) := .perm (by decide : [3, 4, 4, 9].Perm (3 :: [4, 4, 9])) s10_3
  exact .perm (by decide : ([2, 2, 9] ++ [4, 4, 9]).Perm [2, 2, 4, 4, 9, 9]) (.glue h1 h2)

private lemma g10_3 : SurfaceGlueDerivable 10 [3, 3, 4, 4, 8, 8] := by
  have h1 : SurfaceGlueDerivable 10 (1 :: [3, 8, 8]) := s10_1
  have h2 : SurfaceGlueDerivable 10 (9 :: [3, 4, 4]) := .perm (by decide : [3, 4, 4, 9].Perm (9 :: [3, 4, 4])) s10_3
  exact .perm (by decide : ([3, 8, 8] ++ [3, 4, 4]).Perm [3, 3, 4, 4, 8, 8]) (.glue h1 h2)

private lemma g10_4 : SurfaceGlueDerivable 10 [2, 2, 6, 6, 7, 7] := by
  have h1 : SurfaceGlueDerivable 10 (1 :: [6, 6, 7]) := s10_4
  have h2 : SurfaceGlueDerivable 10 (9 :: [2, 2, 7]) := .perm (by decide : [2, 2, 7, 9].Perm (9 :: [2, 2, 7])) s10_2
  exact .perm (by decide : ([6, 6, 7] ++ [2, 2, 7]).Perm [2, 2, 6, 6, 7, 7]) (.glue h1 h2)

set_option maxHeartbeats 800000 in
/-- **All-Dimension Surface-Glue Completeness, Composite Degree `10 = 2 × 5`.** -/
theorem fermat_10_allDim_surfaceGlue (γ : List ℕ) :
    IsHodgeChar 10 γ ↔ SurfaceGlueDerivable 10 γ := by
  refine allDim_surfaceGlue_of_peel (by norm_num) ?_ γ
  intro γ hγ hpos
  obtain ⟨hl1, hl2⟩ := fermat_10_asym_lock hγ
  have hlen_sum : γ.length = γ.count 1 + γ.count 2 + γ.count 3 + γ.count 4 + γ.count 5 +
      γ.count 6 + γ.count 7 + γ.count 8 + γ.count 9 := by
    have := length_eq_sum_count γ (fun a ha => (hγ.1 a ha).2)
    have hc0 : γ.count 0 = 0 := List.count_eq_zero.mpr fun h0 => absurd (hγ.1 0 h0).1 (by omega)
    simp [Finset.sum_range_succ, hc0] at this; omega
  have hlen_ev := hγ.2.1
  set d1 := asym 10 γ 1
  set d2 := asym 10 γ 2
  set d3 := asym 10 γ 3
  set d4 := asym 10 γ 4
  have hd_defs : d1 = (γ.count 1 : ℤ) - γ.count 9 ∧ d2 = (γ.count 2 : ℤ) - γ.count 8 ∧
      d3 = (γ.count 3 : ℤ) - γ.count 7 ∧ d4 = (γ.count 4 : ℤ) - γ.count 6 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have h5_of_odd : d4 % 2 = 1 → 1 ≤ γ.count 5 := by
    intro hodd
    omega
  have hpos' : 0 < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
    simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add] at hpos
    exact hpos

  have s10_1_peel : 1 ≤ d1 ∧ d2 ≤ -2 ∧ 1 ≤ d3 →
      ∃ w : List ℕ, SurfaceGlueDerivable 10 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 w (i + 1)).natAbs).sum <
          asymNorm 10 γ := by
    intro hcond
    refine ⟨[1, 3, 8, 8], s10_1, ?_, ?_⟩
    · intro y
      by_cases hy : y = 1 ∨ y = 3 ∨ y = 8
      · rcases hy with rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 1; omega
        · change (1 : ℕ) ≤ γ.count 3; omega
        · change (2 : ℕ) ≤ γ.count 8; omega
      · have hc0 : ([1, 3, 8, 8] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 [1, 3, 8, 8] (i + 1)).natAbs).sum =
          (asym 10 γ 1 - asym 10 [1, 3, 8, 8] 1).natAbs + (asym 10 γ 2 - asym 10 [1, 3, 8, 8] 2).natAbs + (asym 10 γ 3 - asym 10 [1, 3, 8, 8] 3).natAbs + (asym 10 γ 4 - asym 10 [1, 3, 8, 8] 4).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 10 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 10 [1, 3, 8, 8] 1 = 1 := by decide
      have hw2 : asym 10 [1, 3, 8, 8] 2 = -2 := by decide
      have hw3 : asym 10 [1, 3, 8, 8] 3 = 1 := by decide
      have hw4 : asym 10 [1, 3, 8, 8] 4 = 0 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4]
      have hdec : ∀ d1 d2 d3 d4 : ℤ, 1 ≤ d1 ∧ d2 ≤ -2 ∧ 1 ≤ d3 → (d1 - (1)).natAbs + (d2 - (-2)).natAbs + (d3 - (1)).natAbs + (d4 - (0)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        intro d1 d2 d3 d4 h; omega
      exact hdec d1 d2 d3 d4 hcond

  have s10_2_peel : d1 ≤ -1 ∧ 2 ≤ d2 ∧ d3 ≤ -1 →
      ∃ w : List ℕ, SurfaceGlueDerivable 10 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 w (i + 1)).natAbs).sum <
          asymNorm 10 γ := by
    intro hcond
    refine ⟨[2, 2, 7, 9], s10_2, ?_, ?_⟩
    · intro y
      by_cases hy : y = 2 ∨ y = 7 ∨ y = 9
      · rcases hy with rfl | rfl | rfl
        · change (2 : ℕ) ≤ γ.count 2; omega
        · change (1 : ℕ) ≤ γ.count 7; omega
        · change (1 : ℕ) ≤ γ.count 9; omega
      · have hc0 : ([2, 2, 7, 9] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 [2, 2, 7, 9] (i + 1)).natAbs).sum =
          (asym 10 γ 1 - asym 10 [2, 2, 7, 9] 1).natAbs + (asym 10 γ 2 - asym 10 [2, 2, 7, 9] 2).natAbs + (asym 10 γ 3 - asym 10 [2, 2, 7, 9] 3).natAbs + (asym 10 γ 4 - asym 10 [2, 2, 7, 9] 4).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 10 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 10 [2, 2, 7, 9] 1 = -1 := by decide
      have hw2 : asym 10 [2, 2, 7, 9] 2 = 2 := by decide
      have hw3 : asym 10 [2, 2, 7, 9] 3 = -1 := by decide
      have hw4 : asym 10 [2, 2, 7, 9] 4 = 0 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4]
      have hdec : ∀ d1 d2 d3 d4 : ℤ, d1 ≤ -1 ∧ 2 ≤ d2 ∧ d3 ≤ -1 → (d1 - (-1)).natAbs + (d2 - (2)).natAbs + (d3 - (-1)).natAbs + (d4 - (0)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        intro d1 d2 d3 d4 h; omega
      exact hdec d1 d2 d3 d4 hcond

  have s10_3_peel : d1 ≤ -1 ∧ 1 ≤ d3 ∧ 2 ≤ d4 →
      ∃ w : List ℕ, SurfaceGlueDerivable 10 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 w (i + 1)).natAbs).sum <
          asymNorm 10 γ := by
    intro hcond
    refine ⟨[3, 4, 4, 9], s10_3, ?_, ?_⟩
    · intro y
      by_cases hy : y = 3 ∨ y = 4 ∨ y = 9
      · rcases hy with rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 3; omega
        · change (2 : ℕ) ≤ γ.count 4; omega
        · change (1 : ℕ) ≤ γ.count 9; omega
      · have hc0 : ([3, 4, 4, 9] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 [3, 4, 4, 9] (i + 1)).natAbs).sum =
          (asym 10 γ 1 - asym 10 [3, 4, 4, 9] 1).natAbs + (asym 10 γ 2 - asym 10 [3, 4, 4, 9] 2).natAbs + (asym 10 γ 3 - asym 10 [3, 4, 4, 9] 3).natAbs + (asym 10 γ 4 - asym 10 [3, 4, 4, 9] 4).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 10 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 10 [3, 4, 4, 9] 1 = -1 := by decide
      have hw2 : asym 10 [3, 4, 4, 9] 2 = 0 := by decide
      have hw3 : asym 10 [3, 4, 4, 9] 3 = 1 := by decide
      have hw4 : asym 10 [3, 4, 4, 9] 4 = 2 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4]
      have hdec : ∀ d1 d2 d3 d4 : ℤ, d1 ≤ -1 ∧ 1 ≤ d3 ∧ 2 ≤ d4 → (d1 - (-1)).natAbs + (d2 - (0)).natAbs + (d3 - (1)).natAbs + (d4 - (2)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        intro d1 d2 d3 d4 h; omega
      exact hdec d1 d2 d3 d4 hcond

  have s10_4_peel : 1 ≤ d1 ∧ d3 ≤ -1 ∧ d4 ≤ -2 →
      ∃ w : List ℕ, SurfaceGlueDerivable 10 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 w (i + 1)).natAbs).sum <
          asymNorm 10 γ := by
    intro hcond
    refine ⟨[1, 6, 6, 7], s10_4, ?_, ?_⟩
    · intro y
      by_cases hy : y = 1 ∨ y = 6 ∨ y = 7
      · rcases hy with rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 1; omega
        · change (2 : ℕ) ≤ γ.count 6; omega
        · change (1 : ℕ) ≤ γ.count 7; omega
      · have hc0 : ([1, 6, 6, 7] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 [1, 6, 6, 7] (i + 1)).natAbs).sum =
          (asym 10 γ 1 - asym 10 [1, 6, 6, 7] 1).natAbs + (asym 10 γ 2 - asym 10 [1, 6, 6, 7] 2).natAbs + (asym 10 γ 3 - asym 10 [1, 6, 6, 7] 3).natAbs + (asym 10 γ 4 - asym 10 [1, 6, 6, 7] 4).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 10 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 10 [1, 6, 6, 7] 1 = 1 := by decide
      have hw2 : asym 10 [1, 6, 6, 7] 2 = 0 := by decide
      have hw3 : asym 10 [1, 6, 6, 7] 3 = -1 := by decide
      have hw4 : asym 10 [1, 6, 6, 7] 4 = -2 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4]
      have hdec : ∀ d1 d2 d3 d4 : ℤ, 1 ≤ d1 ∧ d3 ≤ -1 ∧ d4 ≤ -2 → (d1 - (1)).natAbs + (d2 - (0)).natAbs + (d3 - (-1)).natAbs + (d4 - (-2)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        intro d1 d2 d3 d4 h; omega
      exact hdec d1 d2 d3 d4 hcond

  have s10_5_peel : 1 ≤ d1 ∧ d2 ≤ -1 ∧ d4 ≤ -1 ∧ d4 % 2 = 1 →
      ∃ w : List ℕ, SurfaceGlueDerivable 10 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 w (i + 1)).natAbs).sum <
          asymNorm 10 γ := by
    intro hcond
    refine ⟨[1, 5, 6, 8], s10_5, ?_, ?_⟩
    · intro y
      by_cases hy : y = 1 ∨ y = 5 ∨ y = 6 ∨ y = 8
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 1; have := h5_of_odd hcond.2.2.2; omega
        · change (1 : ℕ) ≤ γ.count 5; have := h5_of_odd hcond.2.2.2; omega
        · change (1 : ℕ) ≤ γ.count 6; have := h5_of_odd hcond.2.2.2; omega
        · change (1 : ℕ) ≤ γ.count 8; have := h5_of_odd hcond.2.2.2; omega
      · have hc0 : ([1, 5, 6, 8] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 [1, 5, 6, 8] (i + 1)).natAbs).sum =
          (asym 10 γ 1 - asym 10 [1, 5, 6, 8] 1).natAbs + (asym 10 γ 2 - asym 10 [1, 5, 6, 8] 2).natAbs + (asym 10 γ 3 - asym 10 [1, 5, 6, 8] 3).natAbs + (asym 10 γ 4 - asym 10 [1, 5, 6, 8] 4).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 10 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 10 [1, 5, 6, 8] 1 = 1 := by decide
      have hw2 : asym 10 [1, 5, 6, 8] 2 = -1 := by decide
      have hw3 : asym 10 [1, 5, 6, 8] 3 = 0 := by decide
      have hw4 : asym 10 [1, 5, 6, 8] 4 = -1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4]
      have hdec : ∀ d1 d2 d3 d4 : ℤ, 1 ≤ d1 ∧ d2 ≤ -1 ∧ d4 ≤ -1 ∧ d4 % 2 = 1 → (d1 - (1)).natAbs + (d2 - (-1)).natAbs + (d3 - (0)).natAbs + (d4 - (-1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        intro d1 d2 d3 d4 h; omega
      exact hdec d1 d2 d3 d4 hcond

  have s10_6_peel : d1 ≤ -1 ∧ 1 ≤ d2 ∧ 1 ≤ d4 ∧ d4 % 2 = 1 →
      ∃ w : List ℕ, SurfaceGlueDerivable 10 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 w (i + 1)).natAbs).sum <
          asymNorm 10 γ := by
    intro hcond
    refine ⟨[2, 4, 5, 9], s10_6, ?_, ?_⟩
    · intro y
      by_cases hy : y = 2 ∨ y = 4 ∨ y = 5 ∨ y = 9
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 2; have := h5_of_odd hcond.2.2.2; omega
        · change (1 : ℕ) ≤ γ.count 4; have := h5_of_odd hcond.2.2.2; omega
        · change (1 : ℕ) ≤ γ.count 5; have := h5_of_odd hcond.2.2.2; omega
        · change (1 : ℕ) ≤ γ.count 9; have := h5_of_odd hcond.2.2.2; omega
      · have hc0 : ([2, 4, 5, 9] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 [2, 4, 5, 9] (i + 1)).natAbs).sum =
          (asym 10 γ 1 - asym 10 [2, 4, 5, 9] 1).natAbs + (asym 10 γ 2 - asym 10 [2, 4, 5, 9] 2).natAbs + (asym 10 γ 3 - asym 10 [2, 4, 5, 9] 3).natAbs + (asym 10 γ 4 - asym 10 [2, 4, 5, 9] 4).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 10 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 10 [2, 4, 5, 9] 1 = -1 := by decide
      have hw2 : asym 10 [2, 4, 5, 9] 2 = 1 := by decide
      have hw3 : asym 10 [2, 4, 5, 9] 3 = 0 := by decide
      have hw4 : asym 10 [2, 4, 5, 9] 4 = 1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4]
      have hdec : ∀ d1 d2 d3 d4 : ℤ, d1 ≤ -1 ∧ 1 ≤ d2 ∧ 1 ≤ d4 ∧ d4 % 2 = 1 → (d1 - (-1)).natAbs + (d2 - (1)).natAbs + (d3 - (0)).natAbs + (d4 - (1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        intro d1 d2 d3 d4 h; omega
      exact hdec d1 d2 d3 d4 hcond

  have s10_7_peel : d2 ≤ -1 ∧ 1 ≤ d3 ∧ 1 ≤ d4 ∧ d4 % 2 = 1 →
      ∃ w : List ℕ, SurfaceGlueDerivable 10 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 w (i + 1)).natAbs).sum <
          asymNorm 10 γ := by
    intro hcond
    refine ⟨[3, 4, 5, 8], s10_7, ?_, ?_⟩
    · intro y
      by_cases hy : y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 8
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 3; have := h5_of_odd hcond.2.2.2; omega
        · change (1 : ℕ) ≤ γ.count 4; have := h5_of_odd hcond.2.2.2; omega
        · change (1 : ℕ) ≤ γ.count 5; have := h5_of_odd hcond.2.2.2; omega
        · change (1 : ℕ) ≤ γ.count 8; have := h5_of_odd hcond.2.2.2; omega
      · have hc0 : ([3, 4, 5, 8] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 [3, 4, 5, 8] (i + 1)).natAbs).sum =
          (asym 10 γ 1 - asym 10 [3, 4, 5, 8] 1).natAbs + (asym 10 γ 2 - asym 10 [3, 4, 5, 8] 2).natAbs + (asym 10 γ 3 - asym 10 [3, 4, 5, 8] 3).natAbs + (asym 10 γ 4 - asym 10 [3, 4, 5, 8] 4).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 10 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 10 [3, 4, 5, 8] 1 = 0 := by decide
      have hw2 : asym 10 [3, 4, 5, 8] 2 = -1 := by decide
      have hw3 : asym 10 [3, 4, 5, 8] 3 = 1 := by decide
      have hw4 : asym 10 [3, 4, 5, 8] 4 = 1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4]
      have hdec : ∀ d1 d2 d3 d4 : ℤ, d2 ≤ -1 ∧ 1 ≤ d3 ∧ 1 ≤ d4 ∧ d4 % 2 = 1 → (d1 - (0)).natAbs + (d2 - (-1)).natAbs + (d3 - (1)).natAbs + (d4 - (1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        intro d1 d2 d3 d4 h; omega
      exact hdec d1 d2 d3 d4 hcond

  have s10_8_peel : 1 ≤ d2 ∧ d3 ≤ -1 ∧ d4 ≤ -1 ∧ d4 % 2 = 1 →
      ∃ w : List ℕ, SurfaceGlueDerivable 10 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 w (i + 1)).natAbs).sum <
          asymNorm 10 γ := by
    intro hcond
    refine ⟨[2, 5, 6, 7], s10_8, ?_, ?_⟩
    · intro y
      by_cases hy : y = 2 ∨ y = 5 ∨ y = 6 ∨ y = 7
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 2; have := h5_of_odd hcond.2.2.2; omega
        · change (1 : ℕ) ≤ γ.count 5; have := h5_of_odd hcond.2.2.2; omega
        · change (1 : ℕ) ≤ γ.count 6; have := h5_of_odd hcond.2.2.2; omega
        · change (1 : ℕ) ≤ γ.count 7; have := h5_of_odd hcond.2.2.2; omega
      · have hc0 : ([2, 5, 6, 7] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 [2, 5, 6, 7] (i + 1)).natAbs).sum =
          (asym 10 γ 1 - asym 10 [2, 5, 6, 7] 1).natAbs + (asym 10 γ 2 - asym 10 [2, 5, 6, 7] 2).natAbs + (asym 10 γ 3 - asym 10 [2, 5, 6, 7] 3).natAbs + (asym 10 γ 4 - asym 10 [2, 5, 6, 7] 4).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 10 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 10 [2, 5, 6, 7] 1 = 0 := by decide
      have hw2 : asym 10 [2, 5, 6, 7] 2 = 1 := by decide
      have hw3 : asym 10 [2, 5, 6, 7] 3 = -1 := by decide
      have hw4 : asym 10 [2, 5, 6, 7] 4 = -1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4]
      have hdec : ∀ d1 d2 d3 d4 : ℤ, 1 ≤ d2 ∧ d3 ≤ -1 ∧ d4 ≤ -1 ∧ d4 % 2 = 1 → (d1 - (0)).natAbs + (d2 - (1)).natAbs + (d3 - (-1)).natAbs + (d4 - (-1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        intro d1 d2 d3 d4 h; omega
      exact hdec d1 d2 d3 d4 hcond

  have g10_1_peel : 2 ≤ d1 ∧ d2 ≤ -2 ∧ d4 ≤ -2 →
      ∃ w : List ℕ, SurfaceGlueDerivable 10 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 w (i + 1)).natAbs).sum <
          asymNorm 10 γ := by
    intro hcond
    refine ⟨[1, 1, 6, 6, 8, 8], g10_1, ?_, ?_⟩
    · intro y
      by_cases hy : y = 1 ∨ y = 6 ∨ y = 8
      · rcases hy with rfl | rfl | rfl
        · change (2 : ℕ) ≤ γ.count 1; omega
        · change (2 : ℕ) ≤ γ.count 6; omega
        · change (2 : ℕ) ≤ γ.count 8; omega
      · have hc0 : ([1, 1, 6, 6, 8, 8] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 [1, 1, 6, 6, 8, 8] (i + 1)).natAbs).sum =
          (asym 10 γ 1 - asym 10 [1, 1, 6, 6, 8, 8] 1).natAbs + (asym 10 γ 2 - asym 10 [1, 1, 6, 6, 8, 8] 2).natAbs + (asym 10 γ 3 - asym 10 [1, 1, 6, 6, 8, 8] 3).natAbs + (asym 10 γ 4 - asym 10 [1, 1, 6, 6, 8, 8] 4).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 10 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 10 [1, 1, 6, 6, 8, 8] 1 = 2 := by decide
      have hw2 : asym 10 [1, 1, 6, 6, 8, 8] 2 = -2 := by decide
      have hw3 : asym 10 [1, 1, 6, 6, 8, 8] 3 = 0 := by decide
      have hw4 : asym 10 [1, 1, 6, 6, 8, 8] 4 = -2 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4]
      have hdec : ∀ d1 d2 d3 d4 : ℤ, 2 ≤ d1 ∧ d2 ≤ -2 ∧ d4 ≤ -2 → (d1 - (2)).natAbs + (d2 - (-2)).natAbs + (d3 - (0)).natAbs + (d4 - (-2)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        intro d1 d2 d3 d4 h; omega
      exact hdec d1 d2 d3 d4 hcond

  have g10_2_peel : d1 ≤ -2 ∧ 2 ≤ d2 ∧ 2 ≤ d4 →
      ∃ w : List ℕ, SurfaceGlueDerivable 10 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 w (i + 1)).natAbs).sum <
          asymNorm 10 γ := by
    intro hcond
    refine ⟨[2, 2, 4, 4, 9, 9], g10_2, ?_, ?_⟩
    · intro y
      by_cases hy : y = 2 ∨ y = 4 ∨ y = 9
      · rcases hy with rfl | rfl | rfl
        · change (2 : ℕ) ≤ γ.count 2; omega
        · change (2 : ℕ) ≤ γ.count 4; omega
        · change (2 : ℕ) ≤ γ.count 9; omega
      · have hc0 : ([2, 2, 4, 4, 9, 9] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 [2, 2, 4, 4, 9, 9] (i + 1)).natAbs).sum =
          (asym 10 γ 1 - asym 10 [2, 2, 4, 4, 9, 9] 1).natAbs + (asym 10 γ 2 - asym 10 [2, 2, 4, 4, 9, 9] 2).natAbs + (asym 10 γ 3 - asym 10 [2, 2, 4, 4, 9, 9] 3).natAbs + (asym 10 γ 4 - asym 10 [2, 2, 4, 4, 9, 9] 4).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 10 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 10 [2, 2, 4, 4, 9, 9] 1 = -2 := by decide
      have hw2 : asym 10 [2, 2, 4, 4, 9, 9] 2 = 2 := by decide
      have hw3 : asym 10 [2, 2, 4, 4, 9, 9] 3 = 0 := by decide
      have hw4 : asym 10 [2, 2, 4, 4, 9, 9] 4 = 2 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4]
      have hdec : ∀ d1 d2 d3 d4 : ℤ, d1 ≤ -2 ∧ 2 ≤ d2 ∧ 2 ≤ d4 → (d1 - (-2)).natAbs + (d2 - (2)).natAbs + (d3 - (0)).natAbs + (d4 - (2)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        intro d1 d2 d3 d4 h; omega
      exact hdec d1 d2 d3 d4 hcond

  have g10_3_peel : d2 ≤ -2 ∧ 2 ≤ d3 ∧ 2 ≤ d4 →
      ∃ w : List ℕ, SurfaceGlueDerivable 10 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 w (i + 1)).natAbs).sum <
          asymNorm 10 γ := by
    intro hcond
    refine ⟨[3, 3, 4, 4, 8, 8], g10_3, ?_, ?_⟩
    · intro y
      by_cases hy : y = 3 ∨ y = 4 ∨ y = 8
      · rcases hy with rfl | rfl | rfl
        · change (2 : ℕ) ≤ γ.count 3; omega
        · change (2 : ℕ) ≤ γ.count 4; omega
        · change (2 : ℕ) ≤ γ.count 8; omega
      · have hc0 : ([3, 3, 4, 4, 8, 8] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 [3, 3, 4, 4, 8, 8] (i + 1)).natAbs).sum =
          (asym 10 γ 1 - asym 10 [3, 3, 4, 4, 8, 8] 1).natAbs + (asym 10 γ 2 - asym 10 [3, 3, 4, 4, 8, 8] 2).natAbs + (asym 10 γ 3 - asym 10 [3, 3, 4, 4, 8, 8] 3).natAbs + (asym 10 γ 4 - asym 10 [3, 3, 4, 4, 8, 8] 4).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 10 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 10 [3, 3, 4, 4, 8, 8] 1 = 0 := by decide
      have hw2 : asym 10 [3, 3, 4, 4, 8, 8] 2 = -2 := by decide
      have hw3 : asym 10 [3, 3, 4, 4, 8, 8] 3 = 2 := by decide
      have hw4 : asym 10 [3, 3, 4, 4, 8, 8] 4 = 2 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4]
      have hdec : ∀ d1 d2 d3 d4 : ℤ, d2 ≤ -2 ∧ 2 ≤ d3 ∧ 2 ≤ d4 → (d1 - (0)).natAbs + (d2 - (-2)).natAbs + (d3 - (2)).natAbs + (d4 - (2)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        intro d1 d2 d3 d4 h; omega
      exact hdec d1 d2 d3 d4 hcond

  have g10_4_peel : 2 ≤ d2 ∧ d3 ≤ -2 ∧ d4 ≤ -2 →
      ∃ w : List ℕ, SurfaceGlueDerivable 10 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 w (i + 1)).natAbs).sum <
          asymNorm 10 γ := by
    intro hcond
    refine ⟨[2, 2, 6, 6, 7, 7], g10_4, ?_, ?_⟩
    · intro y
      by_cases hy : y = 2 ∨ y = 6 ∨ y = 7
      · rcases hy with rfl | rfl | rfl
        · change (2 : ℕ) ≤ γ.count 2; omega
        · change (2 : ℕ) ≤ γ.count 6; omega
        · change (2 : ℕ) ≤ γ.count 7; omega
      · have hc0 : ([2, 2, 6, 6, 7, 7] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 4).map fun i => (asym 10 γ (i + 1) - asym 10 [2, 2, 6, 6, 7, 7] (i + 1)).natAbs).sum =
          (asym 10 γ 1 - asym 10 [2, 2, 6, 6, 7, 7] 1).natAbs + (asym 10 γ 2 - asym 10 [2, 2, 6, 6, 7, 7] 2).natAbs + (asym 10 γ 3 - asym 10 [2, 2, 6, 6, 7, 7] 3).natAbs + (asym 10 γ 4 - asym 10 [2, 2, 6, 6, 7, 7] 4).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 10 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 10 [2, 2, 6, 6, 7, 7] 1 = 0 := by decide
      have hw2 : asym 10 [2, 2, 6, 6, 7, 7] 2 = 2 := by decide
      have hw3 : asym 10 [2, 2, 6, 6, 7, 7] 3 = -2 := by decide
      have hw4 : asym 10 [2, 2, 6, 6, 7, 7] 4 = -2 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4]
      have hdec : ∀ d1 d2 d3 d4 : ℤ, 2 ≤ d2 ∧ d3 ≤ -2 ∧ d4 ≤ -2 → (d1 - (0)).natAbs + (d2 - (2)).natAbs + (d3 - (-2)).natAbs + (d4 - (-2)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs := by
        intro d1 d2 d3 d4 h; omega
      exact hdec d1 d2 d3 d4 hcond

  clear hγ hpos hlen_sum hlen_ev h5_of_odd hd_defs
  clear_value d1 d2 d3 d4
  by_cases t10_b0 : 0 ≤ d4
  ·
    by_cases t10_b1 : 0 ≤ d3
    ·
      by_cases t10_b2 : 1 ≤ d1
      ·
        exact s10_1_peel (by omega)
      ·
        by_cases t10_b3 : 1 ≤ d4
        ·
          by_cases t10_b4 : 1 ≤ d3
          ·
            by_cases t10_b5 : 0 ≤ d2
            ·
              exact s10_3_peel (by omega)
            ·
              by_cases t10_b6 : 0 ≤ d1
              ·
                by_cases t10_p7 : d4 % 2 = 1
                ·
                  exact s10_7_peel (by omega)
                ·
                  exact g10_3_peel (by omega)
              ·
                exact s10_3_peel (by omega)
          ·
            by_cases t10_b8 : 0 ≤ d2
            ·
              by_cases t10_b9 : 1 ≤ d2
              ·
                by_cases t10_b10 : 0 ≤ d1
                ·
                  omega
                ·
                  by_cases t10_p11 : d4 % 2 = 1
                  ·
                    exact s10_6_peel (by omega)
                  ·
                    exact g10_2_peel (by omega)
              ·
                omega
            ·
              omega
        ·
          have hzero : d1 = 0 ∧ d2 = 0 ∧ d3 = 0 ∧ d4 = 0 :=
            ⟨by linarith, by linarith, by linarith, by linarith⟩
          simp [hzero] at hpos'
    ·
      exact s10_2_peel (by omega)
  ·
    by_cases t10_b12 : 1 ≤ d3
    ·
      exact s10_1_peel (by omega)
    ·
      by_cases t10_b13 : 0 ≤ d1
      ·
        by_cases t10_b14 : 0 ≤ d3
        ·
          by_cases t10_b15 : 0 ≤ d2
          ·
            omega
          ·
            by_cases t10_b16 : 1 ≤ d1
            ·
              by_cases t10_p17 : d4 % 2 = 1
              ·
                exact s10_5_peel (by omega)
              ·
                exact g10_1_peel (by omega)
            ·
              omega
        ·
          by_cases t10_b18 : 0 ≤ d2
          ·
            by_cases t10_b19 : 1 ≤ d2
            ·
              by_cases t10_b20 : 1 ≤ d1
              ·
                exact s10_4_peel (by omega)
              ·
                by_cases t10_p21 : d4 % 2 = 1
                ·
                  exact s10_8_peel (by omega)
                ·
                  exact g10_4_peel (by omega)
            ·
              exact s10_4_peel (by omega)
          ·
            exact s10_4_peel (by omega)
      ·
        exact s10_2_peel (by omega)

/-! ### Composite Degree `m = 15 = 3 × 5` (First Product of Two Odd Primes) -/

theorem cert_pivot_15 : checkPivotCert 15 [1, 2, 4, 7, 8, 11, 13, 14] 30 [5, 6, 7]
  [
    [0, -2, -1, -1, 0, 0, 0, 0],
    [1, -2, 1, 2, 0, 0, 0, 0],
    [-3, 3, 1, -1, 0, 0, 0, 0],
    [-2, 3, -1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0]]
  [
    [0, 30, 30],
    [30, 0, 30],
    [-30, -30, -60],
    [-30, -30, -30],
    [30, 0, 0],
    [0, 30, 0],
    [0, 0, 30]] = true := by
  decide

theorem fermat_15_asym_lock {γ : List ℕ} (hγ : IsHodgeChar 15 γ) :
    asym 15 γ 1 = asym 15 γ 6 + asym 15 γ 7 ∧
    asym 15 γ 2 = asym 15 γ 5 + asym 15 γ 7 ∧
    asym 15 γ 3 = -asym 15 γ 5 - asym 15 γ 6 - 2 * asym 15 γ 7 ∧
    asym 15 γ 4 = -asym 15 γ 5 - asym 15 γ 6 - asym 15 γ 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := pivot_remainder_of_cert cert_pivot_15 hγ (a := 1) (by norm_num) (by norm_num)
    change (30 : ℤ) * asym 15 γ 1 = 0 * asym 15 γ 5 + (30 * asym 15 γ 6 + (30 * asym 15 γ 7 + 0)) at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_15 hγ (a := 2) (by norm_num) (by norm_num)
    change (30 : ℤ) * asym 15 γ 2 = 30 * asym 15 γ 5 + (0 * asym 15 γ 6 + (30 * asym 15 γ 7 + 0)) at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_15 hγ (a := 3) (by norm_num) (by norm_num)
    change (30 : ℤ) * asym 15 γ 3 = -30 * asym 15 γ 5 + (-30 * asym 15 γ 6 + (-60 * asym 15 γ 7 + 0)) at h; omega
  · have h := pivot_remainder_of_cert cert_pivot_15 hγ (a := 4) (by norm_num) (by norm_num)
    change (30 : ℤ) * asym 15 γ 4 = -30 * asym 15 γ 5 + (-30 * asym 15 γ 6 + (-30 * asym 15 γ 7 + 0)) at h; omega

private lemma s15_1 : SurfaceGlueDerivable 15 [1, 6, 10, 13] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s15_2 : SurfaceGlueDerivable 15 [1, 6, 11, 12] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s15_3 : SurfaceGlueDerivable 15 [1, 7, 10, 12] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s15_4 : SurfaceGlueDerivable 15 [2, 5, 9, 14] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s15_5 : SurfaceGlueDerivable 15 [2, 5, 11, 12] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s15_6 : SurfaceGlueDerivable 15 [2, 7, 9, 12] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s15_7 : SurfaceGlueDerivable 15 [3, 4, 9, 14] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s15_8 : SurfaceGlueDerivable 15 [3, 4, 10, 13] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s15_9 : SurfaceGlueDerivable 15 [3, 5, 8, 14] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s15_10 : SurfaceGlueDerivable 15 [3, 6, 8, 13] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s15_11 : SurfaceGlueDerivable 15 [4, 7, 9, 10] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)
private lemma s15_12 : SurfaceGlueDerivable 15 [5, 6, 8, 11] :=
  .surface (isHodgeChar_of_check (by decide)) (by decide)

private lemma g15_1 : SurfaceGlueDerivable 15 [1, 2, 7, 11, 12, 12] := by
  have h1 : SurfaceGlueDerivable 15 (6 :: [1, 11, 12]) := .perm (by decide : [1, 6, 11, 12].Perm (6 :: [1, 11, 12])) s15_2
  have h2 : SurfaceGlueDerivable 15 (9 :: [2, 7, 12]) := .perm (by decide : [2, 7, 9, 12].Perm (9 :: [2, 7, 12])) s15_6
  exact .perm (by decide : ([1, 11, 12] ++ [2, 7, 12]).Perm [1, 2, 7, 11, 12, 12]) (.glue h1 h2)

private lemma g15_2 : SurfaceGlueDerivable 15 [1, 4, 7, 10, 10, 13] := by
  have h1 : SurfaceGlueDerivable 15 (6 :: [1, 10, 13]) := .perm (by decide : [1, 6, 10, 13].Perm (6 :: [1, 10, 13])) s15_1
  have h2 : SurfaceGlueDerivable 15 (9 :: [4, 7, 10]) := .perm (by decide : [4, 7, 9, 10].Perm (9 :: [4, 7, 10])) s15_11
  exact .perm (by decide : ([1, 10, 13] ++ [4, 7, 10]).Perm [1, 4, 7, 10, 10, 13]) (.glue h1 h2)

private lemma g15_3 : SurfaceGlueDerivable 15 [1, 6, 6, 8, 11, 13] := by
  have h1 : SurfaceGlueDerivable 15 (10 :: [1, 6, 13]) := .perm (by decide : [1, 6, 10, 13].Perm (10 :: [1, 6, 13])) s15_1
  have h2 : SurfaceGlueDerivable 15 (5 :: [6, 8, 11]) := s15_12
  exact .perm (by decide : ([1, 6, 13] ++ [6, 8, 11]).Perm [1, 6, 6, 8, 11, 13]) (.glue h1 h2)

private lemma g15_4 : SurfaceGlueDerivable 15 [2, 4, 7, 9, 9, 14] := by
  have h1 : SurfaceGlueDerivable 15 (5 :: [2, 9, 14]) := .perm (by decide : [2, 5, 9, 14].Perm (5 :: [2, 9, 14])) s15_4
  have h2 : SurfaceGlueDerivable 15 (10 :: [4, 7, 9]) := .perm (by decide : [4, 7, 9, 10].Perm (10 :: [4, 7, 9])) s15_11
  exact .perm (by decide : ([2, 9, 14] ++ [4, 7, 9]).Perm [2, 4, 7, 9, 9, 14]) (.glue h1 h2)

private lemma g15_5 : SurfaceGlueDerivable 15 [2, 5, 5, 8, 11, 14] := by
  have h1 : SurfaceGlueDerivable 15 (9 :: [2, 5, 14]) := .perm (by decide : [2, 5, 9, 14].Perm (9 :: [2, 5, 14])) s15_4
  have h2 : SurfaceGlueDerivable 15 (6 :: [5, 8, 11]) := .perm (by decide : [5, 6, 8, 11].Perm (6 :: [5, 8, 11])) s15_12
  exact .perm (by decide : ([2, 5, 14] ++ [5, 8, 11]).Perm [2, 5, 5, 8, 11, 14]) (.glue h1 h2)

private lemma g15_6 : SurfaceGlueDerivable 15 [3, 3, 4, 8, 13, 14] := by
  have h1 : SurfaceGlueDerivable 15 (9 :: [3, 4, 14]) := .perm (by decide : [3, 4, 9, 14].Perm (9 :: [3, 4, 14])) s15_7
  have h2 : SurfaceGlueDerivable 15 (6 :: [3, 8, 13]) := .perm (by decide : [3, 6, 8, 13].Perm (6 :: [3, 8, 13])) s15_10
  exact .perm (by decide : ([3, 4, 14] ++ [3, 8, 13]).Perm [3, 3, 4, 8, 13, 14]) (.glue h1 h2)

set_option maxHeartbeats 800000 in
/-- **All-Dimension Surface-Glue Completeness, Composite Degree `15 = 3 × 5`.** -/
theorem fermat_15_allDim_surfaceGlue (γ : List ℕ) :
    IsHodgeChar 15 γ ↔ SurfaceGlueDerivable 15 γ := by
  refine allDim_surfaceGlue_of_peel (by norm_num) ?_ γ
  intro γ hγ hpos
  obtain ⟨hl1, hl2, hl3, hl4⟩ := fermat_15_asym_lock hγ
  set d1 := asym 15 γ 1
  set d2 := asym 15 γ 2
  set d3 := asym 15 γ 3
  set d4 := asym 15 γ 4
  set d5 := asym 15 γ 5
  set d6 := asym 15 γ 6
  set d7 := asym 15 γ 7
  have hd_defs :
      d1 = (γ.count 1 : ℤ) - γ.count 14 ∧ d2 = (γ.count 2 : ℤ) - γ.count 13 ∧
      d3 = (γ.count 3 : ℤ) - γ.count 12 ∧ d4 = (γ.count 4 : ℤ) - γ.count 11 ∧
      d5 = (γ.count 5 : ℤ) - γ.count 10 ∧ d6 = (γ.count 6 : ℤ) - γ.count 9 ∧
      d7 = (γ.count 7 : ℤ) - γ.count 8 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpos' : 0 < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
    simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add] at hpos
    exact hpos

  have s15_1_peel : 1 ≤ d1 ∧ d2 ≤ -1 ∧ d5 ≤ -1 ∧ 1 ≤ d6 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[1, 6, 10, 13], s15_1, ?_, ?_⟩
    · intro y
      by_cases hy : y = 1 ∨ y = 6 ∨ y = 10 ∨ y = 13
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 1; omega
        · change (1 : ℕ) ≤ γ.count 6; omega
        · change (1 : ℕ) ≤ γ.count 10; omega
        · change (1 : ℕ) ≤ γ.count 13; omega
      · have hc0 : ([1, 6, 10, 13] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [1, 6, 10, 13] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [1, 6, 10, 13] 1).natAbs + (asym 15 γ 2 - asym 15 [1, 6, 10, 13] 2).natAbs + (asym 15 γ 3 - asym 15 [1, 6, 10, 13] 3).natAbs + (asym 15 γ 4 - asym 15 [1, 6, 10, 13] 4).natAbs + (asym 15 γ 5 - asym 15 [1, 6, 10, 13] 5).natAbs + (asym 15 γ 6 - asym 15 [1, 6, 10, 13] 6).natAbs + (asym 15 γ 7 - asym 15 [1, 6, 10, 13] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [1, 6, 10, 13] 1 = 1 := by decide
      have hw2 : asym 15 [1, 6, 10, 13] 2 = -1 := by decide
      have hw3 : asym 15 [1, 6, 10, 13] 3 = 0 := by decide
      have hw4 : asym 15 [1, 6, 10, 13] 4 = 0 := by decide
      have hw5 : asym 15 [1, 6, 10, 13] 5 = -1 := by decide
      have hw6 : asym 15 [1, 6, 10, 13] 6 = 1 := by decide
      have hw7 : asym 15 [1, 6, 10, 13] 7 = 0 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, 1 ≤ d1 ∧ d2 ≤ -1 ∧ d5 ≤ -1 ∧ 1 ≤ d6 → (d1 - (1)).natAbs + (d2 - (-1)).natAbs + (d3 - (0)).natAbs + (d4 - (0)).natAbs + (d5 - (-1)).natAbs + (d6 - (1)).natAbs + (d7 - (0)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have s15_2_peel : 1 ≤ d1 ∧ d3 ≤ -1 ∧ d4 ≤ -1 ∧ 1 ≤ d6 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[1, 6, 11, 12], s15_2, ?_, ?_⟩
    · intro y
      by_cases hy : y = 1 ∨ y = 6 ∨ y = 11 ∨ y = 12
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 1; omega
        · change (1 : ℕ) ≤ γ.count 6; omega
        · change (1 : ℕ) ≤ γ.count 11; omega
        · change (1 : ℕ) ≤ γ.count 12; omega
      · have hc0 : ([1, 6, 11, 12] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [1, 6, 11, 12] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [1, 6, 11, 12] 1).natAbs + (asym 15 γ 2 - asym 15 [1, 6, 11, 12] 2).natAbs + (asym 15 γ 3 - asym 15 [1, 6, 11, 12] 3).natAbs + (asym 15 γ 4 - asym 15 [1, 6, 11, 12] 4).natAbs + (asym 15 γ 5 - asym 15 [1, 6, 11, 12] 5).natAbs + (asym 15 γ 6 - asym 15 [1, 6, 11, 12] 6).natAbs + (asym 15 γ 7 - asym 15 [1, 6, 11, 12] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [1, 6, 11, 12] 1 = 1 := by decide
      have hw2 : asym 15 [1, 6, 11, 12] 2 = 0 := by decide
      have hw3 : asym 15 [1, 6, 11, 12] 3 = -1 := by decide
      have hw4 : asym 15 [1, 6, 11, 12] 4 = -1 := by decide
      have hw5 : asym 15 [1, 6, 11, 12] 5 = 0 := by decide
      have hw6 : asym 15 [1, 6, 11, 12] 6 = 1 := by decide
      have hw7 : asym 15 [1, 6, 11, 12] 7 = 0 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, 1 ≤ d1 ∧ d3 ≤ -1 ∧ d4 ≤ -1 ∧ 1 ≤ d6 → (d1 - (1)).natAbs + (d2 - (0)).natAbs + (d3 - (-1)).natAbs + (d4 - (-1)).natAbs + (d5 - (0)).natAbs + (d6 - (1)).natAbs + (d7 - (0)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have s15_3_peel : 1 ≤ d1 ∧ d3 ≤ -1 ∧ d5 ≤ -1 ∧ 1 ≤ d7 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[1, 7, 10, 12], s15_3, ?_, ?_⟩
    · intro y
      by_cases hy : y = 1 ∨ y = 7 ∨ y = 10 ∨ y = 12
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 1; omega
        · change (1 : ℕ) ≤ γ.count 7; omega
        · change (1 : ℕ) ≤ γ.count 10; omega
        · change (1 : ℕ) ≤ γ.count 12; omega
      · have hc0 : ([1, 7, 10, 12] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [1, 7, 10, 12] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [1, 7, 10, 12] 1).natAbs + (asym 15 γ 2 - asym 15 [1, 7, 10, 12] 2).natAbs + (asym 15 γ 3 - asym 15 [1, 7, 10, 12] 3).natAbs + (asym 15 γ 4 - asym 15 [1, 7, 10, 12] 4).natAbs + (asym 15 γ 5 - asym 15 [1, 7, 10, 12] 5).natAbs + (asym 15 γ 6 - asym 15 [1, 7, 10, 12] 6).natAbs + (asym 15 γ 7 - asym 15 [1, 7, 10, 12] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [1, 7, 10, 12] 1 = 1 := by decide
      have hw2 : asym 15 [1, 7, 10, 12] 2 = 0 := by decide
      have hw3 : asym 15 [1, 7, 10, 12] 3 = -1 := by decide
      have hw4 : asym 15 [1, 7, 10, 12] 4 = 0 := by decide
      have hw5 : asym 15 [1, 7, 10, 12] 5 = -1 := by decide
      have hw6 : asym 15 [1, 7, 10, 12] 6 = 0 := by decide
      have hw7 : asym 15 [1, 7, 10, 12] 7 = 1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, 1 ≤ d1 ∧ d3 ≤ -1 ∧ d5 ≤ -1 ∧ 1 ≤ d7 → (d1 - (1)).natAbs + (d2 - (0)).natAbs + (d3 - (-1)).natAbs + (d4 - (0)).natAbs + (d5 - (-1)).natAbs + (d6 - (0)).natAbs + (d7 - (1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have s15_4_peel : d1 ≤ -1 ∧ 1 ≤ d2 ∧ 1 ≤ d5 ∧ d6 ≤ -1 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[2, 5, 9, 14], s15_4, ?_, ?_⟩
    · intro y
      by_cases hy : y = 2 ∨ y = 5 ∨ y = 9 ∨ y = 14
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 2; omega
        · change (1 : ℕ) ≤ γ.count 5; omega
        · change (1 : ℕ) ≤ γ.count 9; omega
        · change (1 : ℕ) ≤ γ.count 14; omega
      · have hc0 : ([2, 5, 9, 14] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [2, 5, 9, 14] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [2, 5, 9, 14] 1).natAbs + (asym 15 γ 2 - asym 15 [2, 5, 9, 14] 2).natAbs + (asym 15 γ 3 - asym 15 [2, 5, 9, 14] 3).natAbs + (asym 15 γ 4 - asym 15 [2, 5, 9, 14] 4).natAbs + (asym 15 γ 5 - asym 15 [2, 5, 9, 14] 5).natAbs + (asym 15 γ 6 - asym 15 [2, 5, 9, 14] 6).natAbs + (asym 15 γ 7 - asym 15 [2, 5, 9, 14] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [2, 5, 9, 14] 1 = -1 := by decide
      have hw2 : asym 15 [2, 5, 9, 14] 2 = 1 := by decide
      have hw3 : asym 15 [2, 5, 9, 14] 3 = 0 := by decide
      have hw4 : asym 15 [2, 5, 9, 14] 4 = 0 := by decide
      have hw5 : asym 15 [2, 5, 9, 14] 5 = 1 := by decide
      have hw6 : asym 15 [2, 5, 9, 14] 6 = -1 := by decide
      have hw7 : asym 15 [2, 5, 9, 14] 7 = 0 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, d1 ≤ -1 ∧ 1 ≤ d2 ∧ 1 ≤ d5 ∧ d6 ≤ -1 → (d1 - (-1)).natAbs + (d2 - (1)).natAbs + (d3 - (0)).natAbs + (d4 - (0)).natAbs + (d5 - (1)).natAbs + (d6 - (-1)).natAbs + (d7 - (0)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have s15_5_peel : 1 ≤ d2 ∧ d3 ≤ -1 ∧ d4 ≤ -1 ∧ 1 ≤ d5 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[2, 5, 11, 12], s15_5, ?_, ?_⟩
    · intro y
      by_cases hy : y = 2 ∨ y = 5 ∨ y = 11 ∨ y = 12
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 2; omega
        · change (1 : ℕ) ≤ γ.count 5; omega
        · change (1 : ℕ) ≤ γ.count 11; omega
        · change (1 : ℕ) ≤ γ.count 12; omega
      · have hc0 : ([2, 5, 11, 12] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [2, 5, 11, 12] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [2, 5, 11, 12] 1).natAbs + (asym 15 γ 2 - asym 15 [2, 5, 11, 12] 2).natAbs + (asym 15 γ 3 - asym 15 [2, 5, 11, 12] 3).natAbs + (asym 15 γ 4 - asym 15 [2, 5, 11, 12] 4).natAbs + (asym 15 γ 5 - asym 15 [2, 5, 11, 12] 5).natAbs + (asym 15 γ 6 - asym 15 [2, 5, 11, 12] 6).natAbs + (asym 15 γ 7 - asym 15 [2, 5, 11, 12] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [2, 5, 11, 12] 1 = 0 := by decide
      have hw2 : asym 15 [2, 5, 11, 12] 2 = 1 := by decide
      have hw3 : asym 15 [2, 5, 11, 12] 3 = -1 := by decide
      have hw4 : asym 15 [2, 5, 11, 12] 4 = -1 := by decide
      have hw5 : asym 15 [2, 5, 11, 12] 5 = 1 := by decide
      have hw6 : asym 15 [2, 5, 11, 12] 6 = 0 := by decide
      have hw7 : asym 15 [2, 5, 11, 12] 7 = 0 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, 1 ≤ d2 ∧ d3 ≤ -1 ∧ d4 ≤ -1 ∧ 1 ≤ d5 → (d1 - (0)).natAbs + (d2 - (1)).natAbs + (d3 - (-1)).natAbs + (d4 - (-1)).natAbs + (d5 - (1)).natAbs + (d6 - (0)).natAbs + (d7 - (0)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have s15_6_peel : 1 ≤ d2 ∧ d3 ≤ -1 ∧ d6 ≤ -1 ∧ 1 ≤ d7 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[2, 7, 9, 12], s15_6, ?_, ?_⟩
    · intro y
      by_cases hy : y = 2 ∨ y = 7 ∨ y = 9 ∨ y = 12
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 2; omega
        · change (1 : ℕ) ≤ γ.count 7; omega
        · change (1 : ℕ) ≤ γ.count 9; omega
        · change (1 : ℕ) ≤ γ.count 12; omega
      · have hc0 : ([2, 7, 9, 12] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [2, 7, 9, 12] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [2, 7, 9, 12] 1).natAbs + (asym 15 γ 2 - asym 15 [2, 7, 9, 12] 2).natAbs + (asym 15 γ 3 - asym 15 [2, 7, 9, 12] 3).natAbs + (asym 15 γ 4 - asym 15 [2, 7, 9, 12] 4).natAbs + (asym 15 γ 5 - asym 15 [2, 7, 9, 12] 5).natAbs + (asym 15 γ 6 - asym 15 [2, 7, 9, 12] 6).natAbs + (asym 15 γ 7 - asym 15 [2, 7, 9, 12] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [2, 7, 9, 12] 1 = 0 := by decide
      have hw2 : asym 15 [2, 7, 9, 12] 2 = 1 := by decide
      have hw3 : asym 15 [2, 7, 9, 12] 3 = -1 := by decide
      have hw4 : asym 15 [2, 7, 9, 12] 4 = 0 := by decide
      have hw5 : asym 15 [2, 7, 9, 12] 5 = 0 := by decide
      have hw6 : asym 15 [2, 7, 9, 12] 6 = -1 := by decide
      have hw7 : asym 15 [2, 7, 9, 12] 7 = 1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, 1 ≤ d2 ∧ d3 ≤ -1 ∧ d6 ≤ -1 ∧ 1 ≤ d7 → (d1 - (0)).natAbs + (d2 - (1)).natAbs + (d3 - (-1)).natAbs + (d4 - (0)).natAbs + (d5 - (0)).natAbs + (d6 - (-1)).natAbs + (d7 - (1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have s15_7_peel : d1 ≤ -1 ∧ 1 ≤ d3 ∧ 1 ≤ d4 ∧ d6 ≤ -1 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[3, 4, 9, 14], s15_7, ?_, ?_⟩
    · intro y
      by_cases hy : y = 3 ∨ y = 4 ∨ y = 9 ∨ y = 14
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 3; omega
        · change (1 : ℕ) ≤ γ.count 4; omega
        · change (1 : ℕ) ≤ γ.count 9; omega
        · change (1 : ℕ) ≤ γ.count 14; omega
      · have hc0 : ([3, 4, 9, 14] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [3, 4, 9, 14] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [3, 4, 9, 14] 1).natAbs + (asym 15 γ 2 - asym 15 [3, 4, 9, 14] 2).natAbs + (asym 15 γ 3 - asym 15 [3, 4, 9, 14] 3).natAbs + (asym 15 γ 4 - asym 15 [3, 4, 9, 14] 4).natAbs + (asym 15 γ 5 - asym 15 [3, 4, 9, 14] 5).natAbs + (asym 15 γ 6 - asym 15 [3, 4, 9, 14] 6).natAbs + (asym 15 γ 7 - asym 15 [3, 4, 9, 14] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [3, 4, 9, 14] 1 = -1 := by decide
      have hw2 : asym 15 [3, 4, 9, 14] 2 = 0 := by decide
      have hw3 : asym 15 [3, 4, 9, 14] 3 = 1 := by decide
      have hw4 : asym 15 [3, 4, 9, 14] 4 = 1 := by decide
      have hw5 : asym 15 [3, 4, 9, 14] 5 = 0 := by decide
      have hw6 : asym 15 [3, 4, 9, 14] 6 = -1 := by decide
      have hw7 : asym 15 [3, 4, 9, 14] 7 = 0 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, d1 ≤ -1 ∧ 1 ≤ d3 ∧ 1 ≤ d4 ∧ d6 ≤ -1 → (d1 - (-1)).natAbs + (d2 - (0)).natAbs + (d3 - (1)).natAbs + (d4 - (1)).natAbs + (d5 - (0)).natAbs + (d6 - (-1)).natAbs + (d7 - (0)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have s15_8_peel : d2 ≤ -1 ∧ 1 ≤ d3 ∧ 1 ≤ d4 ∧ d5 ≤ -1 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[3, 4, 10, 13], s15_8, ?_, ?_⟩
    · intro y
      by_cases hy : y = 3 ∨ y = 4 ∨ y = 10 ∨ y = 13
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 3; omega
        · change (1 : ℕ) ≤ γ.count 4; omega
        · change (1 : ℕ) ≤ γ.count 10; omega
        · change (1 : ℕ) ≤ γ.count 13; omega
      · have hc0 : ([3, 4, 10, 13] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [3, 4, 10, 13] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [3, 4, 10, 13] 1).natAbs + (asym 15 γ 2 - asym 15 [3, 4, 10, 13] 2).natAbs + (asym 15 γ 3 - asym 15 [3, 4, 10, 13] 3).natAbs + (asym 15 γ 4 - asym 15 [3, 4, 10, 13] 4).natAbs + (asym 15 γ 5 - asym 15 [3, 4, 10, 13] 5).natAbs + (asym 15 γ 6 - asym 15 [3, 4, 10, 13] 6).natAbs + (asym 15 γ 7 - asym 15 [3, 4, 10, 13] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [3, 4, 10, 13] 1 = 0 := by decide
      have hw2 : asym 15 [3, 4, 10, 13] 2 = -1 := by decide
      have hw3 : asym 15 [3, 4, 10, 13] 3 = 1 := by decide
      have hw4 : asym 15 [3, 4, 10, 13] 4 = 1 := by decide
      have hw5 : asym 15 [3, 4, 10, 13] 5 = -1 := by decide
      have hw6 : asym 15 [3, 4, 10, 13] 6 = 0 := by decide
      have hw7 : asym 15 [3, 4, 10, 13] 7 = 0 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, d2 ≤ -1 ∧ 1 ≤ d3 ∧ 1 ≤ d4 ∧ d5 ≤ -1 → (d1 - (0)).natAbs + (d2 - (-1)).natAbs + (d3 - (1)).natAbs + (d4 - (1)).natAbs + (d5 - (-1)).natAbs + (d6 - (0)).natAbs + (d7 - (0)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have s15_9_peel : d1 ≤ -1 ∧ 1 ≤ d3 ∧ 1 ≤ d5 ∧ d7 ≤ -1 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[3, 5, 8, 14], s15_9, ?_, ?_⟩
    · intro y
      by_cases hy : y = 3 ∨ y = 5 ∨ y = 8 ∨ y = 14
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 3; omega
        · change (1 : ℕ) ≤ γ.count 5; omega
        · change (1 : ℕ) ≤ γ.count 8; omega
        · change (1 : ℕ) ≤ γ.count 14; omega
      · have hc0 : ([3, 5, 8, 14] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [3, 5, 8, 14] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [3, 5, 8, 14] 1).natAbs + (asym 15 γ 2 - asym 15 [3, 5, 8, 14] 2).natAbs + (asym 15 γ 3 - asym 15 [3, 5, 8, 14] 3).natAbs + (asym 15 γ 4 - asym 15 [3, 5, 8, 14] 4).natAbs + (asym 15 γ 5 - asym 15 [3, 5, 8, 14] 5).natAbs + (asym 15 γ 6 - asym 15 [3, 5, 8, 14] 6).natAbs + (asym 15 γ 7 - asym 15 [3, 5, 8, 14] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [3, 5, 8, 14] 1 = -1 := by decide
      have hw2 : asym 15 [3, 5, 8, 14] 2 = 0 := by decide
      have hw3 : asym 15 [3, 5, 8, 14] 3 = 1 := by decide
      have hw4 : asym 15 [3, 5, 8, 14] 4 = 0 := by decide
      have hw5 : asym 15 [3, 5, 8, 14] 5 = 1 := by decide
      have hw6 : asym 15 [3, 5, 8, 14] 6 = 0 := by decide
      have hw7 : asym 15 [3, 5, 8, 14] 7 = -1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, d1 ≤ -1 ∧ 1 ≤ d3 ∧ 1 ≤ d5 ∧ d7 ≤ -1 → (d1 - (-1)).natAbs + (d2 - (0)).natAbs + (d3 - (1)).natAbs + (d4 - (0)).natAbs + (d5 - (1)).natAbs + (d6 - (0)).natAbs + (d7 - (-1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have s15_10_peel : d2 ≤ -1 ∧ 1 ≤ d3 ∧ 1 ≤ d6 ∧ d7 ≤ -1 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[3, 6, 8, 13], s15_10, ?_, ?_⟩
    · intro y
      by_cases hy : y = 3 ∨ y = 6 ∨ y = 8 ∨ y = 13
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 3; omega
        · change (1 : ℕ) ≤ γ.count 6; omega
        · change (1 : ℕ) ≤ γ.count 8; omega
        · change (1 : ℕ) ≤ γ.count 13; omega
      · have hc0 : ([3, 6, 8, 13] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [3, 6, 8, 13] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [3, 6, 8, 13] 1).natAbs + (asym 15 γ 2 - asym 15 [3, 6, 8, 13] 2).natAbs + (asym 15 γ 3 - asym 15 [3, 6, 8, 13] 3).natAbs + (asym 15 γ 4 - asym 15 [3, 6, 8, 13] 4).natAbs + (asym 15 γ 5 - asym 15 [3, 6, 8, 13] 5).natAbs + (asym 15 γ 6 - asym 15 [3, 6, 8, 13] 6).natAbs + (asym 15 γ 7 - asym 15 [3, 6, 8, 13] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [3, 6, 8, 13] 1 = 0 := by decide
      have hw2 : asym 15 [3, 6, 8, 13] 2 = -1 := by decide
      have hw3 : asym 15 [3, 6, 8, 13] 3 = 1 := by decide
      have hw4 : asym 15 [3, 6, 8, 13] 4 = 0 := by decide
      have hw5 : asym 15 [3, 6, 8, 13] 5 = 0 := by decide
      have hw6 : asym 15 [3, 6, 8, 13] 6 = 1 := by decide
      have hw7 : asym 15 [3, 6, 8, 13] 7 = -1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, d2 ≤ -1 ∧ 1 ≤ d3 ∧ 1 ≤ d6 ∧ d7 ≤ -1 → (d1 - (0)).natAbs + (d2 - (-1)).natAbs + (d3 - (1)).natAbs + (d4 - (0)).natAbs + (d5 - (0)).natAbs + (d6 - (1)).natAbs + (d7 - (-1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have s15_11_peel : 1 ≤ d4 ∧ d5 ≤ -1 ∧ d6 ≤ -1 ∧ 1 ≤ d7 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[4, 7, 9, 10], s15_11, ?_, ?_⟩
    · intro y
      by_cases hy : y = 4 ∨ y = 7 ∨ y = 9 ∨ y = 10
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 4; omega
        · change (1 : ℕ) ≤ γ.count 7; omega
        · change (1 : ℕ) ≤ γ.count 9; omega
        · change (1 : ℕ) ≤ γ.count 10; omega
      · have hc0 : ([4, 7, 9, 10] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [4, 7, 9, 10] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [4, 7, 9, 10] 1).natAbs + (asym 15 γ 2 - asym 15 [4, 7, 9, 10] 2).natAbs + (asym 15 γ 3 - asym 15 [4, 7, 9, 10] 3).natAbs + (asym 15 γ 4 - asym 15 [4, 7, 9, 10] 4).natAbs + (asym 15 γ 5 - asym 15 [4, 7, 9, 10] 5).natAbs + (asym 15 γ 6 - asym 15 [4, 7, 9, 10] 6).natAbs + (asym 15 γ 7 - asym 15 [4, 7, 9, 10] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [4, 7, 9, 10] 1 = 0 := by decide
      have hw2 : asym 15 [4, 7, 9, 10] 2 = 0 := by decide
      have hw3 : asym 15 [4, 7, 9, 10] 3 = 0 := by decide
      have hw4 : asym 15 [4, 7, 9, 10] 4 = 1 := by decide
      have hw5 : asym 15 [4, 7, 9, 10] 5 = -1 := by decide
      have hw6 : asym 15 [4, 7, 9, 10] 6 = -1 := by decide
      have hw7 : asym 15 [4, 7, 9, 10] 7 = 1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, 1 ≤ d4 ∧ d5 ≤ -1 ∧ d6 ≤ -1 ∧ 1 ≤ d7 → (d1 - (0)).natAbs + (d2 - (0)).natAbs + (d3 - (0)).natAbs + (d4 - (1)).natAbs + (d5 - (-1)).natAbs + (d6 - (-1)).natAbs + (d7 - (1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have s15_12_peel : d4 ≤ -1 ∧ 1 ≤ d5 ∧ 1 ≤ d6 ∧ d7 ≤ -1 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[5, 6, 8, 11], s15_12, ?_, ?_⟩
    · intro y
      by_cases hy : y = 5 ∨ y = 6 ∨ y = 8 ∨ y = 11
      · rcases hy with rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 5; omega
        · change (1 : ℕ) ≤ γ.count 6; omega
        · change (1 : ℕ) ≤ γ.count 8; omega
        · change (1 : ℕ) ≤ γ.count 11; omega
      · have hc0 : ([5, 6, 8, 11] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [5, 6, 8, 11] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [5, 6, 8, 11] 1).natAbs + (asym 15 γ 2 - asym 15 [5, 6, 8, 11] 2).natAbs + (asym 15 γ 3 - asym 15 [5, 6, 8, 11] 3).natAbs + (asym 15 γ 4 - asym 15 [5, 6, 8, 11] 4).natAbs + (asym 15 γ 5 - asym 15 [5, 6, 8, 11] 5).natAbs + (asym 15 γ 6 - asym 15 [5, 6, 8, 11] 6).natAbs + (asym 15 γ 7 - asym 15 [5, 6, 8, 11] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [5, 6, 8, 11] 1 = 0 := by decide
      have hw2 : asym 15 [5, 6, 8, 11] 2 = 0 := by decide
      have hw3 : asym 15 [5, 6, 8, 11] 3 = 0 := by decide
      have hw4 : asym 15 [5, 6, 8, 11] 4 = -1 := by decide
      have hw5 : asym 15 [5, 6, 8, 11] 5 = 1 := by decide
      have hw6 : asym 15 [5, 6, 8, 11] 6 = 1 := by decide
      have hw7 : asym 15 [5, 6, 8, 11] 7 = -1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, d4 ≤ -1 ∧ 1 ≤ d5 ∧ 1 ≤ d6 ∧ d7 ≤ -1 → (d1 - (0)).natAbs + (d2 - (0)).natAbs + (d3 - (0)).natAbs + (d4 - (-1)).natAbs + (d5 - (1)).natAbs + (d6 - (1)).natAbs + (d7 - (-1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have g15_1_peel : 1 ≤ d1 ∧ 1 ≤ d2 ∧ d3 ≤ -2 ∧ d4 ≤ -1 ∧ 1 ≤ d7 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[1, 2, 7, 11, 12, 12], g15_1, ?_, ?_⟩
    · intro y
      by_cases hy : y = 1 ∨ y = 2 ∨ y = 7 ∨ y = 11 ∨ y = 12
      · rcases hy with rfl | rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 1; omega
        · change (1 : ℕ) ≤ γ.count 2; omega
        · change (1 : ℕ) ≤ γ.count 7; omega
        · change (1 : ℕ) ≤ γ.count 11; omega
        · change (2 : ℕ) ≤ γ.count 12; omega
      · have hc0 : ([1, 2, 7, 11, 12, 12] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [1, 2, 7, 11, 12, 12] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [1, 2, 7, 11, 12, 12] 1).natAbs + (asym 15 γ 2 - asym 15 [1, 2, 7, 11, 12, 12] 2).natAbs + (asym 15 γ 3 - asym 15 [1, 2, 7, 11, 12, 12] 3).natAbs + (asym 15 γ 4 - asym 15 [1, 2, 7, 11, 12, 12] 4).natAbs + (asym 15 γ 5 - asym 15 [1, 2, 7, 11, 12, 12] 5).natAbs + (asym 15 γ 6 - asym 15 [1, 2, 7, 11, 12, 12] 6).natAbs + (asym 15 γ 7 - asym 15 [1, 2, 7, 11, 12, 12] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [1, 2, 7, 11, 12, 12] 1 = 1 := by decide
      have hw2 : asym 15 [1, 2, 7, 11, 12, 12] 2 = 1 := by decide
      have hw3 : asym 15 [1, 2, 7, 11, 12, 12] 3 = -2 := by decide
      have hw4 : asym 15 [1, 2, 7, 11, 12, 12] 4 = -1 := by decide
      have hw5 : asym 15 [1, 2, 7, 11, 12, 12] 5 = 0 := by decide
      have hw6 : asym 15 [1, 2, 7, 11, 12, 12] 6 = 0 := by decide
      have hw7 : asym 15 [1, 2, 7, 11, 12, 12] 7 = 1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, 1 ≤ d1 ∧ 1 ≤ d2 ∧ d3 ≤ -2 ∧ d4 ≤ -1 ∧ 1 ≤ d7 → (d1 - (1)).natAbs + (d2 - (1)).natAbs + (d3 - (-2)).natAbs + (d4 - (-1)).natAbs + (d5 - (0)).natAbs + (d6 - (0)).natAbs + (d7 - (1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have g15_2_peel : 1 ≤ d1 ∧ d2 ≤ -1 ∧ 1 ≤ d4 ∧ d5 ≤ -2 ∧ 1 ≤ d7 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[1, 4, 7, 10, 10, 13], g15_2, ?_, ?_⟩
    · intro y
      by_cases hy : y = 1 ∨ y = 4 ∨ y = 7 ∨ y = 10 ∨ y = 13
      · rcases hy with rfl | rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 1; omega
        · change (1 : ℕ) ≤ γ.count 4; omega
        · change (1 : ℕ) ≤ γ.count 7; omega
        · change (2 : ℕ) ≤ γ.count 10; omega
        · change (1 : ℕ) ≤ γ.count 13; omega
      · have hc0 : ([1, 4, 7, 10, 10, 13] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [1, 4, 7, 10, 10, 13] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [1, 4, 7, 10, 10, 13] 1).natAbs + (asym 15 γ 2 - asym 15 [1, 4, 7, 10, 10, 13] 2).natAbs + (asym 15 γ 3 - asym 15 [1, 4, 7, 10, 10, 13] 3).natAbs + (asym 15 γ 4 - asym 15 [1, 4, 7, 10, 10, 13] 4).natAbs + (asym 15 γ 5 - asym 15 [1, 4, 7, 10, 10, 13] 5).natAbs + (asym 15 γ 6 - asym 15 [1, 4, 7, 10, 10, 13] 6).natAbs + (asym 15 γ 7 - asym 15 [1, 4, 7, 10, 10, 13] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [1, 4, 7, 10, 10, 13] 1 = 1 := by decide
      have hw2 : asym 15 [1, 4, 7, 10, 10, 13] 2 = -1 := by decide
      have hw3 : asym 15 [1, 4, 7, 10, 10, 13] 3 = 0 := by decide
      have hw4 : asym 15 [1, 4, 7, 10, 10, 13] 4 = 1 := by decide
      have hw5 : asym 15 [1, 4, 7, 10, 10, 13] 5 = -2 := by decide
      have hw6 : asym 15 [1, 4, 7, 10, 10, 13] 6 = 0 := by decide
      have hw7 : asym 15 [1, 4, 7, 10, 10, 13] 7 = 1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, 1 ≤ d1 ∧ d2 ≤ -1 ∧ 1 ≤ d4 ∧ d5 ≤ -2 ∧ 1 ≤ d7 → (d1 - (1)).natAbs + (d2 - (-1)).natAbs + (d3 - (0)).natAbs + (d4 - (1)).natAbs + (d5 - (-2)).natAbs + (d6 - (0)).natAbs + (d7 - (1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have g15_3_peel : 1 ≤ d1 ∧ d2 ≤ -1 ∧ d4 ≤ -1 ∧ 2 ≤ d6 ∧ d7 ≤ -1 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[1, 6, 6, 8, 11, 13], g15_3, ?_, ?_⟩
    · intro y
      by_cases hy : y = 1 ∨ y = 6 ∨ y = 8 ∨ y = 11 ∨ y = 13
      · rcases hy with rfl | rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 1; omega
        · change (2 : ℕ) ≤ γ.count 6; omega
        · change (1 : ℕ) ≤ γ.count 8; omega
        · change (1 : ℕ) ≤ γ.count 11; omega
        · change (1 : ℕ) ≤ γ.count 13; omega
      · have hc0 : ([1, 6, 6, 8, 11, 13] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [1, 6, 6, 8, 11, 13] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [1, 6, 6, 8, 11, 13] 1).natAbs + (asym 15 γ 2 - asym 15 [1, 6, 6, 8, 11, 13] 2).natAbs + (asym 15 γ 3 - asym 15 [1, 6, 6, 8, 11, 13] 3).natAbs + (asym 15 γ 4 - asym 15 [1, 6, 6, 8, 11, 13] 4).natAbs + (asym 15 γ 5 - asym 15 [1, 6, 6, 8, 11, 13] 5).natAbs + (asym 15 γ 6 - asym 15 [1, 6, 6, 8, 11, 13] 6).natAbs + (asym 15 γ 7 - asym 15 [1, 6, 6, 8, 11, 13] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [1, 6, 6, 8, 11, 13] 1 = 1 := by decide
      have hw2 : asym 15 [1, 6, 6, 8, 11, 13] 2 = -1 := by decide
      have hw3 : asym 15 [1, 6, 6, 8, 11, 13] 3 = 0 := by decide
      have hw4 : asym 15 [1, 6, 6, 8, 11, 13] 4 = -1 := by decide
      have hw5 : asym 15 [1, 6, 6, 8, 11, 13] 5 = 0 := by decide
      have hw6 : asym 15 [1, 6, 6, 8, 11, 13] 6 = 2 := by decide
      have hw7 : asym 15 [1, 6, 6, 8, 11, 13] 7 = -1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, 1 ≤ d1 ∧ d2 ≤ -1 ∧ d4 ≤ -1 ∧ 2 ≤ d6 ∧ d7 ≤ -1 → (d1 - (1)).natAbs + (d2 - (-1)).natAbs + (d3 - (0)).natAbs + (d4 - (-1)).natAbs + (d5 - (0)).natAbs + (d6 - (2)).natAbs + (d7 - (-1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have g15_4_peel : d1 ≤ -1 ∧ 1 ≤ d2 ∧ 1 ≤ d4 ∧ d6 ≤ -2 ∧ 1 ≤ d7 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[2, 4, 7, 9, 9, 14], g15_4, ?_, ?_⟩
    · intro y
      by_cases hy : y = 2 ∨ y = 4 ∨ y = 7 ∨ y = 9 ∨ y = 14
      · rcases hy with rfl | rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 2; omega
        · change (1 : ℕ) ≤ γ.count 4; omega
        · change (1 : ℕ) ≤ γ.count 7; omega
        · change (2 : ℕ) ≤ γ.count 9; omega
        · change (1 : ℕ) ≤ γ.count 14; omega
      · have hc0 : ([2, 4, 7, 9, 9, 14] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [2, 4, 7, 9, 9, 14] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [2, 4, 7, 9, 9, 14] 1).natAbs + (asym 15 γ 2 - asym 15 [2, 4, 7, 9, 9, 14] 2).natAbs + (asym 15 γ 3 - asym 15 [2, 4, 7, 9, 9, 14] 3).natAbs + (asym 15 γ 4 - asym 15 [2, 4, 7, 9, 9, 14] 4).natAbs + (asym 15 γ 5 - asym 15 [2, 4, 7, 9, 9, 14] 5).natAbs + (asym 15 γ 6 - asym 15 [2, 4, 7, 9, 9, 14] 6).natAbs + (asym 15 γ 7 - asym 15 [2, 4, 7, 9, 9, 14] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [2, 4, 7, 9, 9, 14] 1 = -1 := by decide
      have hw2 : asym 15 [2, 4, 7, 9, 9, 14] 2 = 1 := by decide
      have hw3 : asym 15 [2, 4, 7, 9, 9, 14] 3 = 0 := by decide
      have hw4 : asym 15 [2, 4, 7, 9, 9, 14] 4 = 1 := by decide
      have hw5 : asym 15 [2, 4, 7, 9, 9, 14] 5 = 0 := by decide
      have hw6 : asym 15 [2, 4, 7, 9, 9, 14] 6 = -2 := by decide
      have hw7 : asym 15 [2, 4, 7, 9, 9, 14] 7 = 1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, d1 ≤ -1 ∧ 1 ≤ d2 ∧ 1 ≤ d4 ∧ d6 ≤ -2 ∧ 1 ≤ d7 → (d1 - (-1)).natAbs + (d2 - (1)).natAbs + (d3 - (0)).natAbs + (d4 - (1)).natAbs + (d5 - (0)).natAbs + (d6 - (-2)).natAbs + (d7 - (1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have g15_5_peel : d1 ≤ -1 ∧ 1 ≤ d2 ∧ d4 ≤ -1 ∧ 2 ≤ d5 ∧ d7 ≤ -1 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[2, 5, 5, 8, 11, 14], g15_5, ?_, ?_⟩
    · intro y
      by_cases hy : y = 2 ∨ y = 5 ∨ y = 8 ∨ y = 11 ∨ y = 14
      · rcases hy with rfl | rfl | rfl | rfl | rfl
        · change (1 : ℕ) ≤ γ.count 2; omega
        · change (2 : ℕ) ≤ γ.count 5; omega
        · change (1 : ℕ) ≤ γ.count 8; omega
        · change (1 : ℕ) ≤ γ.count 11; omega
        · change (1 : ℕ) ≤ γ.count 14; omega
      · have hc0 : ([2, 5, 5, 8, 11, 14] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [2, 5, 5, 8, 11, 14] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [2, 5, 5, 8, 11, 14] 1).natAbs + (asym 15 γ 2 - asym 15 [2, 5, 5, 8, 11, 14] 2).natAbs + (asym 15 γ 3 - asym 15 [2, 5, 5, 8, 11, 14] 3).natAbs + (asym 15 γ 4 - asym 15 [2, 5, 5, 8, 11, 14] 4).natAbs + (asym 15 γ 5 - asym 15 [2, 5, 5, 8, 11, 14] 5).natAbs + (asym 15 γ 6 - asym 15 [2, 5, 5, 8, 11, 14] 6).natAbs + (asym 15 γ 7 - asym 15 [2, 5, 5, 8, 11, 14] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [2, 5, 5, 8, 11, 14] 1 = -1 := by decide
      have hw2 : asym 15 [2, 5, 5, 8, 11, 14] 2 = 1 := by decide
      have hw3 : asym 15 [2, 5, 5, 8, 11, 14] 3 = 0 := by decide
      have hw4 : asym 15 [2, 5, 5, 8, 11, 14] 4 = -1 := by decide
      have hw5 : asym 15 [2, 5, 5, 8, 11, 14] 5 = 2 := by decide
      have hw6 : asym 15 [2, 5, 5, 8, 11, 14] 6 = 0 := by decide
      have hw7 : asym 15 [2, 5, 5, 8, 11, 14] 7 = -1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, d1 ≤ -1 ∧ 1 ≤ d2 ∧ d4 ≤ -1 ∧ 2 ≤ d5 ∧ d7 ≤ -1 → (d1 - (-1)).natAbs + (d2 - (1)).natAbs + (d3 - (0)).natAbs + (d4 - (-1)).natAbs + (d5 - (2)).natAbs + (d6 - (0)).natAbs + (d7 - (-1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  have g15_6_peel : d1 ≤ -1 ∧ d2 ≤ -1 ∧ 2 ≤ d3 ∧ 1 ≤ d4 ∧ d7 ≤ -1 →
      ∃ w : List ℕ, SurfaceGlueDerivable 15 w ∧ (∀ y, w.count y ≤ γ.count y) ∧
        ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 w (i + 1)).natAbs).sum <
          asymNorm 15 γ := by
    intro hcond
    refine ⟨[3, 3, 4, 8, 13, 14], g15_6, ?_, ?_⟩
    · intro y
      by_cases hy : y = 3 ∨ y = 4 ∨ y = 8 ∨ y = 13 ∨ y = 14
      · rcases hy with rfl | rfl | rfl | rfl | rfl
        · change (2 : ℕ) ≤ γ.count 3; omega
        · change (1 : ℕ) ≤ γ.count 4; omega
        · change (1 : ℕ) ≤ γ.count 8; omega
        · change (1 : ℕ) ≤ γ.count 13; omega
        · change (1 : ℕ) ≤ γ.count 14; omega
      · have hc0 : ([3, 3, 4, 8, 13, 14] : List ℕ).count y = 0 := by
          rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hy (by simp)
        simp [hc0]
    · have hlhs : ((List.range 7).map fun i => (asym 15 γ (i + 1) - asym 15 [3, 3, 4, 8, 13, 14] (i + 1)).natAbs).sum =
          (asym 15 γ 1 - asym 15 [3, 3, 4, 8, 13, 14] 1).natAbs + (asym 15 γ 2 - asym 15 [3, 3, 4, 8, 13, 14] 2).natAbs + (asym 15 γ 3 - asym 15 [3, 3, 4, 8, 13, 14] 3).natAbs + (asym 15 γ 4 - asym 15 [3, 3, 4, 8, 13, 14] 4).natAbs + (asym 15 γ 5 - asym 15 [3, 3, 4, 8, 13, 14] 5).natAbs + (asym 15 γ 6 - asym 15 [3, 3, 4, 8, 13, 14] 6).natAbs + (asym 15 γ 7 - asym 15 [3, 3, 4, 8, 13, 14] 7).natAbs := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
      have hrhs : asymNorm 15 γ = d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        simp only [asymNorm, List.range_succ, List.range_zero, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.reduceAdd]
        rfl
      have hw1 : asym 15 [3, 3, 4, 8, 13, 14] 1 = -1 := by decide
      have hw2 : asym 15 [3, 3, 4, 8, 13, 14] 2 = -1 := by decide
      have hw3 : asym 15 [3, 3, 4, 8, 13, 14] 3 = 2 := by decide
      have hw4 : asym 15 [3, 3, 4, 8, 13, 14] 4 = 1 := by decide
      have hw5 : asym 15 [3, 3, 4, 8, 13, 14] 5 = 0 := by decide
      have hw6 : asym 15 [3, 3, 4, 8, 13, 14] 6 = 0 := by decide
      have hw7 : asym 15 [3, 3, 4, 8, 13, 14] 7 = -1 := by decide
      rw [hlhs, hrhs, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
      have hdec : ∀ d1 d2 d3 d4 d5 d6 d7 : ℤ, d1 ≤ -1 ∧ d2 ≤ -1 ∧ 2 ≤ d3 ∧ 1 ≤ d4 ∧ d7 ≤ -1 → (d1 - (-1)).natAbs + (d2 - (-1)).natAbs + (d3 - (2)).natAbs + (d4 - (1)).natAbs + (d5 - (0)).natAbs + (d6 - (0)).natAbs + (d7 - (-1)).natAbs < d1.natAbs + d2.natAbs + d3.natAbs + d4.natAbs + d5.natAbs + d6.natAbs + d7.natAbs := by
        intro d1 d2 d3 d4 d5 d6 d7 h; omega
      exact hdec d1 d2 d3 d4 d5 d6 d7 hcond

  clear hγ hpos hd_defs
  clear_value d1 d2 d3 d4 d5 d6 d7
  by_cases t15_b0 : 0 ≤ d6
  ·
    by_cases t15_b1 : 1 ≤ d6
    ·
      by_cases t15_b2 : 0 ≤ d5
      ·
        by_cases t15_b3 : 0 ≤ d7
        ·
          exact s15_2_peel (by omega)
        ·
          by_cases t15_b4 : 0 ≤ d4
          ·
            exact s15_10_peel (by omega)
          ·
            by_cases t15_b5 : 1 ≤ d5
            ·
              exact s15_12_peel (by omega)
            ·
              exact g15_3_peel (by omega)
      ·
        by_cases t15_b6 : 0 ≤ d2
        ·
          exact s15_2_peel (by omega)
        ·
          by_cases t15_b7 : 1 ≤ d1
          ·
            exact s15_1_peel (by omega)
          ·
            exact s15_8_peel (by omega)
    ·
      by_cases t15_b8 : 0 ≤ d5
      ·
        by_cases t15_b9 : 1 ≤ d7
        ·
          exact g15_1_peel (by omega)
        ·
          by_cases t15_b10 : 1 ≤ d4
          ·
            exact g15_6_peel (by omega)
          ·
            by_cases t15_b11 : 1 ≤ d5
            ·
              by_cases t15_b12 : 0 ≤ d7
              ·
                exact s15_5_peel (by omega)
              ·
                by_cases t15_b13 : 0 ≤ d4
                ·
                  exact s15_9_peel (by omega)
                ·
                  exact g15_5_peel (by omega)
            ·
              have hzero : d1 = 0 ∧ d2 = 0 ∧ d3 = 0 ∧ d4 = 0 ∧ d5 = 0 ∧ d6 = 0 ∧ d7 = 0 :=
                ⟨by linarith, by linarith, by linarith, by linarith,
                 by linarith, by linarith, by linarith⟩
              simp [hzero] at hpos'
      ·
        by_cases t15_b14 : 0 ≤ d7
        ·
          by_cases t15_b15 : 1 ≤ d7
          ·
            by_cases t15_b16 : 1 ≤ d4
            ·
              exact g15_2_peel (by omega)
            ·
              exact s15_3_peel (by omega)
          ·
            exact s15_8_peel (by omega)
        ·
          exact s15_8_peel (by omega)
  ·
    by_cases t15_b17 : 0 ≤ d5
    ·
      by_cases t15_b18 : 0 ≤ d2
      ·
        by_cases t15_b19 : 1 ≤ d2
        ·
          by_cases t15_b20 : 0 ≤ d7
          ·
            by_cases t15_b21 : 1 ≤ d7
            ·
              by_cases t15_b22 : 1 ≤ d4
              ·
                exact g15_4_peel (by omega)
              ·
                exact s15_6_peel (by omega)
            ·
              exact s15_4_peel (by omega)
          ·
            exact s15_4_peel (by omega)
        ·
          exact s15_7_peel (by omega)
      ·
        exact s15_7_peel (by omega)
    ·
      by_cases t15_b23 : 0 ≤ d7
      ·
        by_cases t15_b24 : 1 ≤ d7
        ·
          by_cases t15_b25 : 1 ≤ d4
          ·
            exact s15_11_peel (by omega)
          ·
            exact s15_3_peel (by omega)
        ·
          exact s15_7_peel (by omega)
      ·
        exact s15_7_peel (by omega)

end FermatKalmarRemainderAllDim
