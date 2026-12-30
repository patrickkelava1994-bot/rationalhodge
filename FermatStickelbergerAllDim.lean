import Mathlib

/-!
# All-dimension Fermat Hodge characters from a finite Stickelberger certificate

Fix a degree `m`.  For the Fermat variety `X_m^n : x_0^m + ... + x_{n+1}^m = 0` (`n` even), the
primitive middle cohomology splits into characters `γ = (a_0, ..., a_{n+1})` with `0 < a_i < m`.
Shioda's criterion: `γ` is a Hodge character iff for every unit `t` mod `m`
`∑_i ((t * a_i) mod m) = (n/2 + 1) * m`.  We use the dimension-free form `IsHodgeChar m γ`.

The simplest algebraic classes come from *vanishing pairs* `[a, m - a]` and their joins
(Shioda–Katsura inductive structure: a join of pairs is the class of a linear subspace).

**Finite inclusion ⇒ unbounded coverage.**  `checkCert m ts D lam` is a finite Boolean check on an
integer matrix.  The main theorem `hodgeChar_iff_pairJoin_of_cert` shows that if it succeeds then,
in *every* dimension `n`, a list `γ` is a Fermat Hodge character of degree `m` iff it is (up to
order) a join of vanishing pairs.  One finite computation settles infinitely many dimensions.

Certificates are given for `m = 4` and every prime `m ≤ 43`.  They exist exactly when
the Stickelberger matrix `(2 ((t b) mod m) - m)` has trivial rational kernel; for prime `m` this is
equivalent to `B_{1,χ} ≠ 0` for all odd characters `χ` (classical, not formalized here).
`m = 6` shows the boundary: `[1, 3, 4, 4]` is a Hodge character that is *not* a join of pairs.

Scope: this file is purely combinatorial.  The geometric step "join of vanishing pairs ⇒ algebraic
cycle" (Shioda–Katsura) is a cited classical theorem, not formalized here.
-/

namespace FermatStickelbergerAllDim

open Finset

/-! ## Definitions -/

/-- Shioda weight `W_m(t, γ) = ∑_{a ∈ γ} ((t * a) mod m)` (same as `hodge232.weightSum`). -/
def weightSum (m t : ℕ) (γ : List ℕ) : ℕ :=
  (γ.map fun a => (t * a) % m).sum

/-- Dimension-free Fermat Hodge character of degree `m`. -/
def IsHodgeChar (m : ℕ) (γ : List ℕ) : Prop :=
  (∀ a ∈ γ, 0 < a ∧ a < m) ∧ γ.length % 2 = 0 ∧
    ∀ t : ℕ, 0 < t → t < m → Nat.gcd t m = 1 → 2 * weightSum m t γ = γ.length * m

/-- `hodge232`'s dimension-graded Hodge character set `𝔅_m^n`. -/
def InB (m n : ℕ) (α : List ℕ) : Prop :=
  (2 ≤ m ∧ n % 2 = 0 ∧ α.length = n + 2 ∧ (∀ a ∈ α, 0 < a ∧ a < m) ∧ α.sum % m = 0) ∧
    ∀ t : ℕ, 0 < t → t < m → Nat.gcd t m = 1 → weightSum m t α = (n / 2 + 1) * m

/-- Join of vanishing pairs `[a, m - a]`. -/
def pairJoin (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: ps => a :: (m - a) :: pairJoin m ps

/-- Stickelberger linear form `g_t(b) = 2 ((t b) mod m) - m`. -/
def gform (m t b : ℕ) : ℤ := 2 * (((t * b) % m : ℕ) : ℤ) - m

/-- Left side of a certificate row: `∑_t λ_t g_t(b)`. -/
def rowLhs (m : ℕ) (ts : List ℕ) (row : List ℤ) (b : ℕ) : ℤ :=
  ((ts.zip row).map fun p => p.2 * gform m p.1 b).sum

/-- Right side of certificate row `a`: `D ([b = a] - [b = m - a])`. -/
def rowTarget (m : ℕ) (D : ℤ) (a b : ℕ) : ℤ :=
  D * ((if b = a then 1 else 0) - (if b = m - a then 1 else 0))

/-- The finite certificate check. -/
def checkCert (m : ℕ) (ts : List ℕ) (D : ℤ) (lam : List (List ℤ)) : Bool :=
  decide (D ≠ 0) &&
    ts.all (fun t => decide (0 < t ∧ t < m ∧ Nat.gcd t m = 1)) &&
    (List.range ((m - 1) / 2)).all fun i =>
      (List.range m).all fun b =>
        decide (b = 0) || decide (rowLhs m ts (lam.getD i []) b = rowTarget m D (i + 1) b)

/-! ## Basic list lemmas -/

lemma weightSum_cons (m t x : ℕ) (xs : List ℕ) :
    weightSum m t (x :: xs) = (t * x) % m + weightSum m t xs := by
  simp [weightSum]

lemma sum_gform (m t : ℕ) (γ : List ℕ) :
    (γ.map (gform m t)).sum = 2 * (weightSum m t γ : ℤ) - (γ.length : ℤ) * m := by
  induction γ with
  | nil => simp [weightSum]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, weightSum_cons, List.length_cons]
    simp only [gform]
    push_cast
    ring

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
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_ite_eq, if_pos (mem_range.mpr hx)]
    ring

lemma swap_sum (s : Finset ℕ) (c : ℕ → ℤ) (G : ℕ → ℕ → ℤ) (l : List (ℕ × ℤ)) :
    ∑ b ∈ s, c b * (l.map fun p => p.2 * G p.1 b).sum =
      (l.map fun p => p.2 * ∑ b ∈ s, c b * G p.1 b).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih, mul_sum]
    congr 1
    exact sum_congr rfl fun b _ => by ring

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

/-! ## Soundness: joins of vanishing pairs are Hodge characters -/

lemma pair_weight {m t a : ℕ} (ht : Nat.gcd t m = 1) (ha0 : 0 < a) (ham : a < m) :
    (t * a) % m + (t * (m - a)) % m = m := by
  have hm : 0 < m := by omega
  have h1 : ((t * a) % m + (t * (m - a)) % m) % m = 0 := by
    rw [← Nat.add_mod, ← Nat.mul_add, Nat.add_sub_cancel' ham.le, Nat.mul_mod_left]
  have h2 : (t * a) % m ≠ 0 := by
    intro h0
    have hdvd : m ∣ t * a := Nat.dvd_of_mod_eq_zero h0
    have hcop : Nat.Coprime m t := by rw [Nat.coprime_comm]; exact ht
    have : m ∣ a := hcop.dvd_of_dvd_mul_left hdvd
    exact absurd (Nat.le_of_dvd ha0 this) (by omega)
  have hlt1 := Nat.mod_lt (t * a) hm
  have hlt2 := Nat.mod_lt (t * (m - a)) hm
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero h1
  rcases j with _ | _ | j
  · omega
  · omega
  · nlinarith

theorem pairJoin_isHodgeChar {m : ℕ} {ps : List ℕ} (hps : ∀ a ∈ ps, 0 < a ∧ a < m) :
    IsHodgeChar m (pairJoin m ps) := by
  refine ⟨pairJoin_mem hps, by rw [pairJoin_length]; omega, ?_⟩
  intro t _ _ ht
  induction ps with
  | nil => simp [pairJoin, weightSum]
  | cons a ps ih =>
    have ha := hps a (by simp)
    have ih' := ih (fun x hx => hps x (by simp [hx]))
    have hw := pair_weight ht ha.1 ha.2
    simp only [pairJoin, weightSum_cons, List.length_cons] at ih' ⊢
    nlinarith [ih', hw]

/-- `hodge232`'s `𝔅_m^n` is contained in the dimension-free predicate. -/
theorem isHodgeChar_of_inB {m n : ℕ} {α : List ℕ} (h : InB m n α) : IsHodgeChar m α := by
  obtain ⟨⟨_, hn, hlen, hmem, _⟩, hw⟩ := h
  refine ⟨hmem, by omega, fun t h0 ht hg => ?_⟩
  rw [hw t h0 ht hg, hlen]
  have : 2 * (n / 2 + 1) = n + 2 := by omega
  rw [← mul_assoc, this]

/-! ## Certificate ⇒ mirror symmetry of counts -/

lemma hodge_count_eq {m : ℕ} {γ : List ℕ} (hγ : IsHodgeChar m γ) {t : ℕ} (h0 : 0 < t)
    (ht : t < m) (hg : Nat.gcd t m = 1) :
    ∑ b ∈ range m, (γ.count b : ℤ) * gform m t b = 0 := by
  rw [← sum_map_eq_sum_count _ m γ (fun a ha => (hγ.1 a ha).2), sum_gform]
  have := hγ.2.2 t h0 ht hg
  have hz : (2 * weightSum m t γ : ℤ) = (γ.length * m : ℕ) := by exact_mod_cast this
  push_cast at hz
  linarith

lemma target_sum (m : ℕ) (D : ℤ) (c : ℕ → ℤ) {a : ℕ} (ha1 : 1 ≤ a) (ha : 2 * a < m) :
    ∑ b ∈ range m, c b * rowTarget m D a b = D * (c a - c (m - a)) := by
  have hne : a ≠ m - a := by omega
  have hsplit : ∀ b ∈ range m, c b * rowTarget m D a b =
      D * (if a = b then c b else 0) - D * (if m - a = b then c b else 0) := by
    intro b _
    simp only [rowTarget]
    by_cases h1 : b = a
    · subst h1
      simp only [if_true, hne, hne.symm, if_false]
      ring
    · by_cases h2 : b = m - a
      · subst h2
        simp only [if_true, hne, hne.symm, if_false]
        ring
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_eq, sum_ite_eq,
    if_pos (mem_range.mpr (by omega)), if_pos (mem_range.mpr (by omega))]
  ring

/-- **Key lemma.** A valid certificate forces `count a γ = count (m - a) γ` for every Hodge
character `γ` and every `a` with `1 ≤ a`, `2a < m`. -/
theorem mirror_of_cert {m : ℕ} {ts : List ℕ} {D : ℤ} {lam : List (List ℤ)}
    (hcert : checkCert m ts D lam = true) {γ : List ℕ} (hγ : IsHodgeChar m γ)
    {a : ℕ} (ha1 : 1 ≤ a) (ha : 2 * a < m) :
    γ.count a = γ.count (m - a) := by
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at hcert
  obtain ⟨⟨hD, hts⟩, hrows⟩ := hcert
  have hrow := hrows (a - 1) (by omega)
  have ha' : a - 1 + 1 = a := by omega
  rw [ha'] at hrow
  set row := lam.getD (a - 1) []
  set c : ℕ → ℤ := fun b => (γ.count b : ℤ)
  have hc0 : c 0 = 0 := by
    simp only [c, Nat.cast_eq_zero, List.count_eq_zero]
    intro h0
    exact absurd (hγ.1 0 h0).1 (lt_irrefl 0)
  have hLR : ∑ b ∈ range m, c b * rowLhs m ts row b = ∑ b ∈ range m, c b * rowTarget m D a b := by
    refine sum_congr rfl fun b hb => ?_
    rcases hrow b (mem_range.mp hb) with h | h
    · rw [h, hc0]; ring
    · rw [h]
  have hL0 : ∑ b ∈ range m, c b * rowLhs m ts row b = 0 := by
    simp only [rowLhs]
    rw [swap_sum]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t0, ht0, hg0⟩ := hts p.1 (List.of_mem_zip hp).1
    rw [hodge_count_eq hγ t0 ht0 hg0, mul_zero]
  rw [hL0, target_sum m D c ha1 ha] at hLR
  have hsub : c a - c (m - a) = 0 := by
    rcases mul_eq_zero.mp hLR.symm with h | h
    · exact absurd h hD
    · exact h
  have : (γ.count a : ℤ) = γ.count (m - a) := by
    have := sub_eq_zero.mp hsub
    simpa [c] using this
  exact_mod_cast this

/-! ## Mirror symmetry ⇒ join of vanishing pairs -/

/-- Explicit pair list: the small half of `γ` plus half of the middle entries `m / 2`. -/
def pairList (m : ℕ) (γ : List ℕ) : List ℕ :=
  γ.filter (fun x => decide (2 * x < m)) ++
    (if 2 * (m / 2) = m then List.replicate (γ.count (m / 2) / 2) (m / 2) else [])

/-- Leftover middle entry (`0` or `1` copies of `m / 2`). -/
def midRem (m : ℕ) (γ : List ℕ) : ℕ :=
  if 2 * (m / 2) = m then γ.count (m / 2) % 2 else 0

lemma pairList_mem {m : ℕ} (hm : 2 ≤ m) {γ : List ℕ} (hγ : ∀ a ∈ γ, 0 < a ∧ a < m) :
    ∀ a ∈ pairList m γ, 0 < a ∧ 2 * a ≤ m := by
  intro a ha
  simp only [pairList, List.mem_append, List.mem_filter, decide_eq_true_eq] at ha
  rcases ha with ⟨ha, h2⟩ | ha
  · exact ⟨(hγ a ha).1, h2.le⟩
  · split_ifs at ha with hev
    · have := List.eq_of_mem_replicate ha
      omega
    · simp at ha

lemma perm_pairJoin_of_mirror {m : ℕ} (hm : 2 ≤ m) {γ : List ℕ}
    (hγ : ∀ a ∈ γ, 0 < a ∧ a < m)
    (hmir : ∀ a, 1 ≤ a → 2 * a < m → γ.count a = γ.count (m - a)) :
    γ.Perm (pairJoin m (pairList m γ) ++ List.replicate (midRem m γ) (m / 2)) := by
  have hps : ∀ a ∈ pairList m γ, 0 < a ∧ a < m := fun a ha => by
    have := pairList_mem hm hγ a ha; omega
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
        simp only [h1, h2, if_true, if_false]
        split_ifs <;> omega
      · by_cases h3 : 2 * y = m
        · have hk : m / 2 = y := by omega
          have hk' : m - y = y := by omega
          simp only [h1, if_false, hk, hk', if_true]
          omega
        · have h2 : 2 * (m - y) < m := by omega
          have hmy := hmir (m - y) (by omega) h2
          have hmm : m - (m - y) = y := by omega
          rw [hmm] at hmy
          simp only [h1, h2, if_true, if_false]
          split_ifs <;> omega
    · simp only [hev, if_false, List.count_nil, add_zero]
      by_cases h1 : 2 * y < m
      · have h2 : ¬ 2 * (m - y) < m := by omega
        simp [h1, h2]
      · have h3 : 2 * y ≠ m := by omega
        have h2 : 2 * (m - y) < m := by omega
        have hmy := hmir (m - y) (by omega) h2
        have hmm : m - (m - y) = y := by omega
        rw [hmm] at hmy
        simp [h1, h2, hmy]
  · have hγy : γ.count y = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      exact hy (hγ y hmem)
    have hpj : (pairJoin m (pairList m γ)).count y = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      exact hy (pairJoin_mem hps y hmem)
    rw [hγy, hpj]
    simp only [midRem, beq_iff_eq]
    split_ifs <;> omega

/-! ## Main theorem: finite certificate ⇒ all dimensions -/

/-- **Finite certificate ⇒ every dimension.**  If `checkCert m ts D lam` succeeds, every Fermat
Hodge character of degree `m`, in every dimension, is a join of vanishing pairs. -/
theorem pairJoin_of_cert {m : ℕ} (hm : 2 ≤ m) {ts : List ℕ} {D : ℤ} {lam : List (List ℤ)}
    (hcert : checkCert m ts D lam = true) {γ : List ℕ} (hγ : IsHodgeChar m γ) :
    ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ m) ∧ γ.Perm (pairJoin m ps) := by
  have hmir := fun a ha1 ha => mirror_of_cert hcert hγ (a := a) ha1 ha
  have hperm := perm_pairJoin_of_mirror hm hγ.1 hmir
  refine ⟨pairList m γ, pairList_mem hm hγ.1, ?_⟩
  have hps : ∀ a ∈ pairList m γ, 0 < a ∧ a < m := fun a ha => by
    have := pairList_mem hm hγ.1 a ha; omega
  have hlen := hperm.length_eq
  rw [List.length_append, List.length_replicate, pairJoin_length] at hlen
  have hr : midRem m γ = 0 := by
    have hlt : midRem m γ < 2 := by
      simp only [midRem]; split_ifs
      · exact Nat.mod_lt _ (by norm_num)
      · norm_num
    have := hγ.2.1
    omega
  rwa [hr, List.replicate_zero, List.append_nil] at hperm

/-- **Exact characterization** for any degree `m` admitting a certificate. -/
theorem hodgeChar_iff_pairJoin_of_cert {m : ℕ} (hm : 2 ≤ m) {ts : List ℕ} {D : ℤ}
    {lam : List (List ℤ)} (hcert : checkCert m ts D lam = true) (γ : List ℕ) :
    IsHodgeChar m γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ m) ∧ γ.Perm (pairJoin m ps) := by
  constructor
  · exact pairJoin_of_cert hm hcert
  · rintro ⟨ps, hps, hp⟩
    have hps' : ∀ a ∈ ps, 0 < a ∧ a < m := fun a ha => by have := hps a ha; omega
    have hpj := pairJoin_isHodgeChar hps'
    refine ⟨fun a ha => hpj.1 a (hp.subset ha), by rw [hp.length_eq]; exact hpj.2.1, ?_⟩
    intro t h0 ht hg
    have hw : weightSum m t γ = weightSum m t (pairJoin m ps) := by
      simp only [weightSum]
      exact (hp.map _).sum_eq
    rw [hw, hp.length_eq]
    exact hpj.2.2 t h0 ht hg

/-- Graded form for `hodge232`'s `𝔅_m^n`. -/
theorem inB_pairJoin_of_cert {m : ℕ} (hm : 2 ≤ m) {ts : List ℕ} {D : ℤ} {lam : List (List ℤ)}
    (hcert : checkCert m ts D lam = true) :
    ∀ (n : ℕ) (γ : List ℕ), InB m n γ →
      ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ m) ∧ γ.Perm (pairJoin m ps) :=
  fun _ _ hγ => pairJoin_of_cert hm hcert (isHodgeChar_of_inB hγ)

/-! ## Boundary: the method necessarily fails for `m = 6` -/

lemma pairJoin_count_symm {m : ℕ} {ps : List ℕ} (hps : ∀ a ∈ ps, 0 < a ∧ a < m) {y : ℕ}
    (hy0 : 0 < y) (hym : y < m) :
    (pairJoin m ps).count y = (pairJoin m ps).count (m - y) := by
  rw [pairJoin_count hps hy0 hym, pairJoin_count hps (by omega) (by omega),
    Nat.sub_sub_self hym.le]
  ring

/-- `[1, 3, 4, 4]` is a Hodge character of the Fermat surface of degree `6`. -/
theorem m6_witness_isHodgeChar : IsHodgeChar 6 [1, 3, 4, 4] := by
  refine ⟨by decide, by decide, fun t h0 ht hg => ?_⟩
  interval_cases t <;> simp_all [weightSum]

/-- ... but it is not a join of vanishing pairs, so no certificate exists for `m = 6`. -/
theorem m6_witness_not_pairJoin :
    ¬ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 6) ∧ [1, 3, 4, 4].Perm (pairJoin 6 ps) := by
  rintro ⟨ps, hps, hp⟩
  have hps' : ∀ a ∈ ps, 0 < a ∧ a < 6 := fun a ha => by have := hps a ha; omega
  have h := pairJoin_count_symm hps' (y := 1) (by norm_num) (by norm_num)
  rw [← hp.count_eq, ← hp.count_eq] at h
  simp at h

theorem no_cert_m6 (ts : List ℕ) (D : ℤ) (lam : List (List ℤ)) :
    checkCert 6 ts D lam = false := by
  by_contra h
  have h' : checkCert 6 ts D lam = true := by simpa using h
  exact m6_witness_not_pairJoin (pairJoin_of_cert (by norm_num) h' m6_witness_isHodgeChar)

/-! ## Certificates -/

/-- Finite Stickelberger certificate for `m = 3`. -/
theorem cert_3 : checkCert 3 [1] 1
    [[-1]] = true := by
  decide

/-- **All dimensions, degree 3:** every Fermat Hodge character of degree `3` is a join of
vanishing pairs, and conversely. -/
theorem fermat_3_allDim (γ : List ℕ) :
    IsHodgeChar 3 γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 3) ∧ γ.Perm (pairJoin 3 ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_3 γ

/-- Finite Stickelberger certificate for `m = 4`. -/
theorem cert_4 : checkCert 4 [1] 2
    [[-1]] = true := by
  decide

/-- **All dimensions, degree 4:** every Fermat Hodge character of degree `4` is a join of
vanishing pairs, and conversely. -/
theorem fermat_4_allDim (γ : List ℕ) :
    IsHodgeChar 4 γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 4) ∧ γ.Perm (pairJoin 4 ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_4 γ

/-- Finite Stickelberger certificate for `m = 5`. -/
theorem cert_5 : checkCert 5 [1, 2] 10
    [[-3, -1], [-1, 3]] = true := by
  decide

/-- **All dimensions, degree 5:** every Fermat Hodge character of degree `5` is a join of
vanishing pairs, and conversely. -/
theorem fermat_5_allDim (γ : List ℕ) :
    IsHodgeChar 5 γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 5) ∧ γ.Perm (pairJoin 5 ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_5 γ

/-- Finite Stickelberger certificate for `m = 7`. -/
theorem cert_7 : checkCert 7 [1, 2, 3] 14
    [[-2, -1, -1], [-1, 1, 2], [-1, 2, -1]] = true := by
  decide

/-- **All dimensions, degree 7:** every Fermat Hodge character of degree `7` is a join of
vanishing pairs, and conversely. -/
theorem fermat_7_allDim (γ : List ℕ) :
    IsHodgeChar 7 γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 7) ∧ γ.Perm (pairJoin 7 ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_7 γ

/-- Finite Stickelberger certificate for `m = 11`. -/
theorem cert_11 : checkCert 11 [1, 2, 3, 4, 5] 22
    [[-1, -1, -1, 0, -1], [-1, 0, 1, 1, 1], [-1, 1, 1, -1, 0], [0, 1, -1, -1, 1], [-1, 1, 0, 1, -1]] = true := by
  decide

/-- **All dimensions, degree 11:** every Fermat Hodge character of degree `11` is a join of
vanishing pairs, and conversely. -/
theorem fermat_11_allDim (γ : List ℕ) :
    IsHodgeChar 11 γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 11) ∧ γ.Perm (pairJoin 11 ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_11 γ

/-- Finite Stickelberger certificate for `m = 13`. -/
theorem cert_13 : checkCert 13 [1, 2, 3, 4, 5, 6] 26
    [[-1, 0, -1, -1, -1, 0], [0, -1, 0, 1, 1, 1], [-1, 0, 1, 1, 0, -1], [-1, 1, 1, -1, 0, 0], [-1, 1, 0, 0, 1, -1], [0, 1, -1, 0, -1, 1]] = true := by
  decide

/-- **All dimensions, degree 13:** every Fermat Hodge character of degree `13` is a join of
vanishing pairs, and conversely. -/
theorem fermat_13_allDim (γ : List ℕ) :
    IsHodgeChar 13 γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 13) ∧ γ.Perm (pairJoin 13 ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_13 γ

/-- Finite Stickelberger certificate for `m = 17`. -/
theorem cert_17 : checkCert 17 [1, 2, 3, 4, 5, 6, 7, 8] 34
    [[0, -1, -1, 0, -1, 0, -1, 0], [-1, 0, 0, 0, 1, 1, 1, 0], [-1, 0, 0, 1, 1, 0, 0, -1], [0, 0, 1, 0, -1, -1, 0, 1], [-1, 1, 1, -1, 0, 0, 0, 0], [0, 1, 0, -1, 0, -1, 0, 1], [-1, 1, 0, 0, 0, 0, 1, -1], [0, 0, -1, 1, 0, 1, -1, 0]] = true := by
  decide

/-- **All dimensions, degree 17:** every Fermat Hodge character of degree `17` is a join of
vanishing pairs, and conversely. -/
theorem fermat_17_allDim (γ : List ℕ) :
    IsHodgeChar 17 γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 17) ∧ γ.Perm (pairJoin 17 ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_17 γ

/-- Finite Stickelberger certificate for `m = 19`. -/
theorem cert_19 : checkCert 19 [1, 2, 3, 4, 5, 6, 7, 8, 9] 38
    [[0, 0, -1, -1, -1, 0, -1, 0, 0], [0, -1, 0, 0, 0, 1, 1, 1, 0], [-1, 0, 0, 1, 1, 0, 0, -1, 0], [-1, 0, 1, 1, 0, -1, 0, 0, 0], [-1, 0, 1, 0, 0, 0, 1, 0, -1], [0, 1, 0, -1, 0, 0, -1, 0, 1], [-1, 1, 0, 0, 1, -1, 0, 0, 0], [0, 1, -1, 0, 0, 0, 0, -1, 1], [0, 0, 0, 0, -1, 1, 0, 1, -1]] = true := by
  decide

/-- **All dimensions, degree 19:** every Fermat Hodge character of degree `19` is a join of
vanishing pairs, and conversely. -/
theorem fermat_19_allDim (γ : List ℕ) :
    IsHodgeChar 19 γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 19) ∧ γ.Perm (pairJoin 19 ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_19 γ

/-- Finite Stickelberger certificate for `m = 23`. -/
theorem cert_23 : checkCert 23 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 138
    [[-1, -1, -1, -1, -2, -1, -2, -1, -1, 1, -2], [-1, -1, -1, -1, 1, 2, 1, 2, 2, 1, 1], [-1, -1, -1, 2, 1, 2, 1, -1, -1, -2, 1], [-1, -1, 2, 2, 1, -1, -2, -1, -1, 1, 1], [-2, 1, 1, 1, -1, -2, 2, 1, 1, -1, -1], [-1, 2, 2, -1, -2, -1, 1, -1, -1, 1, 1], [-2, 1, 1, -2, 2, 1, -1, 1, 1, -1, -1], [-1, 2, -1, -1, 1, -1, 1, 2, -1, -2, 1], [-1, 2, -1, -1, 1, -1, 1, -1, 2, 1, -2], [1, 1, -2, 1, -1, 1, -1, -2, 1, -1, 2], [-2, 1, 1, 1, -1, 1, -1, 1, -2, 2, -1]] = true := by
  decide

/-- **All dimensions, degree 23:** every Fermat Hodge character of degree `23` is a join of
vanishing pairs, and conversely. -/
theorem fermat_23_allDim (γ : List ℕ) :
    IsHodgeChar 23 γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 23) ∧ γ.Perm (pairJoin 23 ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_23 γ

/-- Finite Stickelberger certificate for `m = 29`. -/
theorem cert_29 : checkCert 29 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 116
    [[0, -1, -1, 0, -1, 0, -1, -1, -1, 0, -1, 0, -1, 0], [-1, 0, 0, -1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0], [-1, 0, -1, 0, 0, 1, 1, 1, 1, 0, 0, -1, 0, -1], [0, -1, 0, 1, 1, 1, 0, -1, -1, -1, 0, 0, 0, 1], [-1, 0, 0, 1, 0, 0, 0, -1, 1, 1, 1, -1, -1, 0], [0, 0, 1, 1, 0, -1, -1, 0, 0, -1, -1, 0, 1, 1], [-1, 0, 1, 0, 0, -1, 1, 1, -1, 0, 0, 1, 0, -1], [-1, 1, 1, -1, -1, 0, 1, 0, 0, 1, 0, -1, 0, 0], [-1, 1, 1, -1, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0], [0, 1, 0, -1, 1, -1, 0, 1, -1, -1, 0, 0, 0, 1], [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 1, -1], [0, 1, -1, 0, -1, 0, 1, -1, 1, 0, 1, 0, -1, 0], [-1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 1, -1], [0, 0, -1, 1, 0, 1, -1, 0, 0, 1, -1, 0, -1, 1]] = true := by
  decide

/-- **All dimensions, degree 29:** every Fermat Hodge character of degree `29` is a join of
vanishing pairs, and conversely. -/
theorem fermat_29_allDim (γ : List ℕ) :
    IsHodgeChar 29 γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 29) ∧ γ.Perm (pairJoin 29 ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_29 γ

/-- Finite Stickelberger certificate for `m = 31`. -/
theorem cert_31 : checkCert 31 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] 558
    [[-1, -1, -2, -1, -4, -2, -7, -1, -4, -4, -5, -2, -5, 2, 1], [-1, -1, -2, -1, -4, -2, 2, -1, 5, 5, 4, 7, 4, 2, 1], [-2, -2, -4, -2, 1, 5, 4, 7, 1, 1, -1, -4, -1, -5, 2], [-1, -1, -2, -1, 5, 7, 2, -1, -4, -4, -5, -2, 4, 2, 1], [-4, -4, 1, 5, 2, 1, -1, -4, 2, 2, 7, 1, -2, -1, -5], [-2, -2, 5, 7, 1, -4, -5, -2, 1, 1, -1, -4, -1, 4, 2], [-7, 2, 4, 2, -1, -5, 5, 2, -1, -1, 1, 4, 1, -4, -2], [-1, -1, 7, -1, -4, -2, 2, -1, -4, 5, 4, -2, -5, 2, 1], [-4, 5, 1, -4, 2, 1, -1, -4, 2, 2, -2, 1, 7, -1, -5], [-4, 5, 1, -4, 2, 1, -1, 5, 2, -7, -2, 1, -2, -1, 4], [-5, 4, -1, -5, 7, -1, 1, 4, -2, -2, 2, -1, 2, 1, -4], [-2, 7, -4, -2, 1, -4, 4, -2, 1, 1, -1, 5, -1, -5, 2], [-5, 4, -1, 4, -2, -1, 1, -5, 7, -2, 2, -1, 2, 1, -4], [2, 2, -5, 2, -1, 4, -4, 2, -1, -1, 1, -5, 1, -4, 7], [1, 1, 2, 1, -5, 2, -2, 1, -5, 4, -4, 2, -4, 7, -1]] = true := by
  decide

/-- **All dimensions, degree 31:** every Fermat Hodge character of degree `31` is a join of
vanishing pairs, and conversely. -/
theorem fermat_31_allDim (γ : List ℕ) :
    IsHodgeChar 31 γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 31) ∧ γ.Perm (pairJoin 31 ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_31 γ

/-- Finite Stickelberger certificate for `m = 37`. -/
theorem cert_37 : checkCert 37 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] 2738
    [[-5, 1, -2, -15, -9, -7, -17, 3, -23, -13, -18, -6, -16, -4, -11, -8, -10, 12], [1, -15, -7, 3, -13, -6, -4, -8, 12, 10, 11, 16, 18, 23, 17, 9, 2, 5], [-2, -7, -23, -6, -11, 12, 8, 16, 13, 17, 15, 5, 1, -9, 3, -18, -4, -10], [-15, 3, -6, -8, 10, 16, 23, 9, 5, -2, -17, -18, -11, -12, 4, 13, 7, -1], [-9, -13, -11, 10, 6, 17, -1, -2, 3, -16, 12, 4, 23, 15, -5, -7, -18, -8], [-7, -6, 12, 16, 17, 5, -9, -18, -10, 4, -3, -1, -15, -13, -8, 11, 23, 2], [-17, -4, 8, 23, -1, -9, -6, -12, 18, 15, -2, -13, -10, 16, 7, -5, 3, -11], [3, -8, 16, 9, -2, -18, -12, 13, -1, -7, -4, 11, 17, -5, -23, -10, 6, 15], [-23, 12, 13, 5, 3, -10, 18, -1, -17, -8, 6, 2, -7, -11, 16, 15, -9, -4], [-13, 10, 17, -2, -16, 4, 15, -7, -8, 18, 5, -23, -12, -3, 1, -6, 11, 9], [-18, 11, 15, -17, 12, -3, -2, -4, 6, 5, -13, 8, 9, -7, -10, 23, 1, -16], [-6, 16, 5, -18, 4, -1, -13, 11, 2, -23, 8, 15, 3, 10, 9, -17, -12, 7], [-16, 18, 1, -11, 23, -15, -10, 17, -7, -12, 9, 3, 8, 2, -13, 4, 5, -6], [-4, 23, -9, -12, 15, -13, 16, -5, -11, -3, -7, 10, 2, -18, 6, 1, -8, 17], [-11, 17, 3, 4, -5, -8, 7, -23, 16, 1, -10, 9, -13, 6, -2, 12, 15, -18], [-8, 9, -18, 13, -7, 11, -5, -10, 15, -6, 23, -17, 4, 1, 12, 2, -16, -3], [-10, 2, -4, 7, -18, 23, 3, 6, -9, 11, 1, -12, 5, -8, 15, -16, 17, -13], [12, 5, -10, -1, -8, 2, -11, 15, -4, 9, -16, 7, -6, 17, -18, -3, -13, 23]] = true := by
  decide

/-- **All dimensions, degree 37:** every Fermat Hodge character of degree `37` is a join of
vanishing pairs, and conversely. -/
theorem fermat_37_allDim (γ : List ℕ) :
    IsHodgeChar 37 γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 37) ∧ γ.Perm (pairJoin 37 ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_37 γ

/-- Finite Stickelberger certificate for `m = 41`. -/
theorem cert_41 : checkCert 41 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] 902
    [[0, -2, -1, 0, -5, -3, -4, -4, -3, 0, -6, -2, -3, -1, -2, 0, -5, 0, -4, 1], [-2, 0, -3, -4, 0, -2, -1, 0, 0, 1, 4, 5, 2, 3, 6, 3, 4, 5, 1, 0], [-1, -3, -3, -2, -2, 0, -1, 5, 1, 6, 4, 5, 2, 0, 0, -4, 0, -3, 0, -4], [0, -4, -2, 0, 1, 5, 3, 3, 5, 0, -1, -4, -6, -2, -4, 0, 1, 0, 3, 2], [-5, 0, -2, 1, 0, 6, 3, 0, 0, -3, -1, -4, 5, 2, 4, 2, -1, -4, -3, 0], [-3, -2, 0, 5, 6, 5, 0, -4, -3, -4, 0, 0, 0, -2, -4, -1, 1, 2, 3, 1], [-4, -1, -1, 3, 3, 0, -4, -2, 4, 2, 5, -2, -3, 0, 0, 6, 0, -1, 0, -5], [-4, 0, 5, 3, 0, -4, -2, 0, 0, 2, -3, -1, 4, 6, 1, -5, -3, -1, 2, 0], [-3, 0, 1, 5, 0, -3, 4, 0, 0, -4, -5, 2, 3, -1, -2, -1, 6, 2, -4, 0], [0, 1, 6, 0, -3, -4, 2, 2, -4, 0, 3, 1, -4, -5, 1, 0, -3, 0, 2, 5], [-6, 4, 4, -1, -1, 0, 5, -3, -5, 3, 2, -3, 1, 0, 0, -2, 0, 4, 0, -2], [-2, 5, 5, -4, -4, 0, -2, -1, 2, 1, -3, -1, 4, 0, 0, 3, 0, -6, 0, 3], [-3, 2, 2, -6, 5, 0, -3, 4, 3, -4, 1, 4, -5, 0, 0, -1, 0, 2, 0, -1], [-1, 3, 0, -2, 2, -2, 0, 6, -1, -5, 0, 0, 0, 3, -5, -4, 4, -3, 1, 4], [-2, 6, 0, -4, 4, -4, 0, 1, -2, 1, 0, 0, 0, -5, 1, 3, -3, 5, 2, -3], [0, 3, -4, 0, 2, -1, 6, -5, -1, 0, -2, 3, -1, -4, 3, 0, 2, 0, -5, 4], [-5, 4, 0, 1, -1, 1, 0, -3, 6, -3, 0, 0, 0, 4, -3, 2, -2, -4, 5, -2], [0, 5, -3, 0, -4, 2, -1, -1, 2, 0, 4, -6, 2, -3, 5, 0, -4, 0, -1, 3], [-4, 1, 0, 3, -3, 3, 0, 2, -4, 2, 0, 0, 0, 1, 2, -5, 5, -1, 4, -6], [1, 0, -4, 2, 0, 1, -5, 0, 0, 5, -2, 3, -1, 4, -3, 4, -2, 3, -6, 0]] = true := by
  decide

/-- **All dimensions, degree 41:** every Fermat Hodge character of degree `41` is a join of
vanishing pairs, and conversely. -/
theorem fermat_41_allDim (γ : List ℕ) :
    IsHodgeChar 41 γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 41) ∧ γ.Perm (pairJoin 41 ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_41 γ

/-- Finite Stickelberger certificate for `m = 43`. -/
theorem cert_43 : checkCert 43 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] 18146
    [[-26, 15, -43, -33, -34, -32, -58, -54, -63, -94, -110, -14, -88, 1, -40, -50, -67, 12, -73, 38, -31], [15, -33, -32, -54, -94, -14, 1, -50, 12, 38, 31, 73, 67, 40, 88, 110, 63, 58, 34, 43, 26], [-43, -32, -63, -14, -40, 12, -31, 73, 50, 88, 94, 58, 33, 26, 15, -34, -54, -110, 1, -67, 38], [-33, -54, -14, -50, 38, 73, 40, 110, 58, 43, -26, -34, -63, -88, -67, -31, -12, -1, 94, 32, -15], [-34, -94, -40, 38, -12, 88, 54, 43, 15, -58, -14, -67, 31, 50, 110, 32, 26, -33, -63, 1, -73], [-32, -14, 12, 73, 88, 58, 26, -34, -110, -67, -38, -1, 54, -15, -33, -94, -50, 31, 40, 63, 43], [-58, 1, -31, 40, 54, 26, -32, -88, 38, 50, 63, -15, -34, -14, -73, 67, 94, 43, -33, -110, 12], [-54, -50, 73, 110, 43, -34, -88, -31, -1, 32, 15, -94, 12, 67, 63, 26, -58, -40, -38, 14, 33], [-63, 12, 50, 58, 15, -110, 38, -1, 34, -33, -88, 31, 14, 43, -32, -40, 73, 94, 26, -54, -67], [-94, 38, 88, 43, -58, -67, 50, 32, -33, 1, 73, 63, -26, -110, -31, 14, -15, -54, 12, 40, 34], [-110, 31, 94, -26, -14, -38, 63, 15, -88, 73, 54, -43, 1, -12, 58, -33, -40, 67, 32, -34, -50], [-14, 73, 58, -34, -67, -1, -15, -94, 31, 63, -43, -40, 50, 33, -54, 38, 110, -26, -88, -12, 32], [-88, 67, 33, -63, 31, 54, -34, 12, 14, -26, 1, 50, 43, -94, -38, 58, -32, -73, 110, 15, -40], [1, 40, 26, -88, 50, -15, -14, 67, 43, -110, -12, 33, -94, 73, 34, -63, -38, 32, -54, 31, 58], [-40, 88, 15, -67, 110, -33, -73, 63, -32, -31, 58, -54, -38, 34, -94, -12, 43, -14, 50, 26, 1], [-50, 110, -34, -31, 32, -94, 67, 26, -40, 14, -33, 38, 58, -63, -12, -15, 1, 88, -43, -73, 54], [-67, 63, -54, -12, 26, -50, 94, -58, 73, -15, -40, 110, -32, -38, 43, 1, 14, -34, 31, 33, -88], [12, 58, -110, -1, -33, 31, 43, -40, 94, -54, 67, -26, -73, 32, -14, 88, -34, -38, -15, -50, 63], [-73, 34, 1, 94, -63, 40, -33, -38, 26, 12, 32, -88, 110, -54, 50, -43, 31, -15, -67, 58, -14], [38, 43, -67, 32, 1, 63, -110, 14, -54, 40, -34, -12, 15, 31, 26, -73, 33, -50, 58, -88, 94], [-31, 26, 38, -15, -73, 43, 12, 33, -67, 34, -50, 32, -40, 58, 1, 54, -88, 63, -14, 94, -110]] = true := by
  decide

/-- **All dimensions, degree 43:** every Fermat Hodge character of degree `43` is a join of
vanishing pairs, and conversely. -/
theorem fermat_43_allDim (γ : List ℕ) :
    IsHodgeChar 43 γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ 43) ∧ γ.Perm (pairJoin 43 ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_43 γ


end FermatStickelbergerAllDim

#print axioms FermatStickelbergerAllDim.pairJoin_of_cert
#print axioms FermatStickelbergerAllDim.hodgeChar_iff_pairJoin_of_cert
#print axioms FermatStickelbergerAllDim.no_cert_m6
#print axioms FermatStickelbergerAllDim.fermat_3_allDim
#print axioms FermatStickelbergerAllDim.fermat_4_allDim
#print axioms FermatStickelbergerAllDim.fermat_5_allDim
#print axioms FermatStickelbergerAllDim.fermat_7_allDim
#print axioms FermatStickelbergerAllDim.fermat_11_allDim
#print axioms FermatStickelbergerAllDim.fermat_13_allDim
#print axioms FermatStickelbergerAllDim.fermat_17_allDim
#print axioms FermatStickelbergerAllDim.fermat_19_allDim
#print axioms FermatStickelbergerAllDim.fermat_23_allDim
#print axioms FermatStickelbergerAllDim.fermat_29_allDim
#print axioms FermatStickelbergerAllDim.fermat_31_allDim
#print axioms FermatStickelbergerAllDim.fermat_37_allDim
#print axioms FermatStickelbergerAllDim.fermat_41_allDim
#print axioms FermatStickelbergerAllDim.fermat_43_allDim
