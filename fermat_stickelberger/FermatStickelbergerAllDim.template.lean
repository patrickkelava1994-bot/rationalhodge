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

-- CERTIFICATES --

end FermatStickelbergerAllDim
