import Mathlib

/-!
# Stickelberger Euler-Factor Annihilation Certificate (All Dimensions)

Proves the exact algebraic mechanism behind composite Fermat unit-profile rank drops:
1. `stickelberger_euler_factor`: for any conductor `f > 1`, prime `p`, and odd
   multiplicative character `χ` mod `f`,
     `∑_{y ∈ (ℤ/pf)ˣ} y · χ(y) = p · (1 - χ(p)) · ∑_{r ∈ (ℤ/f)ˣ} r · χ(r)`.
2. `shioda_half_unit_annihilation`: whenever `χ(p) = 1`, `χ` annihilates every row
   of the dimension-independent centered Shioda matrix `M_unit(p * f)`.
3. `chi3_infinite_unit_drops` & `chi4_infinite_unit_drops`: explicit infinite-family
   instantiations for all `m = 3p` (`p ≡ 1 mod 3`) and all `m = 4p` (`p ≡ 1 mod 4`).
-/

set_option autoImplicit false

namespace CycleHesse.StickelbergerEuler

/-- A primitive-style odd multiplicative character mod `f` taking values in `ℤ`. -/
structure OddIntChar (f : ℕ) where
  hf : 1 < f
  val : ℕ → ℤ
  period : ∀ a, val (a + f) = val a
  zero_of_not_coprime : ∀ a, ¬ Nat.Coprime a f → val a = 0
  ne_zero_of_coprime : ∀ a, Nat.Coprime a f → val a ≠ 0
  mul : ∀ a b, val (a * b) = val a * val b
  odd : ∀ r, 0 < r → r < f → val (f - r) = -val r

namespace OddIntChar

variable {f : ℕ} (χ : OddIntChar f)

theorem val_zero : χ.val 0 = 0 := by
  apply χ.zero_of_not_coprime
  have hne : f ≠ 1 := by have := χ.hf; omega
  simp [Nat.coprime_zero_left, hne]

theorem val_add_mul (k a : ℕ) : χ.val (k * f + a) = χ.val a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_mul, one_mul, add_assoc, add_comm f a, ← add_assoc, χ.period, ih]

theorem val_mod_mul (p a : ℕ) (hp : 0 < p) :
    χ.val (a % (p * f)) = χ.val a := by
  have hdiv : a = (a / (p * f) * p) * f + a % (p * f) := by
    have h := (Nat.div_add_mod a (p * f)).symm
    linarith [mul_assoc (a / (p * f)) p f, mul_comm (p * f) (a / (p * f))]
  conv_rhs => rw [hdiv]
  exact (χ.val_add_mul (a / (p * f) * p) (a % (p * f))).symm

theorem val_sub_mul (p x : ℕ) (hx : x < p * f) (hcop : Nat.Coprime x f) :
    χ.val (p * f - x) = -χ.val x := by
  have hfpos : 0 < f := by have := χ.hf; omega
  have hrlt : x % f < f := Nat.mod_lt x hfpos
  have hrpos : 0 < x % f := by
    by_contra h0
    have hzero : x % f = 0 := by omega
    have hdvd : f ∣ x := Nat.dvd_of_mod_eq_zero hzero
    have h1 : f ∣ Nat.gcd x f := Nat.dvd_gcd hdvd (dvd_refl f)
    rw [hcop.gcd_eq_one] at h1
    have := Nat.le_of_dvd (by omega) h1
    have := χ.hf
    omega
  have hdm : x / f * f + x % f = x := by
    rw [mul_comm]; exact Nat.div_add_mod x f
  have hq : x / f < p := by
    by_contra hge
    have hle : p * f ≤ x / f * f := Nat.mul_le_mul_right f (by omega)
    omega
  have hsplit : p * f - x = (p - 1 - x / f) * f + (f - x % f) := by
    have h1 : (p - 1 - x / f) * f + f = (p - x / f) * f := by
      rw [← Nat.succ_mul]
      congr 1; omega
    have h2 : (p - x / f) * f = p * f - x / f * f := Nat.sub_mul p (x / f) f
    omega
  rw [hsplit, χ.val_add_mul, χ.odd (x % f) hrpos hrlt]
  conv_rhs => rw [← hdm, χ.val_add_mul]

/-- The full period sum of an odd character vanishes. -/
theorem sum_range_eq_zero : ∑ r ∈ Finset.range f, χ.val r = 0 := by
  have hfpos : 0 < f := by have := χ.hf; omega
  have hset : Finset.range f = insert 0 (Finset.Ico 1 f) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Ico 1 f := by simp
  have hsplit : ∑ r ∈ Finset.range f, χ.val r =
      χ.val 0 + ∑ r ∈ Finset.Ico 1 f, χ.val r := by
    rw [hset, Finset.sum_insert h0not]
  rw [hsplit, χ.val_zero, zero_add]
  have hrev : ∑ r ∈ Finset.Ico 1 f, χ.val r = ∑ r ∈ Finset.Ico 1 f, χ.val (f - r) := by
    refine Finset.sum_bij (fun r _ ↦ f - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
    · intro b hb; refine ⟨f - b, ?_, ?_⟩ <;> (simp only [Finset.mem_Ico] at hb ⊢; omega)
    · intro r hr; simp only [Finset.mem_Ico] at hr; congr 1; omega
  have hneg : ∑ r ∈ Finset.Ico 1 f, χ.val (f - r) = - ∑ r ∈ Finset.Ico 1 f, χ.val r := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun r hr ↦ ?_)
    simp only [Finset.mem_Ico] at hr
    exact χ.odd r hr.1 hr.2
  omega

/-- Linear character sum scales by `p` over `range (p * f)`. -/
theorem sum_range_mul_eq (p : ℕ) :
    ∑ y ∈ Finset.range (p * f), (y : ℤ) * χ.val y =
      (p : ℤ) * ∑ r ∈ Finset.range f, (r : ℤ) * χ.val r := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.add_mul, one_mul, Finset.sum_range_add, ih]
    have htail : ∑ r ∈ Finset.range f, ((p * f + r : ℕ) : ℤ) * χ.val (p * f + r) =
        ∑ r ∈ Finset.range f, (r : ℤ) * χ.val r := by
      have h1 : ∀ r ∈ Finset.range f,
          ((p * f + r : ℕ) : ℤ) * χ.val (p * f + r) =
          ((p * f : ℕ) : ℤ) * χ.val r + (r : ℤ) * χ.val r := by
        intro r _
        rw [χ.val_add_mul, Nat.cast_add]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum,
          χ.sum_range_eq_zero, mul_zero, zero_add]
    rw [htail, Nat.cast_add, Nat.cast_one]
    ring

/-- Sum of `χ` over `range (p * f)` vanishes. -/
theorem sum_range_mul_char_eq_zero (p : ℕ) :
    ∑ y ∈ Finset.range (p * f), χ.val y = 0 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.add_mul, one_mul, Finset.sum_range_add, ih, zero_add]
    have h1 : ∀ r ∈ Finset.range f, χ.val (p * f + r) = χ.val r :=
      fun r _ ↦ χ.val_add_mul p r
    rw [Finset.sum_congr rfl h1, χ.sum_range_eq_zero]

/-- Multiples of `p` contribute `p * χ(p)` times the base sum. -/
theorem sum_multiples_p (p : ℕ) (hp : 0 < p) :
    ∑ y ∈ (Finset.range (p * f)).filter (fun y ↦ p ∣ y), (y : ℤ) * χ.val y =
      (p : ℤ) * χ.val p * ∑ z ∈ Finset.range f, (z : ℤ) * χ.val z := by
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun z _ ↦ p * z) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_range] at hz ⊢
    exact ⟨Nat.mul_lt_mul_of_pos_left hz hp, dvd_mul_right p z⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    rcases hy.2 with ⟨z, rfl⟩
    exact ⟨z, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left hy.1), rfl⟩
  · intro z _
    rw [χ.mul, Nat.cast_mul]; ring

theorem sum_multiples_p_char_eq_zero (p : ℕ) (hp : 0 < p) :
    ∑ y ∈ (Finset.range (p * f)).filter (fun y ↦ p ∣ y), χ.val y = 0 := by
  have hbij : ∑ y ∈ (Finset.range (p * f)).filter (fun y ↦ p ∣ y), χ.val y =
      χ.val p * ∑ z ∈ Finset.range f, χ.val z := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun z _ ↦ p * z) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_range] at hz ⊢
      exact ⟨Nat.mul_lt_mul_of_pos_left hz hp, dvd_mul_right p z⟩
    · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hy
      rcases hy.2 with ⟨z, rfl⟩
      exact ⟨z, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left hy.1), rfl⟩
    · intro z _; exact (χ.mul p z).symm
  rw [hbij, χ.sum_range_eq_zero, mul_zero]

/-- **Stickelberger Euler-Factor Identity**:
    `∑_{y ∈ (ℤ/pf)ˣ} y · χ(y) = p · (1 - χ(p)) · ∑_{r ∈ (ℤ/f)ˣ} r · χ(r)`. -/
theorem stickelberger_euler_factor (p : ℕ) (hp : p.Prime) :
    ∑ y ∈ (Finset.range (p * f)).filter (fun y ↦ Nat.Coprime y (p * f)), (y : ℤ) * χ.val y =
      (p : ℤ) * (1 - χ.val p) *
        ∑ r ∈ (Finset.range f).filter (fun r ↦ Nat.Coprime r f), (r : ℤ) * χ.val r := by
  have hbase : ∑ r ∈ (Finset.range f).filter (fun r ↦ Nat.Coprime r f), (r : ℤ) * χ.val r =
      ∑ r ∈ Finset.range f, (r : ℤ) * χ.val r := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    split_ifs with h
    · rfl
    · simp [χ.zero_of_not_coprime r h]
  have hunit_eq :
      ∑ y ∈ (Finset.range (p * f)).filter (fun y ↦ Nat.Coprime y (p * f)), (y : ℤ) * χ.val y =
      ∑ y ∈ (Finset.range (p * f)).filter (fun y ↦ ¬ p ∣ y), (y : ℤ) * χ.val y := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    by_cases hd : p ∣ y
    · have hnc : ¬ Nat.Coprime y (p * f) := by
        intro hc
        have hcp : Nat.Coprime y p := hc.coprime_dvd_right (dvd_mul_right p f)
        have h1 : p ∣ Nat.gcd y p := Nat.dvd_gcd hd (dvd_refl p)
        rw [hcp.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      simp [hd, hnc]
    · have hcp : Nat.Coprime y p := (hp.coprime_iff_not_dvd.mpr hd).symm
      by_cases hcf : Nat.Coprime y f
      · have hcpf : Nat.Coprime y (p * f) := hcp.mul_right hcf
        simp [hd, hcpf]
      · have hnc : ¬ Nat.Coprime y (p * f) :=
          fun hc ↦ hcf (hc.coprime_dvd_right (dvd_mul_left f p))
        simp [hd, hnc, χ.zero_of_not_coprime y hcf]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (p * f))
    (fun y ↦ p ∣ y) (fun y ↦ (y : ℤ) * χ.val y)
  rw [χ.sum_multiples_p p hp.pos, χ.sum_range_mul_eq p] at hsplit
  rw [hunit_eq, hbase]
  linarith

theorem sum_units_char_eq_zero (p : ℕ) (hp : p.Prime) :
    ∑ y ∈ (Finset.range (p * f)).filter (fun y ↦ Nat.Coprime y (p * f)), χ.val y = 0 := by
  have hunit_eq :
      ∑ y ∈ (Finset.range (p * f)).filter (fun y ↦ Nat.Coprime y (p * f)), χ.val y =
      ∑ y ∈ (Finset.range (p * f)).filter (fun y ↦ ¬ p ∣ y), χ.val y := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    by_cases hd : p ∣ y
    · have hnc : ¬ Nat.Coprime y (p * f) := by
        intro hc
        have hcp : Nat.Coprime y p := hc.coprime_dvd_right (dvd_mul_right p f)
        have h1 : p ∣ Nat.gcd y p := Nat.dvd_gcd hd (dvd_refl p)
        rw [hcp.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      simp [hd, hnc]
    · have hcp : Nat.Coprime y p := (hp.coprime_iff_not_dvd.mpr hd).symm
      by_cases hcf : Nat.Coprime y f
      · simp [hd, hcp.mul_right hcf]
      · have hnc : ¬ Nat.Coprime y (p * f) :=
          fun hc ↦ hcf (hc.coprime_dvd_right (dvd_mul_left f p))
        simp [hd, hnc, χ.zero_of_not_coprime y hcf]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (p * f))
    (fun y ↦ p ∣ y) (fun y ↦ χ.val y)
  rw [χ.sum_multiples_p_char_eq_zero p hp.pos, χ.sum_range_mul_char_eq_zero p] at hsplit
  rw [hunit_eq]
  linarith

/-- Full-group centered Shioda annihilation at every unit `u` when `χ(p) = 1`. -/
theorem shioda_full_unit_annihilation (p : ℕ) (hp : p.Prime) (hvan : χ.val p = 1)
    (u : ℕ) (hu : Nat.Coprime u (p * f)) :
    ∑ x ∈ (Finset.range (p * f)).filter (fun x ↦ Nat.Coprime x (p * f)),
      χ.val x * (2 * (((u * x) % (p * f) : ℕ) : ℤ) - ((p * f : ℕ) : ℤ)) = 0 := by
  have huf : Nat.Coprime u f := hu.coprime_dvd_right (dvd_mul_left f p)
  have hxu : χ.val u ≠ 0 := χ.ne_zero_of_coprime u huf
  set m := p * f
  have hm : 0 < m := Nat.mul_pos hp.pos (by have := χ.hf; omega)
  set S := (Finset.range m).filter (fun x ↦ Nat.Coprime x m)
  suffices hmul0 : χ.val u * ∑ x ∈ S, χ.val x * (2 * (((u * x) % m : ℕ) : ℤ) - (m : ℤ)) = 0 by
    exact (mul_eq_zero.mp hmul0).resolve_left hxu
  rw [Finset.mul_sum]
  have hrew : ∀ x ∈ S,
      χ.val u * (χ.val x * (2 * (((u * x) % m : ℕ) : ℤ) - (m : ℤ))) =
      χ.val ((u * x) % m) * (2 * (((u * x) % m : ℕ) : ℤ) - (m : ℤ)) := by
    intro x _
    rw [← mul_assoc, ← χ.mul u x, χ.val_mod_mul p (u * x) hp.pos]
  rw [Finset.sum_congr rfl hrew]
  have hmaps : ∀ x ∈ S, (u * x) % m ∈ S := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_range] at hx ⊢
    refine ⟨Nat.mod_lt _ hm, ?_⟩
    rw [Nat.Coprime, ← Nat.gcd_rec]
    exact (hu.mul_left hx.2).symm
  have hinj : Set.InjOn (fun x ↦ (u * x) % m) S := by
    intro x hx y hy heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hx hy
    have haux : ∀ a b, a < m → b < m → a ≤ b → (u * a) % m = (u * b) % m → a = b := by
      intro a b ha hb hab hmod
      have hdvd : m ∣ u * (b - a) := by
        refine ⟨u * b / m - u * a / m, ?_⟩
        have h1 := Nat.div_add_mod (u * b) m
        have h2 := Nat.div_add_mod (u * a) m
        have hle : u * a ≤ u * b := Nat.mul_le_mul_left u hab
        have hqle : u * a / m ≤ u * b / m := Nat.div_le_div_right hle
        rw [Nat.mul_sub, Nat.mul_sub]
        omega
      have hdvd2 : m ∣ b - a := hu.symm.dvd_of_dvd_mul_left hdvd
      have hba : b - a < m := by omega
      have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hba
      omega
    rcases le_total x y with hxy | hyx
    · exact haux x y hx.1 hy.1 hxy heq
    · exact (haux y x hy.1 hx.1 hyx heq.symm).symm
  have himg : S.image (fun x ↦ (u * x) % m) = S := by
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps)
    rw [Finset.card_image_of_injOn hinj]
  have hsum_eq :
      ∑ x ∈ S, χ.val ((u * x) % m) * (2 * (((u * x) % m : ℕ) : ℤ) - (m : ℤ)) =
      ∑ y ∈ S, χ.val y * (2 * (y : ℤ) - (m : ℤ)) := by
    conv_rhs => rw [← himg]
    exact (Finset.sum_image (f := fun y ↦ χ.val y * (2 * (y : ℤ) - (m : ℤ)))
      (fun x hx y hy h ↦ hinj hx hy h)).symm
  rw [hsum_eq]
  have hexp : ∑ y ∈ S, χ.val y * (2 * (y : ℤ) - (m : ℤ)) =
      2 * (∑ y ∈ S, (y : ℤ) * χ.val y) - (m : ℤ) * (∑ y ∈ S, χ.val y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun y _ ↦ by ring)
  rw [hexp, χ.stickelberger_euler_factor p hp, hvan, sub_self, mul_zero, zero_mul,
      χ.sum_units_char_eq_zero p hp]
  ring

/-- **Half-Range Shioda Odd-Profile Kernel Theorem**:
    For every unit `u` coprime to `m = p * f`, when `χ(p) = 1`, `χ` is an exact
    kernel vector of the dimension-independent centered Shioda matrix `M_unit(m)`. -/
theorem shioda_half_unit_annihilation (p : ℕ) (hp : p.Prime) (hvan : χ.val p = 1)
    (u : ℕ) (hu : Nat.Coprime u (p * f)) :
    ∑ x ∈ (Finset.range (p * f)).filter (fun x ↦ Nat.Coprime x (p * f) ∧ 2 * x < p * f),
      χ.val x * (2 * (((u * x) % (p * f) : ℕ) : ℤ) - ((p * f : ℕ) : ℤ)) = 0 := by
  have hm4_raw : 4 ≤ p * f := by
    have hp2 : 2 ≤ p := hp.two_le
    have hf2 : 2 ≤ f := χ.hf
    nlinarith
  have hfull_raw := χ.shioda_full_unit_annihilation p hp hvan u hu
  set m := p * f
  have hm4 : 4 ≤ m := hm4_raw
  set S := (Finset.range m).filter (fun x ↦ Nat.Coprime x m)
  set S_lo := S.filter (fun x ↦ 2 * x < m)
  set S_hi := S.filter (fun x ↦ ¬ 2 * x < m)
  have hSlo : S_lo = (Finset.range m).filter (fun x ↦ Nat.Coprime x m ∧ 2 * x < m) := by
    ext x; simp [S_lo, S, and_assoc]
  rw [← hSlo]
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun x ↦ 2 * x < m)
    (fun x ↦ χ.val x * (2 * (((u * x) % m : ℕ) : ℤ) - (m : ℤ)))
  have hfull : ∑ x ∈ S, χ.val x * (2 * (((u * x) % m : ℕ) : ℤ) - (m : ℤ)) = 0 := hfull_raw
  have hpair : ∑ x ∈ S_lo, χ.val x * (2 * (((u * x) % m : ℕ) : ℤ) - (m : ℤ)) =
      ∑ x ∈ S_hi, χ.val x * (2 * (((u * x) % m : ℕ) : ℤ) - (m : ℤ)) := by
    refine Finset.sum_bij (fun x _ ↦ m - x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S_lo, S_hi, S, Finset.mem_filter, Finset.mem_range] at hx ⊢
      have hxpos : 0 < x := by
        rcases Nat.eq_zero_or_pos x with rfl | hpos
        · have : m = 1 := by simpa using hx.1.2
          omega
        · exact hpos
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      have hsub : Nat.Coprime (m - x) m ↔ Nat.Coprime x m := by
        rw [show m = (m - x) + x from (Nat.sub_add_cancel (le_of_lt hx.1.1)).symm]
        simp [Nat.coprime_self_add_right, Nat.coprime_comm]
      exact hsub.mpr hx.1.2
    · intro a ha b hb h
      simp only [S_lo, S, Finset.mem_filter, Finset.mem_range] at ha hb
      omega
    · intro y hy
      simp only [S_lo, S_hi, S, Finset.mem_filter, Finset.mem_range] at hy ⊢
      have hne_mid : 2 * y ≠ m := by
        intro h2y
        have hdvd : y ∣ m := ⟨2, by omega⟩
        have h1 : y ∣ Nat.gcd y m := Nat.dvd_gcd (dvd_refl y) hdvd
        rw [hy.1.2.gcd_eq_one] at h1
        have : y = 1 := Nat.dvd_one.mp h1
        omega
      have hsub : Nat.Coprime (m - y) m := by
        have h' : Nat.Coprime (m - y) m ↔ Nat.Coprime y m := by
          rw [show m = (m - y) + y from (Nat.sub_add_cancel (le_of_lt hy.1.1)).symm]
          simp [Nat.coprime_self_add_right, Nat.coprime_comm]
        exact h'.mpr hy.1.2
      exact ⟨m - y, ⟨⟨by omega, hsub⟩, by omega⟩, by omega⟩
    · intro x hx
      simp only [S_lo, S, Finset.mem_filter, Finset.mem_range] at hx
      have hxf : Nat.Coprime x f := hx.1.2.coprime_dvd_right (dvd_mul_left f p)
      have hχsub : χ.val (m - x) = -χ.val x := χ.val_sub_mul p x hx.1.1 hxf
      have hux_cop : Nat.Coprime (u * x) m := hu.mul_left hx.1.2
      have hmod_pos : 0 < (u * x) % m := by
        by_contra h0
        have hz : (u * x) % m = 0 := by omega
        have hdvd : m ∣ u * x := Nat.dvd_of_mod_eq_zero hz
        have h1 : m ∣ Nat.gcd (u * x) m := Nat.dvd_gcd hdvd (dvd_refl m)
        rw [hux_cop.gcd_eq_one] at h1
        have := Nat.le_of_dvd (by omega) h1
        omega
      have hmod_lt : (u * x) % m < m := Nat.mod_lt _ (by omega)
      have hupos : 0 < u := by
        rcases Nat.eq_zero_or_pos u with rfl | hpos
        · have : m = 1 := by simpa using hu
          omega
        · exact hpos
      have hmod_sub : (u * (m - x)) % m = m - (u * x) % m := by
        have hsum : u * (m - x) + u * x = u * m := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hx.1.1)]
        have hq := Nat.div_add_mod (u * x) m
        have hqlt : u * x / m < u := by
          by_contra hge
          have hle : m * u ≤ m * (u * x / m) := Nat.mul_le_mul_left m (by omega)
          have hlt : u * x < u * m := Nat.mul_lt_mul_of_pos_left hx.1.1 hupos
          nlinarith
        have hrel : u * (m - x) = m * (u - 1 - u * x / m) + (m - (u * x) % m) := by
          have h1 : m * (u - 1 - u * x / m) + m = m * (u - u * x / m) := by
            rw [← Nat.mul_succ]; congr 1; omega
          have hms : m * (u - u * x / m) = m * u - m * (u * x / m) := Nat.mul_sub m u (u * x / m)
          have hmu : m * u = u * m := mul_comm m u
          omega
        rw [hrel, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hχsub, hmod_sub, Nat.cast_sub (le_of_lt hmod_lt)]
      ring
  have hsum_zero :
      ∑ x ∈ S_lo, χ.val x * (2 * (((u * x) % m : ℕ) : ℤ) - (m : ℤ)) +
      ∑ x ∈ S_hi, χ.val x * (2 * (((u * x) % m : ℕ) : ℤ) - (m : ℤ)) = 0 := by
    rw [← hfull]; exact hsplit
  linarith

end OddIntChar

/-- The quadratic odd character `χ₋₃` modulo `3`. -/
def chi3 : OddIntChar 3 where
  hf := by decide
  val a := if a % 3 = 1 then 1 else if a % 3 = 2 then -1 else 0
  period a := by simp
  zero_of_not_coprime a h := by
    have hlt : a % 3 < 3 := Nat.mod_lt a (by decide)
    have h0 : a % 3 = 0 := by
      by_contra hne
      apply h
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
      interval_cases (a % 3) <;> simp_all
    simp [h0]
  ne_zero_of_coprime a h := by
    have hlt : a % 3 < 3 := Nat.mod_lt a (by decide)
    have hne0 : a % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ a := Nat.dvd_of_mod_eq_zero h0
      have h1 : 3 ∣ Nat.gcd a 3 := Nat.dvd_gcd hd (dvd_refl 3)
      rw [h.gcd_eq_one] at h1
      omega
    interval_cases (a % 3) <;> simp_all
  mul a b := by
    have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
    have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
    rw [Nat.mul_mod]
    interval_cases (a % 3) <;> interval_cases (b % 3) <;> decide
  odd r h1 h2 := by interval_cases r <;> decide

/-- The quadratic odd character `χ₋₄` modulo `4`. -/
def chi4 : OddIntChar 4 where
  hf := by decide
  val a := if a % 4 = 1 then 1 else if a % 4 = 3 then -1 else 0
  period a := by simp
  zero_of_not_coprime a h := by
    have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
    have hev : a % 4 = 0 ∨ a % 4 = 2 := by
      by_contra hne
      apply h
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
      interval_cases (a % 4) <;> simp_all
    rcases hev with h | h <;> simp [h]
  ne_zero_of_coprime a h := by
    have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
    have hodd : a % 4 = 1 ∨ a % 4 = 3 := by
      by_contra hne
      have hd : 2 ∣ a := by omega
      have h1 : 2 ∣ Nat.gcd a 4 := Nat.dvd_gcd hd (by decide)
      rw [h.gcd_eq_one] at h1
      omega
    rcases hodd with h | h <;> simp [h]
  mul a b := by
    have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
    have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
    rw [Nat.mul_mod]
    interval_cases (a % 4) <;> interval_cases (b % 4) <;> decide
  odd r h1 h2 := by interval_cases r <;> decide

/-- **Infinite Family 1:** For EVERY prime `p ≡ 1 (mod 3)`, `m = 3p` (`21, 39, 57, 93, 111, ...`)
    has an exact dimension-independent Shioda pure-unit kernel vector (`χ₋₃`). -/
theorem chi3_infinite_unit_drops (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1)
    (u : ℕ) (hu : Nat.Coprime u (p * 3)) :
    ∑ x ∈ (Finset.range (p * 3)).filter (fun x ↦ Nat.Coprime x (p * 3) ∧ 2 * x < p * 3),
      chi3.val x * (2 * (((u * x) % (p * 3) : ℕ) : ℤ) - ((p * 3 : ℕ) : ℤ)) = 0 :=
  chi3.shioda_half_unit_annihilation p hp (by simp [chi3, hmod]) u hu

/-- **Infinite Family 2:** For EVERY prime `p ≡ 1 (mod 4)`, `m = 4p` (`20, 52, 68, 116, ...`)
    has an exact dimension-independent Shioda pure-unit kernel vector (`χ₋₄`). -/
theorem chi4_infinite_unit_drops (p : ℕ) (hp : p.Prime) (hmod : p % 4 = 1)
    (u : ℕ) (hu : Nat.Coprime u (p * 4)) :
    ∑ x ∈ (Finset.range (p * 4)).filter (fun x ↦ Nat.Coprime x (p * 4) ∧ 2 * x < p * 4),
      chi4.val x * (2 * (((u * x) % (p * 4) : ℕ) : ℤ) - ((p * 4 : ℕ) : ℤ)) = 0 :=
  chi4.shioda_half_unit_annihilation p hp (by simp [chi4, hmod]) u hu

end CycleHesse.StickelbergerEuler

#print axioms CycleHesse.StickelbergerEuler.OddIntChar.stickelberger_euler_factor
#print axioms CycleHesse.StickelbergerEuler.OddIntChar.shioda_half_unit_annihilation
#print axioms CycleHesse.StickelbergerEuler.chi3_infinite_unit_drops
#print axioms CycleHesse.StickelbergerEuler.chi4_infinite_unit_drops
