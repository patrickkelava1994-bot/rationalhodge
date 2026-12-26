import Mathlib

namespace UniversalAllPrimeFermatSurfaceZeroGeneratorLaw

private lemma exists_inv_mod_prime {p a : ℕ} (hp : Nat.Prime p) (ha0 : 0 < a) (hap : a < p) :
    ∃ u : ℕ, 0 < u ∧ u < p ∧ (u * a) % p = 1 := by
  have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha0 hap)).symm
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a p + (p : ℤ) * Nat.gcdB a p := by
    have h := Nat.gcd_eq_gcd_ab a p
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  set r : ℤ := Nat.gcdA a p % (p : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hpz)
  have hr_lt : r < (p : ℤ) := Int.emod_lt_of_pos _ hpz
  set u : ℕ := r.toNat
  have hu_cast : (u : ℤ) = r := Int.toNat_of_nonneg hr_nn
  have hu_lt : u < p := by omega
  have hua_z : ((u * a : ℕ) : ℤ) % (p : ℤ) = 1 := by
    have hmod1 : (r * (a : ℤ)) % (p : ℤ) = (Nat.gcdA a p * (a : ℤ)) % (p : ℤ) := by
      dsimp only [r]; rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have hmod2 : (Nat.gcdA a p * (a : ℤ)) % (p : ℤ) = 1 % (p : ℤ) := by
      have hsub : Nat.gcdA a p * (a : ℤ) = 1 + (p : ℤ) * (-Nat.gcdB a p) := by linarith
      rw [hsub, Int.add_mul_emod_self_left]
    have h1lt : (1 : ℤ) < (p : ℤ) := by exact_mod_cast hp.one_lt
    push_cast
    rw [hu_cast, hmod1, hmod2, Int.emod_eq_of_lt (by omega) h1lt]
  have hua : (u * a) % p = 1 := by exact_mod_cast hua_z
  have hu_pos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    rw [hu0, zero_mul, Nat.zero_mod] at hua
    omega
  exact ⟨u, hu_pos, hu_lt, hua⟩

private lemma div_eq_of_bounds {n p q : ℕ} (hp : 0 < p) (hlo : q * p ≤ n) (hhi : n < (q + 1) * p) :
    n / p = q := by
  have h1 : q ≤ n / p := (Nat.le_div_iff_mul_le hp).mpr hlo
  have h2 : n / p < q + 1 := (Nat.div_lt_iff_lt_mul hp).mpr hhi
  omega

private lemma compl_div_mod_prime {p t y : ℕ} (hp : Nat.Prime p)
    (ht0 : 0 < t) (htp : t < p) (hy0 : 0 < y) (hyp : y < p) :
    (t * (p - y)) / p = t - 1 - (t * y) / p ∧
    (t * (p - y)) % p = p - (t * y) % p := by
  have hndvd : ¬ (p ∣ t * y) := by
    intro h
    rcases hp.dvd_mul.mp h with ht | hy
    · exact Nat.not_dvd_of_pos_of_lt ht0 htp ht
    · exact Nat.not_dvd_of_pos_of_lt hy0 hyp hy
  have hrem_pos : 0 < (t * y) % p := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  have hrem_lt : (t * y) % p < p := Nat.mod_lt _ hp.pos
  have hdm : p * ((t * y) / p) + (t * y) % p = t * y := Nat.div_add_mod (t * y) p
  have hq_lt : (t * y) / p < t := by rw [Nat.div_lt_iff_lt_mul hp.pos]; nlinarith
  have hdecomp : t * (p - y) = (p - (t * y) % p) + p * (t - 1 - (t * y) / p) := by
    zify [le_of_lt hyp, le_of_lt hrem_lt, show 1 ≤ t by omega, show (t * y) / p ≤ t - 1 by omega]
    have hdmz : (p : ℤ) * ((t * y / p : ℕ) : ℤ) + ((t * y % p : ℕ) : ℤ) = (t : ℤ) * (y : ℤ) := by
      exact_mod_cast hdm
    linarith
  have hpr_lt : p - (t * y) % p < p := by omega
  constructor
  · rw [hdecomp, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hpr_lt, zero_add]
  · rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpr_lt]

private lemma two_witness_ineq_contradiction
    (p a b c T k tk : ℤ)
    (hp : 0 < p) (ha : 2 ≤ a) (hab : a ≤ b) (hc : c = a + b - 1) (h2c : 2 * c < p)
    (hk : 1 ≤ k) (htk : 1 ≤ tk)
    (hTa : p < (T + 1) * a) (hTc : T * c < (k + 1) * p)
    (htkb : k * p < (tk + 1) * b) (htkc : tk * c < k * p) : False := by
  have h_tk_a1 : tk * (a - 1) ≤ b - 1 := by nlinarith
  have h1a : (a - 1) * (k * p) < (a - 1) * ((tk + 1) * b) := by nlinarith
  have h1b : (a - 1) * ((tk + 1) * b) ≤ (c - 1) * b := by nlinarith
  have h1c : 2 * (a - 1) * k * p < b * p := by nlinarith
  have h_ineq1 : 2 * (a - 1) * k < b := by nlinarith
  have h2a : (p - (a - 1)) * c ≤ T * a * c := by nlinarith
  have h2b : T * a * c < (k + 1) * p * a := by nlinarith
  have h2c_step : (2 * c - (a - 1)) * p < 2 * (k + 1) * a * p := by nlinarith
  have h_ineq2 : 2 * b ≤ (2 * k + 1) * a := by nlinarith
  have ha_eq2 : a = 2 := by nlinarith
  have hb_eq : b = 2 * k + 1 := by nlinarith
  have hp_ge : 4 * k + 5 ≤ p := by nlinarith
  have htk_le : tk ≤ 2 * k := by nlinarith
  nlinarith

private lemma no_additive_floor_triple {p a b c : ℕ} (hp : Nat.Prime p)
    (ha : 2 ≤ a) (hab : a ≤ b) (hc : c = a + b - 1) (h2c : 2 * c < p)
    (hadd : ∀ t : ℕ, 0 < t → t < p → (t * a) / p + (t * b) / p = (t * c) / p) : False := by
  have ha_lt_p : a < p := by omega
  have hb_lt_p : b < p := by omega
  obtain ⟨T, hT_def⟩ : ∃ T, T = p / a := ⟨p / a, rfl⟩
  have hT_ge2 : 2 ≤ T := by rw [hT_def, Nat.le_div_iff_mul_le (by omega)]; omega
  have ha_ndvd_p : ¬ (a ∣ p) := fun h => by rcases (Nat.dvd_prime hp).mp h with h1 | h2 <;> omega
  have hpa_pos : 0 < p % a := Nat.pos_of_ne_zero (fun h => ha_ndvd_p (Nat.dvd_of_mod_eq_zero h))
  have hpa_lt : p % a < a := Nat.mod_lt _ (by omega)
  have hdm_pa : a * T + p % a = p := by rw [hT_def]; exact Nat.div_add_mod p a
  have hTa_lt : T * a < p := by nlinarith
  have hTa_gt : p < (T + 1) * a := by nlinarith
  have hT_lt_p : T < p := by nlinarith
  obtain ⟨k, hk_def⟩ : ∃ k, k = (T * b) / p := ⟨(T * b) / p, rfl⟩
  have hW1 : (T * a) / p + k = (T * c) / p := by rw [hk_def]; exact hadd T (by omega) hT_lt_p
  rw [Nat.div_eq_of_lt hTa_lt, zero_add] at hW1
  have hTc_lt : T * c < (k + 1) * p := by
    have hdm := Nat.div_add_mod (T * c) p
    have hlt := Nat.mod_lt (T * c) hp.pos
    rw [← hW1] at hdm
    nlinarith
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hk0)
    rw [hkz, zero_add, one_mul] at hTc_lt
    have hc_ge : 2 * a - 1 ≤ c := by omega
    have hTm : T * (2 * a - 1) ≤ T * c := Nat.mul_le_mul_left T hc_ge
    have hT_lt : T * (2 * a - 1) < (T + 1) * a := lt_of_le_of_lt hTm (lt_trans hTc_lt hTa_gt)
    have hmul_eq : T * (2 * a - 1) + T = 2 * (T * a) := by
      have h1 : 1 ≤ 2 * a := by omega
      calc T * (2 * a - 1) + T = T * (2 * a - 1 + 1) := by ring
        _ = T * (2 * a) := by rw [Nat.sub_add_cancel h1]
        _ = 2 * (T * a) := by ring
    nlinarith
  have hk_lt_b : k < b := by rw [hk_def, Nat.div_lt_iff_lt_mul hp.pos]; nlinarith
  obtain ⟨tk, htk_def⟩ : ∃ tk, tk = (k * p) / b := ⟨(k * p) / b, rfl⟩
  have htk_pos : 1 ≤ tk := by rw [htk_def, Nat.le_div_iff_mul_le (by omega)]; nlinarith
  have hkp_le_Tb : k * p ≤ T * b := by rw [hk_def]; exact Nat.div_mul_le_self (T * b) p
  have htk_le_T : tk ≤ T := by
    calc tk = (k * p) / b := htk_def
      _ ≤ (T * b) / b := Nat.div_le_div_right hkp_le_Tb
      _ = T := Nat.mul_div_cancel T (by omega)
  have htk_lt_p : tk < p := lt_of_le_of_lt htk_le_T hT_lt_p
  have htk_a_lt : tk * a < p := lt_of_le_of_lt (Nat.mul_le_mul_right a htk_le_T) hTa_lt
  have hb_ndvd_kp : ¬ (b ∣ k * p) := by
    have hcop : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hb_lt_p)).symm
    intro h
    exact Nat.not_dvd_of_pos_of_lt hk_pos hk_lt_b (hcop.dvd_of_dvd_mul_right h)
  have hrem_kp_pos : 0 < (k * p) % b := Nat.pos_of_ne_zero (fun h => hb_ndvd_kp (Nat.dvd_of_mod_eq_zero h))
  have hrem_kp_lt : (k * p) % b < b := Nat.mod_lt _ (by omega)
  have hdm_kp : b * tk + (k * p) % b = k * p := by rw [htk_def]; exact Nat.div_add_mod (k * p) b
  have htkb_lt : tk * b < k * p := by nlinarith
  have htkb_gt : k * p < (tk + 1) * b := by nlinarith
  have htkb_div : (tk * b) / p = k - 1 := by
    apply div_eq_of_bounds hp.pos
    · have h1 : (k - 1) * p + p = k * p := by
        calc (k - 1) * p + p = (k - 1 + 1) * p := by ring
          _ = k * p := by rw [Nat.sub_add_cancel hk_pos]
      have h_step : (k - 1) * p + b < tk * b + b := by
        calc (k - 1) * p + b < (k - 1) * p + p := Nat.add_lt_add_left hb_lt_p _
          _ = k * p := h1
          _ < (tk + 1) * b := htkb_gt
          _ = tk * b + b := by ring
      omega
    · rw [Nat.sub_add_cancel hk_pos]; exact htkb_lt
  have hW3 : (tk * a) / p + (tk * b) / p = (tk * c) / p := hadd tk htk_pos htk_lt_p
  rw [Nat.div_eq_of_lt htk_a_lt, zero_add, htkb_div] at hW3
  have htkc_lt : tk * c < k * p := by
    have hdm := Nat.div_add_mod (tk * c) p
    have hlt := Nat.mod_lt (tk * c) hp.pos
    rw [← hW3] at hdm
    have h1 : p * (k - 1) + p = k * p := by
      calc p * (k - 1) + p = p * (k - 1 + 1) := by ring
        _ = k * p := by rw [Nat.sub_add_cancel hk_pos]; ring
    calc tk * c = p * (k - 1) + (tk * c) % p := hdm.symm
      _ < p * (k - 1) + p := Nat.add_lt_add_left hlt _
      _ = k * p := h1
  exact two_witness_ineq_contradiction p a b c T k tk
    (Nat.cast_pos.mpr hp.pos)
    (by exact_mod_cast ha)
    (Nat.cast_le.mpr hab)
    (by omega)
    (by exact_mod_cast h2c)
    (by exact_mod_cast hk_pos)
    (by exact_mod_cast htk_pos)
    (by exact_mod_cast hTa_gt)
    (by exact_mod_cast hTc_lt)
    (by exact_mod_cast htkb_gt)
    (by exact_mod_cast htkc_lt)

private lemma no_sorted_three_floor_sum {p y1 y2 y3 : ℕ} (hp : Nat.Prime p)
    (hy1 : 2 ≤ y1) (h12 : y1 ≤ y2) (h23 : y2 ≤ y3) (hy3p : y3 < p)
    (hsum : y1 + y2 + y3 = p + 1)
    (hfl : ∀ t : ℕ, 0 < t → t < p → (t * y1) / p + (t * y2) / p + (t * y3) / p = t - 1) : False := by
  obtain ⟨t0, ht0_def⟩ : ∃ t0, t0 = p / y3 := ⟨p / y3, rfl⟩
  have hy3_ndvd : ¬ (y3 ∣ p) := fun h => by rcases (Nat.dvd_prime hp).mp h with h1 | h2 <;> omega
  have hdm0 : y3 * t0 + p % y3 = p := by rw [ht0_def]; exact Nat.div_add_mod p y3
  have hr0_pos : 0 < p % y3 := Nat.pos_of_ne_zero (fun h => hy3_ndvd (Nat.dvd_of_mod_eq_zero h))
  have hr0_lt : p % y3 < y3 := Nat.mod_lt _ (by omega)
  have ht0_pos : 0 < t0 := by rw [ht0_def, Nat.div_pos_iff]; exact ⟨by omega, by omega⟩
  have ht0_y3_lt : t0 * y3 < p := by nlinarith
  have ht0_lt_p : t0 < p := by nlinarith
  have ht0_y1_lt : t0 * y1 < p := lt_of_le_of_lt (Nat.mul_le_mul_left t0 (le_trans h12 h23)) ht0_y3_lt
  have ht0_y2_lt : t0 * y2 < p := lt_of_le_of_lt (Nat.mul_le_mul_left t0 h23) ht0_y3_lt
  have hW0 := hfl t0 ht0_pos ht0_lt_p
  rw [Nat.div_eq_of_lt ht0_y1_lt, Nat.div_eq_of_lt ht0_y2_lt, Nat.div_eq_of_lt ht0_y3_lt] at hW0
  have ht0_eq1 : t0 = 1 := by omega
  have h2y3 : p < 2 * y3 := by nlinarith
  set z : ℕ := y1 + y2 - 1
  have hz_eq : p - z = y3 := by omega
  have h2z : 2 * z < p := by omega
  have hadd : ∀ t : ℕ, 0 < t → t < p → (t * y1) / p + (t * y2) / p = (t * z) / p := by
    intro t ht0 htp
    have hcomp := (compl_div_mod_prime hp ht0 htp (by omega : 0 < z) (by omega : z < p)).1
    rw [hz_eq] at hcomp
    have ht_eq := hfl t ht0 htp
    have hq_le : (t * z) / p ≤ t - 1 := by
      have hlt : (t * z) / p < t := by rw [Nat.div_lt_iff_lt_mul hp.pos]; nlinarith
      omega
    omega
  exact no_additive_floor_triple hp hy1 h12 rfl h2z hadd

private lemma no_three_floor_sum {p y1 y2 y3 : ℕ} (hp : Nat.Prime p)
    (hy1 : 2 ≤ y1) (hy2 : 2 ≤ y2) (hy3 : 2 ≤ y3)
    (hy1p : y1 < p) (hy2p : y2 < p) (hy3p : y3 < p)
    (hsum : y1 + y2 + y3 = p + 1)
    (hfl : ∀ t : ℕ, 0 < t → t < p → (t * y1) / p + (t * y2) / p + (t * y3) / p = t - 1) : False := by
  rcases le_total y1 y2 with h12 | h21
  · rcases le_total y2 y3 with h23 | h32
    · exact no_sorted_three_floor_sum hp hy1 h12 h23 hy3p hsum hfl
    · rcases le_total y1 y3 with h13 | h31
      · exact no_sorted_three_floor_sum hp hy1 h13 h32 hy2p (by omega) (fun t h1 h2 => by have := hfl t h1 h2; omega)
      · exact no_sorted_three_floor_sum hp hy3 h31 h12 hy2p (by omega) (fun t h1 h2 => by have := hfl t h1 h2; omega)
  · rcases le_total y1 y3 with h13 | h31
    · exact no_sorted_three_floor_sum hp hy2 h21 h13 hy3p (by omega) (fun t h1 h2 => by have := hfl t h1 h2; omega)
    · rcases le_total y2 y3 with h23 | h32
      · exact no_sorted_three_floor_sum hp hy2 h23 h31 hy1p (by omega) (fun t h1 h2 => by have := hfl t h1 h2; omega)
      · exact no_sorted_three_floor_sum hp hy3 h32 h21 hy1p (by omega) (fun t h1 h2 => by have := hfl t h1 h2; omega)

private lemma floor_sum_of_mod_sum (p t y1 y2 y3 q1 q2 q3 r1 r2 r3 : ℤ)
    (hp : 0 < p) (hsum : y1 + y2 + y3 = p + 1)
    (hr : t + (p - r1) + (p - r2) + (p - r3) = 2 * p)
    (hd1 : p * q1 + r1 = t * y1) (hd2 : p * q2 + r2 = t * y2) (hd3 : p * q3 + r3 = t * y3) :
    q1 + q2 + q3 = t - 1 := by
  have hmul : p * (q1 + q2 + q3) = p * (t - 1) := by
    linear_combination hd1 + hd2 + hd3 + hr + t * hsum
  exact mul_left_cancel₀ (ne_of_gt hp) hmul

private lemma prime_surface_normalized_one {p b c d : ℕ} (hp : Nat.Prime p)
    (hb : 0 < b ∧ b < p) (hc : 0 < c ∧ c < p) (hd : 0 < d ∧ d < p)
    (hH : ∀ t : ℕ, 0 < t → t < p → t + (t * b) % p + (t * c) % p + (t * d) % p = 2 * p) :
    (1 + b = p ∧ c + d = p) ∨ (1 + c = p ∧ b + d = p) ∨ (1 + d = p ∧ b + c = p) := by
  have h1 := hH 1 (by omega) hp.one_lt
  rw [one_mul, one_mul, one_mul, Nat.mod_eq_of_lt hb.2, Nat.mod_eq_of_lt hc.2, Nat.mod_eq_of_lt hd.2] at h1
  by_cases hbp : b = p - 1
  · left; omega
  by_cases hcp : c = p - 1
  · right; left; omega
  by_cases hdp : d = p - 1
  · right; right; omega
  exfalso
  set y1 : ℕ := p - b
  set y2 : ℕ := p - c
  set y3 : ℕ := p - d
  have hfl : ∀ t : ℕ, 0 < t → t < p → (t * y1) / p + (t * y2) / p + (t * y3) / p = t - 1 := by
    intro t ht0 htp
    have c1 := (compl_div_mod_prime hp ht0 htp (by omega : 0 < y1) (by omega : y1 < p)).2
    have c2 := (compl_div_mod_prime hp ht0 htp (by omega : 0 < y2) (by omega : y2 < p)).2
    have c3 := (compl_div_mod_prime hp ht0 htp (by omega : 0 < y3) (by omega : y3 < p)).2
    rw [show p - y1 = b by omega] at c1
    rw [show p - y2 = c by omega] at c2
    rw [show p - y3 = d by omega] at c3
    have ht_eq := hH t ht0 htp
    rw [c1, c2, c3] at ht_eq
    have r1lt := Nat.mod_lt (t * y1) hp.pos
    have r2lt := Nat.mod_lt (t * y2) hp.pos
    have r3lt := Nat.mod_lt (t * y3) hp.pos
    have hr_z : (t : ℤ) + ((p : ℤ) - ((t * y1 % p : ℕ) : ℤ)) +
        ((p : ℤ) - ((t * y2 % p : ℕ) : ℤ)) + ((p : ℤ) - ((t * y3 % p : ℕ) : ℤ)) = 2 * (p : ℤ) := by
      zify [le_of_lt r1lt, le_of_lt r2lt, le_of_lt r3lt] at ht_eq; exact ht_eq
    have hq_z := floor_sum_of_mod_sum p t y1 y2 y3
      ((t * y1) / p) ((t * y2) / p) ((t * y3) / p)
      ((t * y1) % p) ((t * y2) % p) ((t * y3) % p)
      (by exact_mod_cast hp.pos) (by omega) hr_z
      (by exact_mod_cast Nat.div_add_mod (t * y1) p)
      (by exact_mod_cast Nat.div_add_mod (t * y2) p)
      (by exact_mod_cast Nat.div_add_mod (t * y3) p)
    have hnat : (((t * y1) / p + (t * y2) / p + (t * y3) / p : ℕ) : ℤ) = ((t - 1 : ℕ) : ℤ) := by
      push_cast [show 1 ≤ t by omega]; exact hq_z
    exact_mod_cast hnat
  exact no_three_floor_sum hp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hfl

private lemma pair_sum_of_scaled {p u x y : ℕ} (hp : Nat.Prime p)
    (hu0 : 0 < u) (hup : u < p) (hx : 0 < x ∧ x < p) (hy : 0 < y ∧ y < p)
    (hsum : (u * x) % p + (u * y) % p = p) : x + y = p := by
  have hdvd : p ∣ u * (x + y) := by
    rw [Nat.dvd_iff_mod_eq_zero, mul_add, Nat.add_mod, hsum, Nat.mod_self]
  have hcop : Nat.Coprime u p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu0 hup)).symm
  have hdvd_xy : p ∣ x + y := hcop.symm.dvd_of_dvd_mul_left hdvd
  rcases hdvd_xy with ⟨q, hq⟩
  have hq1 : q = 1 := by nlinarith
  rw [hq1, mul_one] at hq
  exact hq

theorem universal_all_prime_fermat_surface_zero_generator_law
    (p a b c d : ℕ) (hp : Nat.Prime p)
    (ha : 0 < a ∧ a < p) (hb : 0 < b ∧ b < p) (hc : 0 < c ∧ c < p) (hd : 0 < d ∧ d < p)
    (hHodge : ∀ t : ℕ, 0 < t → t < p →
      (t * a) % p + (t * b) % p + (t * c) % p + (t * d) % p = 2 * p) :
    (a + b = p ∧ c + d = p) ∨ (a + c = p ∧ b + d = p) ∨ (a + d = p ∧ b + c = p) := by
  obtain ⟨u, hu0, hup, hua⟩ := exists_inv_mod_prime hp ha.1 ha.2
  have hcop_u : Nat.Coprime u p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu0 hup)).symm
  have hpos_scale : ∀ x, 0 < x → x < p → 0 < (u * x) % p ∧ (u * x) % p < p := by
    intro x hx0 hxp
    refine ⟨Nat.pos_of_ne_zero fun h => ?_, Nat.mod_lt _ hp.pos⟩
    have hdvd : p ∣ u * x := Nat.dvd_of_mod_eq_zero h
    exact Nat.not_dvd_of_pos_of_lt hx0 hxp (hcop_u.symm.dvd_of_dvd_mul_left hdvd)
  set b' := (u * b) % p
  set c' := (u * c) % p
  set d' := (u * d) % p
  have hb' := hpos_scale b hb.1 hb.2
  have hc' := hpos_scale c hc.1 hc.2
  have hd' := hpos_scale d hd.1 hd.2
  have hH' : ∀ t : ℕ, 0 < t → t < p → t + (t * b') % p + (t * c') % p + (t * d') % p = 2 * p := by
    intro t ht0 htp
    set s := (t * u) % p
    have hs : 0 < s ∧ s < p := by
      refine ⟨Nat.pos_of_ne_zero fun h => ?_, Nat.mod_lt _ hp.pos⟩
      have hdvd : p ∣ t * u := Nat.dvd_of_mod_eq_zero h
      exact Nat.not_dvd_of_pos_of_lt ht0 htp (hcop_u.symm.dvd_of_dvd_mul_right hdvd)
    have htrans : ∀ x, (t * ((u * x) % p)) % p = (s * x) % p := by
      intro x
      calc (t * ((u * x) % p)) % p
          = (t * (u * x)) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((t * u) * x) % p := by rw [mul_assoc]
        _ = (s * x) % p := by
              dsimp only [s]
              rw [Nat.mul_mod (t * u) x, Nat.mul_mod ((t * u) % p) x, Nat.mod_mod]
    have ht_sa : t = (s * a) % p := by
      calc t = (t * 1) % p := by rw [mul_one, Nat.mod_eq_of_lt htp]
        _ = (t * ((u * a) % p)) % p := by rw [hua]
        _ = (s * a) % p := htrans a
    rw [htrans b, htrans c, htrans d, ht_sa]
    exact hHodge s hs.1 hs.2
  rcases prime_surface_normalized_one hp hb' hc' hd' hH' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [← hua] at h1
    exact ⟨pair_sum_of_scaled hp hu0 hup ha hb h1, pair_sum_of_scaled hp hu0 hup hc hd h2⟩
  · right; left
    rw [← hua] at h1
    exact ⟨pair_sum_of_scaled hp hu0 hup ha hc h1, pair_sum_of_scaled hp hu0 hup hb hd h2⟩
  · right; right
    rw [← hua] at h1
    exact ⟨pair_sum_of_scaled hp hu0 hup ha hd h1, pair_sum_of_scaled hp hu0 hup hb hc h2⟩

end UniversalAllPrimeFermatSurfaceZeroGeneratorLaw

#print axioms UniversalAllPrimeFermatSurfaceZeroGeneratorLaw.universal_all_prime_fermat_surface_zero_generator_law
