import Mathlib

namespace UniversalHalfDropDoubleFourfoldFunctor

private lemma odd_mul_half_mod (k t : ℕ) (hk : 1 ≤ k) (ht : Nat.Coprime t (2 * k)) :
    (t * k) % (2 * k) = k := by
  have ht_odd : t % 2 = 1 := by
    have hne : t % 2 ≠ 0 := by
      intro h0
      have h2g : 2 ∣ Nat.gcd t (2 * k) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) ⟨k, by ring⟩
      rw [ht.gcd_eq_one] at h2g
      have h21 : 2 = 1 := Nat.dvd_one.mp h2g; omega
    omega
  have hdt : 2 * (t / 2) + 1 = t := by
    have h := Nat.div_add_mod t 2; rw [ht_odd] at h; exact h
  have hdecomp : t * k = k + (2 * k) * (t / 2) := by
    calc t * k = (2 * (t / 2) + 1) * k := by rw [hdt]
      _ = k + (2 * k) * (t / 2) := by ring
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- **Theorem 1 (Universal All-Dimension Half-Drop-and-Double Functor `B_{2k}^{2r} → B_{2k}^{4r}`):**
    For ALL `k ≥ 1`, ALL `r ≥ 0`, and ANY Hodge character `k :: β ∈ B_{2k}^{2r}` containing
    the half-element `k = m / 2`, dropping `k` and doubling `β` yields `β ++ β ∈ B_{2k}^{4r}`!
    At `r = 1`, this maps every surface quad `[k, a, b, c] ∈ B_{2k}²` straight to the
    fourfold hex `[a, b, c, a, b, c] ∈ B_{2k}⁴`! -/
theorem universal_all_dim_half_drop_double_functor
    (k r : ℕ) (hk : 1 ≤ k) (β : List ℕ)
    (hB : ∀ t, Nat.Coprime t (2 * k) →
      ((k :: β).map (fun x => (t * x) % (2 * k))).sum = (r + 1) * (2 * k)) :
    ∀ t, Nat.Coprime t (2 * k) →
      ((β ++ β).map (fun x => (t * x) % (2 * k))).sum = (2 * r + 1) * (2 * k) := by
  intro t ht
  have hbase := hB t ht
  simp only [List.map_cons, List.sum_cons] at hbase
  rw [odd_mul_half_mod k t hk ht] at hbase
  rw [List.map_append, List.sum_append]
  have h1 : (β.map (fun x => (t * x) % (2 * k))).sum + (β.map (fun x => (t * x) % (2 * k))).sum + 2 * k =
      (2 * r + 1) * (2 * k) + 2 * k := by
    calc (β.map (fun x => (t * x) % (2 * k))).sum + (β.map (fun x => (t * x) % (2 * k))).sum + 2 * k
        = 2 * (k + (β.map (fun x => (t * x) % (2 * k))).sum) := by ring
      _ = 2 * ((r + 1) * (2 * k)) := by rw [hbase]
      _ = (2 * r + 1) * (2 * k) + 2 * k := by ring
  exact Nat.add_right_cancel h1

/-- **Theorem 2 (Universal All-`k` Fourfold Hex Family `[a, k+a, 2k-2a, a, k+a, 2k-2a] ∈ B_{2k}⁴`):**
    Compresses all 42 universal fourfold certificates in `auto_certs.zip` (and infinitely many
    more for EVERY `k ≥ 2`, `1 ≤ a < k`) into one zero-induction theorem! -/
theorem universal_all_2k_fourfold_hex_family
    (k a t : ℕ) (hk : 2 ≤ k) (ha0 : 1 ≤ a) (hak : a < k) (ht : Nat.Coprime t (2 * k)) :
    (t * a) % (2 * k) + (t * (k + a)) % (2 * k) + (t * (2 * k - 2 * a)) % (2 * k) +
      ((t * a) % (2 * k) + (t * (k + a)) % (2 * k) + (t * (2 * k - 2 * a)) % (2 * k)) =
      6 * k := by
  have hk_pos : 0 < k := by omega
  have ht_odd : t % 2 = 1 := by
    have hne : t % 2 ≠ 0 := by
      intro h0
      have h2g : 2 ∣ Nat.gcd t (2 * k) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) ⟨k, by ring⟩
      rw [ht.gcd_eq_one] at h2g
      have h21 : 2 = 1 := Nat.dvd_one.mp h2g; omega
    omega
  set q := (t * a) / k
  set r := (t * a) % k
  have hdm : k * q + r = t * a := Nat.div_add_mod (t * a) k
  have hr_lt : r < k := Nat.mod_lt _ hk_pos
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hdvd_k : k ∣ t * a := Nat.dvd_of_mod_eq_zero (by omega)
    have hdvd_2k : 2 * k ∣ t * (2 * a) := by
      rcases hdvd_k with ⟨c, hc⟩
      exact ⟨c, by calc t * (2 * a) = 2 * (t * a) := by ring
                    _ = 2 * (k * c) := by rw [hc]
                    _ = 2 * k * c := by ring⟩
    have hdvd_2a : 2 * k ∣ 2 * a := ht.symm.dvd_of_dvd_mul_left hdvd_2k
    rcases hdvd_2a with ⟨c, hc⟩
    have ha_eq : a = k * c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) (by rw [hc, mul_assoc])
    exact Nat.not_dvd_of_pos_of_lt ha0 hak ⟨c, ha_eq⟩
  have hmod2 : ∀ n, (k * n + r) % (2 * k) = k * (n % 2) + r := fun n => by
    have hdn : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
    have hd : k * n + r = (k * (n % 2) + r) + (2 * k) * (n / 2) := by
      calc k * n + r = k * (2 * (n / 2) + n % 2) + r := by rw [hdn]
        _ = (k * (n % 2) + r) + (2 * k) * (n / 2) := by ring
    have hlt : k * (n % 2) + r < 2 * k := by have h2 := Nat.mod_lt n (by omega : 0 < 2); nlinarith
    rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have h1 : (t * a) % (2 * k) = k * (q % 2) + r := by rw [← hdm]; exact hmod2 q
  have h2 : (t * (k + a)) % (2 * k) = k * ((q + t) % 2) + r := by
    rw [show t * (k + a) = k * (q + t) + r by
      calc t * (k + a) = t * a + t * k := by ring
        _ = (k * q + r) + t * k := by rw [← hdm]
        _ = k * (q + t) + r := by ring]
    exact hmod2 (q + t)
  have hq_lt_t : q < t := by
    rw [show q = (t * a) / k from rfl, Nat.div_lt_iff_lt_mul hk_pos]
    exact Nat.mul_lt_mul_of_pos_left hak (by omega)
  have h3 : (t * (2 * k - 2 * a)) % (2 * k) = 2 * k - 2 * r := by
    have hd3 : t * (2 * k - 2 * a) = (2 * k - 2 * r) + (2 * k) * (t - 1 - q) := by
      zify [show 2 * a ≤ 2 * k by omega, show 2 * r ≤ 2 * k by omega,
            show 1 ≤ t by omega, show q ≤ t - 1 by omega]
      have hdmz : (k : ℤ) * (q : ℤ) + (r : ℤ) = (t : ℤ) * (a : ℤ) := by exact_mod_cast hdm
      linear_combination 2 * hdmz
    rw [hd3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hpar : q % 2 + (q + t) % 2 = 1 := by omega
  rw [h1, h2, h3]
  have hmul : k * (q % 2) + k * ((q + t) % 2) = k := by
    calc k * (q % 2) + k * ((q + t) % 2) = k * (q % 2 + (q + t) % 2) := by ring
      _ = k := by rw [hpar, mul_one]
  omega

end UniversalHalfDropDoubleFourfoldFunctor

#print axioms UniversalHalfDropDoubleFourfoldFunctor.universal_all_dim_half_drop_double_functor
#print axioms UniversalHalfDropDoubleFourfoldFunctor.universal_all_2k_fourfold_hex_family
