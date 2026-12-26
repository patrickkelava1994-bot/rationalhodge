import Mathlib

namespace UniversalDoublingAndDivisorPullbackFunctorsAllDimensions

private lemma mod_two_half (h n r : ℕ) (hr : r < h) :
    (h * n + r) % (2 * h) = h * (n % 2) + r := by
  have hdn : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hdecomp : h * n + r = (h * (n % 2) + r) + (2 * h) * (n / 2) := by
    calc h * n + r = h * (2 * (n / 2) + n % 2) + r := by rw [hdn]
      _ = (h * (n % 2) + r) + (2 * h) * (n / 2) := by ring
  have hlt : h * (n % 2) + r < 2 * h := by
    have h2 : n % 2 < 2 := Nat.mod_lt n (by omega)
    nlinarith
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma odd_pair_mod_four_k (k t a : ℕ) (hk : 0 < k) (ht_odd : t % 2 = 1) :
    (t * a) % (4 * k) + (t * (2 * k + a)) % (4 * k) = 2 * k + 2 * ((t * a) % (2 * k)) := by
  set q := (t * a) / (2 * k)
  set r := (t * a) % (2 * k)
  have hdm : (2 * k) * q + r = t * a := Nat.div_add_mod (t * a) (2 * k)
  have hr : r < 2 * k := Nat.mod_lt _ (by omega)
  have h1 : (t * a) % (4 * k) = (2 * k) * (q % 2) + r := by
    rw [show 4 * k = 2 * (2 * k) by ring, ← hdm]
    exact mod_two_half (2 * k) q r hr
  have h2 : (t * (2 * k + a)) % (4 * k) = (2 * k) * ((q + t) % 2) + r := by
    rw [show 4 * k = 2 * (2 * k) by ring,
        show t * (2 * k + a) = (2 * k) * (q + t) + r by
          calc t * (2 * k + a) = t * a + (2 * k) * t := by ring
            _ = ((2 * k) * q + r) + (2 * k) * t := by rw [← hdm]
            _ = (2 * k) * (q + t) + r := by ring]
    exact mod_two_half (2 * k) (q + t) r hr
  have hpar : q % 2 + (q + t) % 2 = 1 := by omega
  rw [h1, h2]
  calc (2 * k) * (q % 2) + r + ((2 * k) * ((q + t) % 2) + r)
      = (2 * k) * (q % 2 + (q + t) % 2) + 2 * r := by ring
    _ = 2 * k + 2 * r := by rw [hpar, mul_one]

private lemma list_map_mul_mod_sum (q d t : ℕ) (α : List ℕ) :
    ((α.map (fun x => q * x)).map (fun x => (t * x) % (q * d))).sum =
      q * (α.map (fun x => (t * x) % d)).sum := by
  induction α with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [show t * (q * x) = q * (t * x) by ring, Nat.mul_mod_mul_left, ih]
    ring

private lemma coprime_of_dvd_right_local {t a b : ℕ} (ht : Nat.Coprime t b) (hdvd : a ∣ b) :
    Nat.Coprime t a := by
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.dvd_one.mp (ht.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left t a) (dvd_trans (Nat.gcd_dvd_right t a) hdvd))

/-- **Theorem 1 (Universal All-Dimension Divisor Pullback Functor `B_d^{2r} → B_{q d}^{2r}`):**
    For ALL `q ≥ 1`, `d ≥ 1`, `r ≥ 0`, and ANY Hodge character `α ∈ B_d^{2r}`,
    scaling every entry by `q` yields `α.map (q * ·) ∈ B_{q d}^{2r}`! -/
theorem universal_all_dim_divisor_pullback_functor
    (q d r : ℕ) (α : List ℕ)
    (hB : ∀ t, Nat.Coprime t d → (α.map (fun x => (t * x) % d)).sum = (r + 1) * d) :
    ∀ t, Nat.Coprime t (q * d) →
      ((α.map (fun x => q * x)).map (fun x => (t * x) % (q * d))).sum = (r + 1) * (q * d) := by
  intro t ht
  have htd : Nat.Coprime t d := coprime_of_dvd_right_local ht ⟨q, by ring⟩
  rw [list_map_mul_mod_sum q d t α, hB t htd]
  ring

/-- **Theorem 2 (Universal All-Dimension Doubling Functor `B_{2k}^{2r} → B_{4k}^{2r}`):**
    For ALL `k ≥ 1`, ALL even dimensions `2r`, and ANY character `k :: a :: β ∈ B_{2k}^{2r}`
    containing the half-element `k`, replacing `(k, a)` by `(a, 2k + a)` and doubling `β`
    produces `a :: (2k + a) :: β.map (2 * ·) ∈ B_{4k}^{2r}`! -/
theorem universal_all_dim_doubling_functor
    (k r a : ℕ) (hk : 1 ≤ k) (β : List ℕ)
    (hB : ∀ t, Nat.Coprime t (2 * k) →
      ((k :: a :: β).map (fun x => (t * x) % (2 * k))).sum = (r + 1) * (2 * k)) :
    ∀ t, Nat.Coprime t (4 * k) →
      (((a :: (2 * k + a) :: β.map (fun x => 2 * x))).map (fun x => (t * x) % (4 * k))).sum =
        (r + 1) * (4 * k) := by
  intro t ht
  have ht2k : Nat.Coprime t (2 * k) := coprime_of_dvd_right_local ht ⟨2, by ring⟩
  have ht_odd : t % 2 = 1 := by
    have hcop2 : Nat.Coprime t 2 := coprime_of_dvd_right_local ht ⟨2 * k, by ring⟩
    have hne : t % 2 ≠ 0 := by
      intro h0
      have h2g : 2 ∣ Nat.gcd t 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 2)
      rw [hcop2.gcd_eq_one] at h2g
      have h21 : 2 = 1 := Nat.dvd_one.mp h2g; omega
    omega
  have htk : (t * k) % (2 * k) = k := by
    have hdt : 2 * (t / 2) + 1 = t := by have h := Nat.div_add_mod t 2; rw [ht_odd] at h; exact h
    have hdecomp : t * k = k + (2 * k) * (t / 2) := by
      calc t * k = (2 * (t / 2) + 1) * k := by rw [hdt]
        _ = k + (2 * k) * (t / 2) := by ring
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hbase := hB t ht2k
  simp only [List.map_cons, List.sum_cons] at hbase ⊢
  rw [htk] at hbase
  rw [show 4 * k = 2 * (2 * k) by ring, list_map_mul_mod_sum 2 (2 * k) t β,
      show 2 * (2 * k) = 4 * k by ring, ← add_assoc, odd_pair_mod_four_k k t a hk ht_odd]
  omega

end UniversalDoublingAndDivisorPullbackFunctorsAllDimensions

#print axioms UniversalDoublingAndDivisorPullbackFunctorsAllDimensions.universal_all_dim_divisor_pullback_functor
#print axioms UniversalDoublingAndDivisorPullbackFunctorsAllDimensions.universal_all_dim_doubling_functor
