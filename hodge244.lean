import Mathlib

namespace QuadModulusInfiniteFermatSurfaceFamilies

private lemma mod_four_k_of_decomp (k n r : ℕ) (hr : r < k) :
    (k * n + r) % (4 * k) = k * (n % 4) + r := by
  have hdn : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  have hdecomp : k * n + r = (k * (n % 4) + r) + (4 * k) * (n / 4) := by
    calc k * n + r = k * (4 * (n / 4) + n % 4) + r := by rw [hdn]
      _ = (k * (n % 4) + r) + (4 * k) * (n / 4) := by ring
  have hlt : k * (n % 4) + r < 4 * k := by
    have h4 : n % 4 < 4 := Nat.mod_lt n (by omega)
    nlinarith
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma mod_four_k_even_step (k m s : ℕ) (hs : s < k) :
    (k * (2 * m) + 2 * s) % (4 * k) = k * ((2 * m) % 4) + 2 * s := by
  have hdn : 4 * ((2 * m) / 4) + (2 * m) % 4 = 2 * m := Nat.div_add_mod (2 * m) 4
  have hdecomp : k * (2 * m) + 2 * s = (k * ((2 * m) % 4) + 2 * s) + (4 * k) * ((2 * m) / 4) := by
    calc k * (2 * m) + 2 * s = k * (4 * ((2 * m) / 4) + (2 * m) % 4) + 2 * s := by rw [hdn]
      _ = (k * ((2 * m) % 4) + 2 * s) + (4 * k) * ((2 * m) / 4) := by ring
  have hle2 : (2 * m) % 4 ≤ 2 := by omega
  have hlt : k * ((2 * m) % 4) + 2 * s < 4 * k := by nlinarith
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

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

/-- **Theorem 1 (Infinite Family #3 — All `m = 4k`, `k ≥ 2`, `1 ≤ a < k`):**
    `[a, 2k + a, 2k + 2a, 4k - 4a] ∈ B_{4k}²` for ALL `k ≥ 2`, `1 ≤ a < k`, and `Coprime t (4k)`! -/
theorem universal_all_4k_doubling_surface_quad
    (k a t : ℕ) (hk : 2 ≤ k) (ha0 : 1 ≤ a) (hak : a < k) (ht : Nat.Coprime t (4 * k)) :
    (t * a) % (4 * k) + (t * (2 * k + a)) % (4 * k) +
      (t * (2 * k + 2 * a)) % (4 * k) + (t * (4 * k - 4 * a)) % (4 * k) = 8 * k := by
  have hk_pos : 0 < k := by omega
  have ht_odd : t % 2 = 1 := by
    have hne : t % 2 ≠ 0 := by
      intro h0
      have h2t : 2 ∣ t := Nat.dvd_of_mod_eq_zero h0
      have h2m : 2 ∣ 4 * k := ⟨2 * k, by ring⟩
      have h2g : 2 ∣ Nat.gcd t (4 * k) := Nat.dvd_gcd h2t h2m
      rw [ht.gcd_eq_one] at h2g; omega
    omega
  set Q : ℕ := (t * a) / k
  set s : ℕ := (t * a) % k
  have hdm : k * Q + s = t * a := Nat.div_add_mod (t * a) k
  have hs_lt : s < k := Nat.mod_lt _ hk_pos
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hsz : s = 0 := by omega
    have hdvd_k : k ∣ t * a := Nat.dvd_of_mod_eq_zero hsz
    have hdvd_4k : 4 * k ∣ t * (4 * a) := by
      rcases hdvd_k with ⟨c, hc⟩
      exact ⟨c, by calc t * (4 * a) = 4 * (t * a) := by ring
                    _ = 4 * (k * c) := by rw [hc]
                    _ = 4 * k * c := by ring⟩
    have hdvd_4a : 4 * k ∣ 4 * a := ht.symm.dvd_of_dvd_mul_left hdvd_4k
    rcases hdvd_4a with ⟨c, hc⟩
    have hc0 : a = k * c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4) (by rw [hc, mul_assoc])
    exact Nat.not_dvd_of_pos_of_lt ha0 hak ⟨c, hc0⟩
  have hterm1 : (t * a) % (4 * k) = k * (Q % 4) + s := by
    rw [← hdm]; exact mod_four_k_of_decomp k Q s hs_lt
  have hterm2 : (t * (2 * k + a)) % (4 * k) = k * ((Q + 2 * t) % 4) + s := by
    have heq : t * (2 * k + a) = k * (Q + 2 * t) + s := by
      calc t * (2 * k + a) = t * a + 2 * t * k := by ring
        _ = (k * Q + s) + 2 * t * k := by rw [← hdm]
        _ = k * (Q + 2 * t) + s := by ring
    rw [heq]; exact mod_four_k_of_decomp k (Q + 2 * t) s hs_lt
  have hterm3 : (t * (2 * k + 2 * a)) % (4 * k) = k * ((2 * (Q + t)) % 4) + 2 * s := by
    have heq : t * (2 * k + 2 * a) = k * (2 * (Q + t)) + 2 * s := by
      calc t * (2 * k + 2 * a) = 2 * (t * a) + 2 * t * k := by ring
        _ = 2 * (k * Q + s) + 2 * t * k := by rw [← hdm]
        _ = k * (2 * (Q + t)) + 2 * s := by ring
    rw [heq]; exact mod_four_k_even_step k (Q + t) s hs_lt
  have hQ_lt_t : Q < t := by
    rw [show Q = (t * a) / k from rfl, Nat.div_lt_iff_lt_mul hk_pos]
    exact Nat.mul_lt_mul_of_pos_left hak (by omega)
  have hterm4 : (t * (4 * k - 4 * a)) % (4 * k) = 4 * k - 4 * s := by
    have hdecomp4 : t * (4 * k - 4 * a) = (4 * k - 4 * s) + (4 * k) * (t - 1 - Q) := by
      zify [show 4 * a ≤ 4 * k by omega, show 4 * s ≤ 4 * k by omega,
            show 1 ≤ t by omega, show Q ≤ t - 1 by omega]
      have hdmz : (k : ℤ) * (Q : ℤ) + (s : ℤ) = (t : ℤ) * (a : ℤ) := by exact_mod_cast hdm
      linear_combination 4 * hdmz
    rw [hdecomp4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hq4 : Q % 4 + (Q + 2 * t) % 4 + (2 * (Q + t)) % 4 = 4 := by omega
  rw [hterm1, hterm2, hterm3, hterm4]
  have hmul : k * (Q % 4) + k * ((Q + 2 * t) % 4) + k * ((2 * (Q + t)) % 4) = 4 * k := by
    calc k * (Q % 4) + k * ((Q + 2 * t) % 4) + k * ((2 * (Q + t)) % 4)
        = k * (Q % 4 + (Q + 2 * t) % 4 + (2 * (Q + t)) % 4) := by ring
      _ = k * 4 := by rw [hq4]
      _ = 4 * k := by ring
  omega

/-- **Theorem 2 (Infinite Family #4 — All `m = 4k + 2`, `k ≥ 2`):**
    `[1, k + 1, 3k + 2, 4k] ∈ B_{4k+2}²` for ALL `k ≥ 2` and `Coprime t (4k + 2)`! -/
theorem universal_all_4k_plus_2_surface_quad
    (k t : ℕ) (hk : 2 ≤ k) (ht : Nat.Coprime t (4 * k + 2)) :
    (t * 1) % (4 * k + 2) + (t * (k + 1)) % (4 * k + 2) +
      (t * (3 * k + 2)) % (4 * k + 2) + (t * (4 * k)) % (4 * k + 2) = 8 * k + 4 := by
  set m := 4 * k + 2
  set u := t % m
  have hred : ∀ v, (t * v) % m = (u * v) % m := fun v => by
    dsimp only [u]; rw [Nat.mul_mod t v m, Nat.mul_mod (t % m) v m, Nat.mod_mod]
  rw [hred 1, hred (k + 1), hred (3 * k + 2), hred (4 * k)]
  have hu_lt : u < m := Nat.mod_lt t (by omega)
  have hu_pos : 0 < u := by
    by_contra hu0
    have hmdvd : m ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    have hg : m ∣ Nat.gcd t m := Nat.dvd_gcd hmdvd (dvd_refl m)
    rw [ht.gcd_eq_one] at hg
    have hm1 : m = 1 := Nat.dvd_one.mp hg; omega
  have hu_odd : u % 2 = 1 := by
    have h2m : 2 ∣ m := ⟨2 * k + 1, by dsimp only [m]; ring⟩
    have hne : t % 2 ≠ 0 := by
      intro h0
      have hg : 2 ∣ Nat.gcd t m := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) h2m
      rw [ht.gcd_eq_one] at hg
      have h21 : 2 = 1 := Nat.dvd_one.mp hg; omega
    have hdm : 2 * ((2 * k + 1) * (t / m)) + u = t := by
      have h := Nat.div_add_mod t m
      calc 2 * ((2 * k + 1) * (t / m)) + u = (4 * k + 2) * (t / m) + u := by ring
        _ = t := h
    omega
  have hu_ne_half : u ≠ 2 * k + 1 := by
    intro heq
    have hdm : m * (t / m) + u = t := Nat.div_add_mod t m
    have hdvd_half : 2 * k + 1 ∣ t := by
      refine ⟨2 * (t / m) + 1, ?_⟩
      calc t = m * (t / m) + u := hdm.symm
        _ = (4 * k + 2) * (t / m) + (2 * k + 1) := by rw [heq]
        _ = (2 * k + 1) * (2 * (t / m) + 1) := by ring
    have hg : 2 * k + 1 ∣ Nat.gcd t m := Nat.dvd_gcd hdvd_half ⟨2, by dsimp only [m]; ring⟩
    rw [ht.gcd_eq_one] at hg
    have h1 : 2 * k + 1 = 1 := Nat.dvd_one.mp hg; omega
  have hm_eq : m = 2 * (2 * k + 1) := by dsimp only [m]; ring
  by_cases hlt_half : u < 2 * k + 1
  · -- Case 1: u = 2*s + 1 with 0 <= s < k
    set s := u / 2
    have hu_eq : u = 2 * s + 1 := by omega
    have hs_lt : s < k := by omega
    have h1 : (u * 1) % m = 2 * s + 1 := by rw [mul_one, Nat.mod_eq_of_lt hu_lt, hu_eq]
    have h2 : (u * (k + 1)) % m = (2 * k + 1) * (s % 2) + (s + k + 1) := by
      rw [hm_eq, show u * (k + 1) = (2 * k + 1) * s + (s + k + 1) by rw [hu_eq]; ring]
      exact mod_two_half (2 * k + 1) s (s + k + 1) (by omega)
    have h3 : (u * (3 * k + 2)) % m = (2 * k + 1) * ((3 * s + 1) % 2) + (s + k + 1) := by
      rw [hm_eq, show u * (3 * k + 2) = (2 * k + 1) * (3 * s + 1) + (s + k + 1) by rw [hu_eq]; ring]
      exact mod_two_half (2 * k + 1) (3 * s + 1) (s + k + 1) (by omega)
    have h4 : (u * (4 * k)) % m = 4 * k - 4 * s := by
      have hd4 : u * (4 * k) = (4 * k - 4 * s) + m * (2 * s) := by
        zify [show 4 * s ≤ 4 * k by omega]; dsimp only [m]; rw [hu_eq]; push_cast; ring
      rw [hd4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hpar : s % 2 + (3 * s + 1) % 2 = 1 := by omega
    rw [h1, h2, h3, h4]
    have hmul : (2 * k + 1) * (s % 2) + (2 * k + 1) * ((3 * s + 1) % 2) = 2 * k + 1 := by
      calc (2 * k + 1) * (s % 2) + (2 * k + 1) * ((3 * s + 1) % 2)
          = (2 * k + 1) * (s % 2 + (3 * s + 1) % 2) := by ring
        _ = 2 * k + 1 := by rw [hpar, mul_one]
    omega
  · -- Case 2: u = 2*k + 1 + 2*s with 1 <= s <= k
    set s := (u - (2 * k + 1)) / 2
    have hu_eq : u = 2 * k + 1 + 2 * s := by omega
    have hs_pos : 1 ≤ s := by omega
    have hs_le : s ≤ k := by omega
    have h1 : (u * 1) % m = 2 * k + 1 + 2 * s := by rw [mul_one, Nat.mod_eq_of_lt hu_lt, hu_eq]
    have h2 : (u * (k + 1)) % m = (2 * k + 1) * ((k + s + 1) % 2) + s := by
      rw [hm_eq, show u * (k + 1) = (2 * k + 1) * (k + s + 1) + s by rw [hu_eq]; ring]
      exact mod_two_half (2 * k + 1) (k + s + 1) s (by omega)
    have h3 : (u * (3 * k + 2)) % m = (2 * k + 1) * ((3 * k + 3 * s + 2) % 2) + s := by
      rw [hm_eq, show u * (3 * k + 2) = (2 * k + 1) * (3 * k + 3 * s + 2) + s by rw [hu_eq]; ring]
      exact mod_two_half (2 * k + 1) (3 * k + 3 * s + 2) s (by omega)
    have h4 : (u * (4 * k)) % m = 4 * k + 2 - 4 * s := by
      have hd4 : u * (4 * k) = (4 * k + 2 - 4 * s) + m * (2 * k + 2 * s - 1) := by
        zify [show 4 * s ≤ 4 * k + 2 by omega, show 1 ≤ 2 * k + 2 * s by omega]
        dsimp only [m]; rw [hu_eq]; push_cast; ring
      rw [hd4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hpar : (k + s + 1) % 2 + (3 * k + 3 * s + 2) % 2 = 1 := by omega
    rw [h1, h2, h3, h4]
    have hmul : (2 * k + 1) * ((k + s + 1) % 2) + (2 * k + 1) * ((3 * k + 3 * s + 2) % 2) = 2 * k + 1 := by
      calc (2 * k + 1) * ((k + s + 1) % 2) + (2 * k + 1) * ((3 * k + 3 * s + 2) % 2)
          = (2 * k + 1) * ((k + s + 1) % 2 + (3 * k + 3 * s + 2) % 2) := by ring
        _ = 2 * k + 1 := by rw [hpar, mul_one]
    omega

end QuadModulusInfiniteFermatSurfaceFamilies

#print axioms QuadModulusInfiniteFermatSurfaceFamilies.universal_all_4k_doubling_surface_quad
#print axioms QuadModulusInfiniteFermatSurfaceFamilies.universal_all_4k_plus_2_surface_quad
