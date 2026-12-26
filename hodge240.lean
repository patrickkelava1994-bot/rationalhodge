/-
  hodge240.lean (DoubleInfiniteAllDAllKAokiShiodaCharacterTower)

  Self-contained Lean 4 + Mathlib4 formalization promoting BOTH of GLOVE MCP's infinite
  Fermat surface rules (`INF_SHIODA_EVEN_SURFACE_QUAD` for `m = 2k` and `INF_AOKI_3K_SURFACE_QUAD`
  for `m = 3k`) into a **SINGLE DOUBLE-INFINITE ALL-`d`, ALL-`k`, ALL-EVEN-DIMENSION THEOREM**:

    1. **Universal Odd-Factor Tower (`d = 2r + 1 ≥ 3`, `m = d k`, dimension `n = 2r`):**
       `universal_all_odd_d_all_k_aoki_shioda_character`:
       For ALL `r ≥ 1`, `k ≥ 2`, `1 ≤ a < k`, and `t` coprime to `(2r + 1) k`:
         `∑ j : Fin (2r + 1), (t * (a + j * k)) % m + (t * (m - (2r + 1) * a)) % m = (r + 1) * m`.

    2. **Universal Even-Factor Tower (`d = 2r ≥ 2`, `m = d k`, dimension `n = 2r`):**
       `universal_all_even_d_all_k_shioda_character`:
       For ALL `r ≥ 1`, `k ≥ 2`, `1 ≤ a < k`, and `t` coprime to `(2r) k`:
         `∑ j : Fin (2r), (t * (a + j * k)) % m + (t * (m - 2r * a)) % m + (t * (r * k)) % m = (r + 1) * m`.
       Specializing `r = 1` gives GLOVE's `INF_SHIODA_EVEN_SURFACE_QUAD` (`[a, a+k, 2k-2a, k] ∈ B_{2k}²`).

    3. **Triple-Infinite `(r, k, ℓ)` Bridge-B3 Semigroup Tower Closure:**
       `triple_infinite_shioda_semigroup_power_sum`:
       For ANY `ℓ ≥ 1`, concatenating `ℓ` copies of a character of length `2r + 2` and
       unit-sum `(r + 1) * m` yields a character of length `ℓ * (2r + 2)` (`dim = ℓ*(2r+2) - 2`)
       with exact unit-sum `ℓ * (r + 1) * m = ((ℓ * (r + 1) - 1) + 1) * m`!

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

namespace DoubleInfiniteAllDAllKAokiShiodaCharacterTower

/-! ============================================================================
    SECTION 1 — CORE MODULAR & `Fin d` BIJECTION LEMMAS (ZERO INDUCTION ON `d`!)
    ============================================================================ -/

private lemma mod_dk_of_decomp (d k n r : ℕ) (hd : 0 < d) (hr : r < k) :
    (k * n + r) % (d * k) = k * (n % d) + r := by
  have hdn : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hdecomp : k * n + r = (k * (n % d) + r) + (d * k) * (n / d) := by
    calc k * n + r = k * (d * (n / d) + n % d) + r := by rw [hdn]
      _ = (k * (n % d) + r) + (d * k) * (n / d) := by ring
  have hlt : k * (n % d) + r < d * k := by
    have hm : n % d < d := Nat.mod_lt n hd
    nlinarith
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma dvd_sub_of_mod_eq {a b d : ℕ} (hle : a ≤ b) (hmod : a % d = b % d) :
    d ∣ b - a := by
  have ha : d * (a / d) + a % d = a := Nat.div_add_mod a d
  have hb : d * (b / d) + b % d = b := Nat.div_add_mod b d
  have hq : a / d ≤ b / d := Nat.div_le_div_right hle
  refine ⟨b / d - a / d, ?_⟩
  have hmul : d * (b / d - a / d) + d * (a / d) = d * (b / d) := by
    rw [← mul_add, Nat.sub_add_cancel hq]
  omega

/-- Affine shift `j ↦ (q + j * t) % d` is a bijection on `Fin d` whenever `Coprime t d`,
    so `∑ j : Fin d, (q + j * t) % d = ∑ j : Fin d, j.val`! -/
private lemma sum_affine_mod_eq_sum_fin (d q t : ℕ) (hd : 0 < d) (htd : Nat.Coprime t d) :
    ∑ j : Fin d, (q + j.val * t) % d = ∑ j : Fin d, j.val := by
  let f : Fin d → Fin d := fun j => ⟨(q + j.val * t) % d, Nat.mod_lt _ hd⟩
  have hinj : Function.Injective f := by
    intro j1 j2 hfeq
    have hmod : (q + j1.val * t) % d = (q + j2.val * t) % d := congrArg Fin.val hfeq
    have hstep : ∀ x y : Fin d, x.val ≤ y.val →
        (q + x.val * t) % d = (q + y.val * t) % d → x = y := by
      intro x y hxy hxy_mod
      have hle : q + x.val * t ≤ q + y.val * t := Nat.add_le_add_left (Nat.mul_le_mul_right t hxy) q
      have hdvd_sub : d ∣ (q + y.val * t) - (q + x.val * t) := dvd_sub_of_mod_eq hle hxy_mod
      have hsub_eq : (q + y.val * t) - (q + x.val * t) = (y.val - x.val) * t := by
        zify [hxy, hle]; ring
      rw [hsub_eq] at hdvd_sub
      have hdvd_yx : d ∣ y.val - x.val := htd.symm.dvd_of_dvd_mul_right hdvd_sub
      have hlt : y.val - x.val < d := by omega
      have hzero : y.val - x.val = 0 := by
        by_contra hnz
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hnz) hlt hdvd_yx
      exact Fin.ext (by omega)
    rcases le_total j1.val j2.val with h12 | h21
    · exact hstep j1 j2 h12 hmod
    · exact (hstep j2 j1 h21 hmod.symm).symm
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  exact Fintype.sum_bijective f hbij (fun x => (f x).val) (fun y => y.val) (fun _ => rfl)

private lemma two_mul_sum_fin_succ (n : ℕ) :
    2 * ∑ j : Fin (n + 1), j.val = (n + 1) * n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    ring

/-- Core unified sum for ANY `d ≥ 1`, `k ≥ 2`, `1 ≤ a < k`, `Coprime t (d * k)`:
      `2 * (∑ j : Fin d, (t * (a + j * k)) % (d*k) + (t * (d*k - d*a)) % (d*k)) = d * (d + 1) * k`! -/
private lemma core_double_infinite_sum (d k a t : ℕ)
    (hd : 1 ≤ d) (hk : 2 ≤ k) (ha0 : 1 ≤ a) (hak : a < k) (ht : Nat.Coprime t (d * k)) :
    2 * ((∑ j : Fin d, (t * (a + j.val * k)) % (d * k)) + (t * (d * k - d * a)) % (d * k)) =
      d * (d + 1) * k := by
  have hd_pos : 0 < d := by omega
  have hk_pos : 0 < k := by omega
  have htd : Nat.Coprime t d := ht.coprime_mul_right_right
  set q : ℕ := (t * a) / k
  set r : ℕ := (t * a) % k
  have hdm : k * q + r = t * a := Nat.div_add_mod (t * a) k
  have hr_lt : r < k := Nat.mod_lt _ hk_pos
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hrz : r = 0 := by omega
    have hdvd_k : k ∣ t * a := Nat.dvd_of_mod_eq_zero hrz
    have hdvd_dk : d * k ∣ t * (d * a) := by
      rcases hdvd_k with ⟨c, hc⟩
      exact ⟨c, by calc t * (d * a) = d * (t * a) := by ring
                    _ = d * (k * c) := by rw [hc]
                    _ = d * k * c := by ring⟩
    have hdvd_da : d * k ∣ d * a := ht.symm.dvd_of_dvd_mul_left hdvd_dk
    rcases hdvd_da with ⟨c, hc⟩
    have hc0 : a = k * c := Nat.eq_of_mul_eq_mul_left hd_pos (by rw [hc, mul_assoc])
    exact Nat.not_dvd_of_pos_of_lt ha0 hak ⟨c, hc0⟩
  have ht_pos : 0 < t := by
    by_contra ht0
    have htz : t = 0 := by omega
    rw [htz] at ht
    have : d * k = 1 := by simpa using ht
    nlinarith
  have hterm : ∀ j : Fin d, (t * (a + j.val * k)) % (d * k) = k * ((q + j.val * t) % d) + r := by
    intro j
    have heq : t * (a + j.val * k) = k * (q + j.val * t) + r := by
      calc t * (a + j.val * k) = t * a + j.val * t * k := by ring
        _ = (k * q + r) + j.val * t * k := by rw [← hdm]
        _ = k * (q + j.val * t) + r := by ring
    rw [heq]; exact mod_dk_of_decomp d k (q + j.val * t) r hd_pos hr_lt
  have hsum_terms : ∑ j : Fin d, (t * (a + j.val * k)) % (d * k) =
      k * (∑ j : Fin d, j.val) + d * r := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_affine_mod_eq_sum_fin d q t hd_pos htd,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hq_lt_t : q < t := by
    rw [show q = (t * a) / k from rfl, Nat.div_lt_iff_lt_mul hk_pos]
    exact Nat.mul_lt_mul_of_pos_left hak ht_pos
  have hlast : (t * (d * k - d * a)) % (d * k) = d * k - d * r := by
    have hda_le : d * a ≤ d * k := Nat.mul_le_mul_left d (le_of_lt hak)
    have hdr_le : d * r ≤ d * k := Nat.mul_le_mul_left d (le_of_lt hr_lt)
    have hdecomp : t * (d * k - d * a) = (d * k - d * r) + (d * k) * (t - 1 - q) := by
      zify [hda_le, hdr_le, show 1 ≤ t by omega, show q ≤ t - 1 by omega]
      have hdmz : (k : ℤ) * (q : ℤ) + (r : ℤ) = (t : ℤ) * (a : ℤ) := by exact_mod_cast hdm
      linear_combination (d : ℤ) * hdmz
    have hlt : d * k - d * r < d * k := by
      have hdr_pos : 0 < d * r := Nat.mul_pos hd_pos hr_pos
      omega
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hfin_sum : 2 * ∑ j : Fin d, j.val = d * (d - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    simpa using two_mul_sum_fin_succ m
  have hdr_le : d * r ≤ d * k := Nat.mul_le_mul_left d (le_of_lt hr_lt)
  rw [hsum_terms, hlast]
  have hcancel : k * (∑ j : Fin d, j.val) + d * r + (d * k - d * r) =
      k * (∑ j : Fin d, j.val) + d * k := by omega
  rw [hcancel]
  calc 2 * (k * (∑ j : Fin d, j.val) + d * k)
      = k * (2 * ∑ j : Fin d, j.val) + 2 * (d * k) := by ring
    _ = k * (d * (d - 1)) + 2 * (d * k) := by rw [hfin_sum]
    _ = d * (d - 1 + 2) * k := by ring
    _ = d * (d + 1) * k := by rw [show d - 1 + 2 = d + 1 by omega]

/-! ============================================================================
    SECTION 2 — MASTER DOUBLE-INFINITE THEOREMS (ALL ODD `d` & ALL EVEN `d`)
    ============================================================================ -/

/-- **Theorem 1 (Double-Infinite Odd-Factor Aoki–Shioda Theorem — ALL `r ≥ 1`, ALL `k ≥ 2`):**
    For `d = 2r + 1`, `m = (2r + 1) k`, `1 ≤ a < k`, and EVERY unit `t` coprime to `m`:
      `∑ j : Fin (2r + 1), (t * (a + j * k)) % m + (t * (m - (2r + 1) * a)) % m = (r + 1) * m`!
    Specializes to `INF_AOKI_3K_SURFACE_QUAD` at `r = 1`, Fermat 4-folds `X_{5k}⁴` at `r = 2`, etc.! -/
theorem universal_all_odd_d_all_k_aoki_shioda_character
    (r k a t : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) (ha0 : 1 ≤ a) (hak : a < k)
    (ht : Nat.Coprime t ((2 * r + 1) * k)) :
    (∑ j : Fin (2 * r + 1), (t * (a + j.val * k)) % ((2 * r + 1) * k)) +
      (t * ((2 * r + 1) * k - (2 * r + 1) * a)) % ((2 * r + 1) * k) =
      (r + 1) * ((2 * r + 1) * k) := by
  have h2 := core_double_infinite_sum (2 * r + 1) k a t (by omega) hk ha0 hak ht
  have hrhs : (2 * r + 1) * (2 * r + 1 + 1) * k = 2 * ((r + 1) * ((2 * r + 1) * k)) := by ring
  rw [hrhs] at h2
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2

/-- **Theorem 2 (Double-Infinite Even-Factor Shioda Theorem — ALL `r ≥ 1`, ALL `k ≥ 2`):**
    For `d = 2r`, `m = 2r k`, `1 ≤ a < k`, and EVERY unit `t` coprime to `m`:
      `∑ j : Fin (2r), (t * (a + j * k)) % m + (t * (m - 2r * a)) % m + (t * (r * k)) % m = (r + 1) * m`!
    Specializes to GLOVE's `INF_SHIODA_EVEN_SURFACE_QUAD` (`[a, a+k, 2k-2a, k] ∈ B_{2k}²`) at `r = 1`,
    Fermat 4-folds `X_{4k}⁴` at `r = 2`, etc.! -/
theorem universal_all_even_d_all_k_shioda_character
    (r k a t : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) (ha0 : 1 ≤ a) (hak : a < k)
    (ht : Nat.Coprime t ((2 * r) * k)) :
    (∑ j : Fin (2 * r), (t * (a + j.val * k)) % ((2 * r) * k)) +
      (t * ((2 * r) * k - (2 * r) * a)) % ((2 * r) * k) +
      (t * (r * k)) % ((2 * r) * k) =
      (r + 1) * ((2 * r) * k) := by
  have h2 := core_double_infinite_sum (2 * r) k a t (by omega) hk ha0 hak ht
  -- Since Coprime t (2*r*k), t is odd, so (t * (r * k)) % (2 * r * k) = r * k!
  have ht_odd : t % 2 = 1 := by
    have hcop2 : Nat.Coprime t 2 := by
      have h1 : Nat.Coprime t (2 * r) := ht.coprime_mul_right_right
      exact h1.coprime_mul_right_right
    have hne : t % 2 ≠ 0 := by
      intro h0
      have h2t : 2 ∣ t := Nat.dvd_of_mod_eq_zero h0
      have h2g : 2 ∣ Nat.gcd t 2 := Nat.dvd_gcd h2t (dvd_refl 2)
      rw [hcop2.gcd_eq_one] at h2g
      omega
    omega
  have hmid : (t * (r * k)) % ((2 * r) * k) = r * k := by
    have hdt : 2 * (t / 2) + 1 = t := by
      have h := Nat.div_add_mod t 2; rw [ht_odd] at h; exact h
    have hdecomp : t * (r * k) = r * k + ((2 * r) * k) * (t / 2) := by
      calc t * (r * k) = (2 * (t / 2) + 1) * (r * k) := by rw [hdt]
        _ = r * k + ((2 * r) * k) * (t / 2) := by ring
    have hlt : r * k < (2 * r) * k := by nlinarith
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmid]
  have hcomb : 2 * ((∑ j : Fin (2 * r), (t * (a + j.val * k)) % ((2 * r) * k)) +
      (t * ((2 * r) * k - (2 * r) * a)) % ((2 * r) * k) + r * k) =
      2 * ((r + 1) * ((2 * r) * k)) := by
    calc 2 * ((∑ j : Fin (2 * r), (t * (a + j.val * k)) % ((2 * r) * k)) +
            (t * ((2 * r) * k - (2 * r) * a)) % ((2 * r) * k) + r * k)
        = 2 * ((∑ j : Fin (2 * r), (t * (a + j.val * k)) % ((2 * r) * k)) +
            (t * ((2 * r) * k - (2 * r) * a)) % ((2 * r) * k)) + 2 * (r * k) := by ring
      _ = (2 * r) * (2 * r + 1) * k + 2 * (r * k) := by rw [h2]
      _ = 2 * ((r + 1) * ((2 * r) * k)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hcomb

/-- Explicit `r = 1` Corollary recovering GLOVE MCP's `INF_SHIODA_EVEN_SURFACE_QUAD`
    `[a, a + k, 2k - 2a, k] ∈ B_{2k}²` for ALL `k ≥ 2`, `1 ≤ a < k`! -/
theorem universal_all_2k_shioda_even_surface_quad_in_B
    (k a t : ℕ) (hk : 2 ≤ k) (ha0 : 1 ≤ a) (hak : a < k) (ht : Nat.Coprime t (2 * k)) :
    (t * a) % (2 * k) + (t * (a + k)) % (2 * k) + (t * (2 * k - 2 * a)) % (2 * k) +
      (t * k) % (2 * k) = 4 * k := by
  have h := universal_all_even_d_all_k_shioda_character 1 k a t (le_refl 1) hk ha0 hak (by simpa using ht)
  rw [Fin.sum_univ_two] at h; simp only [Fin.val_zero, Fin.val_one, zero_mul, add_zero, one_mul, mul_one] at h; omega

/-! ============================================================================
    SECTION 3 — TRIPLE-INFINITE `(r, k, ℓ)` BRIDGE-B3 SEMIGROUP TOWER CLOSURE
    ============================================================================ -/

/-- **Theorem 3 (Triple-Infinite `(r, k, ℓ)` Semigroup Tower Closure):**
    Concatenating `ℓ ≥ 1` copies of ANY character `α` of length `2r + 2` and unit-sum
    `(r + 1) * m` produces a character of length `ℓ * (2r + 2)` (`dim = ℓ * (2r + 2) - 2`)
    with exact unit-sum `ℓ * (r + 1) * m`! -/
theorem triple_infinite_shioda_semigroup_power_sum
    (m r ℓ : ℕ) (α : List ℕ) (hlen : α.length = 2 * r + 2)
    (hsum : ∀ t, Nat.Coprime t m → (α.map (fun x => (t * x) % m)).sum = (r + 1) * m) :
    (List.replicate ℓ α).flatten.length = ℓ * (2 * r + 2) ∧
    (∀ t, Nat.Coprime t m →
      (((List.replicate ℓ α).flatten).map (fun x => (t * x) % m)).sum = ℓ * (r + 1) * m) := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ih_len, ih_sum⟩
    refine ⟨?_, fun t ht => ?_⟩
    · simp [List.replicate_succ, hlen, ih_len]; ring
    · simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append]
      rw [hsum t ht, ih_sum t ht]
      ring

end DoubleInfiniteAllDAllKAokiShiodaCharacterTower

#print axioms DoubleInfiniteAllDAllKAokiShiodaCharacterTower.universal_all_odd_d_all_k_aoki_shioda_character
#print axioms DoubleInfiniteAllDAllKAokiShiodaCharacterTower.universal_all_even_d_all_k_shioda_character
#print axioms DoubleInfiniteAllDAllKAokiShiodaCharacterTower.universal_all_2k_shioda_even_surface_quad_in_B
#print axioms DoubleInfiniteAllDAllKAokiShiodaCharacterTower.triple_infinite_shioda_semigroup_power_sum
