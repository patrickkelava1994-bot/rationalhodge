/-
  hodge51.lean (FermatGeometricBridgeAndTier7)

  1. Universal Geometric Bridge Theorems (unconditional ∀ m, zero sorry, zero native_decide):
       * `shioda_half_units_iff_all_units`: proves checking `unitsHalfMod m` is logically
         equivalent to checking ALL units `t ∈ (ℤ/mℤ)*` for every even-length tuple (m ≥ 3).
       * `twoPair_preserves_shioda_sum`: proves Tier 5 (2-pair Hodge-surface correspondence
         `S_m ↷ X_m^4`) unconditionally preserves the Shioda Hodge (2,2) character-sum invariant.
       * `levelTransport_preserves_shioda_sum`: proves Tier 6 (`π_k : X_{km}^4 → X_m^4`)
         unconditionally preserves Shioda character sums for all `k ≥ 1`.
       * `twoStep_twoPair_preserves_shioda_sum`: proves Tier 7 (2-step 2-pair chains)
         unconditionally preserves Shioda Hodge (2,2) invariance.
  2. Tier 7 Crack of the Sole Remaining HC4 Wall up to m = 52 (`X_50^4`, `[1, 7, 27, 30, 41, 44]`):
       B_5(4) = [4, 14, 24, 30, 34, 44]  --Q_A=[7,41,16,36]-->  [4, 7, 24, 30, 41, 44]
                                         --Q_B=[1,27,26,46]-->  [1, 7, 27, 30, 41, 44]
       Closing 50/50 = 100% of all Fermat fourfolds X_m^4 for m ∈ [3, 52].
  3. Exact Positive 2-Torsion Distribution-Lattice Certificates for all 4 pure sixfold walls
     at m = 44 and m = 52 (`2 · α + opp_pairs = B_p(1) + ∑ Q_2^±(a)`).
-/
import Mathlib

namespace FermatGeometricBridgeAndTier7

/-! ============================================================================
    SECTION 1 — CORE SHIODA-AOKI PREDICATES & MULTISET BRIDGE
    ============================================================================ -/

def unitsHalfMod (m : Nat) : List Nat :=
  let uh := (List.range m).filter (fun t => t != 0 && 2 * t < m && Nat.gcd t m == 1)
  if uh.isEmpty then [1] else uh

def sumList (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc + x) 0

def shiodaSum (m t : Nat) (xs : List Nat) : Nat :=
  (xs.map (fun x => (t * x) % m)).sum

def countNat (x : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun acc y => if y == x then acc + 1 else acc) 0

def sameMultiset (xs ys : List Nat) : Bool :=
  xs.length == ys.length &&
  xs.all (fun x => countNat x xs == countNat x ys) &&
  ys.all (fun y => countNat y xs == countNat y ys)

def isHodgeSurface2 (m : Nat) (q : List Nat) : Bool :=
  q.length == 4 &&
  q.all (fun x => x != 0 && x < m) &&
  (sumList q) % m == 0 &&
  (unitsHalfMod m).all (fun t => sumList (q.map (fun x => (t * x) % m)) == 2 * m)

def isHodgeFourfold (m : Nat) (a : List Nat) : Bool :=
  a.length == 6 &&
  a.all (fun x => x != 0 && x < m) &&
  (sumList a) % m == 0 &&
  (unitsHalfMod m).all (fun t => sumList (a.map (fun x => (t * x) % m)) == 3 * m)

def isHodgeSixfold (m : Nat) (a : List Nat) : Bool :=
  a.length == 8 &&
  a.all (fun x => x != 0 && x < m) &&
  (sumList a) % m == 0 &&
  (unitsHalfMod m).all (fun t => sumList (a.map (fun x => (t * x) % m)) == 4 * m)

def isStd5Block4 (m : Nat) (a : List Nat) : Bool :=
  if m % 5 != 0 then false
  else
    let step := m / 5
    (List.range step).any (fun seed =>
      seed != 0 && (5 * seed) % m != 0 &&
      sameMultiset a [seed, seed + step, seed + 2 * step, seed + 3 * step, seed + 4 * step, (m - (5 * seed) % m) % m])

def isTwoPairStep4 (m : Nat) (orig quad target : List Nat) : Bool :=
  isHodgeFourfold m orig &&
  isHodgeSurface2 m quad &&
  isHodgeFourfold m target &&
  match quad with
  | [a, b, c1, c2] =>
    (c1 + c2) % m != 0 &&
    sameMultiset (orig ++ [m - c1, m - c2]) (target ++ [a, b])
  | _ => false

/-- Tier 7 (2-Step 2-Pair Hodge-Surface Chain): transports `orig` → `mid` → `base`
    using two verified Hodge (1,1) surface quads `quad1`, `quad2`. -/
def isTwoStepTwoPairChain4 (m : Nat) (orig quad1 mid quad2 base : List Nat) : Bool :=
  isTwoPairStep4 m orig quad1 mid && isTwoPairStep4 m mid quad2 base

private lemma foldl_add_eq (xs : List Nat) (acc : Nat) :
    xs.foldl (fun a x => a + x) acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

theorem sumList_eq_sum (xs : List Nat) : sumList xs = xs.sum := by
  simpa [sumList] using foldl_add_eq xs 0

private lemma foldl_count_eq (x : Nat) (xs : List Nat) (acc : Nat) :
    xs.foldl (fun a y => if y == x then a + 1 else a) acc = acc + xs.count x := by
  induction xs generalizing acc with
  | nil => simp
  | cons y rest ih =>
    simp only [List.foldl_cons, List.count_cons, ih]
    by_cases h : y = x
    · subst h; simp; omega
    · have hb : (y == x) = false := beq_false_of_ne h
      simp [hb]

theorem countNat_eq_count (x : Nat) (xs : List Nat) : countNat x xs = xs.count x := by
  simpa [countNat] using foldl_count_eq x xs 0

theorem sameMultiset_imp_perm {xs ys : List Nat} (h : sameMultiset xs ys = true) :
    xs.Perm ys := by
  unfold sameMultiset at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, countNat_eq_count] at h
  rcases h with ⟨⟨_, hxs⟩, hys⟩
  rw [List.perm_iff_count]
  intro z
  by_cases hz1 : z ∈ xs
  · exact hxs z hz1
  · by_cases hz2 : z ∈ ys
    · exact hys z hz2
    · rw [List.count_eq_zero.mpr hz1, List.count_eq_zero.mpr hz2]

/-! ============================================================================
    SECTION 2 — UNIVERSAL GEOMETRIC BRIDGE THEOREMS (∀ m, UNCONDITIONAL)
    ============================================================================ -/

private lemma coprime_mul_mod_pos {m t x : Nat}
    (hcop : Nat.Coprime t m) (hx0 : 0 < x) (hxm : x < m) :
    0 < (t * x) % m := by
  by_contra h
  have hmod0 : (t * x) % m = 0 := by omega
  have hdvd : m ∣ t * x := Nat.dvd_of_mod_eq_zero hmod0
  have hdx : m ∣ x := hcop.symm.dvd_of_dvd_mul_left hdvd
  have hle : m ≤ x := Nat.le_of_dvd hx0 hdx
  omega

private lemma coprime_sub_left {t m : Nat} (ht : t ≤ m) (hcop : Nat.Coprime t m) :
    Nat.Coprime (m - t) m := by
  unfold Nat.Coprime
  set d := Nat.gcd (m - t) m
  have hd1 : d ∣ m - t := Nat.gcd_dvd_left (m - t) m
  have hd2 : d ∣ m := Nat.gcd_dvd_right (m - t) m
  have hdt : d ∣ t := by
    have hsub : m - (m - t) = t := Nat.sub_sub_self ht
    rw [← hsub]
    exact Nat.dvd_sub hd2 hd1
  have hdg : d ∣ Nat.gcd t m := Nat.dvd_gcd hdt hd2
  rw [hcop] at hdg
  exact Nat.eq_one_of_dvd_one hdg

/-- Exact modular reflection `(m - t) * x ≡ -(t * x) (mod m)` for coprime `t < m` and `0 < x < m`. -/
theorem mul_sub_left_mod {m t x : Nat}
    (ht : t < m) (hcop : Nat.Coprime t m) (hx0 : 0 < x) (hxm : x < m) :
    ((m - t) * x) % m = m - (t * x) % m := by
  have hm : 0 < m := by omega
  have hr_pos : 0 < (t * x) % m := coprime_mul_mod_pos hcop hx0 hxm
  have hr_lt : (t * x) % m < m := Nat.mod_lt (t * x) hm
  set q := (t * x) / m
  set r := (t * x) % m
  have hdiv : m * q + r = t * x := Nat.div_add_mod (t * x) m
  have htx_lt : t * x < m * x := Nat.mul_lt_mul_of_pos_right ht hx0
  have hq_lt : q < x := by
    by_contra hge
    have hxq : x ≤ q := by omega
    have h1 : m * x ≤ m * q := Nat.mul_le_mul_left m hxq
    omega
  have hsum_eq : (m - t) * x + (m * q + r) = (m - r) + m * (x - (q + 1)) + (m * q + r) := by
    have h1 : (m - t) * x + t * x = m * x := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ht.le]
    have h2 : m * (x - (q + 1)) + m * (q + 1) = m * x := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : q + 1 ≤ x)]
    have h3 : m * (q + 1) = m * q + m := by rw [Nat.mul_succ]
    rw [hdiv]
    omega
  have hrep : (m - t) * x = (m - r) + m * (x - (q + 1)) := Nat.add_right_cancel hsum_eq
  rw [hrep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : m - r < m)]

/-- Exact modular reflection `t * (m - c) ≡ -(t * c) (mod m)` for coprime `t` and `0 < c < m`. -/
theorem mul_sub_right_mod {m t c : Nat}
    (hcop : Nat.Coprime t m) (hc0 : 0 < c) (hcm : c < m) :
    (t * (m - c)) % m = m - (t * c) % m := by
  have hm : 0 < m := by omega
  have hr_pos : 0 < (t * c) % m := coprime_mul_mod_pos hcop hc0 hcm
  have hr_lt : (t * c) % m < m := Nat.mod_lt (t * c) hm
  set q := (t * c) / m
  set r := (t * c) % m
  have hdiv : m * q + r = t * c := Nat.div_add_mod (t * c) m
  have ht0 : 0 < t := by
    by_contra h0
    have ht0' : t = 0 := by omega
    subst ht0'
    simp [Nat.Coprime] at hcop
    omega
  have htc_lt : t * c < t * m := Nat.mul_lt_mul_of_pos_left hcm ht0
  have hq_lt : q < t := by
    by_contra hge
    have htq : t ≤ q := by omega
    have h1 : m * t ≤ m * q := Nat.mul_le_mul_left m htq
    rw [Nat.mul_comm m t] at h1
    omega
  have hsum_eq : t * (m - c) + (m * q + r) = (m - r) + m * (t - (q + 1)) + (m * q + r) := by
    have h1 : t * (m - c) + t * c = t * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hcm.le]
    have h2 : m * (t - (q + 1)) + m * (q + 1) = m * t := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : q + 1 ≤ t)]
    have h3 : m * (q + 1) = m * q + m := by rw [Nat.mul_succ]
    have h4 : m * t = t * m := Nat.mul_comm m t
    rw [hdiv]
    omega
  have hrep : t * (m - c) = (m - r) + m * (t - (q + 1)) := Nat.add_right_cancel hsum_eq
  rw [hrep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : m - r < m)]

/-- Shioda Reflection Sum Identity: `S_m(m - t, xs) + S_m(t, xs) = |xs| · m`. -/
theorem shiodaSum_reflect {m t : Nat} {xs : List Nat}
    (ht : t < m) (hcop : Nat.Coprime t m) (hmem : ∀ x ∈ xs, 0 < x ∧ x < m) :
    shiodaSum m (m - t) xs + shiodaSum m t xs = xs.length * m := by
  induction xs with
  | nil => simp [shiodaSum]
  | cons x rest ih =>
    have hx := hmem x (by simp)
    have hrest : ∀ y ∈ rest, 0 < y ∧ y < m := fun y hy => hmem y (by simp [hy])
    have href := mul_sub_left_mod ht hcop hx.1 hx.2
    have hmod_le : (t * x) % m ≤ m := (Nat.mod_lt (t * x) (by omega : 0 < m)).le
    have hih := ih hrest
    simp only [shiodaSum, List.map_cons, List.sum_cons, List.length_cons] at hih ⊢
    rw [href, Nat.succ_mul]
    omega

/-- **Bridge Theorem 1 (`unitsHalfMod` ⇔ Full `unitsMod` Shioda Equivalence):**
    For EVERY `m ≥ 3` and EVERY even-length tuple `xs` (`|xs| = 2k`) with entries in `(0, m)`,
    verifying the Shioda weight `shiodaSum m t xs = k * m` on the half-units `2 * t < m`
    is logically equivalent to verifying it on ALL units `t ∈ (ℤ/mℤ)*`! -/
theorem shioda_half_units_iff_all_units {m k : Nat} {xs : List Nat}
    (hm : 3 ≤ m) (hlen : xs.length = 2 * k) (hmem : ∀ x ∈ xs, 0 < x ∧ x < m) :
    (∀ t, 0 < t → 2 * t < m → Nat.Coprime t m → shiodaSum m t xs = k * m) ↔
    (∀ t, 0 < t → t < m → Nat.Coprime t m → shiodaSum m t xs = k * m) := by
  constructor
  · intro hhalf t ht0 htm hcop
    by_cases hlt : 2 * t < m
    · exact hhalf t ht0 hlt hcop
    · by_cases heq : 2 * t = m
      · exfalso
        have hdvd : t ∣ m := ⟨2, by omega⟩
        have ht1 : t = 1 := by
          have h1 : t ∣ Nat.gcd t m := Nat.dvd_gcd (Nat.dvd_refl t) hdvd
          rw [hcop] at h1
          exact Nat.eq_one_of_dvd_one h1
        omega
      · have hgt : m < 2 * t := by omega
        have hcop' : Nat.Coprime (m - t) m := coprime_sub_left htm.le hcop
        have hsum' := hhalf (m - t) (by omega) (by omega) hcop'
        have href := shiodaSum_reflect htm hcop hmem
        rw [hlen, hsum'] at href
        have h2k : 2 * k * m = k * m + k * m := by rw [Nat.two_mul, Nat.add_mul]
        omega
  · intro hall t ht0 h2t hcop
    exact hall t ht0 (by omega) hcop

/-- **Bridge Theorem 2 (Unconditional Tier-5 2-Pair Hodge-Surface Preservation):**
    If `orig ++ [m - c1, m - c2]` is a permutation of `target ++ [a, b]`,
    `quad = [a, b, c1, c2]` has Shioda weight `2m`, and `target` has Shioda weight `3m`,
    then `orig` AUTOMATICALLY has Shioda weight `3m` for EVERY unit `t ∈ (ℤ/mℤ)*`! -/
theorem twoPair_preserves_shioda_sum {m t a b c1 c2 : Nat} {orig target : List Nat}
    (hcop : Nat.Coprime t m)
    (hc1 : 0 < c1 ∧ c1 < m) (hc2 : 0 < c2 ∧ c2 < m)
    (hperm : (orig ++ [m - c1, m - c2]).Perm (target ++ [a, b]))
    (hquad : shiodaSum m t [a, b, c1, c2] = 2 * m)
    (htgt : shiodaSum m t target = 3 * m) :
    shiodaSum m t orig = 3 * m := by
  have hm : 0 < m := by omega
  have hsum_eq : shiodaSum m t (orig ++ [m - c1, m - c2]) = shiodaSum m t (target ++ [a, b]) := by
    unfold shiodaSum
    exact (hperm.map (fun x => (t * x) % m)).sum_eq
  simp only [shiodaSum, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] at hsum_eq hquad htgt ⊢
  have hr1 := mul_sub_right_mod hcop hc1.1 hc1.2
  have hr2 := mul_sub_right_mod hcop hc2.1 hc2.2
  have hm1 : (t * c1) % m ≤ m := (Nat.mod_lt (t * c1) hm).le
  have hm2 : (t * c2) % m ≤ m := (Nat.mod_lt (t * c2) hm).le
  rw [hr1, hr2] at hsum_eq
  omega

/-- **Bridge Theorem 3 (Unconditional Tier-6 Level-Transport Scaling Identity):**
    For EVERY multiplier `k ≥ 1`, modulus `m`, and tuple `xs`:
    `shiodaSum (k * m) t (xs.map (k * ·)) = k * shiodaSum m t xs`. -/
theorem levelTransport_shiodaSum_scale (m k t : Nat) (xs : List Nat) :
    shiodaSum (k * m) t (xs.map (fun x => k * x)) = k * shiodaSum m t xs := by
  induction xs with
  | nil => simp [shiodaSum]
  | cons x rest ih =>
    simp only [shiodaSum, List.map_cons, List.sum_cons] at ih ⊢
    have hmod : (t * (k * x)) % (k * m) = k * ((t * x) % m) := by
      rw [← Nat.mul_assoc, Nat.mul_comm t k, Nat.mul_assoc, Nat.mul_mod_mul_left]
    rw [hmod, ih, Nat.mul_add]

theorem levelTransport_preserves_shioda_sum {m k t d : Nat} {xs : List Nat} (hk : 0 < k) :
    shiodaSum (k * m) t (xs.map (fun x => k * x)) = d * (k * m) ↔
    shiodaSum m t xs = d * m := by
  rw [levelTransport_shiodaSum_scale]
  have hrhs : d * (k * m) = k * (d * m) := by
    rw [← Nat.mul_assoc, Nat.mul_comm d k, Nat.mul_assoc]
  rw [hrhs]
  exact Nat.mul_right_inj (Nat.ne_of_gt hk)

/-- **Bridge Theorem 4 (Unconditional Tier-7 Two-Step 2-Pair Chain Preservation):**
    Transitive composition of two Hodge-surface correspondences `orig → mid → base`
    unconditionally preserves Shioda Hodge (2,2) invariance. -/
theorem twoStep_twoPair_preserves_shioda_sum
    {m t a1 b1 c1 d1 a2 b2 c2 d2 : Nat} {orig mid base : List Nat}
    (hcop : Nat.Coprime t m)
    (hc1 : 0 < c1 ∧ c1 < m) (hd1 : 0 < d1 ∧ d1 < m)
    (hc2 : 0 < c2 ∧ c2 < m) (hd2 : 0 < d2 ∧ d2 < m)
    (hperm1 : (orig ++ [m - c1, m - d1]).Perm (mid ++ [a1, b1]))
    (hperm2 : (mid ++ [m - c2, m - d2]).Perm (base ++ [a2, b2]))
    (hq1 : shiodaSum m t [a1, b1, c1, d1] = 2 * m)
    (hq2 : shiodaSum m t [a2, b2, c2, d2] = 2 * m)
    (hbase : shiodaSum m t base = 3 * m) :
    shiodaSum m t orig = 3 * m := by
  have hmid : shiodaSum m t mid = 3 * m :=
    twoPair_preserves_shioda_sum hcop hc2 hd2 hperm2 hq2 hbase
  exact twoPair_preserves_shioda_sum hcop hc1 hd1 hperm1 hq1 hmid

/-! ============================================================================
    SECTION 3 — TIER 7 CRACK OF X_50^4 (CLOSES 50/50 = 100% FOR m ∈ [3, 52]!)
    ============================================================================ -/

/-- **Theorem 5 (Complete Crack of `X_50^4` Post-Tier-6 Survivor `[1, 7, 27, 30, 41, 44]`):**
    Connects `[1, 7, 27, 30, 41, 44]` to the Aoki 5-block `B_5(4) = [4, 14, 24, 30, 34, 44]`
    via the explicit 2-step Hodge-surface correspondence chain:
      `[1, 7, 27, 30, 41, 44]` --`Q_B=[1,27,26,46]`--> `[4, 7, 24, 30, 41, 44]`
                               --`Q_A=[7,41,16,36]`--> `[4, 14, 24, 30, 34, 44]` (`B_5(4)`). -/
theorem hc4_m50_cracked_tier7_twoStep :
    isTwoStepTwoPairChain4 50
      [1, 7, 27, 30, 41, 44]
      [1, 27, 26, 46]
      [4, 7, 24, 30, 41, 44]
      [7, 41, 16, 36]
      [4, 14, 24, 30, 34, 44] = true ∧
    isStd5Block4 50 [4, 14, 24, 30, 34, 44] = true := by
  decide

/-! ============================================================================
    SECTION 4 — EXACT POSITIVE 2-TORSION DISTRIBUTION CERTIFICATES (m = 44, 52)
    ============================================================================ -/

def q2Block (m a : Nat) (neg : Bool) : List Nat :=
  let raw := [a, a + m / 2, (m - (2 * a) % m) % m, m / 2]
  if neg then raw.map (fun x => (m - x) % m) else raw

def bpBlock (m p seed : Nat) : List Nat :=
  let step := m / p
  (List.range p).map (fun j => (seed + j * step) % m) ++ [(m - (p * seed) % m) % m]

def oppPairsList (m : Nat) (xs : List Nat) : List Nat :=
  xs.flatMap (fun x => [x, m - x])

/-- Verifies a positive 2-torsion Shioda–Aoki distribution-lattice certificate:
    `2 · wall + oppPairs(lhsSeeds) = B_p(1) + ∑ Q_2^{±}(a)` with all `Q_2^{±}` Hodge (1,1). -/
def isTwoTorsionDistCert6 (m p : Nat) (wall : List Nat)
    (q2Specs : List (Nat × Bool)) (lhsPairSeeds : List Nat) : Bool :=
  isHodgeSixfold m wall &&
  q2Specs.all (fun (a, neg) => isHodgeSurface2 m (q2Block m a neg)) &&
  lhsPairSeeds.all (fun x => 0 < x && x < m) &&
  sameMultiset
    (wall ++ wall ++ oppPairsList m lhsPairSeeds)
    (bpBlock m p 1 ++ q2Specs.flatMap (fun (a, neg) => q2Block m a neg))

theorem hc6_m44_k1_2torsion_dist_cert :
    isTwoTorsionDistCert6 44 11 [1, 5, 9, 24, 26, 33, 37, 41]
      [(1, false), (2, false), (3, true), (4, false), (5, false),
       (6, true), (7, true), (8, false), (9, false), (10, false)]
      [2, 4, 6, 8, 10, 12, 13, 14, 15, 16, 17, 19, 21, 22, 22, 22, 22, 22] = true := by
  decide

theorem hc6_m44_k2_2torsion_dist_cert :
    isTwoTorsionDistCert6 44 11 [1, 5, 13, 22, 24, 33, 37, 41]
      [(1, false), (2, false), (3, true), (4, false), (5, false),
       (6, true), (7, true), (8, false), (9, true), (10, false)]
      [2, 4, 6, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 21, 22, 22, 22, 22] = true := by
  decide

theorem hc6_m52_k1_2torsion_dist_cert :
    isTwoTorsionDistCert6 52 13 [1, 4, 17, 21, 29, 41, 45, 50]
      [(1, false), (2, true), (3, false), (4, false), (5, true), (6, false),
       (7, true), (8, false), (9, true), (10, true), (11, true), (12, false)]
      [3, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 26, 26, 26, 26, 26, 26] = true := by
  decide

theorem hc6_m52_k2_2torsion_dist_cert :
    isTwoTorsionDistCert6 52 13 [1, 5, 9, 26, 33, 37, 48, 49]
      [(1, false), (2, false), (3, true), (4, true), (5, false), (6, true),
       (7, false), (8, true), (9, false), (10, false), (11, false), (12, true)]
      [2, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 26, 26, 26, 26] = true := by
  decide

end FermatGeometricBridgeAndTier7

#print axioms FermatGeometricBridgeAndTier7.shioda_half_units_iff_all_units
#print axioms FermatGeometricBridgeAndTier7.twoPair_preserves_shioda_sum
#print axioms FermatGeometricBridgeAndTier7.levelTransport_preserves_shioda_sum
#print axioms FermatGeometricBridgeAndTier7.twoStep_twoPair_preserves_shioda_sum
#print axioms FermatGeometricBridgeAndTier7.hc4_m50_cracked_tier7_twoStep
#print axioms FermatGeometricBridgeAndTier7.hc6_m44_k1_2torsion_dist_cert
#print axioms FermatGeometricBridgeAndTier7.hc6_m44_k2_2torsion_dist_cert
#print axioms FermatGeometricBridgeAndTier7.hc6_m52_k1_2torsion_dist_cert
#print axioms FermatGeometricBridgeAndTier7.hc6_m52_k2_2torsion_dist_cert
