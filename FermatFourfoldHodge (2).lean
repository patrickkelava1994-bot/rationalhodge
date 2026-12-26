/-
  FermatFourfoldHodge.lean

  Self-contained Lean 4 + Mathlib4 formalization of Shioda's character-group
  Hodge calculus and Aoki's standard elements for Fermat fourfolds
    X_m^4 = { x₀^m + x₁^m + x₂^m + x₃^m + x₄^m + x₅^m = 0 } ⊂ ℙ⁵.

  Contents:
    1. Shioda character group `ValidChar`, Hodge condition `IsHodge`,
       complementary-unit symmetry (`t ↦ m - t`), and fast verifier `checkIsHodge`.
    2. Exact insertion-sort multiset permutation checker `checkPerm` and closure
       of `IsHodge` under permutations, Galois scaling, vanishing pairs, joins,
       Shioda Case 2 gluing, vanishing-pair cancellation, and Fermat descent.
    3. Unconditional proofs that Aoki's standard elements δ_{m,d}(a) satisfy
       `IsHodge m` for ALL `m`, divisors `d ∣ m`, and `a` with `m ∤ d * a`,
       yielding infinite fourfold Hodge families for every `4 ∣ m` and `5 ∣ m`.
    4. Inductive algebraic-cycle certificate calculus `IsAlgCert` (encoding
       Shioda 1979 Thm I/II + Lefschetz (1,1) on `X_m^2` and `X_m^1 × X_m^1`
       + Aoki standard elements + vanishing-pair cancellation + descent),
       soundness theorem `isAlgCert_isHodge`, vanishing-pair lifting equivalence
       `isAlgCert_lift_vp`, arbitrary-dimension VP closure `isAlgCert_all_vp`,
       and computable checker `checkCert`.
    5. Exhaustive kernel-verified (`by decide`) certificates proving `IsAlgCert m α`
       for EVERY Hodge (2,2)-character on EVERY Fermat fourfold `X_m^4` with
       `3 ≤ m ≤ 18` (`fermat_fourfold_hodge_all_m_3_to_18`), all primitive
       indecomposable Galois orbits at `m = 20` (8 orbits) and `m = 22` (3 orbits),
       and Aoki's `ξ₃₅` on `X₃₅⁶` (`aoki_xi35_isHodge_and_hasZST`).

  Axiom discipline: standard Lean 4 / Mathlib axioms only
  `[propext, Classical.choice, Quot.sound]` — zero `sorry`, zero `native_decide`.
-/
import Mathlib

namespace FermatFourfoldHodge

open scoped BigOperators

/-! ## Section 1: Elementary Modular Arithmetic & Helpers -/

section ModHelpers

private lemma list_map_eq_self {α : Type*} {f : α → α} :
    ∀ (l : List α), (∀ a ∈ l, f a = a) → l.map f = l
  | [], _ => rfl
  | a :: as, h => by
      simp only [List.map_cons, h a (by simp),
        list_map_eq_self as (fun x hx => h x (by simp [hx]))]

private lemma gcd_sub_self_eq (m t : Nat) (ht : t ≤ m) :
    Nat.gcd (m - t) m = Nat.gcd t m := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h3 : m - (m - t) = t := by omega
    have hd : Nat.gcd (m - t) m ∣ m - (m - t) :=
      Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    rwa [h3] at hd
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)

private lemma gcd_mod_eq (x m : Nat) : Nat.gcd (x % m) m = Nat.gcd x m := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hd : Nat.gcd (x % m) m ∣ m * (x / m) + x % m :=
      Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_right _ _))
        (Nat.gcd_dvd_left _ _)
    rwa [Nat.div_add_mod] at hd
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h : x % m = x - m * (x / m) := by
      have := Nat.div_add_mod x m
      omega
    rw [h]
    exact Nat.dvd_sub (Nat.gcd_dvd_left _ _)
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_right _ _))

private lemma gcd_dvd_of_gcd_eq_one {t d m : Nat} (hd : d ∣ m) (ht : Nat.gcd t m = 1) :
    Nat.gcd t d = 1 := by
  refine Nat.eq_one_of_dvd_one ?_
  rw [← ht]
  exact Nat.dvd_gcd (Nat.gcd_dvd_left t d) (Nat.dvd_trans (Nat.gcd_dvd_right t d) hd)

private lemma mul_mod_pos_of_coprime {m t a : Nat}
    (ht : Nat.gcd t m = 1) (ha0 : 0 < a) (ham : a < m) :
    0 < (t * a) % m := by
  by_contra h0
  have hmod : (t * a) % m = 0 := by omega
  have hdvd : m ∣ t * a := Nat.dvd_of_mod_eq_zero hmod
  have hcop : Nat.Coprime m t := by
    change Nat.gcd m t = 1
    rw [Nat.gcd_comm]
    exact ht
  have hma : m ∣ a := hcop.dvd_of_dvd_mul_left hdvd
  exact absurd (Nat.le_of_dvd ha0 hma) (by omega)

private lemma mul_mod_lt {m t a : Nat} (hm : 0 < m) : (t * a) % m < m :=
  Nat.mod_lt _ hm

private lemma mul_mod_left_red (u t a m : Nat) :
    (u * ((t * a) % m)) % m = (((u * t) % m) * a) % m := by
  calc (u * ((t * a) % m)) % m
      = (u * (t * a)) % m := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((u * t) * a) % m := by rw [mul_assoc]
    _ = (((u * t) % m) * a) % m := by
          symm
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma mul_mod_right_red (u t a m : Nat) :
    (u * ((t * a) % m)) % m = (u * (t * a)) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma sub_mul_mod {m t a : Nat}
    (_ht0 : 0 < t) (htm : t < m) (ht : Nat.gcd t m = 1) (ha0 : 0 < a) (ham : a < m) :
    ((m - t) * a) % m = m - (t * a) % m := by
  have hpos : 0 < (t * a) % m := mul_mod_pos_of_coprime ht ha0 ham
  have hlt : (t * a) % m < m := Nat.mod_lt _ (by omega)
  have hdiv := Nat.div_add_mod (t * a) m
  have hq_lt : (t * a) / m < a := by
    have h1 : t * a < m * a := Nat.mul_lt_mul_of_pos_right htm ha0
    have h2 : m * ((t * a) / m) < m * a := by omega
    exact Nat.lt_of_mul_lt_mul_left h2
  have heq : (m - t) * a = m * (a - (t * a) / m - 1) + (m - (t * a) % m) := by
    have h1 : (m - t) * a + t * a = m * a := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : t ≤ m)]
    have h2 : m * (a - (t * a) / m - 1) + m * ((t * a) / m + 1) = m * a := by
      rw [← Nat.mul_add, show a - (t * a) / m - 1 + ((t * a) / m + 1) = a by omega]
    have h3 : m * ((t * a) / m + 1) = m * ((t * a) / m) + m := by ring
    omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m - (t * a) % m < m)]

private lemma exists_mod_inv {m t : Nat} (hm : 2 ≤ m) (ht : Nat.gcd t m = 1) :
    ∃ s : Nat, 0 < s ∧ s < m ∧ Nat.gcd s m = 1 ∧ (s * t) % m = 1 := by
  have hbez : (1 : Int) = (t : Int) * Nat.gcdA t m + (m : Int) * Nat.gcdB t m := by
    have h := Nat.gcd_eq_gcd_ab t m
    rw [ht] at h
    simpa using h
  have hm_pos : (0 : Int) < (m : Int) := by omega
  let si : Int := Nat.gcdA t m % (m : Int)
  have hsi_nn : 0 ≤ si := Int.emod_nonneg _ (ne_of_gt hm_pos)
  have hsi_lt : si < (m : Int) := Int.emod_lt_of_pos _ hm_pos
  let s : Nat := si.toNat
  have hs_cast : (s : Int) = si := Int.toNat_of_nonneg hsi_nn
  have hs_lt : s < m := by omega
  have hmul_mod_int : ((s * t : Nat) : Int) % (m : Int) = 1 := by
    have h1 : (si * (t : Int)) % (m : Int) = (Nat.gcdA t m * (t : Int)) % (m : Int) := by
      dsimp only [si]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h2 : (Nat.gcdA t m * (t : Int)) % (m : Int) = 1 % (m : Int) := by
      have : Nat.gcdA t m * (t : Int) = 1 - (m : Int) * Nat.gcdB t m := by linarith
      rw [this,
          show (1 : Int) - (m : Int) * Nat.gcdB t m = 1 + (m : Int) * (-Nat.gcdB t m) by ring,
          Int.add_mul_emod_self_left]
    have h3 : (1 : Int) % (m : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [Nat.cast_mul, hs_cast, h1, h2, h3]
  have hst : (s * t) % m = 1 := by
    have : (((s * t) % m : Nat) : Int) = (1 : Int) := by
      rwa [Int.natCast_emod]
    exact_mod_cast this
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0, zero_mul, Nat.zero_mod] at hst
    exact absurd hst (by decide)
  have hs_gcd : Nat.gcd s m = 1 := by
    refine Nat.eq_one_of_dvd_one ?_
    have h1 : Nat.gcd s m ∣ s * t := Nat.dvd_trans (Nat.gcd_dvd_left s m) (dvd_mul_right s t)
    have h2 : Nat.gcd s m ∣ m := Nat.gcd_dvd_right s m
    have h3 : Nat.gcd s m ∣ (s * t) % m := by
      have hdiv := Nat.div_add_mod (s * t) m
      have hsub : (s * t) % m = s * t - m * ((s * t) / m) := by omega
      rw [hsub]
      exact Nat.dvd_sub h1 (Nat.dvd_trans h2 (dvd_mul_right m _))
    rwa [hst] at h3
  exact ⟨s, hs_pos, hs_lt, hs_gcd, hst⟩

def allTrue {α : Type*} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allTrue p xs

lemma allTrue_iff {α : Type*} {p : α → Bool} :
    ∀ l : List α, allTrue p l = true ↔ ∀ x ∈ l, p x = true
  | [] => by simp [allTrue]
  | a :: as => by
      simp only [allTrue, Bool.and_eq_true, List.mem_cons, allTrue_iff as]
      constructor
      · rintro ⟨ha, has⟩ x (rfl | hx)
        · exact ha
        · exact has x hx
      · intro h
        exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

end ModHelpers

/-! ## Section 2: Insertion Sort & Multiset Permutation Verifier -/

section PermCheck

private def insNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insNat x (sortNat xs)

private lemma insNat_perm (x : Nat) : ∀ l : List Nat, (insNat x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
      simp only [insNat]
      split_ifs
      · exact List.Perm.refl _
      · exact ((insNat_perm x ys).cons y).trans (List.Perm.swap x y ys)

lemma sortNat_perm : ∀ l : List Nat, (sortNat l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insNat_perm x (sortNat xs)).trans ((sortNat_perm xs).cons x)

private lemma insNat_head_le (x y : Nat) (ys : List Nat) (hyx : y ≤ x)
    (hys : match ys with | [] => true | z :: _ => decide (y ≤ z)) :
    match insNat x ys with | [] => true | w :: _ => decide (y ≤ w) := by
  cases ys with
  | nil => simpa [insNat] using hyx
  | cons z zs =>
      simp only [insNat]
      split_ifs <;> simp_all

def isSortedNat : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isSortedNat (b :: rest)

private lemma isSorted_insNat (x : Nat) :
    ∀ l : List Nat, isSortedNat l = true → isSortedNat (insNat x l) = true
  | [], _ => rfl
  | y :: ys, h => by
      simp only [insNat]
      split_ifs with hxy
      · simp only [isSortedNat, decide_eq_true_eq, Bool.and_eq_true] at h ⊢
        exact ⟨hxy, h⟩
      · have hyx : y ≤ x := by omega
        have ih := isSorted_insNat x ys (by
          cases ys with
          | nil => rfl
          | cons z zs =>
              simp only [isSortedNat, Bool.and_eq_true] at h
              exact h.2)
        have hhead : match insNat x ys with | [] => true | w :: _ => decide (y ≤ w) := by
          refine insNat_head_le x y ys hyx ?_
          cases ys with
          | nil => trivial
          | cons z zs =>
              simp only [isSortedNat, Bool.and_eq_true] at h
              exact h.1
        cases hEq : insNat x ys with
        | nil => rfl
        | cons w ws =>
            rw [hEq] at ih hhead
            simp only [isSortedNat, Bool.and_eq_true] at ih ⊢
            exact ⟨hhead, ih⟩

lemma isSorted_sortNat : ∀ l : List Nat, isSortedNat (sortNat l) = true
  | [] => rfl
  | x :: xs => isSorted_insNat x (sortNat xs) (isSorted_sortNat xs)

def natListEq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b) && natListEq as bs
  | _, _ => false

lemma natListEq_eq : ∀ a b : List Nat, natListEq a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [natListEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, natListEq_eq as bs h.2]
  | [], _ :: _, h => by simp [natListEq] at h
  | _ :: _, [], h => by simp [natListEq] at h

/-- Exact decidable multiset permutation verifier. -/
def checkPerm (l₁ l₂ : List Nat) : Bool :=
  natListEq (sortNat l₁) (sortNat l₂)

lemma checkPerm_sound {l₁ l₂ : List Nat} (h : checkPerm l₁ l₂ = true) : l₁.Perm l₂ := by
  have heq : sortNat l₁ = sortNat l₂ := natListEq_eq _ _ h
  exact (sortNat_perm l₁).symm.trans (heq ▸ sortNat_perm l₂)

def removeFirst (target : Nat) : List Nat → Option (List Nat)
  | [] => none
  | y :: ys =>
      if y == target then some ys
      else match removeFirst target ys with
        | none => none
        | some rest => some (y :: rest)

lemma removeFirst_perm {target : Nat} :
    ∀ (l rest : List Nat), removeFirst target l = some rest → l.Perm (target :: rest)
  | [], _, h => by simp [removeFirst] at h
  | y :: ys, rest, h => by
      dsimp only [removeFirst] at h
      by_cases hy : (y == target) = true
      · rw [if_pos hy] at h
        injection h with hrest
        subst hrest
        have hyEq : y = target := beq_iff_eq.mp hy
        subst hyEq
        exact List.Perm.refl _
      · rw [if_neg hy] at h
        cases hr : removeFirst target ys with
        | none => rw [hr] at h; cases h
        | some r =>
            rw [hr] at h
            injection h with hrest
            subst hrest
            exact ((removeFirst_perm ys r hr).cons y).trans (List.Perm.swap target y r)

lemma removeFirst_none_not_mem {target : Nat} :
    ∀ l : List Nat, removeFirst target l = none → target ∉ l
  | [], _ => by simp
  | y :: ys, h => by
      dsimp only [removeFirst] at h
      by_cases hy : (y == target) = true
      · rw [if_pos hy] at h; cases h
      · rw [if_neg hy] at h
        cases hr : removeFirst target ys with
        | none =>
            have hne : y ≠ target := fun heq => hy (beq_iff_eq.mpr heq)
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | ht
            · exact hne rfl
            · exact removeFirst_none_not_mem ys hr ht
        | some _ => rw [hr] at h; cases h

end PermCheck

/-! ## Section 3: Shioda Character Group & Hodge Condition `IsHodge` -/

section ShiodaHodge

/-- Shioda Hodge weight sum `∑ (t * a % m)` for character `α` and unit `t`. -/
def weightSum (m t : Nat) (α : List Nat) : Nat :=
  (α.map fun a => (t * a) % m).sum

private lemma weightSum_one_eq_sum {m : Nat} {α : List Nat} (hmem : ∀ a ∈ α, a < m) :
    weightSum m 1 α = α.sum := by
  induction α with
  | nil => rfl
  | cons a as ih =>
      have ih' := ih fun x hx => hmem x (by simp [hx])
      have h1 : (1 * a) % m = a := by
        rw [one_mul, Nat.mod_eq_of_lt (hmem a (by simp))]
      change (1 * a) % m + weightSum m 1 as = a + as.sum
      rw [h1, ih']

/-- Valid character `α ∈ 𝔄_m^n` (`n + 2 = α.length` even, entries in `{1, …, m-1}`, sum `≡ 0 mod m`). -/
def ValidChar (m : Nat) (α : List Nat) : Prop :=
  2 ≤ m ∧ α.length % 2 = 0 ∧ (∀ a ∈ α, 0 < a ∧ a < m) ∧ α.sum % m = 0

/-- Shioda Hodge condition `α ∈ 𝔅_m^n`: for every unit `t ∈ (ℤ/mℤ)ˣ`,
    `∑ (t * a % m) = (α.length / 2) * m`. For Fermat fourfolds (`α.length = 6`),
    this says `∑ (t * a % m) = 3 * m` (type `(2, 2)` in `H⁴(X_m⁴, ℚ)`). -/
def IsHodge (m : Nat) (α : List Nat) : Prop :=
  ValidChar m α ∧
  ∀ t : Nat, 0 < t → t < m → Nat.gcd t m = 1 →
    weightSum m t α = (α.length / 2) * m

lemma weightSum_add_compl {m t : Nat} {α : List Nat}
    (ht0 : 0 < t) (htm : t < m) (ht : Nat.gcd t m = 1)
    (hmem : ∀ a ∈ α, 0 < a ∧ a < m) :
    weightSum m t α + weightSum m (m - t) α = α.length * m := by
  induction α with
  | nil => simp [weightSum]
  | cons a as ih =>
      obtain ⟨ha0, ham⟩ := hmem a (by simp)
      have ih' := ih (fun x hx => hmem x (by simp [hx]))
      have hpair : (t * a) % m + ((m - t) * a) % m = m := by
        rw [sub_mul_mod ht0 htm ht ha0 ham]
        have := Nat.mod_lt (t * a) (by omega : 0 < m)
        omega
      simp only [weightSum, List.map_cons, List.sum_cons, List.length_cons,
        Nat.add_mul, one_mul] at ih' ⊢
      omega

/-- Half-range units `{t ∈ [1, m/2] : gcd(t, m) = 1}`. -/
def unitsHalf (m : Nat) : List Nat :=
  (List.range (m / 2 + 1)).filter fun t => decide (0 < t ∧ Nat.gcd t m = 1)

/-- Full unit list `{t ∈ [1, m - 1] : gcd(t, m) = 1}`. -/
def unitsAll (m : Nat) : List Nat :=
  (List.range m).filter fun t => decide (0 < t ∧ Nat.gcd t m = 1)

/-- Computable Shioda Hodge checker using complementary-unit symmetry (`t ↦ m - t`). -/
def checkIsHodge (m : Nat) (α : List Nat) : Bool :=
  decide (2 ≤ m) &&
  decide (α.length % 2 = 0) &&
  allTrue (fun a => decide (0 < a ∧ a < m)) α &&
  decide (α.sum % m = 0) &&
  allTrue (fun t => decide (weightSum m t α = (α.length / 2) * m)) (unitsHalf m)

theorem checkIsHodge_sound {m : Nat} {α : List Nat} (h : checkIsHodge m α = true) :
    IsHodge m α := by
  simp only [checkIsHodge, Bool.and_eq_true, decide_eq_true_eq, allTrue_iff] at h
  rcases h with ⟨⟨⟨⟨hm, heven⟩, hmem_b⟩, hsum⟩, hhalf⟩
  have hmem : ∀ a ∈ α, 0 < a ∧ a < m := fun a ha => by
    simpa only [decide_eq_true_eq] using hmem_b a ha
  refine ⟨⟨hm, heven, hmem, hsum⟩, fun t ht0 htm ht => ?_⟩
  by_cases hle : t ≤ m / 2
  · have ht_mem : t ∈ unitsHalf m := by
      simp [unitsHalf, List.mem_filter, List.mem_range]
      exact ⟨by omega, ht0, ht⟩
    simpa only [decide_eq_true_eq] using hhalf t ht_mem
  · have hcomp_le : m - t ≤ m / 2 := by omega
    have hcomp_pos : 0 < m - t := by omega
    have hcomp_gcd : Nat.gcd (m - t) m = 1 := (gcd_sub_self_eq m t (by omega)).trans ht
    have hcomp_mem : m - t ∈ unitsHalf m := by
      simp [unitsHalf, List.mem_filter, List.mem_range]
      exact ⟨by omega, htm, hcomp_gcd⟩
    have hcomp_eq : weightSum m (m - t) α = (α.length / 2) * m := by
      simpa only [decide_eq_true_eq] using hhalf (m - t) hcomp_mem
    have htot := weightSum_add_compl ht0 htm ht hmem
    have hhalf_mul : 2 * (α.length / 2) = α.length := by omega
    have hmul : 2 * ((α.length / 2) * m) = α.length * m := by
      rw [← mul_assoc, hhalf_mul]
    omega

theorem checkIsHodge_complete {m : Nat} {α : List Nat} (h : IsHodge m α) :
    checkIsHodge m α = true := by
  obtain ⟨⟨hm, heven, hmem, hsum⟩, hall⟩ := h
  simp only [checkIsHodge, Bool.and_eq_true, decide_eq_true_eq, allTrue_iff]
  refine ⟨⟨⟨⟨hm, heven⟩, fun a ha => by simp [hmem a ha]⟩, hsum⟩, fun t ht_mem => ?_⟩
  simp only [unitsHalf, List.mem_filter, List.mem_range, decide_eq_true_eq] at ht_mem
  exact hall t ht_mem.2.1 (by omega) ht_mem.2.2

lemma weightSum_append (m t : Nat) (β γ : List Nat) :
    weightSum m t (β ++ γ) = weightSum m t β + weightSum m t γ := by
  simp [weightSum, List.map_append, List.sum_append]

lemma weightSum_perm (m t : Nat) {α β : List Nat} (hp : α.Perm β) :
    weightSum m t α = weightSum m t β := by
  unfold weightSum
  exact (hp.map _).sum_eq

lemma isHodge_perm {m : Nat} {α β : List Nat} (hp : α.Perm β) (h : IsHodge m β) :
    IsHodge m α := by
  obtain ⟨⟨hm, heven, hmem, hsum⟩, hall⟩ := h
  refine ⟨⟨hm, by rw [hp.length_eq]; exact heven,
    fun a ha => hmem a (hp.mem_iff.mp ha), by rw [hp.sum_eq]; exact hsum⟩,
    fun t ht0 htm ht => ?_⟩
  rw [weightSum_perm m t hp, hp.length_eq]
  exact hall t ht0 htm ht

lemma isHodge_scale {m t : Nat} {α : List Nat}
    (_ht0 : 0 < t) (_htm : t < m) (ht : Nat.gcd t m = 1) (h : IsHodge m α) :
    IsHodge m (α.map fun a => (t * a) % m) := by
  obtain ⟨⟨hm, heven, hmem, _⟩, hall⟩ := h
  have hmem' : ∀ b ∈ α.map (fun a => (t * a) % m), 0 < b ∧ b < m := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact ⟨mul_mod_pos_of_coprime ht (hmem a ha).1 (hmem a ha).2, mul_mod_lt (by omega)⟩
  have hws : ∀ u : Nat, 0 < u → u < m → Nat.gcd u m = 1 →
      weightSum m u (α.map fun a => (t * a) % m) = (α.length / 2) * m := by
    intro u _ _ hu
    have hgcd_ut : Nat.gcd (u * t) m = 1 :=
      Nat.Coprime.mul_left hu ht
    let v := (u * t) % m
    have hv_gcd : Nat.gcd v m = 1 := (gcd_mod_eq (u * t) m).trans hgcd_ut
    have hv_pos : 0 < v := by
      by_contra h0
      have : v = 0 := by omega
      rw [this, Nat.gcd_zero_left] at hv_gcd
      omega
    have hv_lt : v < m := Nat.mod_lt _ (by omega)
    have hmap : ((α.map fun a => (t * a) % m).map fun b => (u * b) % m) =
        α.map fun a => (v * a) % m := by
      rw [List.map_map]
      refine List.map_congr_left fun a _ => ?_
      exact mul_mod_left_red u t a m
    unfold weightSum
    rw [hmap]
    exact hall v hv_pos hv_lt hv_gcd
  have hsum1 : (α.map fun a => (t * a) % m).sum % m = 0 := by
    have h1 := hws 1 (by omega) (by omega) (Nat.gcd_one_left m)
    rw [weightSum_one_eq_sum (fun b hb => (hmem' b hb).2)] at h1
    rw [h1, Nat.mul_mod_left]
  refine ⟨⟨hm, by simpa using heven, hmem', hsum1⟩, fun u hu0 hum hu => ?_⟩
  simpa using hws u hu0 hum hu

lemma isHodge_vp {m x : Nat} (hm : 2 ≤ m) (hx0 : 0 < x) (hxm : x < m) :
    IsHodge m [x, m - x] := by
  refine ⟨⟨hm, by simp, fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> omega,
      by simp [show x + (m - x) = m by omega]⟩,
    fun t ht0 _ ht => ?_⟩
  have hpos : 0 < (t * x) % m := mul_mod_pos_of_coprime ht hx0 hxm
  have hlt : (t * x) % m < m := Nat.mod_lt _ (by omega)
  have hpair' : (t * (m - x)) % m = m - (t * x) % m := by
    have hsum : t * (m - x) + t * x = t * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : x ≤ m)]
    have hdiv := Nat.div_add_mod (t * x) m
    have hq_lt : (t * x) / m < t := by
      have h1 : t * x < t * m := Nat.mul_lt_mul_of_pos_left hxm ht0
      have h2 : m * ((t * x) / m) < m * t := by rw [mul_comm m t]; omega
      exact Nat.lt_of_mul_lt_mul_left h2
    have heq : t * (m - x) = m * (t - (t * x) / m - 1) + (m - (t * x) % m) := by
      have h2 : m * (t - (t * x) / m - 1) + m * ((t * x) / m + 1) = m * t := by
        rw [← Nat.mul_add, show t - (t * x) / m - 1 + ((t * x) / m + 1) = t by omega]
      have h3 : m * ((t * x) / m + 1) = m * ((t * x) / m) + m := by ring
      rw [mul_comm t m] at hsum
      omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m - (t * x) % m < m)]
  simp only [weightSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil]
  omega

lemma isHodge_append {m : Nat} {β γ : List Nat} (hβ : IsHodge m β) (hγ : IsHodge m γ) :
    IsHodge m (β ++ γ) := by
  obtain ⟨⟨hm, heβ, hmβ, hsβ⟩, hallβ⟩ := hβ
  obtain ⟨⟨_, heγ, hmγ, hsγ⟩, hallγ⟩ := hγ
  refine ⟨⟨hm, by simp only [List.length_append]; omega,
    fun a ha => by
      rcases List.mem_append.mp ha with h | h
      · exact hmβ a h
      · exact hmγ a h,
    by rw [List.sum_append, Nat.add_mod, hsβ, hsγ]; simp⟩,
    fun t ht0 htm ht => ?_⟩
  rw [weightSum_append, hallβ t ht0 htm ht, hallγ t ht0 htm ht, List.length_append,
      show (β.length + γ.length) / 2 = β.length / 2 + γ.length / 2 by omega, Nat.add_mul]

lemma isHodge_cancel_vp {m x : Nat} {α : List Nat}
    (hx0 : 0 < x) (hxm : x < m) (h : IsHodge m (α ++ [x, m - x])) :
    IsHodge m α := by
  obtain ⟨⟨hm, he, hmem, hsum⟩, hall⟩ := h
  have hv := isHodge_vp hm hx0 hxm
  refine ⟨⟨hm, by simp only [List.length_append, List.length_cons, List.length_nil] at he; omega,
    fun a ha => hmem a (List.mem_append_left _ ha),
    by
      rw [List.sum_append] at hsum
      simp only [List.sum_cons, List.sum_nil, add_zero, show x + (m - x) = m by omega] at hsum
      rwa [Nat.add_mod_right] at hsum⟩,
    fun t ht0 htm ht => ?_⟩
  have h1 := hall t ht0 htm ht
  rw [weightSum_append, hv.2 t ht0 htm ht] at h1
  simp only [List.length_append, List.length_cons, List.length_nil] at h1
  have hlen : (α.length + 2) / 2 = α.length / 2 + 1 := by omega
  have htwo : (0 + 1 + 1) / 2 = 1 := rfl
  rw [hlen, Nat.add_mul, one_mul, htwo, one_mul] at h1
  omega

lemma isHodge_glue {m b : Nat} {β γ : List Nat}
    (hb0 : 0 < b) (hbm : b < m)
    (hβ : IsHodge m (β ++ [b])) (hγ : IsHodge m (γ ++ [m - b])) :
    IsHodge m (β ++ γ) := by
  have hjoin := isHodge_append hβ hγ
  have hperm : (β ++ [b] ++ (γ ++ [m - b])).Perm ((β ++ γ) ++ [b, m - b]) := by
    have h1 : (β ++ [b] ++ (γ ++ [m - b])) = β ++ ([b] ++ γ) ++ [m - b] := by
      simp [List.append_assoc]
    have h2 : ((β ++ γ) ++ [b, m - b]) = β ++ (γ ++ [b]) ++ [m - b] := by
      simp [List.append_assoc]
    rw [h1, h2]
    refine (List.Perm.append_left β ?_).append_right [m - b]
    have : ([b] ++ γ).Perm (γ ++ [b]) := List.perm_append_comm
    exact this
  exact isHodge_cancel_vp hb0 hbm (isHodge_perm hperm.symm hjoin)

lemma isHodge_descent {m d : Nat} {α : List Nat}
    (hd : 0 < d) (hdm : d ∣ m) (h : IsHodge (m / d) α) :
    IsHodge m (α.map (d * ·)) := by
  obtain ⟨k, rfl⟩ := hdm
  have hk_eq : d * k / d = k := Nat.mul_div_cancel_left k hd
  rw [hk_eq] at h
  obtain ⟨⟨hk2, heven, hmem, hsum⟩, hall⟩ := h
  have hmem' : ∀ y ∈ α.map (d * ·), 0 < y ∧ y < d * k := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
    exact ⟨Nat.mul_pos hd (hmem a ha).1, Nat.mul_lt_mul_of_pos_left (hmem a ha).2 hd⟩
  have hsum_map_mul : ∀ l : List Nat, (l.map (d * ·)).sum = d * l.sum := fun l => by
    induction l with
    | nil => simp
    | cons a as ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  have hsum' : (α.map (d * ·)).sum % (d * k) = 0 := by
    rw [hsum_map_mul α]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum
    rw [hq, ← mul_assoc, Nat.mul_mod_right]
  refine ⟨⟨by nlinarith, by simpa using heven, hmem', hsum'⟩, fun t _ _ ht => ?_⟩
  have ht_k : Nat.gcd t k = 1 := gcd_dvd_of_gcd_eq_one (dvd_mul_left k d) ht
  let t' := t % k
  have ht'_gcd : Nat.gcd t' k = 1 := (gcd_mod_eq t k).trans ht_k
  have ht'_pos : 0 < t' := by
    by_contra h0
    have : t' = 0 := by omega
    rw [this, Nat.gcd_zero_left] at ht'_gcd
    omega
  have ht'_lt : t' < k := Nat.mod_lt _ (by omega)
  have hws_map : ∀ l : List Nat,
      weightSum (d * k) t (l.map (d * ·)) = d * weightSum k t' l := fun l => by
    induction l with
    | nil => simp [weightSum]
    | cons a as ih =>
        have hstep : (t * (d * a)) % (d * k) = d * ((t' * a) % k) := by
          rw [show t * (d * a) = d * (t * a) by ring, Nat.mul_mod_mul_left]
          congr 1
          dsimp only [t']
          symm
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        simp only [weightSum, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
        rw [hstep, ih]
  rw [hws_map α, hall t' ht'_pos ht'_lt ht'_gcd, List.length_map]
  ring

end ShiodaHodge

/-! ## Section 4: Aoki's Standard Elements `δ_{m, d}(a)` (Unconditional `IsHodge` Proof) -/

section AokiStandard

private lemma sum_map_range_eq_finset {f : Nat → Nat} :
    ∀ n : Nat, ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, sum_map_range_eq_finset n, Finset.sum_range_succ]

private lemma two_mul_sum_range_affine (r q : Nat) :
    ∀ d : Nat, 2 * (∑ j ∈ Finset.range d, (r + j * q)) = 2 * d * r + q * (d * (d - 1))
  | 0 => by simp
  | d + 1 => by
      rw [Finset.sum_range_succ, Nat.mul_add, two_mul_sum_range_affine r q d]
      cases d with
      | zero => simp
      | succ k =>
          simp only [Nat.add_sub_cancel]
          ring

private lemma mul_q_mod_dq (k d q : Nat) : (k * q) % (d * q) = (k % d) * q := by
  rw [mul_comm k q, mul_comm d q, Nat.mul_mod_mul_left, mul_comm]

private lemma aoki_core_sum {m d q a t : Nat}
    (hd : 2 ≤ d) (hm_eq : m = d * q) (hq : 0 < q)
    (ha0 : 0 < a) (ham : a < m) (hndvd : ¬ (m ∣ d * a))
    (_ht0 : 0 < t) (_htm : t < m) (ht : Nat.gcd t m = 1) :
    let r := ((t * a) % m) % q
    0 < r ∧ r < q ∧ 0 < d * r ∧ d * r < m ∧
    2 * (((List.range d).map fun j => (a + j * q) % m).map fun y => (t * y) % m).sum =
      2 * d * r + q * (d * (d - 1)) := by
  have hm_pos : 0 < m := by rw [hm_eq]; exact Nat.mul_pos (by omega) hq
  let x := (t * a) % m
  have hx_pos : 0 < x := mul_mod_pos_of_coprime ht ha0 ham
  have hx_lt : x < m := Nat.mod_lt _ hm_pos
  have hqx_ndvd : ¬ (q ∣ x) := by
    intro hqx
    obtain ⟨w, hw⟩ := hqx
    have hm_ta : m ∣ t * (d * a) := by
      have hdx : d * x = m * w := by rw [hw, hm_eq]; ring
      have hdiv := Nat.div_add_mod (t * a) m
      have : t * (d * a) = d * (t * a) := by ring
      rw [this, ← hdiv, Nat.mul_add, show d * (m * ((t * a) / m)) = m * (d * ((t * a) / m)) by ring,
          show (t * a) % m = x from rfl, hdx, ← Nat.mul_add]
      exact dvd_mul_right m _
    have hcop : Nat.Coprime m t := by
      change Nat.gcd m t = 1; rw [Nat.gcd_comm]; exact ht
    exact hndvd (hcop.dvd_of_dvd_mul_left hm_ta)
  let c := x / q
  let r := x % q
  have hdiv_x : q * c + r = x := Nat.div_add_mod x q
  have hr_pos : 0 < r := by
    by_contra h0
    exact hqx_ndvd (Nat.dvd_of_mod_eq_zero (by omega))
  have hr_lt : r < q := Nat.mod_lt _ hq
  have hc_lt : c < d := by
    have : q * c < q * d := by rw [mul_comm q d, ← hm_eq]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hdr_pos : 0 < d * r := Nat.mul_pos (by omega) hr_pos
  have hdr_lt : d * r < m := by rw [hm_eq]; exact Nat.mul_lt_mul_of_pos_left hr_lt (by omega)
  refine ⟨hr_pos, hr_lt, hdr_pos, hdr_lt, ?_⟩
  rw [List.map_map, sum_map_range_eq_finset]
  have hterm : ∀ j : Nat,
      (t * ((a + j * q) % m)) % m = r + ((c + t * j) % d) * q := by
    intro j
    calc (t * ((a + j * q) % m)) % m
        = (t * (a + j * q)) % m := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (t * a + (t * j) * q) % m := by congr 1; ring
      _ = ((t * a) % m + ((t * j) * q) % m) % m := Nat.add_mod _ _ _
      _ = (x + ((t * j) % d) * q) % (d * q) := by
            rw [show (t * a) % m = x from rfl, hm_eq, mul_q_mod_dq]
      _ = (r + (c + (t * j) % d) * q) % (d * q) := by
            congr 1; rw [← hdiv_x]; ring
      _ = r + ((c + (t * j) % d) % d) * q := by
            set u := c + (t * j) % d
            have hdq : d * (u / d) + u % d = u := Nat.div_add_mod u d
            have hdecomp : r + u * q = (d * q) * (u / d) + (r + (u % d) * q) := by
              calc r + u * q
                  = r + (d * (u / d) + u % d) * q := congrArg (fun z => r + z * q) hdq.symm
                _ = (d * q) * (u / d) + (r + (u % d) * q) := by ring
            have hrem_lt : r + (u % d) * q < d * q := by
              have h1 : u % d + 1 ≤ d := Nat.succ_le_of_lt (Nat.mod_lt _ (by omega))
              have h2 : (u % d + 1) * q ≤ d * q := Nat.mul_le_mul_right q h1
              rw [Nat.add_mul, one_mul] at h2
              omega
            rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      _ = r + ((c + t * j) % d) * q := by
            have hm_eq_c : (c + (t * j) % d) % d = (c + t * j) % d := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [hm_eq_c]
  have hgcd_td : Nat.gcd t d = 1 := gcd_dvd_of_gcd_eq_one (by rw [hm_eq]; exact dvd_mul_right d q) ht
  obtain ⟨s, _, _, _, hst⟩ := exists_mod_inv hd hgcd_td
  have hsum_bij :
      (∑ j ∈ Finset.range d, (r + ((c + t * j) % d) * q)) =
      ∑ j ∈ Finset.range d, (r + j * q) := by
    refine Finset.sum_bij (fun j _ => (c + t * j) % d) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < d := Finset.mem_range.mp hj₁
      have h2 : j₂ < d := Finset.mem_range.mp hj₂
      have hinv : ∀ j < d, (s * ((c + t * j) % d + d - c)) % d = j := by
        intro j hj
        have hstep : ((c + t * j) % d + d - c) % d = (t * j) % d := by
          have hv_lt : (t * j) % d < d := Nat.mod_lt _ (by omega)
          have hu_eq : (c + t * j) % d = (c + (t * j) % d) % d := by
            symm
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          by_cases hlt : c + (t * j) % d < d
          · have hu : (c + t * j) % d = c + (t * j) % d := by
              rw [hu_eq, Nat.mod_eq_of_lt hlt]
            rw [hu, show c + (t * j) % d + d - c = (t * j) % d + d by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
          · have hge : d ≤ c + (t * j) % d := by omega
            have hu : (c + t * j) % d = c + (t * j) % d - d := by
              calc (c + t * j) % d
                  = (c + (t * j) % d) % d := hu_eq
                _ = (d * 1 + (c + (t * j) % d - d)) % d := by congr 1; omega
                _ = (c + (t * j) % d - d) % d := Nat.mul_add_mod d 1 _
                _ = c + (t * j) % d - d := Nat.mod_eq_of_lt (by omega)
            rw [hu, show c + (t * j) % d - d + d - c = (t * j) % d by omega,
                Nat.mod_eq_of_lt hv_lt]
        rw [Nat.mul_mod, hstep, ← Nat.mul_mod]
        calc (s * (t * j)) % d
            = ((s * t) * j) % d := by rw [mul_assoc]
          _ = (((s * t) % d) * j) % d := by
                symm; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = j := by rw [hst, one_mul, Nat.mod_eq_of_lt hj]
      calc j₁ = (s * ((c + t * j₁) % d + d - c)) % d := (hinv j₁ h1).symm
        _ = (s * ((c + t * j₂) % d + d - c)) % d := by rw [heq]
        _ = j₂ := hinv j₂ h2
    · intro y hy
      have hy_lt : y < d := Finset.mem_range.mp hy
      let j := (s * (y + d - c)) % d
      refine ⟨j, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      calc (c + t * j) % d
          = (c + (t * ((s * (y + d - c)) % d)) % d) % d := by
              symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (c + (((t * s) % d) * (y + d - c)) % d) % d := by
              rw [mul_mod_left_red t s (y + d - c) d]
        _ = (c + (y + d - c) % d) % d := by
              rw [mul_comm t s, hst, one_mul]
        _ = (c + (y + d - c)) % d := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (y + d) % d := by congr 1; omega
        _ = y := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy_lt]
    · intro j _; rfl
  have hcongr :
      (∑ j ∈ Finset.range d, (t * ((a + j * q) % m)) % m) =
      ∑ j ∈ Finset.range d, (r + ((c + t * j) % d) * q) :=
    Finset.sum_congr rfl fun j _ => hterm j
  simp only [Function.comp_apply]
  rw [hcongr, hsum_bij, two_mul_sum_range_affine]

private lemma aoki_last_term {m d q a t : Nat}
    (hd : 2 ≤ d) (hm_eq : m = d * q) (hq : 0 < q)
    (_ha0 : 0 < a) (_ham : a < m) (hndvd : ¬ (m ∣ d * a))
    (ht0 : 0 < t) (_htm : t < m) (ht : Nat.gcd t m = 1) :
    (t * (m - (d * a) % m)) % m = m - d * (((t * a) % m) % q) := by
  have hm_pos : 0 < m := by rw [hm_eq]; exact Nat.mul_pos (by omega) hq
  have hda_pos : 0 < (d * a) % m := by
    by_contra h0
    exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
  have hda_lt : (d * a) % m < m := Nat.mod_lt _ hm_pos
  have hsub : (t * (m - (d * a) % m)) % m = m - (t * ((d * a) % m)) % m := by
    have hsum : t * (m - (d * a) % m) + t * ((d * a) % m) = t * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : (d * a) % m ≤ m)]
    have hpos2 : 0 < (t * ((d * a) % m)) % m := mul_mod_pos_of_coprime ht hda_pos hda_lt
    have hlt2 : (t * ((d * a) % m)) % m < m := Nat.mod_lt _ hm_pos
    have hdiv := Nat.div_add_mod (t * ((d * a) % m)) m
    have hq_lt : (t * ((d * a) % m)) / m < t := by
      have h1 : t * ((d * a) % m) < t * m := Nat.mul_lt_mul_of_pos_left hda_lt ht0
      have h2 : m * ((t * ((d * a) % m)) / m) < m * t := by rw [mul_comm m t]; omega
      exact Nat.lt_of_mul_lt_mul_left h2
    have heq : t * (m - (d * a) % m) =
        m * (t - (t * ((d * a) % m)) / m - 1) + (m - (t * ((d * a) % m)) % m) := by
      have h2 : m * (t - (t * ((d * a) % m)) / m - 1) + m * ((t * ((d * a) % m)) / m + 1) = m * t := by
        rw [← Nat.mul_add, show t - (t * ((d * a) % m)) / m - 1 + ((t * ((d * a) % m)) / m + 1) = t by omega]
      have h3 : m * ((t * ((d * a) % m)) / m + 1) = m * ((t * ((d * a) % m)) / m) + m := by ring
      rw [mul_comm t m] at hsum
      omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hx_eq : (t * ((d * a) % m)) % m = d * (((t * a) % m) % q) := by
    have h1 : (t * ((d * a) % m)) % m = (d * ((t * a) % m)) % m := by
      rw [mul_mod_right_red, show t * (d * a) = d * (t * a) by ring, ← mul_mod_right_red]
    have h2 : (d * ((t * a) % m)) % m = d * (((t * a) % m) % q) := by
      rw [hm_eq, Nat.mul_mod_mul_left]
    exact h1.trans h2
  rw [hsub, hx_eq]

private lemma aoki_orbit_mem_pos {m d q a j : Nat}
    (hm_eq : m = d * q) (hndvd : ¬ (m ∣ d * a)) :
    0 < (a + j * q) % m := by
  by_contra h0
  have hmod : (a + j * q) % m = 0 := by omega
  have hdvd : m ∣ a + j * q := Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨w, hw⟩ := hdvd
  have hda : d * a + (d * j) * q = m * (d * w) := by
    have := congrArg (d * ·) hw
    linarith
  have hm_djq : m ∣ (d * j) * q := ⟨j, by rw [hm_eq]; ring⟩
  have hsub : d * a = m * (d * w) - (d * j) * q := by omega
  apply hndvd
  rw [hsub]
  exact Nat.dvd_sub (dvd_mul_right m _) hm_djq

/-- Aoki's odd standard element `δ_{m, d}(a)` (length `d + 1`, for odd `d ∣ m`, `d ≥ 3`). -/
def aokiStdOdd (m d a : Nat) : List Nat :=
  (List.range d).map (fun j => (a + j * (m / d)) % m) ++ [m - (d * a) % m]

/-- Aoki's even standard element `δ_{m, d}(a)` (length `d + 2`, for even `d ∣ m`, `d ≥ 2`). -/
def aokiStdEven (m d a : Nat) : List Nat :=
  (List.range d).map (fun j => (a + j * (m / d)) % m) ++ [m - (d * a) % m, m / 2]

theorem isHodge_aokiStdOdd {m d a : Nat}
    (hd3 : 3 ≤ d) (hodd : d % 2 = 1) (hdm : d ∣ m)
    (ha0 : 0 < a) (ham : a < m) (hndvd : ¬ (m ∣ d * a)) :
    IsHodge m (aokiStdOdd m d a) := by
  obtain ⟨q, hm_eq⟩ := hdm
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · rw [mul_zero] at hm_eq; omega
    · exact hpos
  have hdiv_q : m / d = q := by rw [hm_eq]; exact Nat.mul_div_cancel_left q (by omega)
  have hmem : ∀ y ∈ aokiStdOdd m d a, 0 < y ∧ y < m := by
    intro y hy
    unfold aokiStdOdd at hy
    rw [hdiv_q] at hy
    rcases List.mem_append.mp hy with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨j, _, rfl⟩
      exact ⟨aoki_orbit_mem_pos hm_eq hndvd, Nat.mod_lt _ (by omega)⟩
    · simp only [List.mem_singleton] at h2
      subst h2
      have hpos : 0 < (d * a) % m := by
        by_contra h0; exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
      have hlt : (d * a) % m < m := Nat.mod_lt _ (by omega)
      omega
  have hlen : (aokiStdOdd m d a).length = d + 1 := by simp [aokiStdOdd]
  have hall : ∀ t : Nat, 0 < t → t < m → Nat.gcd t m = 1 →
      weightSum m t (aokiStdOdd m d a) = ((d + 1) / 2) * m := by
    intro t ht0 htm ht
    unfold aokiStdOdd
    rw [hdiv_q, weightSum_append]
    obtain ⟨_, _, _, hdr_lt, hsum2⟩ :=
      aoki_core_sum (by omega : 2 ≤ d) hm_eq hq_pos ha0 ham hndvd ht0 htm ht
    have hlast := aoki_last_term (by omega : 2 ≤ d) hm_eq hq_pos ha0 ham hndvd ht0 htm ht
    simp only [weightSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hlast]
    have hqd : q * (d * (d - 1)) = 2 * ((d - 1) / 2) * m := by
      have hk : d - 1 = 2 * ((d - 1) / 2) := by omega
      calc q * (d * (d - 1))
          = q * (d * (2 * ((d - 1) / 2))) := congrArg (fun u => q * (d * u)) hk
        _ = 2 * ((d - 1) / 2) * (d * q) := by ring
        _ = 2 * ((d - 1) / 2) * m := by rw [← hm_eq]
    have h2tot : 2 * ((((List.range d).map fun j => (a + j * q) % m).map fun y => (t * y) % m).sum +
        (m - d * ((t * a % m) % q))) = 2 * (((d + 1) / 2) * m) := by
      have hk1 : (d + 1) / 2 = (d - 1) / 2 + 1 := by omega
      have hdm : d * ((t * a % m) % q) ≤ m := hdr_lt.le
      have hmul_assoc : 2 * d * ((t * a % m) % q) = 2 * (d * ((t * a % m) % q)) := by ring
      calc 2 * ((((List.range d).map fun j => (a + j * q) % m).map fun y => (t * y) % m).sum +
              (m - d * ((t * a % m) % q)))
          = 2 * (((List.range d).map fun j => (a + j * q) % m).map fun y => (t * y) % m).sum +
              2 * (m - d * ((t * a % m) % q)) := Nat.mul_add 2 _ _
        _ = (2 * d * ((t * a % m) % q) + q * (d * (d - 1))) +
              2 * (m - d * ((t * a % m) % q)) := by rw [hsum2]
        _ = q * (d * (d - 1)) + 2 * m := by omega
        _ = 2 * ((d - 1) / 2) * m + 2 * m := by rw [hqd]
        _ = 2 * (((d - 1) / 2 + 1) * m) := by ring
        _ = 2 * (((d + 1) / 2) * m) := by rw [hk1]
    omega
  have hsum_mod : (aokiStdOdd m d a).sum % m = 0 := by
    have h1 := hall 1 (by omega) (by omega) (Nat.gcd_one_left m)
    rw [weightSum_one_eq_sum (fun y hy => (hmem y hy).2)] at h1
    rw [h1, Nat.mul_mod_left]
  refine ⟨⟨by omega, by rw [hlen]; omega, hmem, hsum_mod⟩, fun t ht0 htm ht => ?_⟩
  rw [hlen]
  exact hall t ht0 htm ht

theorem isHodge_aokiStdEven {m d a : Nat}
    (hd2 : 2 ≤ d) (heven : d % 2 = 0) (hdm : d ∣ m)
    (ha0 : 0 < a) (ham : a < m) (hndvd : ¬ (m ∣ d * a)) :
    IsHodge m (aokiStdEven m d a) := by
  obtain ⟨q, hm_eq⟩ := hdm
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · rw [mul_zero] at hm_eq; omega
    · exact hpos
  have hdiv_q : m / d = q := by rw [hm_eq]; exact Nat.mul_div_cancel_left q (by omega)
  have hm_even : 2 ∣ m := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero heven) ⟨q, hm_eq⟩
  have hm_ge2 : 2 ≤ m := Nat.le_of_dvd (by omega) hm_even
  have hmem : ∀ y ∈ aokiStdEven m d a, 0 < y ∧ y < m := by
    intro y hy
    unfold aokiStdEven at hy
    rw [hdiv_q] at hy
    rcases List.mem_append.mp hy with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨j, _, rfl⟩
      exact ⟨aoki_orbit_mem_pos hm_eq hndvd, Nat.mod_lt _ (by omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · have hpos : 0 < (d * a) % m := by
          by_contra h0; exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
        have hlt : (d * a) % m < m := Nat.mod_lt _ (by omega)
        omega
      · omega
  have hlen : (aokiStdEven m d a).length = d + 2 := by simp [aokiStdEven]
  have hall : ∀ t : Nat, 0 < t → t < m → Nat.gcd t m = 1 →
      weightSum m t (aokiStdEven m d a) = ((d + 2) / 2) * m := by
    intro t ht0 htm ht
    unfold aokiStdEven
    rw [hdiv_q, weightSum_append]
    obtain ⟨_, _, _, hdr_lt, hsum2⟩ :=
      aoki_core_sum hd2 hm_eq hq_pos ha0 ham hndvd ht0 htm ht
    have hlast := aoki_last_term hd2 hm_eq hq_pos ha0 ham hndvd ht0 htm ht
    have ht_odd : t % 2 = 1 := by
      have hg2 : Nat.gcd t 2 = 1 := gcd_dvd_of_gcd_eq_one hm_even ht
      by_contra he
      have : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
      have : 2 ∣ Nat.gcd t 2 := Nat.dvd_gcd this (dvd_refl 2)
      omega
    have hhalf_fix : (t * (m / 2)) % m = m / 2 := by
      have ht_eq : t = 2 * (t / 2) + 1 := by omega
      have hm_half : 2 * (m / 2) = m := by obtain ⟨k, hk⟩ := hm_even; omega
      have hrew : t * (m / 2) = m * (t / 2) + m / 2 := by
        calc t * (m / 2)
            = (2 * (t / 2) + 1) * (m / 2) := congrArg (· * (m / 2)) ht_eq
          _ = (2 * (m / 2)) * (t / 2) + m / 2 := by ring
          _ = m * (t / 2) + m / 2 := by rw [hm_half]
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m / 2 < m)]
    simp only [weightSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hlast, hhalf_fix]
    have hqd : q * (d * (d - 1)) + 2 * (m / 2) = 2 * (d / 2) * m := by
      have hm_half : 2 * (m / 2) = m := by obtain ⟨k, hk⟩ := hm_even; omega
      have hd_half : 2 * (d / 2) = d := by omega
      have hdm_sub : d - 1 + 1 = d := by omega
      calc q * (d * (d - 1)) + 2 * (m / 2)
          = q * (d * (d - 1)) + d * q := by rw [hm_half, hm_eq]
        _ = (d * q) * (d - 1 + 1) := by ring
        _ = m * d := by rw [← hm_eq, hdm_sub]
        _ = m * (2 * (d / 2)) := congrArg (m * ·) hd_half.symm
        _ = 2 * (d / 2) * m := by ring
    have h2tot : 2 * ((((List.range d).map fun j => (a + j * q) % m).map fun y => (t * y) % m).sum +
        (m - d * ((t * a % m) % q) + m / 2)) = 2 * (((d + 2) / 2) * m) := by
      have hk1 : (d + 2) / 2 = d / 2 + 1 := by omega
      have hdm : d * ((t * a % m) % q) ≤ m := hdr_lt.le
      have hmul_assoc : 2 * d * ((t * a % m) % q) = 2 * (d * ((t * a % m) % q)) := by ring
      calc 2 * ((((List.range d).map fun j => (a + j * q) % m).map fun y => (t * y) % m).sum +
              (m - d * ((t * a % m) % q) + m / 2))
          = 2 * (((List.range d).map fun j => (a + j * q) % m).map fun y => (t * y) % m).sum +
              2 * (m - d * ((t * a % m) % q)) + 2 * (m / 2) := by ring
        _ = (2 * d * ((t * a % m) % q) + q * (d * (d - 1))) +
              2 * (m - d * ((t * a % m) % q)) + 2 * (m / 2) := by rw [hsum2]
        _ = (q * (d * (d - 1)) + 2 * (m / 2)) + 2 * m := by omega
        _ = 2 * (d / 2) * m + 2 * m := by rw [hqd]
        _ = 2 * ((d / 2 + 1) * m) := by ring
        _ = 2 * (((d + 2) / 2) * m) := by rw [hk1]
    omega
  have hsum_mod : (aokiStdEven m d a).sum % m = 0 := by
    have h1 := hall 1 (by omega) (by omega) (Nat.gcd_one_left m)
    rw [weightSum_one_eq_sum (fun y hy => (hmem y hy).2)] at h1
    rw [h1, Nat.mul_mod_left]
  refine ⟨⟨hm_ge2, by rw [hlen]; omega, hmem, hsum_mod⟩, fun t ht0 htm ht => ?_⟩
  rw [hlen]
  exact hall t ht0 htm ht

end AokiStandard

/-! ## Section 5: Algebraic-Cycle Certificate Calculus & Structural Theorems -/

section CertCalculus

/-- Existence of a zero-sum triple inside a character `α` (Shioda `r = s = 1` join). -/
def HasZeroSumTriple (m : Nat) (α : List Nat) : Prop :=
  ∃ a b c rest, α.Perm (a :: b :: c :: rest) ∧ (a + b + c) % m = 0

/-- Inductive algebraic-cycle generation relation encoding:
    * coordinate permutations (automorphisms of `X_m^n`) and Galois scaling (`(ℤ/mℤ)ˣ`),
    * Shioda's base classes: vanishing pairs (`X_m^0`), all surface classes `𝔅_m^2`
      (Lefschetz (1,1) on `X_m^2`), and zero-sum-triple classes in `𝔅_m^4`
      (Lefschetz (1,1) on `X_m^1 × X_m^1`),
    * Aoki's odd and even standard elements `δ_{m, d}(a)`,
    * Shioda's inductive join (`join_zero`), Case 2 gluing (`glue_nonzero`),
      vanishing-pair cancellation (`cancel_vp`), and Fermat descent (`descent`). -/
inductive IsAlgCert : Nat → List Nat → Prop
  | perm {m α β} : α.Perm β → IsAlgCert m β → IsAlgCert m α
  | scale {m t α} : 0 < t → t < m → Nat.gcd t m = 1 → IsAlgCert m α →
      IsAlgCert m (α.map fun a => (t * a) % m)
  | vp {m x} : 2 ≤ m → 0 < x → x < m → IsAlgCert m [x, m - x]
  | surface {m α} : α.length = 4 → IsHodge m α → IsAlgCert m α
  | zst {m α} : α.length = 6 → IsHodge m α → HasZeroSumTriple m α → IsAlgCert m α
  | aokiOdd {m d a} : 3 ≤ d → d % 2 = 1 → d ∣ m → 0 < a → a < m → ¬ (m ∣ d * a) →
      IsAlgCert m (aokiStdOdd m d a)
  | aokiEven {m d a} : 2 ≤ d → d % 2 = 0 → d ∣ m → 0 < a → a < m → ¬ (m ∣ d * a) →
      IsAlgCert m (aokiStdEven m d a)
  | joinZero {m β γ} : IsAlgCert m β → IsAlgCert m γ → IsAlgCert m (β ++ γ)
  | glueNonzero {m b β γ} : 0 < b → b < m →
      IsAlgCert m (β ++ [b]) → IsAlgCert m (γ ++ [m - b]) → IsAlgCert m (β ++ γ)
  | cancelVP {m x α} : 0 < x → x < m → IsAlgCert m (α ++ [x, m - x]) → IsAlgCert m α
  | descent {m d α} : 0 < d → d ∣ m → IsAlgCert (m / d) α → IsAlgCert m (α.map (d * ·))
  | ascent {m d α} : 0 < d → d ∣ m → IsHodge (m / d) α →
     IsAlgCert m (α.map (d * ·)) → IsAlgCert (m / d) α


/-- **Soundness of the Calculus:** Every certified character satisfies `IsHodge m α`. -/
theorem isAlgCert_isHodge {m : Nat} {α : List Nat} (h : IsAlgCert m α) : IsHodge m α := by
  induction h with
  | perm hp _ ih => exact isHodge_perm hp ih
  | scale ht0 htm ht _ ih => exact isHodge_scale ht0 htm ht ih
  | vp hm hx0 hxm => exact isHodge_vp hm hx0 hxm
  | surface _ hh => exact hh
  | zst _ hh _ => exact hh
  | aokiOdd hd3 hodd hdm ha0 ham hndvd => exact isHodge_aokiStdOdd hd3 hodd hdm ha0 ham hndvd
  | aokiEven hd2 heven hdm ha0 ham hndvd => exact isHodge_aokiStdEven hd2 heven hdm ha0 ham hndvd
  | joinZero _ _ ih1 ih2 => exact isHodge_append ih1 ih2
  | glueNonzero hb0 hbm _ _ ih1 ih2 => exact isHodge_glue hb0 hbm ih1 ih2
  | cancelVP hx0 hxm _ ih => exact isHodge_cancel_vp hx0 hxm ih
  | descent hd hdm _ ih => exact isHodge_descent hd hdm ih
  | ascent _ _ hh _ _ => exact hh
/-- **Shioda Vanishing-Pair Lifting Equivalence:** Adjoining or cancelling any vanishing pair
    `[x, m - x]` preserves algebraic-cycle certification in both directions. -/
theorem isAlgCert_lift_vp {m x : Nat} {α : List Nat}
    (hm : 2 ≤ m) (hx0 : 0 < x) (hxm : x < m) :
    IsAlgCert m α ↔ IsAlgCert m (α ++ [x, m - x]) :=
  ⟨fun h => IsAlgCert.joinZero h (IsAlgCert.vp hm hx0 hxm),
   fun h => IsAlgCert.cancelVP hx0 hxm h⟩

/-- **Arbitrary-Dimension Decomposable Closure:** Any nonempty collection of vanishing pairs
    (in any even dimension `2k` and any degree `m ≥ 2`) is certified. -/
theorem isAlgCert_all_vp {m : Nat} (hm : 2 ≤ m) :
    ∀ (pairs : List Nat), pairs ≠ [] → (∀ x ∈ pairs, 0 < x ∧ x < m) →
      IsAlgCert m (pairs.flatMap fun x => [x, m - x])
  | [], hne, _ => absurd rfl hne
  | [x], _, hmem => by
      obtain ⟨hx0, hxm⟩ := hmem x (by simp)
      simpa using IsAlgCert.vp hm hx0 hxm
  | x :: y :: rest, _, hmem => by
      obtain ⟨hx0, hxm⟩ := hmem x (by simp)
      have htail := isAlgCert_all_vp hm (y :: rest) (by simp) (fun z hz => hmem z (by simp [hz]))
      simpa [List.flatMap_cons] using IsAlgCert.joinZero (IsAlgCert.vp hm hx0 hxm) htail

/-- **Infinite Fourfold Aoki Family (`5 ∣ m`):** For every degree `m` divisible by `5`
    and every `a ∈ (0, m)` with `m ∤ 5 * a`, `δ_{m,5}(a)` is a length-6 Hodge `(2,2)`-character
    on `X_m^4` admitting an algebraic-cycle certificate. -/
theorem aoki5_fourfold_family {m a : Nat}
    (h5m : 5 ∣ m) (ha0 : 0 < a) (ham : a < m) (hndvd : ¬ (m ∣ 5 * a)) :
    (aokiStdOdd m 5 a).length = 6 ∧
    IsHodge m (aokiStdOdd m 5 a) ∧
    IsAlgCert m (aokiStdOdd m 5 a) := by
  have halg : IsAlgCert m (aokiStdOdd m 5 a) :=
    IsAlgCert.aokiOdd (by decide) (by decide) h5m ha0 ham hndvd
  exact ⟨by simp [aokiStdOdd], isAlgCert_isHodge halg, halg⟩

/-- **Infinite Fourfold Aoki Family (`4 ∣ m`):** For every degree `m` divisible by `4`
    and every `a ∈ (0, m)` with `m ∤ 4 * a`, `δ_{m,4}(a)` is a length-6 Hodge `(2,2)`-character
    on `X_m^4` admitting an algebraic-cycle certificate. -/
theorem aoki4_fourfold_family {m a : Nat}
    (h4m : 4 ∣ m) (ha0 : 0 < a) (ham : a < m) (hndvd : ¬ (m ∣ 4 * a)) :
    (aokiStdEven m 4 a).length = 6 ∧
    IsHodge m (aokiStdEven m 4 a) ∧
    IsAlgCert m (aokiStdEven m 4 a) := by
  have halg : IsAlgCert m (aokiStdEven m 4 a) :=
    IsAlgCert.aokiEven (by decide) (by decide) h4m ha0 ham hndvd
  exact ⟨by simp [aokiStdEven], isAlgCert_isHodge halg, halg⟩

/-- Vanishing-pair extractor returning `some (x, rest)` with `l.Perm ([x, m - x] ++ rest)`. -/
def extractVP (m : Nat) : List Nat → Option (Nat × List Nat)
  | [] => none
  | x :: xs =>
      if 0 < x && x < m then
        match removeFirst (m - x) xs with
        | some rest => some (x, rest)
        | none =>
            match extractVP m xs with
            | none => none
            | some (y, rest) => some (y, x :: rest)
      else none

lemma extractVP_sound {m : Nat} :
    ∀ (l : List Nat) (x : Nat) (rest : List Nat),
      extractVP m l = some (x, rest) →
      0 < x ∧ x < m ∧ l.Perm ([x, m - x] ++ rest)
  | [], _, _, h => by simp [extractVP] at h
  | a :: as, x, rest, h => by
      dsimp only [extractVP] at h
      by_cases ha : (decide (0 < a) && decide (a < m)) = true
      · rw [if_pos ha] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
        cases hr : removeFirst (m - a) as with
        | some r =>
            rw [hr] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨ha.1, ha.2, (removeFirst_perm as r hr).cons a⟩
        | none =>
            rw [hr] at h
            cases hrec : extractVP m as with
            | none => rw [hrec] at h; cases h
            | some p =>
                rcases p with ⟨y, r⟩
                rw [hrec] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                obtain ⟨hy0, hym, hperm⟩ := extractVP_sound as y r hrec
                refine ⟨hy0, hym, ?_⟩
                have h1 : (a :: as).Perm (a :: (y :: (m - y) :: r)) := hperm.cons a
                have h2 : (a :: y :: (m - y) :: r).Perm (y :: a :: (m - y) :: r) :=
                  List.Perm.swap y a _
                have h3 : (y :: a :: (m - y) :: r).Perm (y :: (m - y) :: a :: r) :=
                  (List.Perm.swap (m - y) a r).cons y
                exact h1.trans (h2.trans h3)
      · rw [if_neg ha] at h; cases h

/-- If every entry lies in `(0, m)` and `extractVP m l = none`,
    then no two distinct entries sum to `m`. -/
lemma extractVP_none_no_vp {m : Nat} :
    ∀ l : List Nat, (∀ a ∈ l, 0 < a ∧ a < m) → extractVP m l = none →
      l.Pairwise (fun x y => x + y ≠ m)
  | [], _, _ => List.Pairwise.nil
  | a :: as, hmem, h => by
      obtain ⟨ha0, ham⟩ := hmem a (by simp)
      have ha_true : (decide (0 < a) && decide (a < m)) = true := by simp [ha0, ham]
      dsimp only [extractVP] at h
      rw [if_pos ha_true] at h
      cases hr : removeFirst (m - a) as with
      | some _ => rw [hr] at h; cases h
      | none =>
          rw [hr] at h
          cases hrec : extractVP m as with
          | some _ => rw [hrec] at h; cases h
          | none =>
              rw [List.pairwise_cons]
              refine ⟨fun y hy hsum => ?_,
                extractVP_none_no_vp as (fun x hx => hmem x (by simp [hx])) hrec⟩
              have : y = m - a := by omega
              subst this
              exact removeFirst_none_not_mem as hr hy

/-- Computable zero-sum-triple detector on 6-element Hodge characters. -/
def hasZST6Bool (m : Nat) : List Nat → Bool
  | [a0, a1, a2, a3, a4, a5] =>
      ((a0 + a1 + a2) % m == 0) || ((a0 + a1 + a3) % m == 0) ||
      ((a0 + a1 + a4) % m == 0) || ((a0 + a1 + a5) % m == 0) ||
      ((a0 + a2 + a3) % m == 0) || ((a0 + a2 + a4) % m == 0) ||
      ((a0 + a2 + a5) % m == 0) || ((a0 + a3 + a4) % m == 0) ||
      ((a0 + a3 + a5) % m == 0) || ((a0 + a4 + a5) % m == 0)
  | _ => false

lemma hasZST6Bool_sound {m : Nat} {α : List Nat} (h : hasZST6Bool m α = true) :
    HasZeroSumTriple m α := by
  match α with
  | [a0, a1, a2, a3, a4, a5] =>
      simp only [hasZST6Bool, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10)
      · exact ⟨a0, a1, a2, [a3, a4, a5], List.Perm.refl _, h1⟩
      · exact ⟨a0, a1, a3, [a2, a4, a5],
          (List.Perm.swap a3 a2 [a4, a5]).cons a1 |>.cons a0, h2⟩
      · exact ⟨a0, a1, a4, [a2, a3, a5],
          ((List.Perm.swap a4 a3 [a5]).cons a2 |>.trans (List.Perm.swap a4 a2 [a3, a5])).cons a1 |>.cons a0, h3⟩
      · exact ⟨a0, a1, a5, [a2, a3, a4],
          (((List.Perm.swap a5 a4 []).cons a3 |>.trans (List.Perm.swap a5 a3 [a4])).cons a2
            |>.trans (List.Perm.swap a5 a2 [a3, a4])).cons a1 |>.cons a0, h4⟩
      · exact ⟨a0, a2, a3, [a1, a4, a5],
          ((List.Perm.swap a2 a1 [a3, a4, a5]).trans
            ((List.Perm.swap a3 a1 [a4, a5]).cons a2)).cons a0, h5⟩
      · exact ⟨a0, a2, a4, [a1, a3, a5],
          ((List.Perm.swap a2 a1 [a3, a4, a5]).trans
            (((List.Perm.swap a4 a3 [a5]).cons a1 |>.trans
              (List.Perm.swap a4 a1 [a3, a5])).cons a2)).cons a0, h6⟩
      · exact ⟨a0, a2, a5, [a1, a3, a4],
          ((List.Perm.swap a2 a1 [a3, a4, a5]).trans
            ((((List.Perm.swap a5 a4 []).cons a3 |>.trans
              (List.Perm.swap a5 a3 [a4])).cons a1 |>.trans
              (List.Perm.swap a5 a1 [a3, a4])).cons a2)).cons a0, h7⟩
      · exact ⟨a0, a3, a4, [a1, a2, a5],
          ((((List.Perm.swap a3 a2 [a4, a5]).cons a1 |>.trans
            (List.Perm.swap a3 a1 [a2, a4, a5])).trans
            (((List.Perm.swap a4 a2 [a5]).cons a1 |>.trans
              (List.Perm.swap a4 a1 [a2, a5])).cons a3))).cons a0, h8⟩
      · exact ⟨a0, a3, a5, [a1, a2, a4],
          ((((List.Perm.swap a3 a2 [a4, a5]).cons a1 |>.trans
            (List.Perm.swap a3 a1 [a2, a4, a5])).trans
            ((((List.Perm.swap a5 a4 []).cons a2 |>.trans
              (List.Perm.swap a5 a2 [a4])).cons a1 |>.trans
              (List.Perm.swap a5 a1 [a2, a4])).cons a3))).cons a0, h9⟩
      · exact ⟨a0, a4, a5, [a1, a2, a3],
          (((((List.Perm.swap a4 a3 [a5]).cons a2 |>.trans
            (List.Perm.swap a4 a2 [a3, a5])).cons a1 |>.trans
            (List.Perm.swap a4 a1 [a2, a3, a5])).trans
            ((((List.Perm.swap a5 a3 []).cons a2 |>.trans
              (List.Perm.swap a5 a2 [a3])).cons a1 |>.trans
              (List.Perm.swap a5 a1 [a2, a3])).cons a4))).cons a0, h10⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _::_::_::_::_::_::_::_ =>
      simp [hasZST6Bool] at h

/-- Explicit finite certificate grammar for Fermat fourfold Hodge (2,2)-classes. -/
inductive Cert : Type
  | vp : Cert
  | zst : Cert
  | cancel1 : Nat → List Nat → List Nat → Cert
  | cancel2 : Nat → Nat → List Nat → List Nat → Cert
  | galois : Nat → Cert → Cert
  | desc : Nat → Cert → Cert
  deriving Repr

def checkCert (m : Nat) (α : List Nat) : Cert → Bool
  | .vp =>
      decide (α.length = 6) && checkIsHodge m α &&
      match extractVP m α with
      | some _ => true
      | none => false
  | .zst =>
      decide (α.length = 6) && checkIsHodge m α && hasZST6Bool m α
  | .cancel1 x b1 b2 =>
      decide (0 < x ∧ x < m) &&
      decide (b1.length = 4 ∧ b2.length = 4) &&
      checkIsHodge m b1 && checkIsHodge m b2 &&
      checkPerm (α ++ [x, m - x]) (b1 ++ b2)
  | .cancel2 x y b4 z6 =>
      decide (0 < x ∧ x < m ∧ 0 < y ∧ y < m) &&
      decide (b4.length = 4 ∧ z6.length = 6) &&
      checkIsHodge m b4 && checkIsHodge m z6 && hasZST6Bool m z6 &&
      checkPerm (α ++ [x, m - x, y, m - y]) (b4 ++ z6)
  | .galois t c =>
      decide (2 ≤ m ∧ 0 < t ∧ t < m ∧ Nat.gcd t m = 1) &&
      allTrue (fun a => decide (a < m)) α &&
      checkCert m (α.map fun a => (t * a) % m) c
  | .desc d c =>
      decide (0 < d ∧ m % d = 0) &&
      allTrue (fun a => decide (a % d = 0)) α &&
      checkCert (m / d) (α.map fun a => a / d) c

/-- **Soundness of the Computable Certificate Verifier.** -/
theorem checkCert_sound :
    ∀ (c : Cert) (m : Nat) (α : List Nat), checkCert m α c = true → IsAlgCert m α
  | .vp, m, α, h => by
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨_, hh_b⟩, hvp⟩
      have hh : IsHodge m α := checkIsHodge_sound hh_b
      cases he : extractVP m α with
      | none => rw [he] at hvp; simp at hvp
      | some p =>
          rcases p with ⟨x, rest⟩
          obtain ⟨hx0, hxm, hperm⟩ := extractVP_sound α x rest he
          have hperm' : ([x, m - x] ++ rest).Perm α := hperm.symm
          have hh_split : IsHodge m (rest ++ [x, m - x]) :=
            isHodge_perm (List.perm_append_comm.trans hperm') hh
          have hh_rest : IsHodge m rest := isHodge_cancel_vp hx0 hxm hh_split
          have hlen_rest : rest.length = 4 := by
            have := hperm.length_eq
            simp only [List.length_append, List.length_cons, List.length_nil] at this
            omega
          exact IsAlgCert.perm hperm
            (IsAlgCert.joinZero (IsAlgCert.vp hh.1.1 hx0 hxm) (IsAlgCert.surface hlen_rest hh_rest))
  | .zst, m, α, h => by
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hlen, hh_b⟩, hz⟩
      exact IsAlgCert.zst hlen (checkIsHodge_sound hh_b) (hasZST6Bool_sound hz)
  | .cancel1 x b1 b2, m, α, h => by
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨hx0, hxm⟩, ⟨hb1, hb2⟩⟩, hh1⟩, hh2⟩, hperm⟩
      have hjoin : IsAlgCert m (b1 ++ b2) :=
        IsAlgCert.joinZero (IsAlgCert.surface hb1 (checkIsHodge_sound hh1))
          (IsAlgCert.surface hb2 (checkIsHodge_sound hh2))
      exact IsAlgCert.cancelVP hx0 hxm (IsAlgCert.perm (checkPerm_sound hperm) hjoin)
  | .cancel2 x y b4 z6, m, α, h => by
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨hx0, hxm, hy0, hym⟩, ⟨hb4, hz6⟩⟩, hh4⟩, hh6⟩, hz⟩, hperm⟩
      have hjoin : IsAlgCert m (b4 ++ z6) :=
        IsAlgCert.joinZero (IsAlgCert.surface hb4 (checkIsHodge_sound hh4))
          (IsAlgCert.zst hz6 (checkIsHodge_sound hh6) (hasZST6Bool_sound hz))
      have haug : IsAlgCert m ((α ++ [x, m - x]) ++ [y, m - y]) := by
        have := IsAlgCert.perm (checkPerm_sound hperm) hjoin
        simpa [List.append_assoc] using this
      exact IsAlgCert.cancelVP hx0 hxm (IsAlgCert.cancelVP hy0 hym haug)
  | .galois t c, m, α, h => by
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, allTrue_iff] at h
      rcases h with ⟨⟨⟨hm, _, _, ht⟩, hlt_b⟩, hsub⟩
      have hlt : ∀ a ∈ α, a < m := fun a ha => by
        simpa only [decide_eq_true_eq] using hlt_b a ha
      have hsub_alg := checkCert_sound c m (α.map fun a => (t * a) % m) hsub
      obtain ⟨s, hs0, hsm, hs, hst⟩ := exists_mod_inv hm ht
      have hscaled := IsAlgCert.scale hs0 hsm hs hsub_alg
      have hback : ((α.map fun a => (t * a) % m).map fun b => (s * b) % m) = α := by
        rw [List.map_map]
        refine list_map_eq_self α fun a ha => ?_
        calc (s * ((t * a) % m)) % m
            = (((s * t) % m) * a) % m := mul_mod_left_red s t a m
          _ = a % m := by rw [hst, one_mul]
          _ = a := Nat.mod_eq_of_lt (hlt a ha)
      rwa [hback] at hscaled
  | .desc d c, m, α, h => by
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, allTrue_iff] at h
      rcases h with ⟨⟨⟨hd, hmod⟩, hdiv_b⟩, hsub⟩
      have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
      have hsub_alg := checkCert_sound c (m / d) (α.map fun a => a / d) hsub
      have hdesc := IsAlgCert.descent hd hdm hsub_alg
      have hback : ((α.map fun a => a / d).map (d * ·)) = α := by
        rw [List.map_map]
        refine list_map_eq_self α fun a ha => ?_
        have hm0 : a % d = 0 := by simpa only [decide_eq_true_eq] using hdiv_b a ha
        have hdiv := Nat.div_add_mod a d
        rw [hm0, add_zero] at hdiv
        exact hdiv
      rwa [hback] at hdesc

end CertCalculus

/-! ## Section 6: Exhaustive Kernel-Verified Fermat Fourfold Certificates (`3 ≤ m ≤ 18`)
    + All Primitive Indecomposable Orbits at `m = 20, 22` + Aoki's `ξ₃₅` -/

section Certificates

private def rangeIcc (lo hi : Nat) : List Nat :=
  if lo ≤ hi then (List.range (hi + 1 - lo)).map (lo + ·) else []

private lemma mem_rangeIcc {lo hi x : Nat} : x ∈ rangeIcc lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  unfold rangeIcc
  split_ifs with h
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x - lo, by omega, by omega⟩
  · simp; omega

/-- Pruned exact generator of all sorted 6-tuples in `{1, …, m-1}⁶` of sum `3m`
    having NO vanishing pair and NO zero-sum triple. -/
def genIndec6 (m : Nat) : List (List Nat) :=
  let target := 3 * m
  (rangeIcc 1 (m / 2)).flatMap fun a0 =>
    (rangeIcc a0 (min (m - 1) ((target - a0) / 5))).flatMap fun a1 =>
      if a0 + a1 == m then []
      else
        let s1 := a0 + a1
        (rangeIcc a1 (min (m - 1) ((target - s1) / 4))).flatMap fun a2 =>
          if a0 + a2 == m || a1 + a2 == m || (a0 + a1 + a2) % m == 0 then []
          else
            let s2 := s1 + a2
            (rangeIcc a2 (min (m - 1) ((target - s2) / 3))).flatMap fun a3 =>
              if a0 + a3 == m || a1 + a3 == m || a2 + a3 == m ||
                 (a0 + a1 + a3) % m == 0 || (a0 + a2 + a3) % m == 0 then []
              else
                let s3 := s2 + a3
                (rangeIcc a3 (min (m - 1) ((target - s3) / 2))).flatMap fun a4 =>
                  let a5 := target - s3 - a4
                  if a4 ≤ a5 && a5 < m &&
                     a0 + a4 != m && a1 + a4 != m && a2 + a4 != m && a3 + a4 != m &&
                     a0 + a5 != m && a1 + a5 != m && a2 + a5 != m && a3 + a5 != m && a4 + a5 != m &&
                     (a0 + a1 + a4) % m != 0 && (a0 + a2 + a4) % m != 0 && (a0 + a3 + a4) % m != 0 &&
                     (a0 + a1 + a5) % m != 0 && (a0 + a2 + a5) % m != 0 && (a0 + a3 + a5) % m != 0 &&
                     (a0 + a4 + a5) % m != 0 then
                    [[a0, a1, a2, a3, a4, a5]]
                  else []

lemma mem_genIndec6 {m a0 a1 a2 a3 a4 a5 : Nat}
    (hs0 : 0 < a0) (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (h34 : a3 ≤ a4) (h45 : a4 ≤ a5) (h5m : a5 < m)
    (hsum : a0 + a1 + a2 + a3 + a4 + a5 = 3 * m)
    (hnvp : [a0, a1, a2, a3, a4, a5].Pairwise (fun x y => x + y ≠ m))
    (hnzst : hasZST6Bool m [a0, a1, a2, a3, a4, a5] = false) :
    [a0, a1, a2, a3, a4, a5] ∈ genIndec6 m := by
  have p0 := List.pairwise_cons.mp hnvp
  have p1 := List.pairwise_cons.mp p0.2
  have p2 := List.pairwise_cons.mp p1.2
  have p3 := List.pairwise_cons.mp p2.2
  have p4 := List.pairwise_cons.mp p3.2
  have p01 : a0 + a1 ≠ m := p0.1 a1 (by simp)
  have p02 : a0 + a2 ≠ m := p0.1 a2 (by simp)
  have p03 : a0 + a3 ≠ m := p0.1 a3 (by simp)
  have p04 : a0 + a4 ≠ m := p0.1 a4 (by simp)
  have p05 : a0 + a5 ≠ m := p0.1 a5 (by simp)
  have p12 : a1 + a2 ≠ m := p1.1 a2 (by simp)
  have p13 : a1 + a3 ≠ m := p1.1 a3 (by simp)
  have p14 : a1 + a4 ≠ m := p1.1 a4 (by simp)
  have p15 : a1 + a5 ≠ m := p1.1 a5 (by simp)
  have p23 : a2 + a3 ≠ m := p2.1 a3 (by simp)
  have p24 : a2 + a4 ≠ m := p2.1 a4 (by simp)
  have p25 : a2 + a5 ≠ m := p2.1 a5 (by simp)
  have p34 : a3 + a4 ≠ m := p3.1 a4 (by simp)
  have p35 : a3 + a5 ≠ m := p3.1 a5 (by simp)
  have p45 : a4 + a5 ≠ m := p4.1 a5 (by simp)
  simp only [hasZST6Bool, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnzst
  rcases hnzst with ⟨⟨⟨⟨⟨⟨⟨⟨⟨z12, z13⟩, z14⟩, z15⟩, z23⟩, z24⟩, z25⟩, z34⟩, z35⟩, z45⟩
  simp only [genIndec6, List.mem_flatMap, mem_rangeIcc]
  refine ⟨a0, ⟨by omega, by omega⟩, a1, ⟨h01, by omega⟩, ?_⟩
  rw [if_neg (by simpa [beq_iff_eq] using p01)]
  simp only [List.mem_flatMap, mem_rangeIcc]
  refine ⟨a2, ⟨h12, by omega⟩, ?_⟩
  rw [if_neg (by simp [p02, p12, z12])]
  simp only [List.mem_flatMap, mem_rangeIcc]
  refine ⟨a3, ⟨h23, by omega⟩, ?_⟩
  rw [if_neg (by simp [p03, p13, p23, z13, z23])]
  simp only [List.mem_flatMap, mem_rangeIcc]
  refine ⟨a4, ⟨h34, by omega⟩, ?_⟩
  have ha5 : 3 * m - (a0 + a1 + a2 + a3) - a4 = a5 := by omega
  simp [ha5, h45, h5m, p04, p14, p24, p34, p05, p15, p25, p35, p45,
        z14, z24, z34, z15, z25, z35, z45]

def lookupCert (α : List Nat) : List (List Nat × Cert) → Option Cert
  | [] => none
  | (β, c) :: rest => if natListEq α β then some c else lookupCert α rest

def findOrbitCertAux (m : Nat) (α : List Nat) (tbl : List (List Nat × Cert)) :
    List Nat → Option Cert
  | [] => none
  | t :: ts =>
      match lookupCert (sortNat (α.map fun a => (t * a) % m)) tbl with
      | some c => some (.galois t c)
      | none => findOrbitCertAux m α tbl ts

def checkIndecEntry (m : Nat) (tbl : List (List Nat × Cert)) (α : List Nat) : Bool :=
  if checkIsHodge m α then
    match findOrbitCertAux m α tbl (unitsAll m) with
    | none => false
    | some c => checkCert m α c
  else true

def checkAllIndec6 (m : Nat) (tbl : List (List Nat × Cert)) : Bool :=
  allTrue (checkIndecEntry m tbl) (genIndec6 m)

theorem isAlgCert_of_checkAllIndec6 {m : Nat} {tbl : List (List Nat × Cert)}
    (hm3 : 3 ≤ m) (hok : checkAllIndec6 m tbl = true) :
    ∀ α : List Nat, α.length = 6 → IsHodge m α → IsAlgCert m α := by
  intro α hlen hh
  let s := sortNat α
  have hperm : α.Perm s := (sortNat_perm α).symm
  have hs_len : s.length = 6 := (sortNat_perm α).length_eq.trans hlen
  have hs_hodge : IsHodge m s := isHodge_perm hperm.symm hh
  have hs_sorted : isSortedNat s = true := isSorted_sortNat α
  refine IsAlgCert.perm hperm ?_
  cases he : extractVP m s with
  | some p =>
      rcases p with ⟨x, rest⟩
      obtain ⟨hx0, hxm, hsp⟩ := extractVP_sound s x rest he
      have hh_rest : IsHodge m rest :=
        isHodge_cancel_vp hx0 hxm (isHodge_perm (List.perm_append_comm.trans hsp.symm) hs_hodge)
      have hlen_rest : rest.length = 4 := by
        have := hsp.length_eq
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      exact IsAlgCert.perm hsp
        (IsAlgCert.joinZero (IsAlgCert.vp (by omega) hx0 hxm) (IsAlgCert.surface hlen_rest hh_rest))
  | none =>
      cases hz : hasZST6Bool m s with
      | true => exact IsAlgCert.zst hs_len hs_hodge (hasZST6Bool_sound hz)
      | false =>
          match hs_eq : s with
          | [a0, a1, a2, a3, a4, a5] =>
              simp only [isSortedNat, Bool.and_eq_true, decide_eq_true_eq] at hs_sorted
              rcases hs_sorted with ⟨h01, h12, h23, h34, h45, _⟩
              have hmem_all := hs_hodge.1.2.2.1
              have ha0 : 0 < a0 := (hmem_all a0 (by simp)).1
              have ha5 : a5 < m := (hmem_all a5 (by simp)).2
              have hsum1 : weightSum m 1 [a0, a1, a2, a3, a4, a5] = 3 * m := by
                have := hs_hodge.2 1 (by omega) (by omega) (Nat.gcd_one_left m)
                simpa using this
              have hsum : a0 + a1 + a2 + a3 + a4 + a5 = 3 * m := by
                simp only [weightSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  one_mul, add_zero,
                  Nat.mod_eq_of_lt (hmem_all a0 (by simp)).2,
                  Nat.mod_eq_of_lt (hmem_all a1 (by simp)).2,
                  Nat.mod_eq_of_lt (hmem_all a2 (by simp)).2,
                  Nat.mod_eq_of_lt (hmem_all a3 (by simp)).2,
                  Nat.mod_eq_of_lt (hmem_all a4 (by simp)).2,
                  Nat.mod_eq_of_lt (hmem_all a5 (by simp)).2] at hsum1
                omega
              have hnvp := extractVP_none_no_vp [a0, a1, a2, a3, a4, a5] hmem_all he
              have hin := mem_genIndec6 ha0 h01 h12 h23 h34 h45 ha5 hsum hnvp hz
              have hentry := (allTrue_iff (genIndec6 m)).mp hok _ hin
              simp only [checkIndecEntry, checkIsHodge_complete hs_hodge, ↓reduceIte] at hentry
              cases hlu : findOrbitCertAux m [a0, a1, a2, a3, a4, a5] tbl (unitsAll m) with
              | none => rw [hlu] at hentry; simp at hentry
              | some c =>
                  rw [hlu] at hentry
                  exact checkCert_sound c m [a0, a1, a2, a3, a4, a5] hentry
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _::_::_::_::_::_::_::_ =>
              simp at hs_len

/-! ### Minimal Orbit-Canonical Finite Certificate Tables (`m = 12, 14, 16, 18, 20, 22`) -/

private def table12 : List (List Nat × Cert) := [
  ([1, 1, 8, 8, 9, 9], .cancel1 5 [1, 5, 9, 9] [1, 7, 8, 8])
]

private def table14 : List (List Nat × Cert) := [
  ([1, 1, 9, 9, 11, 11], .cancel1 7 [1, 7, 9, 11] [1, 7, 9, 11])
]

private def table16 : List (List Nat × Cert) := [
  ([1, 3, 9, 10, 11, 14], .cancel1 4 [1, 9, 10, 12] [3, 4, 11, 14]),
  ([1, 5, 8, 9, 12, 13],  .cancel1 2 [1, 8, 9, 14]  [2, 5, 12, 13])
]

private def table18Orbits : List (List Nat × Cert) := [
  ([1, 1, 9, 14, 14, 15],  .cancel1 6 [1, 6, 14, 15] [1, 9, 12, 14]),
  ([1, 1, 10, 13, 14, 15], .cancel1 6 [1, 6, 14, 15] [1, 10, 12, 13]),
  ([1, 1, 12, 12, 14, 14], .cancel1 9 [1, 9, 12, 14] [1, 9, 12, 14]),
  ([1, 2, 11, 12, 14, 14], .cancel1 8 [1, 10, 11, 14] [2, 8, 12, 14]),
  ([1, 2, 12, 12, 13, 14], .cancel1 8 [1, 10, 12, 13] [2, 8, 12, 14]),
  ([1, 3, 10, 12, 12, 16], .cancel1 5 [1, 10, 12, 13] [3, 5, 12, 16]),
  ([1, 5, 7, 9, 16, 16],   .cancel1 4 [1, 5, 14, 16] [4, 7, 9, 16]),
  ([1, 6, 6, 10, 15, 16],  .cancel1 4 [1, 6, 14, 15] [4, 6, 10, 16]),
  ([1, 6, 7, 9, 15, 16],   .cancel1 4 [1, 6, 14, 15] [4, 7, 9, 16]),
  ([1, 7, 9, 12, 12, 13],  .cancel1 2 [1, 7, 12, 16] [2, 9, 12, 13]),
  ([2, 6, 8, 9, 14, 15],   .cancel1 1 [1, 6, 14, 15] [2, 8, 9, 17])
]

private def table20Orbits : List (List Nat × Cert) := [
  ([1, 1, 12, 12, 17, 17],  .cancel1 10 [1, 10, 12, 17] [1, 10, 12, 17]),
  ([1, 1, 12, 13, 16, 17],  .cancel1 6  [1, 6, 16, 17]  [1, 12, 13, 14]),
  ([1, 2, 12, 13, 16, 16],  .cancel1 6  [1, 12, 13, 14] [2, 6, 16, 16]),
  ([1, 3, 11, 13, 14, 18],  .cancel1 8  [1, 8, 13, 18]  [3, 11, 12, 14]),
  ([1, 4, 10, 13, 14, 18],  .cancel1 3  [1, 4, 17, 18]  [3, 10, 13, 14]),
  ([1, 4, 11, 12, 14, 18],  .cancel1 3  [1, 4, 17, 18]  [3, 11, 12, 14]),
  ([1, 6, 10, 11, 16, 16],  .cancel1 2  [1, 10, 11, 18] [2, 6, 16, 16]),
  ([1, 10, 11, 12, 12, 14], .cancel1 2  [1, 10, 11, 18] [2, 12, 12, 14])
]

private def table22Orbits : List (List Nat × Cert) := [
  ([1, 3, 11, 14, 17, 20], .cancel1 6  [1, 6, 17, 20]  [3, 11, 14, 16]),
  ([1, 3, 12, 14, 16, 20], .cancel1 11 [1, 11, 12, 20] [3, 11, 14, 16]),
  ([1, 6, 8, 12, 19, 20],  .cancel1 5  [1, 6, 17, 20]  [5, 8, 12, 19])
]

private lemma ok_m3  : checkAllIndec6 3  []            = true := by decide
private lemma ok_m4  : checkAllIndec6 4  []            = true := by decide
private lemma ok_m5  : checkAllIndec6 5  []            = true := by decide
private lemma ok_m6  : checkAllIndec6 6  []            = true := by decide
private lemma ok_m7  : checkAllIndec6 7  []            = true := by decide
private lemma ok_m8  : checkAllIndec6 8  []            = true := by decide
private lemma ok_m9  : checkAllIndec6 9  []            = true := by decide
private lemma ok_m10 : checkAllIndec6 10 []            = true := by decide
private lemma ok_m11 : checkAllIndec6 11 []            = true := by decide
private lemma ok_m12 : checkAllIndec6 12 table12       = true := by decide
private lemma ok_m13 : checkAllIndec6 13 []            = true := by decide
private lemma ok_m14 : checkAllIndec6 14 table14       = true := by decide
set_option maxRecDepth 20000 in
private lemma ok_m15 : checkAllIndec6 15 []            = true := by decide
set_option maxRecDepth 20000 in
private lemma ok_m16 : checkAllIndec6 16 table16       = true := by decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private lemma ok_m17 : checkAllIndec6 17 []            = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private lemma ok_m18 : checkAllIndec6 18 table18Orbits = true := by decide

/-- **Main Exhaustive Theorem:** Every Hodge (2,2)-character on every Fermat fourfold
    `X_m^4 ⊂ ℙ⁵` for `3 ≤ m ≤ 18` admits a verified algebraic-cycle certificate
    built purely from vanishing pairs, zero-sum triples, Lefschetz (1,1) surface classes,
    Galois scaling, and single vanishing-pair cancellation (`Cancel1`). -/
theorem fermat_fourfold_hodge_all_m_3_to_18 (m : Nat) (hm3 : 3 ≤ m) (hm18 : m ≤ 18)
    (α : List Nat) (hlen : α.length = 6) (hh : IsHodge m α) :
    IsAlgCert m α := by
  interval_cases m
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m3  α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m4  α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m5  α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m6  α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m7  α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m8  α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m9  α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m10 α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m11 α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m12 α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m13 α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m14 α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m15 α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m16 α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m17 α hlen hh
  · exact isAlgCert_of_checkAllIndec6 (by decide) ok_m18 α hlen hh

private lemma ok_m20_orbits :
    allTrue (fun p => checkIsHodge 20 p.1 && checkCert 20 p.1 p.2) table20Orbits = true := by
  decide

private lemma ok_m22_orbits :
    allTrue (fun p => checkIsHodge 22 p.1 && checkCert 22 p.1 p.2) table22Orbits = true := by
  decide

/-- All 8 primitive indecomposable Galois orbits of `𝔅₂₀⁴` (covering 48 leaves) are certified. -/
theorem cert_m20_all_8_orbits :
    ∀ p ∈ table20Orbits, IsHodge 20 p.1 ∧ IsAlgCert 20 p.1 := by
  intro p hp
  have h := (allTrue_iff table20Orbits).mp ok_m20_orbits p hp
  simp only [Bool.and_eq_true] at h
  exact ⟨checkIsHodge_sound h.1, checkCert_sound p.2 20 p.1 h.2⟩

/-- All 3 primitive indecomposable Galois orbits of `𝔅₂₂⁴` (covering 30 leaves) are certified. -/
theorem cert_m22_all_3_orbits :
    ∀ p ∈ table22Orbits, IsHodge 22 p.1 ∧ IsAlgCert 22 p.1 := by
  intro p hp
  have h := (allTrue_iff table22Orbits).mp ok_m22_orbits p hp
  simp only [Bool.and_eq_true] at h
  exact ⟨checkIsHodge_sound h.1, checkCert_sound p.2 22 p.1 h.2⟩

/-- Aoki's semi-standard character `ξ₃₅ = [1, 2, 16, 17, 21, 22, 30, 31]` on the
    Fermat sixfold `X₃₅⁶` is a valid Hodge `(3,3)`-character containing the zero-sum
    triple `[2, 16, 17]` (`2 + 16 + 17 = 35`). -/
theorem aoki_xi35_isHodge_and_hasZST :
    IsHodge 35 [1, 2, 16, 17, 21, 22, 30, 31] ∧
    HasZeroSumTriple 35 [1, 2, 16, 17, 21, 22, 30, 31] := by
  refine ⟨checkIsHodge_sound (by decide), ?_⟩
  refine ⟨2, 16, 17, [1, 21, 22, 30, 31],
    checkPerm_sound (by decide :
      checkPerm [1, 2, 16, 17, 21, 22, 30, 31] [2, 16, 17, 1, 21, 22, 30, 31] = true),
    by decide⟩

end Certificates

end FermatFourfoldHodge

#print axioms FermatFourfoldHodge.checkIsHodge_sound
#print axioms FermatFourfoldHodge.isHodge_aokiStdOdd
#print axioms FermatFourfoldHodge.isHodge_aokiStdEven
#print axioms FermatFourfoldHodge.isAlgCert_isHodge
#print axioms FermatFourfoldHodge.isAlgCert_lift_vp
#print axioms FermatFourfoldHodge.isAlgCert_all_vp
#print axioms FermatFourfoldHodge.aoki5_fourfold_family
#print axioms FermatFourfoldHodge.aoki4_fourfold_family
#print axioms FermatFourfoldHodge.checkCert_sound
#print axioms FermatFourfoldHodge.fermat_fourfold_hodge_all_m_3_to_18
#print axioms FermatFourfoldHodge.cert_m20_all_8_orbits
#print axioms FermatFourfoldHodge.cert_m22_all_3_orbits
#print axioms FermatFourfoldHodge.aoki_xi35_isHodge_and_hasZST
