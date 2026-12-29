import Mathlib

/-!
# Monomial orbit bases and universal `G₇₂` sextic family for `cycle-hesse`

Matches the `QcrMonomials` interface for the `10`-parameter `G₇₂`-invariant
sextic family (`8` Fermat-tangent directions `E8`) and the `38`-dimensional
`(6, 26, 6)` target frame `(B6, B12, B18)`:
- `B6 5 = ![1, 2, 2, 1, 0, 0]` (`orbitPoly = A₇₇ = ∑ Xᵢ Yᵢ Xᵢ₊₁² Xᵢ₊₂²`);
- `B18 5 = ![3, 4, 4, 3, 2, 2]` (nonzero mod-7 Pfaffian witness orbit);
- `fermatPoint`: `e ∈ {0, 5} ↦ 1`, else `0`;
- `targetPointQ`: `e ∈ {0, 5, 9} ↦ 1`, `e = 8 ↦ 1/2`, else `0`.
-/

set_option autoImplicit false

namespace CycleHesse.Monomials

open MvPolynomial

abbrev Tuple := Fin 6 → ℕ
abbrev Exp6 := Tuple
abbrev Exp := Fin 6 →₀ ℕ

noncomputable def toExp (a : Tuple) : Exp :=
  Finsupp.equivFunOnFinite.symm a

theorem toExp_injective : Function.Injective toExp :=
  Finsupp.equivFunOnFinite.symm.injective

def totalDeg (a : Tuple) : ℕ :=
  a 0 + a 1 + a 2 + a 3 + a 4 + a 5

abbrev deg := totalDeg

def yParity (a : Tuple) : ℕ :=
  (a 3 + a 4 + a 5) % 2

def k4Even (a : Tuple) : Bool :=
  (a 0 + a 3) % 2 == 0 && (a 1 + a 4) % 2 == 0 && (a 2 + a 5) % 2 == 0

def g6Wt (a : Tuple) : ℕ :=
  (a 1 + 2 * a 2 + 2 * a 3 + 3 * a 4 + 4 * a 5) % 6

def fermatReduced (a : Tuple) : Bool :=
  a 0 ≤ 4 && a 1 ≤ 4 && a 2 ≤ 4 && a 3 ≤ 4 && a 4 ≤ 4 && a 5 ≤ 4

def mk6 (a0 a1 a2 b0 b1 b2 : ℕ) : Tuple :=
  ![a0, a1, a2, b0, b1, b2]

def cyc (a : Tuple) : Tuple :=
  mk6 (a 1) (a 2) (a 0) (a 4) (a 5) (a 3)

theorem cyc_cyc_cyc (a : Tuple) : cyc (cyc (cyc a)) = a := by
  ext i; fin_cases i <;> rfl

def orbitList (a : Tuple) : List Tuple :=
  [a, cyc a, cyc (cyc a)]

def orbitFinset (a : Tuple) : Finset Tuple :=
  {a, cyc a, cyc (cyc a)}

theorem orbitList_toFinset (a : Tuple) : (orbitList a).toFinset = orbitFinset a := by
  simp [orbitList, orbitFinset]

/-- The `6` `B6` target-sector orbit representatives (`h^{3,1} = 6`). -/
def B6 : Fin 6 → Tuple :=
  ![mk6 0 0 1 0 2 3,
    mk6 0 0 1 4 0 1,
    mk6 0 0 3 2 0 1,
    mk6 0 1 2 0 3 0,
    mk6 0 2 1 0 2 1,
    mk6 1 2 2 1 0 0]

/-- The `26` `B12` middle-layer orbit representatives (`h^{2,2} = 26`). -/
def B12 : Fin 26 → Tuple :=
  ![mk6 0 0 3 4 2 3, mk6 0 1 2 4 1 4, mk6 0 1 4 2 1 4, mk6 0 1 4 4 3 0,
    mk6 0 2 1 2 4 3, mk6 0 2 3 0 4 3, mk6 0 2 3 4 2 1, mk6 0 3 2 0 3 4,
    mk6 0 3 2 4 1 2, mk6 0 3 4 2 1 2, mk6 0 4 1 2 4 1, mk6 0 4 1 4 0 3,
    mk6 0 4 3 0 4 1, mk6 0 4 3 2 0 3, mk6 1 1 3 3 3 1, mk6 1 2 2 3 2 2,
    mk6 1 2 4 1 2 2, mk6 1 3 3 1 1 3, mk6 1 4 2 1 0 4, mk6 1 4 2 3 2 0,
    mk6 1 4 4 1 2 0, mk6 2 2 3 0 2 3, mk6 2 2 3 4 0 1, mk6 2 3 4 0 3 0,
    mk6 2 4 3 0 2 1, mk6 3 4 4 1 0 0]

/-- The `6` `B18` top-layer orbit representatives (`h^{1,3} = 6`). -/
def B18 : Fin 6 → Tuple :=
  ![mk6 0 3 4 4 3 4,
    mk6 1 2 4 3 4 4,
    mk6 1 4 4 3 4 2,
    mk6 2 3 4 4 1 4,
    mk6 2 4 3 2 4 3,
    mk6 3 4 4 3 2 2]

/-- The `8` Fermat-tangent `G₇₂`-invariant sextic deformation orbits. -/
def E8 : Fin 8 → Tuple :=
  ![mk6 0 0 0 2 2 2,
    mk6 0 0 2 0 2 2,
    mk6 0 0 2 4 0 0,
    mk6 0 0 4 2 0 0,
    mk6 0 1 1 0 1 3,
    mk6 0 2 2 0 2 0,
    mk6 0 3 1 0 1 1,
    mk6 2 2 2 0 0 0]

/-- All `10` `G₇₂`-invariant degree-6 sextic orbits (including `∑ Xᵢ⁶` and `∑ Yᵢ⁶`). -/
def E10 : Fin 10 → Tuple :=
  ![mk6 0 0 0 0 0 6,
    mk6 0 0 0 2 2 2,
    mk6 0 0 2 0 2 2,
    mk6 0 0 2 4 0 0,
    mk6 0 0 4 2 0 0,
    mk6 0 0 6 0 0 0,
    mk6 0 1 1 0 1 3,
    mk6 0 2 2 0 2 0,
    mk6 0 3 1 0 1 1,
    mk6 2 2 2 0 0 0]

def tangentIdx : Fin 8 → Fin 10 :=
  ![1, 2, 3, 4, 6, 7, 8, 9]

theorem E10_tangentIdx : ∀ m, E10 (tangentIdx m) = E8 m := by decide +kernel
theorem tangentIdx_injective : Function.Injective tangentIdx := by decide +kernel

abbrev Label := Fin 6 ⊕ Fin 26 ⊕ Fin 6

def labelTuple : Label → Tuple
  | Sum.inl i => B6 i
  | Sum.inr (Sum.inl j) => B12 j
  | Sum.inr (Sum.inr k) => B18 k

def labelPole : Label → ℕ
  | Sum.inl _ => 2
  | Sum.inr (Sum.inl _) => 3
  | Sum.inr (Sum.inr _) => 4

theorem B6_valid :
    ∀ i : Fin 6, totalDeg (B6 i) = 6 ∧ yParity (B6 i) = 1 ∧ k4Even (B6 i) = true ∧
      g6Wt (B6 i) = 2 ∧ fermatReduced (B6 i) = true := by decide +kernel

theorem B12_valid :
    ∀ i : Fin 26, totalDeg (B12 i) = 12 ∧ yParity (B12 i) = 1 ∧ k4Even (B12 i) = true ∧
      g6Wt (B12 i) = 2 ∧ fermatReduced (B12 i) = true := by decide +kernel

theorem B18_valid :
    ∀ i : Fin 6, totalDeg (B18 i) = 18 ∧ yParity (B18 i) = 1 ∧ k4Even (B18 i) = true ∧
      g6Wt (B18 i) = 2 ∧ fermatReduced (B18 i) = true := by decide +kernel

theorem E8_valid :
    ∀ i : Fin 8, totalDeg (E8 i) = 6 ∧ yParity (E8 i) = 0 ∧ k4Even (E8 i) = true ∧
      g6Wt (E8 i) = 0 ∧ fermatReduced (E8 i) = true := by decide +kernel

theorem E10_valid :
    ∀ i : Fin 10, totalDeg (E10 i) = 6 ∧ yParity (E10 i) = 0 ∧ k4Even (E10 i) = true ∧
      g6Wt (E10 i) = 0 := by decide +kernel

theorem B6_source_index : B6 5 = ![1, 2, 2, 1, 0, 0] := by decide +kernel
theorem B18_witness_index : B18 5 = ![3, 4, 4, 3, 2, 2] := by decide +kernel

noncomputable def orbitPoly (R : Type*) [CommRing R] (a : Tuple) : MvPolynomial (Fin 6) R :=
  ∑ b ∈ orbitFinset a, MvPolynomial.monomial (toExp b) 1

theorem orbitPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : Tuple) :
    MvPolynomial.map f (orbitPoly R a) = orbitPoly S a := by
  simp [orbitPoly, map_sum]

/-- Universal `10`-parameter `G₇₂`-invariant sextic over `R[t₀, …, t₉]`. -/
noncomputable def universalF (R : Type*) [CommRing R] :
    MvPolynomial (Fin 6) (MvPolynomial (Fin 10) R) :=
  ∑ e : Fin 10, MvPolynomial.C (MvPolynomial.X e) * orbitPoly (MvPolynomial (Fin 10) R) (E10 e)

/-- Fermat sextic `∑ i, X i ^ 6` over `R`. -/
noncomputable def fermatF (R : Type*) [CommRing R] : MvPolynomial (Fin 6) R :=
  ∑ i : Fin 6, MvPolynomial.X i ^ 6

/-- Parameter specialization hitting `fermatF R` (`e = 0` gives `∑ Yᵢ⁶`, `e = 5` gives `∑ Xᵢ⁶`). -/
def fermatPoint (R : Type*) [CommRing R] (e : Fin 10) : R :=
  if e = 0 ∨ e = 5 then 1 else 0

/-- Rational parameter point hitting the protected `#77 cycle-hesse` target sextic `F`. -/
def targetPointQ : Fin 10 → ℚ := fun e =>
  if e = 0 ∨ e = 5 ∨ e = 9 then 1
  else if e = 8 then 1 / 2
  else 0


private lemma toExp_single_six (i : Fin 6) (a : Tuple)
    (h : ∀ k : Fin 6, a k = if k = i then 6 else 0) :
    toExp a = Finsupp.single i 6 := by
  ext k
  simpa [toExp, Finsupp.single_apply, eq_comm] using h k

theorem map_universalF_fermat (R : Type*) [CommRing R] :
    MvPolynomial.map (MvPolynomial.eval (fermatPoint R)) (universalF R) = fermatF R := by
  simp only [universalF, fermatF, map_sum, map_mul, map_C, orbitPoly_map, eval_X, fermatPoint]
  have hsub : ({0, 5} : Finset (Fin 10)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by decide)]
    simp only [true_or, or_true, ↓reduceIte, map_one, one_mul]
    have h0 : orbitPoly R (E10 0) = X 5 ^ 6 + X 4 ^ 6 + X 3 ^ 6 := by
      simp only [orbitPoly, orbitFinset, E10, cyc, mk6]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [toExp_single_six 5 _ (by decide), toExp_single_six 4 _ (by decide),
          toExp_single_six 3 _ (by decide)]
      simp only [← X_pow_eq_monomial]; ring
    have h5 : orbitPoly R (E10 5) = X 2 ^ 6 + X 1 ^ 6 + X 0 ^ 6 := by
      simp only [orbitPoly, orbitFinset, E10, cyc, mk6]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [toExp_single_six 2 _ (by decide), toExp_single_six 1 _ (by decide),
          toExp_single_six 0 _ (by decide)]
      simp only [← X_pow_eq_monomial]; ring
    rw [h0, h5, Fin.sum_univ_six]
    ring
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hx.1, hx.2]


@[simp] theorem toExp_apply (a : Tuple) (i : Fin 6) : toExp a i = a i := rfl

theorem B6_deg (i : Fin 6) : totalDeg (B6 i) = 6 := (B6_valid i).1
theorem B12_deg (i : Fin 26) : totalDeg (B12 i) = 12 := (B12_valid i).1
theorem B18_deg (i : Fin 6) : totalDeg (B18 i) = 18 := (B18_valid i).1
theorem E8_deg (i : Fin 8) : totalDeg (E8 i) = 6 := (E8_valid i).1

theorem B6_le_four : ∀ i k, B6 i k ≤ 4 := by decide +kernel
theorem B12_le_four : ∀ i k, B12 i k ≤ 4 := by decide +kernel
theorem B18_le_four : ∀ i k, B18 i k ≤ 4 := by decide +kernel

theorem labelTuple_le_four (s : Label) (k : Fin 6) : labelTuple s k ≤ 4 := by
  rcases s with a | (b | c)
  · exact B6_le_four a k
  · exact B12_le_four b k
  · exact B18_le_four c k

theorem labelTuple_not_mem_orbit : ∀ u s : Label, u ≠ s →
    labelTuple u ∉ orbitFinset (labelTuple s) := by decide +kernel

noncomputable def orbitMult (E X Y : Tuple) : ℕ :=
  ((orbitFinset E ×ˢ orbitFinset X).filter (fun p => p.1 + p.2 = Y)).card

noncomputable def upMult (m : Fin 8) (a : Fin 6) (b : Fin 26) : ℕ :=
  orbitMult (E8 m) (B6 a) (B12 b)

noncomputable def dnMult (m : Fin 8) (b : Fin 26) (c : Fin 6) : ℕ :=
  orbitMult (E8 m) (B12 b) (B18 c)


def pairedEven (a : Tuple) : Prop :=
  (a 0 + a 3) % 2 = 0 ∧ (a 1 + a 4) % 2 = 0 ∧ (a 2 + a 5) % 2 = 0

instance (a : Tuple) : Decidable (pairedEven a) := by
  unfold pairedEven; infer_instance

def toList6 (a : Tuple) : List ℕ := [a 0, a 1, a 2, a 3, a 4, a 5]

theorem toList6_injective : Function.Injective toList6 := by
  intro a b h
  simp only [toList6, List.cons.injEq, and_true] at h
  funext i
  fin_cases i <;> tauto

def minTuple (a b : Tuple) : Tuple :=
  if toList6 a ≤ toList6 b then a else b

private theorem minTuple_comm (a b : Tuple) : minTuple a b = minTuple b a := by
  unfold minTuple
  rcases le_total (toList6 a) (toList6 b) with h1 | h2
  · by_cases h2' : toList6 b ≤ toList6 a
    · simp [h1, h2', toList6_injective (le_antisymm h1 h2')]
    · simp [h1, h2']
  · by_cases h1' : toList6 a ≤ toList6 b
    · simp [h1', h2, toList6_injective (le_antisymm h1' h2)]
    · simp [h1', h2]

private theorem toList6_minTuple (a b : Tuple) :
    toList6 (minTuple a b) = min (toList6 a) (toList6 b) := by
  unfold minTuple
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

private theorem minTuple_assoc (a b c : Tuple) :
    minTuple (minTuple a b) c = minTuple a (minTuple b c) :=
  toList6_injective (by simp only [toList6_minTuple, min_assoc])

def canonical (t : Tuple) : Tuple :=
  minTuple t (minTuple (cyc t) (cyc (cyc t)))

theorem canonical_cyc (t : Tuple) : canonical (cyc t) = canonical t := by
  unfold canonical
  rw [cyc_cyc_cyc, minTuple_comm (cyc (cyc t)) t, ← minTuple_assoc,
      minTuple_comm (cyc t) t, minTuple_assoc]

theorem canonical_of_mem {a t : Tuple} (h : a ∈ orbitFinset t) : canonical a = canonical t := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · rfl
  · exact canonical_cyc t
  · rw [canonical_cyc, canonical_cyc]

end CycleHesse.Monomials
