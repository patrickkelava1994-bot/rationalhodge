/-!
PrimeSymmetryTracks.lean

A small Lean overlay for the two prime-modulus tracks.

Run from the root of `rationalhodge` (where FermatFourfoldHodge.lean lives):
  lake env lean PrimeSymmetryTracks.lean

Track A extracts the centred-residue equation from the existing Shioda
`IsHodge` definition.  This is the exact bridge to the odd multiplicity
operator; the remaining uniform step is nonvanishing/injectivity of its
prime Fourier eigenvalues.

Track B records the Burnside count for triples of labels in
(F_p^*/{+1,-1}) under Galois scaling.
-/
import FermatFourfoldHodge

namespace PrimeSymmetryTracks

open FermatFourfoldHodge

/-- The centred least-positive residue, scaled by two to stay integral. -/
def centeredResidue (m n : Nat) : Int :=
  2 * Int.ofNat (n % m) - Int.ofNat m

/-- Sum of centred residues over a Shioda character. -/
def centeredWeight (m t : Nat) : List Nat → Int
  | [] => 0
  | a :: as => centeredResidue m (t * a) + centeredWeight m t as

/-- Exact conversion from the existing natural-valued Shioda weight to the
    centred integer-valued weight. -/
theorem centeredWeight_eq (m t : Nat) (α : List Nat) :
    centeredWeight m t α =
      2 * (FermatFourfoldHodge.weightSum m t α : Int) -
        (α.length : Int) * (m : Int) := by
  induction α with
  | nil =>
      simp [centeredWeight, FermatFourfoldHodge.weightSum]
  | cons a as ih =>
      simp only [centeredWeight, FermatFourfoldHodge.weightSum,
        List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]
      simp [centeredResidue]
      push_cast
      ring

/-- A length-six Shioda Hodge character has zero centred weight at every
    unit.  This is the equation used by the prime odd-Fourier operator. -/
theorem isHodge_centeredWeight_zero
    {m : Nat} {α : List Nat}
    (h : IsHodge m α) (hlen : α.length = 6)
    (t : Nat) (ht0 : 0 < t) (htm : t < m) (ht : Nat.gcd t m = 1) :
    centeredWeight m t α = 0 := by
  have hw := h.2 t ht0 htm ht
  have hw' : FermatFourfoldHodge.weightSum m t α = 3 * m := by
    simpa [hlen] using hw
  rw [centeredWeight_eq, hlen, hw']
  norm_num

/-- If a six-character is written as a four-character followed by one
    complementary pair, then its certificate follows from the surface
    generator and the vanishing-pair generator. -/
theorem pair_tail_isAlgCert
    {m x : Nat} {β : List Nat}
    (hm : 2 ≤ m) (hx0 : 0 < x) (hxm : x < m)
    (hlen : β.length = 4)
    (h : IsHodge m (β ++ [x, m - x])) :
    IsAlgCert m (β ++ [x, m - x]) := by
  have hβ : IsHodge m β := isHodge_cancel_vp hx0 hxm h
  exact IsAlgCert.joinZero
    (IsAlgCert.surface hlen hβ)
    (IsAlgCert.vp hm hx0 hxm)

/-- Number of unordered triples with repetition from `h` projective pair
    labels.  These are the six-entry characters after complementary pairing. -/
def pairTripleCount (h : Nat) : Nat := Nat.choose (h + 2) 3

/-- Burnside numerator for translation orbits of three-element multisets
    in the cyclic group of order `h`.  Besides the identity, only elements
    of order three can fix a multiset of cardinality three. -/
def pairTripleOrbitNumerator (h : Nat) : Nat :=
  pairTripleCount h + if 3 ∣ h then 2 * (h / 3) else 0

/-- The Burnside orbit count, expressed as the integer quotient. -/
def pairTripleOrbitCount (h : Nat) : Nat :=
  pairTripleOrbitNumerator h / h

/-- Small exact orbit-count checks matching the Python scanner. -/
example : pairTripleOrbitCount 1 = 1 := by norm_num [pairTripleOrbitCount,
  pairTripleOrbitNumerator, pairTripleCount]
example : pairTripleOrbitCount 2 = 2 := by norm_num [pairTripleOrbitCount,
  pairTripleOrbitNumerator, pairTripleCount]
example : pairTripleOrbitCount 3 = 4 := by norm_num [pairTripleOrbitCount,
  pairTripleOrbitNumerator, pairTripleCount]
example : pairTripleOrbitCount 5 = 7 := by norm_num [pairTripleOrbitCount,
  pairTripleOrbitNumerator, pairTripleCount]
example : pairTripleOrbitCount 6 = 10 := by norm_num [pairTripleOrbitCount,
  pairTripleOrbitNumerator, pairTripleCount]
example : pairTripleOrbitCount 8 = 15 := by norm_num [pairTripleOrbitCount,
  pairTripleOrbitNumerator, pairTripleCount]
example : pairTripleOrbitCount 9 = 19 := by norm_num [pairTripleOrbitCount,
  pairTripleOrbitNumerator, pairTripleCount]
example : pairTripleOrbitCount 11 = 26 := by norm_num [pairTripleOrbitCount,
  pairTripleOrbitNumerator, pairTripleCount]
example : pairTripleOrbitCount 14 = 40 := by norm_num [pairTripleOrbitCount,
  pairTripleOrbitNumerator, pairTripleCount]
example : pairTripleOrbitCount 15 = 46 := by norm_num [pairTripleOrbitCount,
  pairTripleOrbitNumerator, pairTripleCount]
example : pairTripleOrbitCount 18 = 64 := by norm_num [pairTripleOrbitCount,
  pairTripleOrbitNumerator, pairTripleCount]
example : pairTripleOrbitCount 20 = 77 := by norm_num [pairTripleOrbitCount,
  pairTripleOrbitNumerator, pairTripleCount]
example : pairTripleOrbitCount 21 = 85 := by norm_num [pairTripleOrbitCount,
  pairTripleOrbitNumerator, pairTripleCount]

#print axioms centeredWeight_eq
#print axioms isHodge_centeredWeight_zero
#print axioms pair_tail_isAlgCert

end PrimeSymmetryTracks
