module

public import Mathlib
public import HodgeConjecture.FiniteSearchReduction

public section

/-!
# Totient-weighted Kalmár shells and parity monodromy

This module joins two existing pieces of the project:

* `HodgeConjecture.FiniteReduction.shiodaCutoff`, the Euler-totient finite
  search boundary `2 * (Nat.totient m - 1)`;
* the totient-weighted Kalmár recurrence
      K_phi(1) = 1,
      K_phi(n) = sum_{d | n, d > 1} phi(d) K_phi(n/d).

The new deformation parameter `twist` weights each added factor.  `twist = 1`
recovers the unsigned recurrence; `twist = -1` records the parity of the
number of factors.  The latter is a two-sheet state, represented below by a
Boolean monodromy which is invisible to the projected view.

The finite (2,3)-grid is checked exactly.  The file does not claim that the
finite grid proves the infinite recurrence or that the conditional
finite-search reduction in `FiniteSearchReduction.lean` has acquired its
missing decomposition/combine hypotheses.
-/

namespace HodgeConjecture.TotientSeashell

/-- The existing Euler-totient cutoff used by the finite-search reduction. -/
def shiodaCutoff (m : Nat) : Nat :=
  HodgeConjecture.FiniteReduction.shiodaCutoff m

theorem shiodaCutoff_even (m : Nat) : Even (shiodaCutoff m) := by
  refine ⟨Nat.totient m - 1, ?_⟩
  rfl

theorem shiodaCutoff_small_values :
    shiodaCutoff 3 = 2 ∧ shiodaCutoff 4 = 2 ∧
    shiodaCutoff 5 = 6 ∧ shiodaCutoff 6 = 2 := by
  exact HodgeConjecture.FiniteReduction.shiodaCutoff_small_degrees

/-- Along prime moduli the totient cutoff is exactly linear: 2(p - 2). -/
theorem shiodaCutoff_prime {p : Nat} (hp : p.Prime) :
    shiodaCutoff p = 2 * (p - 2) := by
  change 2 * (Nat.totient p - 1) = 2 * (p - 2)
  rw [Nat.totient_prime hp]
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-- For prime p >= 4, the proposed search cutoff is at least p itself. -/
theorem shiodaCutoff_prime_ge {p : Nat} (hp : p.Prime) (hp4 : 4 ≤ p) :
    p ≤ shiodaCutoff p := by
  rw [shiodaCutoff_prime hp]
  omega

/-- Divisors which contribute a new factor to the Kalmár recurrence. -/
def divisorShell (n : Nat) : Finset Nat :=
  (Finset.range (n + 1)).filter (fun d => 1 < d ∧ d ∣ n)

/-- One step of the factor-depth-twisted totient recurrence. -/
def weightedTotientStep (twist : Int) (K : Nat → Int) (n : Nat) : Int :=
  ∑ d ∈ divisorShell n,
    twist * (Nat.totient d : Int) * K (n / d)

/-- An exact recurrence certificate.  `twist = 1` is the Kalmár function;
`twist = -1` assigns a minus sign whenever one more factor is prepended. -/
structure WeightedTotientCertificate (twist : Int) where
  value : Nat → Int
  atZero : value 0 = 0
  atOne : value 1 = 1
  recurrence : ∀ n, 1 < n → value n = weightedTotientStep twist value n

/-- The recurrence determines at most one sequence for a fixed twist. -/
theorem WeightedTotientCertificate.unique
    {twist : Int} (A B : WeightedTotientCertificate twist) :
    A.value = B.value := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn0 : n = 0
      · subst n
        exact A.atZero.trans B.atZero.symm
      · by_cases hn1 : n = 1
        · subst n
          exact A.atOne.trans B.atOne.symm
        · have hn : 1 < n := by omega
          rw [A.recurrence n hn, B.recurrence n hn]
          unfold weightedTotientStep
          apply Finset.sum_congr rfl
          intro d hd
          have hmem : d ∈ divisorShell n := hd
          have hfilter :
              d ∈ (Finset.range (n + 1)).filter (fun d => 1 < d ∧ d ∣ n) := by
            simpa [divisorShell] using hmem
          have hparts := Finset.mem_filter.mp hfilter
          have hdgt : 1 < d := hparts.2.1
          have hlt : n / d < n := Nat.div_lt_self (by omega) hdgt
          exact congrArg
            (fun z : Int => twist * (Nat.totient d : Int) * z)
            (ih (n / d) hlt)

/-- Rational even-depth component recovered from the unsigned and
alternating-depth certificates. -/
def evenDepthPart (Kplus Kminus : Nat → Int) (n : Nat) : Rat :=
  ((Kplus n : Rat) + (Kminus n : Rat)) / 2

/-- Rational odd-depth component recovered from the unsigned and
alternating-depth certificates. -/
def oddDepthPart (Kplus Kminus : Nat → Int) (n : Nat) : Rat :=
  ((Kplus n : Rat) - (Kminus n : Rat)) / 2

theorem unsigned_reconstructs_from_parity_parts
    (Kplus Kminus : Nat → Int) (n : Nat) :
    (Kplus n : Rat) =
      evenDepthPart Kplus Kminus n + oddDepthPart Kplus Kminus n := by
  simp [evenDepthPart, oddDepthPart]
  ring

theorem alternating_reconstructs_from_parity_parts
    (Kplus Kminus : Nat → Int) (n : Nat) :
    (Kminus n : Rat) =
      evenDepthPart Kplus Kminus n - oddDepthPart Kplus Kminus n := by
  simp [evenDepthPart, oddDepthPart]
  ring

/-- The finite 5-by-5 table shipped with `euler_totient_kalmar_k3.py`.
Rows are powers of 2; columns are powers of 3. -/
def kphi23Rows : List (List Nat) :=
  [ [1, 2, 10, 50, 250]
  , [1, 6, 38, 230, 1350]
  , [3, 22, 158, 1062, 6830]
  , [9, 78, 622, 4558, 31598]
  , [27, 270, 2358, 18622, 137766]
  ]

def kphi23 (i j : Nat) : Nat :=
  (kphi23Rows.getD i []).getD j 0

/-- Divisor recurrence restricted to the exponent grid `2^i * 3^j`.
The pair `(a,b) = (0,0)` is omitted because it contributes no new factor. -/
def totientGridStep (K : Nat → Nat → Nat) (i j : Nat) : Nat :=
  ∑ a ∈ Finset.range (i + 1),
    ∑ b ∈ Finset.range (j + 1),
      if 0 < a + b then
        Nat.totient (2 ^ a * 3 ^ b) * K (i - a) (j - b)
      else 0

theorem kphi23_origin : kphi23 0 0 = 1 := by
  rfl

/-- All 24 non-origin cells of the stored `(2,3)` table satisfy the exact
Euler-totient divisor recurrence.  This is a kernel-checkable finite
certificate, not an extrapolation to all exponents. -/
theorem kphi23_finite_recurrence
    (i j : Nat) (hi : i ≤ 4) (hj : j ≤ 4) (hpos : 0 < i + j) :
    kphi23 i j = totientGridStep kphi23 i j := by
  interval_cases i <;> interval_cases j <;>
    norm_num [kphi23, kphi23Rows, totientGridStep, Nat.totient] at *

/-- Exchange-axis defect: it measures the handedness of the `(2,3)` grid. -/
def axisDefect (K : Nat → Nat → Int) (i j : Nat) : Int :=
  K i j - K j i

theorem axisDefect_diagonal (K : Nat → Nat → Int) (i : Nat) :
    axisDefect K i i = 0 := by
  simp [axisDefect]

theorem axisDefect_antisymmetric (K : Nat → Nat → Int) (i j : Nat) :
    axisDefect K j i = -axisDefect K i j := by
  simp [axisDefect]
  ring

def kphi23Int (i j : Nat) : Int := (kphi23 i j : Int)

theorem kphi23_axis_defect_0_1 : axisDefect kphi23Int 0 1 = 1 := by
  norm_num [axisDefect, kphi23Int, kphi23, kphi23Rows]

theorem kphi23_axis_defect_1_2 : axisDefect kphi23Int 1 2 = 16 := by
  norm_num [axisDefect, kphi23Int, kphi23, kphi23Rows]

/-- The reflection-odd part of a finite combinatorial profile. -/
def reflectionOdd {α : Type*} (f : α → Rat) (ι : α → α) (x : α) : Rat :=
  (f x - f (ι x)) / 2

/-- The reflection-even part of a finite combinatorial profile. -/
def reflectionEven {α : Type*} (f : α → Rat) (ι : α → α) (x : α) : Rat :=
  (f x + f (ι x)) / 2

theorem reflection_even_plus_odd
    {α : Type*} (f : α → Rat) (ι : α → α) (x : α) :
    f x = reflectionEven f ι x + reflectionOdd f ι x := by
  simp [reflectionEven, reflectionOdd]
  ring

theorem reflectionOdd_zero_iff
    {α : Type*} (f : α → Rat) (ι : α → α) :
    (∀ x, reflectionOdd f ι x = 0) ↔ ∀ x, f x = f (ι x) := by
  constructor
  · intro h x
    have hx := h x
    simp [reflectionOdd] at hx
    linarith
  · intro h x
    simp [reflectionOdd, h x]

theorem reflectionEven_invariant
    {α : Type*} (f : α → Rat) (ι : α → α)
    (hι : Function.Involutive ι) (x : α) :
    reflectionEven f ι (ι x) = reflectionEven f ι x := by
  simp [reflectionEven, hι x] <;> ring

theorem reflectionOdd_antisymmetric
    {α : Type*} (f : α → Rat) (ι : α → α)
    (hι : Function.Involutive ι) (x : α) :
    reflectionOdd f ι (ι x) = -reflectionOdd f ι x := by
  simp [reflectionOdd, hι x]
  ring

/-- Abstract seashell cover: `view` forgets an internal sheet, while `turn`
swaps the two points in each visible fibre. The signed observable records
which side is currently the hidden doorway. -/
structure SeashellCover (E V : Type*) where
  nonempty : Nonempty E
  view : E → V
  turn : E → E
  turn_involutive : ∀ e, turn (turn e) = e
  turn_free : ∀ e, turn e ≠ e
  view_invariant : ∀ e, view (turn e) = view e
  /-- Each visible fibre consists of exactly one two-point turn orbit. -/
  fiber_exact : ∀ e₁ e₂, view e₁ = view e₂ ↔ e₂ = e₁ ∨ e₂ = turn e₁
  /-- A signed orientation/wall-door observable on the hidden sheet. -/
  asymmetry : E → Int
  asymmetry_turn : ∀ e, asymmetry (turn e) = -asymmetry e
  asymmetry_nonzero : ∀ e, asymmetry e ≠ 0

theorem hidden_sheet_same_view {E V : Type*} (S : SeashellCover E V) :
    ∃ e, S.view (S.turn e) = S.view e ∧ S.turn e ≠ e := by
  obtain ⟨e⟩ := S.nonempty
  exact ⟨e, S.view_invariant e, S.turn_free e⟩

theorem hidden_asymmetry_flips {E V : Type*} (S : SeashellCover E V) (e : E) :
    S.asymmetry (S.turn e) = -S.asymmetry e :=
  S.asymmetry_turn e

/-- One factor toggles the hidden parity sheet. -/
def factorTurn (s : Bool) : Bool := !s

theorem factorTurn_involutive : Function.Involutive factorTurn := by
  intro s
  cases s <;> rfl

theorem factorTurn_nontrivial (s : Bool) : factorTurn s ≠ s := by
  cases s <;> decide

/-- Concrete two-sheet seashell: the visible projection is constant, while a
turn flips the hidden Boolean sheet. -/
def paritySeashell : SeashellCover (Bool × Unit) Unit where
  nonempty := ⟨(false, ())⟩
  view := fun _ => ()
  turn := fun s => (factorTurn s.1, s.2)
  turn_involutive := by
    intro s
    cases s with
    | mk b u => cases b <;> rfl
  turn_free := by
    intro s
    cases s with
    | mk b u => cases b <;> simp [factorTurn]
  view_invariant := by
    intro s
    rfl
  fiber_exact := by
    intro e₁ e₂
    rcases e₁ with ⟨b₁, u₁⟩
    rcases e₂ with ⟨b₂, u₂⟩
    cases b₁ <;> cases b₂ <;> simp [factorTurn]
  asymmetry := fun s => if s.1 then -1 else 1
  asymmetry_turn := by
    intro s
    cases s with
    | mk b u => cases b <;> norm_num [factorTurn]
  asymmetry_nonzero := by
    intro s
    cases s with
    | mk b u => cases b <;> norm_num

theorem paritySeashell_has_hidden_door :
    ∃ e, paritySeashell.view (paritySeashell.turn e) = paritySeashell.view e ∧
      paritySeashell.turn e ≠ e := by
  exact hidden_sheet_same_view paritySeashell

#print axioms WeightedTotientCertificate.unique
#print axioms kphi23_finite_recurrence
#print axioms reflectionOdd_zero_iff
#print axioms paritySeashell_has_hidden_door

end HodgeConjecture.TotientSeashell
