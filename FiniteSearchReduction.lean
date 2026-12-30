module

public import Mathlib.Data.Nat.Totient

public section

/-!
An abstract, kernel-checkable form of the finite-base-to-all-dimensions
strategy used by the Fermat character development.

This module does not instantiate the search, decomposition, or certificate
rules for Hodge classes. It makes those obligations explicit so that a finite
Boolean audit cannot be mistaken for an all-dimensional theorem by itself.
-/
namespace HodgeConjecture.FiniteReduction

/-- Shioda's proposed finite dimension cutoff for a fixed Fermat degree. -/
def shiodaCutoff (m : Nat) : Nat :=
  2 * (Nat.totient m - 1)

/-- Boolean conjunction over a finite candidate list. -/
def allBool {α : Type*} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allBool p xs

private theorem allBool_of_mem {α : Type*} (p : α → Bool) :
    ∀ {xs : List α} {x : α}, allBool p xs = true → x ∈ xs → p x = true := by
  intro xs
  induction xs with
  | nil =>
      intro x _ hmem
      simp at hmem
  | cons y ys ih =>
      intro x hcheck hmem
      simp only [allBool, Bool.and_eq_true, List.mem_cons] at hcheck hmem
      rcases hcheck with ⟨hy, htail⟩
      rcases hmem with rfl | hmem
      · exact hy
      · exact ih htail hmem

/--
Data needed to turn a finite Boolean audit into an all-dimensions certificate
theorem. `decomposes` must encode a mathematically sound dimension-lowering
rule; `combine` must reconstruct a certificate for the original object.
-/
structure FiniteSearchSystem
    (State : Nat → Type*)
    (Hodge : ∀ n, State n → Prop)
    (Certified : ∀ n, State n → Prop)
    (decomposes : ∀ {n}, State n → (i j : Nat) → State i → State j → Prop)
    (cutoff : Nat) where
  candidates : (n : Nat) → List (State n)
  candidates_complete : ∀ {n} (x : State n), Hodge n x → x ∈ candidates n
  check : ∀ n, State n → Bool
  check_sound : ∀ {n} {x : State n}, check n x = true → Certified n x
  base_search : ∀ n, n ≤ cutoff → allBool (check n) (candidates n) = true
  split_high : ∀ {n} (x : State n), cutoff < n → Hodge n x →
    ∃ (i j : Nat) (x₁ : State i) (x₂ : State j),
      i < n ∧ j < n ∧ Hodge i x₁ ∧ Hodge j x₂ ∧ decomposes x i j x₁ x₂
  combine : ∀ {n i j} {x : State n} {x₁ : State i} {x₂ : State j},
    decomposes x i j x₁ x₂ →
    Certified i x₁ → Certified j x₂ → Certified n x

namespace FiniteSearchSystem

/-- Every target object is certified if the finite base audit and descent
rules are complete and sound. -/
theorem all_certified
    {State : Nat → Type*}
    {Hodge : ∀ n, State n → Prop}
    {Certified : ∀ n, State n → Prop}
    {decomposes : ∀ {n}, State n → (i j : Nat) → State i → State j → Prop}
    {cutoff : Nat}
    (S : FiniteSearchSystem State Hodge Certified decomposes cutoff) :
    ∀ n (x : State n), Hodge n x → Certified n x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro x hx
      by_cases hbase : n ≤ cutoff
      · have hmem := S.candidates_complete x hx
        have hall := S.base_search n hbase
        have hcheck := allBool_of_mem (S.check n) hall hmem
        exact S.check_sound hcheck
      · have hlarge : cutoff < n := Nat.lt_of_not_ge hbase
        obtain ⟨i, j, x₁, x₂, hi, hj, hx₁, hx₂, hsplit⟩ :=
          S.split_high x hlarge hx
        exact S.combine hsplit (ih i hi x₁ hx₁) (ih j hj x₂ hx₂)

/-- Specialization of the generic finite-search reduction to Shioda's cutoff.
This remains conditional on supplying a `FiniteSearchSystem` for the chosen
degree. -/
theorem all_certified_at_shioda_cutoff
    (m : Nat)
    {State : Nat → Type*}
    {Hodge : ∀ n, State n → Prop}
    {Certified : ∀ n, State n → Prop}
    {decomposes : ∀ {n}, State n → (i j : Nat) → State i → State j → Prop}
    (S : FiniteSearchSystem State Hodge Certified decomposes (shiodaCutoff m)) :
    ∀ n (x : State n), Hodge n x → Certified n x :=
  S.all_certified

end FiniteSearchSystem

theorem shiodaCutoff_small_degrees :
    shiodaCutoff 3 = 2 ∧ shiodaCutoff 4 = 2 ∧
    shiodaCutoff 5 = 6 ∧ shiodaCutoff 6 = 2 := by
  decide

#print axioms FiniteSearchSystem.all_certified
#print axioms FiniteSearchSystem.all_certified_at_shioda_cutoff
#print axioms shiodaCutoff_small_degrees

end HodgeConjecture.FiniteReduction
