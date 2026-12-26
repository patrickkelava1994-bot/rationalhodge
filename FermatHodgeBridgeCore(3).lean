import Mathlib
import FermatFourfoldHodge

namespace FermatHodgeBridge

open FermatFourfoldHodge

/--
Abstract interface on a fixed cohomology family. The additive-group and rational
module structures are supplied as typeclass parameters, not as fields of `B`;
this avoids trying to register projections that depend on an uninferable `B`.
-/
structure FermatCohomologyBridge
    (Cohom : Nat → Nat → Type)
    [∀ m n, AddCommGroup (Cohom m n)]
    [∀ m n, Module ℚ (Cohom m n)] where
  /-- Rational middle-Hodge subspace in the chosen cohomology family. -/
  HodgeSpace : ∀ m n, Submodule ℚ (Cohom m n)

  /-- Image of the rational algebraic cycle-class map in the chosen cohomology family. -/
  AlgCycles : ∀ m n, Submodule ℚ (Cohom m n)

  /-- Character eigenspace indexed by the Shioda character tuple. -/
  Eigenspace : ∀ m n, List Nat → Submodule ℚ (Cohom m n)

  /-- Hodge classes lie in the supremum of the relevant character eigenspaces. -/
  hodge_le_iSup_eigenspace :
    ∀ m n, Even n →
      HodgeSpace m n ≤
        ⨆ (α : List Nat) (_ : α.length = n + 2) (_ : IsHodge m α), Eigenspace m n α

  /-- Coordinate permutations preserve algebraicity. -/
  alg_perm :
    ∀ {m α β}, α.Perm β →
      Eigenspace m (β.length - 2) β ≤ AlgCycles m (β.length - 2) →
      Eigenspace m (α.length - 2) α ≤ AlgCycles m (α.length - 2)

  /-- Galois scaling preserves algebraicity of character eigenspaces. -/
  alg_scale :
    ∀ {m t α}, 0 < t → t < m → Nat.gcd t m = 1 →
      Eigenspace m (α.length - 2) α ≤ AlgCycles m (α.length - 2) →
      Eigenspace m ((α.map fun a => (t * a) % m).length - 2)
          (α.map fun a => (t * a) % m) ≤
        AlgCycles m ((α.map fun a => (t * a) % m).length - 2)

  /-- Vanishing-pair base case. -/
  alg_vp :
    ∀ {m x}, 2 ≤ m → 0 < x → x < m →
      Eigenspace m 0 [x, m - x] ≤ AlgCycles m 0

  /-- Lefschetz (1,1) base case on the Fermat surface. -/
  alg_surface :
    ∀ {m α}, α.length = 4 → IsHodge m α →
      Eigenspace m 2 α ≤ AlgCycles m 2

  /-- Zero-sum-triple base case. -/
  alg_zst :
    ∀ {m α}, α.length = 6 → IsHodge m α → HasZeroSumTriple m α →
      Eigenspace m 4 α ≤ AlgCycles m 4

  /-- Aoki odd standard elements are algebraic. -/
  alg_aokiOdd :
    ∀ {m d a}, 3 ≤ d → d % 2 = 1 → d ∣ m → 0 < a → a < m → ¬ (m ∣ d * a) →
      Eigenspace m ((aokiStdOdd m d a).length - 2) (aokiStdOdd m d a) ≤
        AlgCycles m ((aokiStdOdd m d a).length - 2)

  /-- Aoki even standard elements are algebraic. -/
  alg_aokiEven :
    ∀ {m d a}, 2 ≤ d → d % 2 = 0 → d ∣ m → 0 < a → a < m → ¬ (m ∣ d * a) →
      Eigenspace m ((aokiStdEven m d a).length - 2) (aokiStdEven m d a) ≤
        AlgCycles m ((aokiStdEven m d a).length - 2)

  /-- Shioda Case 1: join of two already algebraic character eigenspaces. -/
  alg_joinZero :
    ∀ {m β γ},
      Eigenspace m (β.length - 2) β ≤ AlgCycles m (β.length - 2) →
      Eigenspace m (γ.length - 2) γ ≤ AlgCycles m (γ.length - 2) →
      Eigenspace m ((β ++ γ).length - 2) (β ++ γ) ≤
        AlgCycles m ((β ++ γ).length - 2)

  /-- Shioda Case 2: gluing along a nonzero complementary pair. -/
  alg_glueNonzero :
    ∀ {m b β γ}, 0 < b → b < m →
      Eigenspace m ((β ++ [b]).length - 2) (β ++ [b]) ≤
        AlgCycles m ((β ++ [b]).length - 2) →
      Eigenspace m ((γ ++ [m - b]).length - 2) (γ ++ [m - b]) ≤
        AlgCycles m ((γ ++ [m - b]).length - 2) →
      Eigenspace m ((β ++ γ).length - 2) (β ++ γ) ≤
        AlgCycles m ((β ++ γ).length - 2)

  /-- Vanishing-pair cancellation. -/
  alg_cancelVP :
    ∀ {m x α}, 0 < x → x < m →
      Eigenspace m ((α ++ [x, m - x]).length - 2) (α ++ [x, m - x]) ≤
        AlgCycles m ((α ++ [x, m - x]).length - 2) →
      Eigenspace m (α.length - 2) α ≤ AlgCycles m (α.length - 2)

  /-- Fermat descent. -/
  alg_descent :
    ∀ {m d α}, 0 < d → d ∣ m →
      Eigenspace (m / d) (α.length - 2) α ≤ AlgCycles (m / d) (α.length - 2) →
      Eigenspace m ((α.map (d * ·)).length - 2) (α.map (d * ·)) ≤
        AlgCycles m ((α.map (d * ·)).length - 2)

  /-- Fermat ascent. -/
  alg_ascent :
    ∀ {m d α}, 0 < d → d ∣ m → IsHodge (m / d) α →
      Eigenspace m ((α.map (d * ·)).length - 2) (α.map (d * ·)) ≤
        AlgCycles m ((α.map (d * ·)).length - 2) →
      Eigenspace (m / d) (α.length - 2) α ≤ AlgCycles (m / d) (α.length - 2)

variable {Cohom : Nat → Nat → Type}
  [∀ m n, AddCommGroup (Cohom m n)]
  [∀ m n, Module ℚ (Cohom m n)]

/-- Every arithmetic `IsAlgCert` is sent into the supplied algebraic-cycle subspace.

This is conditional on the geometric content of the fields of `B`; it does not prove
that those fields are genuine Hodge-theoretic constructions. -/
theorem isAlgCert_le_algCycles
    (B : FermatCohomologyBridge Cohom)
    {m : Nat} {α : List Nat}
    (h : IsAlgCert m α) :
    B.Eigenspace m (α.length - 2) α ≤ B.AlgCycles m (α.length - 2) := by
  -- `IsAlgCert` is indexed by exactly `m` and `α`; its Prop recursor motive
  -- therefore takes those two indices (not the proof of `IsAlgCert` as a
  -- third argument). The recursive `descent`/`ascent` cases change both.
  induction h using IsAlgCert.rec
      (motive := fun m α =>
        B.Eigenspace m (α.length - 2) α ≤ B.AlgCycles m (α.length - 2)) with
  | perm hp _ ih =>
      exact B.alg_perm hp ih
  | scale ht0 htm ht _ ih =>
      exact B.alg_scale ht0 htm ht ih
  | vp hm hx0 hxm =>
      exact B.alg_vp hm hx0 hxm
  | surface hlen hh =>
      have hdim : α.length - 2 = 2 := by omega
      rw [hdim]
      exact B.alg_surface hlen hh
  | zst hlen hh hz =>
      have hdim : α.length - 2 = 4 := by omega
      rw [hdim]
      exact B.alg_zst hlen hh hz
  | aokiOdd hd3 hodd hdm ha0 ham hndvd =>
      exact B.alg_aokiOdd hd3 hodd hdm ha0 ham hndvd
  | aokiEven hd2 heven hdm ha0 ham hndvd =>
      exact B.alg_aokiEven hd2 heven hdm ha0 ham hndvd
  | joinZero _ _ ih1 ih2 =>
      exact B.alg_joinZero ih1 ih2
  | glueNonzero hb0 hbm _ _ ih1 ih2 =>
      exact B.alg_glueNonzero hb0 hbm ih1 ih2
  | cancelVP hx0 hxm _ ih =>
      exact B.alg_cancelVP hx0 hxm ih
  | descent hd hdm _ ih =>
      exact B.alg_descent hd hdm ih
  | ascent hd hdm hh _ ih =>
      exact B.alg_ascent hd hdm hh ih

/--
Conditional fourfold inclusion: if a genuine geometric bridge `B` is supplied,
the arithmetic certificates imply the Hodge-subspace/cycle-subspace inclusion
for `3 ≤ m ≤ 18`.
-/
theorem fermat_fourfold_hodge_conjecture_3_to_18
    (B : FermatCohomologyBridge Cohom)
    (m : Nat) (hm3 : 3 ≤ m) (hm18 : m ≤ 18) :
    B.HodgeSpace m 4 ≤ B.AlgCycles m 4 := by
  refine (B.hodge_le_iSup_eigenspace m 4 ⟨2, rfl⟩).trans ?_
  refine iSup_le fun α => iSup_le fun hlen => iSup_le fun hh => ?_
  have hcert : IsAlgCert m α :=
    fermat_fourfold_hodge_all_m_3_to_18 m hm3 hm18 α hlen hh
  have halg := isAlgCert_le_algCycles B hcert
  have hdim : α.length - 2 = 4 := by omega
  -- The target is already expressed in degree 4 after using `hlen`; rewrite
  -- the certificate inclusion instead of trying to rewrite the goal.
  rw [hdim] at halg
  exact halg

#print axioms FermatHodgeBridge.isAlgCert_le_algCycles
#print axioms FermatHodgeBridge.fermat_fourfold_hodge_conjecture_3_to_18

end FermatHodgeBridge
