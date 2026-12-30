import Mathlib

/-!
# Hodge / Kalmár / Siegert exclusion preliminary

This is a deliberately preliminary consolidation of the repository inspection
and the exclusion-barrier discussion.  It formalizes several exact algebraic
facts and a reusable positive-gap certificate interface.  It does NOT prove the
Hodge conjecture, construct the outstanding OMA `R2.H3.R3.H1` witness, or turn
numerical searches into universal theorems.

## Findings recorded here

* The proposed equation `1 + x^2 = (1 + x^2 - y)^2` is not contradictory:
  `(x,y) = (0,0)` is a real solution.
* The corrected real-valued barrier
      B(x,y) = 1 + x^2 + (1 + x^2 - y)^2
  satisfies `B(x,y) >= 1` for every real pair.  Thus it is not merely
  unsolvable at zero: it stays a uniform distance at least one from zero.
* A reusable `PositiveGapCertificate` can encode such a barrier for an
  admissible candidate space.  Certificates compose by adding their
  nonnegative defects, provided both certificates apply to the same candidate.
  This is the basic logical kernel for a recursive certificate/exclusion engine.
* The inspected Kalmár finite GF report (`p=2,q=3`) records numerator
      1 - 2X - 3Y + 6XY
  and denominator
      1 - 3X - 5Y + 11XY.
  Its first-axis coefficients are `1` and `2`, hence this finite model is not
  invariant under swapping X and Y.  This is a finite symmetry-breaking datum,
  not a universal non-Fermat theorem.
* The inspected Siegert/AESZ Lean certificate contains exact Wronskian and
  discriminant factorization identities.  The identities below reproduce the
  algebraic portion.
* The inspected symmetry-breaker certificate contains exact dyadic interval
  locks.  Those inequalities are reproduced below.
* The Kalmár K3 lane constructs a candidate (4,4) branch curve on
  `P^1 x P^1` from the 5x5 table of `K_phi(2^i 3^j)`.  Its Python certificate
  reports four affine charts and Bezout/resultant gcd checks for smoothness;
  the double-cover K3 conclusion then uses the standard double-cover formula.
  This is a concrete K3 construction, not yet a cycle on the OMA target variety.
* The Kalmár Picard--Fuchs lane reports exact integer Jacobian invariants,
  discriminant/resultant identities, a Gauss--Manin connection, and a scalar
  operator of order two (coefficient degrees 42/41/40), plus exact rational
  series checks.  The lane explicitly records that the remaining bridge is the
  algebraic gauge from the Jacobian model to the quartic-fiber differential.
  The repository note says the symbolic identities are SymPy-replayable, not
  kernel-verified.
* The tensor/sigmoid repository contains sparse/dense Taylor-jet recentering,
  monodromy experiments, split-vortex sigmoids, dyadic root hunting, Q[i]
  arithmetic, and Banach/Kantorovich-style estimates.  Some reports show zero
  sparse-vs-dense discrepancy for finite test grids and numerical monodromy
  near `-I`; these are finite diagnostics, not universal theorems.  In
  particular, the quadtree hunter samples boundary phases, so winding counts
  alone are not certified without interval bounds proving boundary nonvanishing.
  The exact rational audit must be linked to the exact root/ball data by a
  checked Lean interface.
* The inspected Siegert neuron Lean module claims formal identities for the
  logistic Riccati law, a KdV one-soliton, an Allen--Cahn kink, a Sine--Gordon
  identity, and a global four-channel contraction.  These are useful reusable
  analytic lemmas; they do not themselves construct Hodge cycles.
* The existing graph engine v11 scans Lean files but also hard-codes bridge,
  frontier, and dead-end nodes.  Its supplied report snapshot is dated
  2026-12-27, with 182 Lean modules, 1065 declarations counted, no `sorry`, and
  two files flagged for `native_decide`; it is not a live universal proof
  ledger.  The engine's file-cleanliness heuristic is not a proof of semantic
  correctness.  Repository tree inspection did not locate a current
  reconstruction-Dijkstra implementation.  A future pathfinder should use
  typed certificate nodes, conjunctive hyperedges, exact dependency edges,
  proof payload hashes, and independently replayable exclusion certificates.
* OMA's remaining target is still `R2.H3.R3.H1`.  The local gradient-slice
  lemma only gives a tangent-space dimension.  It does not globalize to a
  projective algebraic cycle or establish the required nonzero pairing.  A
  prior concern about a global map on `HSpace` was withdrawn after inspecting
  the actual matrix-ambient definition: the ambient is the full matrix space,
  so the partial-trace construction is available there.  This does not close
  the geometric witness obligation.

## Intended next use

Replace the toy `(x,y)` barrier by a residual built from the actual Kalmár
polynomial/Jacobian data and the target Hodge pairing.  A valid global exclusion
must establish one positive lower bound uniformly over the entire admissible
parameter/candidate space, including projective boundary and infinity charts.
-/

set_option autoImplicit false

namespace HodgeExclusionPreliminary

/-! ## 1. The original equation is solvable; the corrected barrier is not. -/

def paradoxResidual (x y : ℝ) : ℝ :=
  1 + x ^ 2 - (1 + x ^ 2 - y) ^ 2

theorem original_paradox_equation_has_solution :
    1 + (0 : ℝ) ^ 2 = (1 + (0 : ℝ) ^ 2 - 0) ^ 2 := by
  norm_num

def correctedBarrier (x y : ℝ) : ℝ :=
  1 + x ^ 2 + (1 + x ^ 2 - y) ^ 2

/-- The corrected expression has a uniform gap of at least one from zero. -/
theorem corrected_barrier_uniform_lower_bound (x y : ℝ) :
    1 ≤ correctedBarrier x y := by
  unfold correctedBarrier
  nlinarith [sq_nonneg x, sq_nonneg (1 + x ^ 2 - y)]

theorem corrected_barrier_abs_uniform_lower_bound (x y : ℝ) :
    1 ≤ |correctedBarrier x y| := by
  have h := corrected_barrier_uniform_lower_bound x y
  rw [abs_of_nonneg (by linarith [h] : 0 ≤ correctedBarrier x y)]
  exact h

theorem corrected_barrier_ne_zero (x y : ℝ) :
    correctedBarrier x y ≠ 0 := by
  intro hzero
  have h := corrected_barrier_uniform_lower_bound x y
  rw [hzero] at h
  norm_num at h

/-! ## 2. Reusable gap certificates and recursive composition.

A defect is required to be bounded below by a strictly positive rational/real
margin on every admissible candidate.  This is stronger than merely proving
that the defect has no exact zero: it rules out arbitrarily close approaches.
-/

structure PositiveGapCertificate (α : Type*) where
  admissible : α → Prop
  defect : α → ℝ
  gap : ℝ
  gap_pos : 0 < gap
  gap_le_defect : ∀ a, admissible a → gap ≤ defect a

/-- A positive-gap certificate excludes every exact zero on its admissible set. -/
theorem PositiveGapCertificate.excludes_zero
    {α : Type*} (C : PositiveGapCertificate α) (a : α)
    (ha : C.admissible a) : C.defect a ≠ 0 := by
  intro hz
  have h := C.gap_le_defect a ha
  rw [hz] at h
  linarith [C.gap_pos]

/-- The uniform lower bound is the formal no-approach guarantee. -/
theorem PositiveGapCertificate.uniform_gap
    {α : Type*} (C : PositiveGapCertificate α) (a : α)
    (ha : C.admissible a) : C.gap ≤ C.defect a :=
  C.gap_le_defect a ha

/-- Add two independent exclusion defects on their common admissible domain. -/
def PositiveGapCertificate.combine
    {α : Type*} (C D : PositiveGapCertificate α) : PositiveGapCertificate α where
  admissible := fun a => C.admissible a ∧ D.admissible a
  defect := fun a => C.defect a + D.defect a
  gap := C.gap + D.gap
  gap_pos := add_pos C.gap_pos D.gap_pos
  gap_le_defect := by
    intro a ha
    have hC := C.gap_le_defect a ha.1
    have hD := D.gap_le_defect a ha.2
    linarith

/-- Iterated certificate composition: depth `n` uses `n+1` copies. -/
def PositiveGapCertificate.repeat
    {α : Type*} (C : PositiveGapCertificate α) : ℕ → PositiveGapCertificate α
  | 0 => C
  | n + 1 => (PositiveGapCertificate.repeat C n).combine C

theorem PositiveGapCertificate.repeat_gap_positive
    {α : Type*} (C : PositiveGapCertificate α) (n : ℕ) :
    0 < (PositiveGapCertificate.repeat C n).gap := by
  induction n with
  | zero => exact C.gap_pos
  | succ n ih =>
      change 0 < (PositiveGapCertificate.repeat C n).gap + C.gap
      exact add_pos ih C.gap_pos

/-- The corrected paradox equation is a concrete instance of the certificate API. -/
def correctedBarrierCertificate : PositiveGapCertificate (ℝ × ℝ) where
  admissible := fun _ => True
  defect := fun p => correctedBarrier p.1 p.2
  gap := 1
  gap_pos := by norm_num
  gap_le_defect := by
    intro p _
    exact corrected_barrier_uniform_lower_bound p.1 p.2

theorem corrected_barrier_certificate_excludes_all_real_pairs (p : ℝ × ℝ) :
    correctedBarrierCertificate.defect p ≠ 0 :=
  correctedBarrierCertificate.excludes_zero p trivial

/-! ## 3. Exact finite Kalmár symmetry-breaking data (p=2, q=3).

These declarations encode the coefficients in the inspected JSON certificate.
They do not independently derive the recurrence or its generating function.
-/

def kalmarNumeratorAxisCoefficients : ℚ × ℚ := (-2, -3)
def kalmarDenominatorAxisCoefficients : ℚ × ℚ := (-3, -5)
def kalmarFirstAxisCoefficients : ℚ × ℚ := (1, 2)

def SwapInvariantPair (p : ℚ × ℚ) : Prop := p.1 = p.2

theorem kalmar_numerator_axis_breaks_swap :
    ¬ SwapInvariantPair kalmarNumeratorAxisCoefficients := by
  norm_num [SwapInvariantPair, kalmarNumeratorAxisCoefficients]

theorem kalmar_denominator_axis_breaks_swap :
    ¬ SwapInvariantPair kalmarDenominatorAxisCoefficients := by
  norm_num [SwapInvariantPair, kalmarDenominatorAxisCoefficients]

theorem kalmar_first_coefficients_break_swap :
    ¬ SwapInvariantPair kalmarFirstAxisCoefficients := by
  norm_num [SwapInvariantPair, kalmarFirstAxisCoefficients]

theorem kalmar_numerator_expansion (X Y : ℚ) :
    (1 - 2 * X) * (1 - 3 * Y) = 1 - 2 * X - 3 * Y + 6 * X * Y := by
  ring

theorem kalmar_denominator_expansion (X Y : ℚ) :
    2 * (1 - 2 * X) * (1 - 3 * Y) - (1 - X) * (1 - Y) =
      1 - 3 * X - 5 * Y + 11 * X * Y := by
  ring

/-! ## 4. Exact Siegert/AESZ algebraic identities.

The first two Wronskian identities and the two quadratic discriminant
factorizations are reproduced from the inspected Siegert certificate file.
-/

theorem siegert_quintic_wronskian (t : ℚ) :
    -25000 * t ^ 4 + 6 * t ^ 3 =
      6 * t ^ 3 * (1 - 3125 * t) + 2 * t ^ 4 * (-3125) := by
  ring

theorem siegert_x33_wronskian (t : ℚ) :
    -5832 * t ^ 4 + 6 * t ^ 3 =
      6 * t ^ 3 * (1 - 729 * t) + 2 * t ^ 4 * (-729) := by
  ring

theorem aesz15_discriminant_factorization (t : ℚ) :
    (1 - 216 * t) * (1 + 27 * t) = 1 - 189 * t - 5832 * t ^ 2 := by
  ring

theorem mirror_x122_discriminant_factorization (t s5 : ℚ)
    (hs5 : s5 ^ 2 = 5) :
    (1 - (88 + 40 * s5) * t) * (1 - (88 - 40 * s5) * t) =
      1 - 176 * t - 256 * t ^ 2 := by
  linear_combination -1600 * t ^ 2 * hs5

/-! ## 5. Exact symmetry-breaker dyadic locks from the inspected Lean file. -/

theorem reflection_breaker_15_margin
    (x16 x56 : ℚ)
    (h16 : (656514225221589 : ℚ) / 17592186044416 < x16 ∧
      x16 < (656514225221590 : ℚ) / 17592186044416)
    (h56 : (37997442013414 : ℚ) / 17592186044416 < x56 ∧
      x56 < (37997442013415 : ℚ) / 17592186044416) :
    (35 : ℚ) < x16 - x56 := by
  linarith [h16.1, h56.2]

theorem reflection_breaker_24_margin
    (x13 x23 : ℚ)
    (h13 : (177603622859984 : ℚ) / 17592186044416 < x13 ∧
      x13 < (177603622859985 : ℚ) / 17592186044416)
    (h23 : (53900266218349 : ℚ) / 17592186044416 < x23 ∧
      x23 < (53900266218350 : ℚ) / 17592186044416) :
    (7 : ℚ) < x13 - x23 := by
  linarith [h13.1, h23.2]

theorem antisym_collinearity_lock_in
    (x16 x13 x23 x56 : ℚ)
    (h16 : (656514225221589 : ℚ) / 17592186044416 < x16 ∧
      x16 < (656514225221590 : ℚ) / 17592186044416)
    (h13 : (177603622859984 : ℚ) / 17592186044416 < x13 ∧
      x13 < (177603622859985 : ℚ) / 17592186044416)
    (h23 : (53900266218349 : ℚ) / 17592186044416 < x23 ∧
      x23 < (53900266218350 : ℚ) / 17592186044416)
    (h56 : (37997442013414 : ℚ) / 17592186044416 < x56 ∧
      x56 < (37997442013415 : ℚ) / 17592186044416) :
    -(1 : ℚ) / 549755813888 < (x16 - x56) - 5 * (x13 - x23) ∧
      (x16 - x56) - 5 * (x13 - x23) < (1 : ℚ) / 549755813888 := by
  constructor <;>
    linarith [h16.1, h16.2, h13.1, h13.2, h23.1, h23.2, h56.1, h56.2]

/-! ## 6. Kalmár totient path data reproduced from the inspected path certificate. -/

theorem kalmar_totient_weights :
    Nat.totient 6 = 2 ∧ Nat.totient 3 = 2 := by
  decide

theorem kalmar_path_d6_to_d3 (D15 D24 : ℚ) (hdup : D15 = 5 * D24) :
    (5 * D15 + D24) / 26 = D24 := by
  rw [hdup]
  ring

/-! ## 7. Sigmoid critical splitting datum.

For `D(w) = 1 + w + gamma*w^2`, the quadratic discriminant is `1 - 4*gamma`.
The threshold `gamma=1/4` is an exact algebraic double-root boundary.  This
records the symmetry-breaking parameter used by the search scripts; it does not
by itself certify a Hodge class or an algebraic cycle.
-/

def sigmoidDiscriminant (gamma : ℚ) : ℚ := 1 - 4 * gamma

theorem sigmoid_double_root_threshold :
    sigmoidDiscriminant (1 / 4) = 0 := by
  norm_num [sigmoidDiscriminant]

/-! ## 8. Minimal typed status vocabulary for the certificate hypergraph.

This records the intended distinction between exact proof, exact replayable
computation, numerical candidate generation, open obligations, and proved
exclusions.  A repository scanner must not infer `KernelProved` merely because
it cannot find the word `sorry`.
-/

inductive EvidenceStatus where
  | kernelProved
  | exactReplayable
  | numericalCandidate
  | openObligation
  | certifiedExclusion
  deriving DecidableEq, Repr

structure CertificateNode where
  id : String
  status : EvidenceStatus
  cost : ℕ
  deriving Repr

structure CertificateHyperedge where
  premises : List String
  conclusion : String
  deriving Repr

/-- The outstanding parent theorem is explicitly tagged as an open obligation. -/
def omaH1Node : CertificateNode :=
  { id := "R2.H3.R3.H1", status := .openObligation, cost := 1 }

/-- The sigmoid-to-cycle shortcut is a recorded exclusion, not a proof route. -/
def sigmoidCycleShortcutNode : CertificateNode :=
  { id := "OBS_SIG_TO_HODGE_CYCLE", status := .certifiedExclusion, cost := 0 }

/-! ## 9. What remains open (typed as explicit obligations, not hidden axioms).

The following are intentionally not asserted as proved:

1. A universal algebraic symmetry-breaker for arbitrary smooth projective
   varieties / non-Fermat hypersurfaces.
2. A theorem that Kalmár gradient data gives a global algebraic first integral.
3. Globalization of the local gradient-kernel section to a closed projective
   cycle of the OMA-required dimension.
4. A nonzero intersection/cohomological pairing with the target rational Hodge
   class, and the actual `R2.H3.R3.H1` witness.
5. A rigorous universal infinity-chart exclusion theorem from the sigmoid,
   tensor-soliton, or numerical hunter outputs.
6. A verified reconstruction-Dijkstra path through the current hypergraph.

The positive-gap interface above is the proposed proof boundary: a future
instantiation must provide the real residual, the admissible locus, and a
strict positive lower bound that is uniform over all admissible points.
-/

end HodgeExclusionPreliminary

#print axioms HodgeExclusionPreliminary.corrected_barrier_uniform_lower_bound
#print axioms HodgeExclusionPreliminary.PositiveGapCertificate.combine
#print axioms HodgeExclusionPreliminary.kalmar_first_coefficients_break_swap
#print axioms HodgeExclusionPreliminary.mirror_x122_discriminant_factorization
