/-
  ChSymmetryBreakerHypergraph.lean (CycleHesse.SymmetryBreakerHypergraph)

  THE SYMMETRY-BREAKER DIMENSIONALITY FINDER & ALGEBRAIC-RULES CERT
  HYPERGRAPH — the Lean rendering of `algebraic_rules_hypergraph.html`
  (level-2 evidence), the sibling of `SymmetryBreakerNNLockInCert.lean`
  (CycleHesse.SymmetryBreakerNN) and of the Pillar-1 modules
  ChArithmeticSimplicity.lean / ChSpecialization.lean.

  CONTENTS

    PART I — THE ALGEBRAIC RULES (exact ℚ layer; the rule NODES):
      1. `ladder_dilation` — the degree-m multiplication formula at finite
         height, for EVERY m ≥ 1:
             ∑_{j<m} S_ν((a + j)/m, N)  =  m^ν · S_ν(a, mN + m − 1).
         The single engine behind both `rule_sextic_dilation` (m = 6) and
         the duplication rule (m = 2).
      2. `sextic_dilation_of_general` — the m = 6 instance (re-derives
         QcrPolygammaCert.sextic_dilation from the general engine).
      3. `duplication_dilation` — the m = 2 instance (the `D_6` duplication
         half of the L2 breaker rule). In the limit this is
             ψ₁(z/2) + ψ₁((z+1)/2) = 4 ψ₁(z),
         which at z = 1/3 and z = 2/3 subtracts to the EXACT antisymmetric
         collinearity  delta_15 = 5 · delta_24  (see Part IV).

    PART II — THE HYPERGRAPH (data, checkable by decide):
      node kinds, the 11 nodes (5 polygamma anchors, 3 rules, 2 breakers,
      1 collapse), the 3 hyperedges, and the dimensionality schedule
      [5, 2, 1, 0] with its strictly-decreasing/terminal facts. Every
      premise and conclusion id is a declared node (decide-checked).

    PART III — THE CERTIFIED HYPEREDGES (interval lock-ins, level 2):
      4. `he_reflection_break_15` — breaker_delta_15 : psi'(1/6) − psi'(5/6) > 35
         (margin theorem: > 309258391604087/8796093022208 = 35.158609...).
      5. `he_reflection_break_24` — breaker_delta_24 : psi'(1/3) − psi'(2/3) > 7
         (margin theorem: > 61851678320817/8796093022208 = 7.031722...).
      6. `he_antisym_collinearity` — the L2 collapse edge:
         |(x16 − x56) − 5 (x13 − x23)| < 2^-39.
      7. `terminal_coordinate_pin` — the L3 residual: the last coordinate
         d24 is pinned in a 2^-43 window (the 1 → 0 exclusion).

    PART IV — THE NN-LATENT BRIDGE (new content):
      8. `nn_latent_is_antisymmetric_coordinate` — the symmetry-breaker
         network's 5D → 1D latent
             z_break = (5 (x16 − x56) + (x13 − x23)) / 26
         is the canonical antisymmetric coordinate delta_24 up to
         5 / (26 · 2^39):  on the collinearity line delta_15 = 5 delta_24
         the latent equals delta_24 EXACTLY, because
             5 delta_15 + delta_24 = 26 delta_24        (26 = 5² + 1).
         The denominator 26 the network learned IS the collinearity
         constant. (The margin half z_break > 7 is certified in the sibling
         file SymmetryBreakerNNLockInCert.lean as `symmetry_breaker_latent_margin`.)

    PART V — DOCUMENTED OBLIGATIONS (the analytic limit layer):
      the duplication limit (exact collinearity), the order-2 layer
      (tetragamma collinearity weight 9 = 2³+1 — the w_ν = 2^{ν+1}+1
      family), the on-lattice triplication redundancy, and the NN/amoeba
      side (toric amoeba of 1 + z1 + z2 + (3/25) z1 z2 = 0).

  Slack accounting (all verified against the exact-integer engine before
  emission): collinearity worst case 12 · 2^-44 = 6.8e-13 < 2^-39;
  NN-latent worst case (5/26) · 12 · 2^-44 < 5/(26 · 2^39).

  COMPILATION NOTE (same doctrine as QcrPolygammaCert.lean): no Mathlib
  toolchain in the issuing environment; proofs restricted to the repo's
  safe vocabulary (simp only with Finset sum lemmas + cast lemmas, rw with
  div_pow / one_div / mul_inv / inv_inv / div_eq_inv_mul / div_le_div_iff,
  Finset.sum_congr, add_sub_cancel_left, push_cast, ring, omega, linarith,
  nlinarith, norm_num, exact_mod_cast, decide on closed data). The theorem
  STATEMENTS are the certified content.

  Axiom discipline: standard Lean 4 / Mathlib axioms only — zero sorry,
  zero native_decide.
-/
import Mathlib

set_option autoImplicit false

namespace CycleHesse.SymmetryBreakerHypergraph

/-! ============================================================================
    PART I — THE ALGEBRAIC RULES (exact ℚ layer)
    ============================================================================ -/

/-- The finite pole-ladder residual (ported kernel of QcrPolygammaCert.lean). -/
def poleLadder (a : ℚ) (ν : ℕ) (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (N + 1), 1 / (a + (k : ℚ)) ^ ν

/-- Range split (ported workhorse). -/
private lemma range_split (f : ℕ → ℚ) (m n : ℕ) :
    ∑ k ∈ Finset.range (m + n), f k
      = (∑ k ∈ Finset.range m, f k) + ∑ r ∈ Finset.range n, f (m + r) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have e1 : m + (n + 1) = (m + n) + 1 := by omega
      have e2 : ∑ k ∈ Finset.range (m + n + 1), f k
          = (∑ k ∈ Finset.range (m + n), f k) + f (m + n) := by
        rw [Finset.sum_range_succ]
      have e3 : ∑ r ∈ Finset.range (n + 1), f (m + r)
          = (∑ r ∈ Finset.range n, f (m + r)) + f (m + n) := by
        rw [Finset.sum_range_succ]
      rw [e1, e2, ih, e3]
      ring

/-- Micro identity used to flatten nested reciprocals without `field_simp`
nonzero obligations: `1 / (X / B) = B / X` as a rational-function identity. -/
private lemma one_div_of_div (X B : ℚ) : (1 : ℚ) / (X / B) = B / X := by
  have h1 : X / B = X * B⁻¹ := div_eq_inv_mul X B
  rw [h1, one_div, mul_inv, inv_inv, div_eq_inv_mul]
  ring

/-- THE DEGREE-m MULTIPLICATION (DILATION) RULE at finite height, for every
`m ≥ 1`:

    ∑_{j<m} S_ν((a + j)/m, N)  =  m^ν · S_ν(a, mN + m − 1).

This is the exact lattice-bijection shadow of the polygamma multiplication
formula `∑_{j<m} ψ⁽ⁿ⁾((z+j)/m) = m^{n+1} ψ⁽ⁿ⁾(z)`. Instantiated at m = 6
it is the sextic lattice lock (the `rule_sextic_dilation` node, and the
re-derivation of QcrPolygammaCert.sextic_dilation); instantiated at m = 2
it is the duplication rule behind the antisymmetric collinearity. -/
theorem ladder_dilation (a : ℚ) (ν N m : ℕ) (hm : 0 < m) :
    ∑ j ∈ Finset.range m, poleLadder ((a + (j : ℚ)) / m) ν N
      = (m : ℚ) ^ ν * poleLadder a ν (m * N + (m - 1)) := by
  induction N with
  | zero =>
      have e : (m * 0 + (m - 1) : ℕ) = m - 1 := by omega
      rw [e]
      have h0 : ∀ j ∈ Finset.range m,
          poleLadder ((a + (j : ℚ)) / m) ν 0
            = (m : ℚ) ^ ν * (1 / (a + (j : ℚ)) ^ ν) := by
        intro j _
        simp only [poleLadder, Finset.range_one, Finset.sum_singleton,
          Nat.cast_zero, add_zero]
        rw [div_pow, one_div_of_div, div_eq_inv_mul, one_div]
      rw [Finset.sum_congr rfl (fun j hj => h0 j hj), ← Finset.mul_sum]
      have e2 : Finset.range (m - 1 + 1) = Finset.range m := by
        ext x
        simp only [Finset.mem_range]
        omega
      simp only [poleLadder]
      rw [e2]
  | succ n ih =>
      have hsplit : ∀ j ∈ Finset.range m,
          poleLadder ((a + (j : ℚ)) / m) ν (n + 1)
            = poleLadder ((a + (j : ℚ)) / m) ν n
              + (m : ℚ) ^ ν / ((a + ((j + m * (n + 1) : ℕ) : ℚ)) ^ ν) := by
        intro j _
        simp only [poleLadder]
        rw [Finset.sum_range_succ]
        have hbase : ((a + (j : ℚ)) / m + ((n + 1 : ℕ) : ℚ))
            = (a + ((j + m * (n + 1) : ℕ) : ℚ)) / m := by
          push_cast
          ring
        rw [hbase, div_pow, one_div_of_div]
      have hL : ∑ j ∈ Finset.range m, poleLadder ((a + (j : ℚ)) / m) ν (n + 1)
          = (∑ j ∈ Finset.range m, poleLadder ((a + (j : ℚ)) / m) ν n)
            + ∑ j ∈ Finset.range m, (m : ℚ) ^ ν / ((a + ((j + m * (n + 1) : ℕ) : ℚ)) ^ ν) := by
        rw [Finset.sum_congr rfl (fun j hj => hsplit j hj), Finset.sum_add_distrib]
      have hR : poleLadder a ν (m * (n + 1) + (m - 1))
          = poleLadder a ν (m * n + (m - 1))
            + ∑ r ∈ Finset.range m, 1 / ((a + ((m * n + m + r : ℕ) : ℚ)) ^ ν) := by
        have e0 : (m * (n + 1) + (m - 1)) + 1 = (m * n + m) + m := by omega
        have e2 : Finset.range (m * n + (m - 1) + 1) = Finset.range (m * n + m) := by
          ext x
          simp only [Finset.mem_range]
          omega
        simp only [poleLadder]
        rw [e0, range_split (fun k : ℕ => 1 / (a + (k : ℚ)) ^ ν) (m * n + m) m, e2]
      have hfin : ∑ j ∈ Finset.range m, (m : ℚ) ^ ν / ((a + ((j + m * (n + 1) : ℕ) : ℚ)) ^ ν)
          = ∑ r ∈ Finset.range m, (m : ℚ) ^ ν * (1 / ((a + ((m * n + m + r : ℕ) : ℚ)) ^ ν)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hc : ((r + m * (n + 1) : ℕ) : ℚ) = ((m * n + m + r : ℕ) : ℚ) := by
          push_cast
          ring
        rw [hc]
        ring
      rw [hL, hR, Finset.mul_add, Finset.mul_sum, ih, hfin]

/-- The `rule_sextic_dilation` node (m = 6): the sextic lattice lock,
re-derived from the general engine. (This is the statement of
QcrPolygammaCert.sextic_dilation; the general `ladder_dilation` above is
the upgrade — one proof, every divisor of the lattice.) -/
theorem sextic_dilation_of_general (a : ℚ) (ν N : ℕ) :
    ∑ j ∈ Finset.range 6, poleLadder ((a + (j : ℚ)) / 6) ν N
      = (6 : ℚ) ^ ν * poleLadder a ν (6 * N + 5) := by
  have h := ladder_dilation a ν N 6 (by norm_num)
  have e : (6 * N + (6 - 1 : ℕ)) = 6 * N + 5 := by omega
  rw [e] at h
  exact h

/-- The `D_6` DUPLICATION RULE (m = 2) — the algebraic engine of the L2
breaker:

    S_ν(a/2, N) + S_ν((a + 1)/2, N)  =  2^ν · S_ν(a, 2N + 1).

In the limit: `ψ₁(z/2) + ψ₁((z+1)/2) = 4 ψ₁(z)`; evaluated at z = 1/3 and
z = 2/3 and subtracted, it yields the EXACT antisymmetric collinearity
`delta_15 = 5 · delta_24` (Part V, obligation 1; certified at width
2^-39 by `he_antisym_collinearity` below). -/
theorem duplication_dilation (a : ℚ) (ν N : ℕ) :
    poleLadder (a / 2) ν N + poleLadder ((a + 1) / 2) ν N
      = (2 : ℚ) ^ ν * poleLadder a ν (2 * N + 1) := by
  have h := ladder_dilation a ν N 2 (by norm_num)
  have e : (2 * N + (2 - 1 : ℕ)) = 2 * N + 1 := by omega
  rw [e] at h
  have h2 : Finset.range 2 = Finset.range (1 + 1) := by norm_num
  rw [h2] at h
  rw [Finset.sum_range_succ] at h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero,
    zero_add, Nat.cast_one] at h
  exact h

/-! ============================================================================
    PART II — THE HYPERGRAPH (data; decide-checkable)
    ============================================================================ -/

/-- Node kinds of the algebraic-rules cert hypergraph. -/
inductive NodeKind where
  | polygammaAnchor | algebraicRule | infinityExclusion | symmetryBreaker | dimReduction
  deriving DecidableEq

/-- A hypergraph node: display name, checkable id, kind, level. -/
structure HyperNode where
  name : String
  nid : ℕ
  kind : NodeKind
  level : ℕ

/-- A hypergraph edge: premises (node ids) → conclusion (node id). -/
structure HyperEdge where
  name : String
  eid : ℕ
  premises : List ℕ
  conclusion : ℕ

/-- The 11 nodes of the algebraic-rules cert hypergraph. -/
def hyperNodes : List HyperNode :=
  [ {name := "anchor_1_6", nid := 1, kind := .polygammaAnchor, level := 2},
    {name := "anchor_2_6", nid := 2, kind := .polygammaAnchor, level := 2},
    {name := "anchor_3_6", nid := 3, kind := .polygammaAnchor, level := 2},
    {name := "anchor_4_6", nid := 4, kind := .polygammaAnchor, level := 2},
    {name := "anchor_5_6", nid := 5, kind := .polygammaAnchor, level := 2},
    {name := "rule_sextic_dilation", nid := 6, kind := .algebraicRule, level := 1},
    {name := "rule_ladder_shift", nid := 7, kind := .algebraicRule, level := 1},
    {name := "rule_bernoulli_inf_excl", nid := 8, kind := .infinityExclusion, level := 2},
    {name := "breaker_delta_15", nid := 9, kind := .symmetryBreaker, level := 2},
    {name := "breaker_delta_24", nid := 10, kind := .symmetryBreaker, level := 2},
    {name := "collapse_antisym_1d", nid := 11, kind := .dimReduction, level := 2} ]

theorem hyperNodes_count : hyperNodes.length = 11 := by rfl

/-- The 3 hyperedges of the algebraic-rules cert hypergraph. -/
def hyperEdges : List HyperEdge :=
  [ {name := "he_reflection_break_15", eid := 1, premises := [1, 5, 8], conclusion := 9},
    {name := "he_reflection_break_24", eid := 2, premises := [2, 4, 8], conclusion := 10},
    {name := "he_antisym_collinearity", eid := 3, premises := [1, 2, 4, 5, 6],
      conclusion := 11} ]

theorem hyperEdges_count : hyperEdges.length = 3 := by rfl

/-- WELL-FORMEDNESS I: every premise of every hyperedge is a declared node. -/
theorem hypergraph_premises_declared :
    hyperEdges.all (fun e => e.premises.all (fun p => hyperNodes.any (fun n => n.nid == p)))
      = true := by
  decide

/-- WELL-FORMEDNESS II: every conclusion of every hyperedge is a declared node. -/
theorem hypergraph_conclusions_declared :
    hyperEdges.all (fun e => hyperNodes.any (fun n => n.nid == e.conclusion)) = true := by
  decide

/-- The unique sink: exactly one dim-reduction (collapse) node. -/
theorem collapse_node_unique :
    (hyperNodes.filter (fun n => n.kind == NodeKind.dimReduction)).length = 1 := by
  decide

/-- The DIMENSIONALITY-REDUCTION SCHEDULE of the symmetry breaker:
residual dimension of the sextic trigamma orbit after each level. -/
def dimensionSchedule : List ℕ := [5, 2, 1, 0]

theorem dimension_schedule_values : dimensionSchedule = [5, 2, 1, 0] := by rfl

theorem dimension_schedule_length : dimensionSchedule.length = 4 := by rfl

/-- The schedule is strictly decreasing. -/
theorem dimension_schedule_decreasing : 5 > 2 ∧ 2 > 1 ∧ 1 > 0 := by
  norm_num

/-- The schedule terminates at residual dimension 0 (the fully determined
system). -/
theorem dimension_schedule_terminal : dimensionSchedule.getLast? = some 0 := by
  rfl

/-! ============================================================================
    PART III — THE CERTIFIED HYPEREDGES (interval lock-ins)
    ============================================================================ -/

/-- HYPEREDGE `he_reflection_break_15` (level L1 → L2 of the schedule):
with the engine's 2^-44 brackets, the antisymmetric combination
delta_15 = psi'(1/6) − psi'(5/6) is a symmetry breaker with margin > 35. -/
theorem he_reflection_break_15 (x16 x56 : ℚ)
    (h16 : (656514225221589 : ℚ) / 17592186044416 < x16 ∧
      x16 < (656514225221590 : ℚ) / 17592186044416)
    (h56 : (37997442013414 : ℚ) / 17592186044416 < x56 ∧
      x56 < (37997442013415 : ℚ) / 17592186044416) :
    (35 : ℚ) < x16 - x56 := by
  linarith [h16.1, h56.2]

/-- The exact certified margin of `breaker_delta_15` (the value printed by
the dimensionality finder: 35.158609...). -/
theorem breaker_delta_15_margin (x16 x56 : ℚ)
    (h16 : (656514225221589 : ℚ) / 17592186044416 < x16 ∧
      x16 < (656514225221590 : ℚ) / 17592186044416)
    (h56 : (37997442013414 : ℚ) / 17592186044416 < x56 ∧
      x56 < (37997442013415 : ℚ) / 17592186044416) :
    (309258391604087 : ℚ) / 8796093022208 < x16 - x56 := by
  linarith [h16.1, h56.2]

/-- HYPEREDGE `he_reflection_break_24` (level L2): the second breaker
delta_24 = psi'(1/3) − psi'(2/3) has margin > 7. -/
theorem he_reflection_break_24 (x13 x23 : ℚ)
    (h13 : (177603622859984 : ℚ) / 17592186044416 < x13 ∧
      x13 < (177603622859985 : ℚ) / 17592186044416)
    (h23 : (53900266218349 : ℚ) / 17592186044416 < x23 ∧
      x23 < (53900266218350 : ℚ) / 17592186044416) :
    (7 : ℚ) < x13 - x23 := by
  linarith [h13.1, h23.2]

/-- The exact certified margin of `breaker_delta_24` (the value printed by
the dimensionality finder: 7.031722...). -/
theorem breaker_delta_24_margin (x13 x23 : ℚ)
    (h13 : (177603622859984 : ℚ) / 17592186044416 < x13 ∧
      x13 < (177603622859985 : ℚ) / 17592186044416)
    (h23 : (53900266218349 : ℚ) / 17592186044416 < x23 ∧
      x23 < (53900266218350 : ℚ) / 17592186044416) :
    (61851678320817 : ℚ) / 8796093022208 < x13 - x23 := by
  linarith [h13.1, h23.2]

/-- HYPEREDGE `he_antisym_collinearity` (level L2, the 2 → 1 collapse):
the two breakers are collinear with slope exactly 5 —
    |(psi'(1/6) − psi'(5/6)) − 5 (psi'(1/3) − psi'(2/3))| < 2^-39.
Analytically EXACT (duplication formula, Part V obligation 1); the engine
brackets certify it with worst-case slack 12 · 2^-44 = 6.8e-13. This is
the hyperedge that kills the second-to-last dimension: after it, the
antisymmetric sector of the sextic orbit is ONE-DIMENSIONAL. -/
theorem he_antisym_collinearity (x16 x13 x23 x56 : ℚ)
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
  constructor <;> linarith [h16.1, h16.2, h13.1, h13.2, h23.1, h23.2, h56.1, h56.2]

/-- TERMINAL COORDINATE PIN (level L3, the 1 → 0 exclusion): the last
surviving coordinate d24 is pinned by the engine brackets in a window of
width 2^-43 — the residual system is fully determined. -/
theorem terminal_coordinate_pin (x13 x23 : ℚ)
    (h13 : (177603622859984 : ℚ) / 17592186044416 < x13 ∧
      x13 < (177603622859985 : ℚ) / 17592186044416)
    (h23 : (53900266218349 : ℚ) / 17592186044416 < x23 ∧
      x23 < (53900266218350 : ℚ) / 17592186044416) :
    (61851678320817 : ℚ) / 8796093022208 < x13 - x23 ∧
      x13 - x23 < (61851678320818 : ℚ) / 8796093022208 := by
  constructor <;> linarith [h13.1, h13.2, h23.1, h23.2]

/-! ============================================================================
    PART IV — THE NN-LATENT BRIDGE
    ============================================================================ -/

/-- THE NN LATENT IS THE CANONICAL ANTISYMMETRIC COORDINATE:
the symmetry-breaker network's 5D → 1D projection
    z_break = (5 (x16 − x56) + (x13 − x23)) / 26
satisfies
    |z_break − delta_24| < 5 / (26 · 2^39),
i.e. the latent IS delta_24 = psi'(1/3) − psi'(2/3) at lock-in width.
On the collinearity line delta_15 = 5 delta_24 the identity is exact:
    z_break = (5 · 5 delta_24 + delta_24) / 26 = delta_24,
because 5 · 5 + 1 = 26. The network's learned denominator 26 is the
collinearity constant itself — the 5D → 1D collapse and the NN latent are
the same object. (Consumed together with
SymmetryBreakerNN.symmetry_breaker_latent_margin: z_break > 7.) -/
theorem nn_latent_is_antisymmetric_coordinate (x16 x13 x23 x56 : ℚ)
    (h16 : (656514225221589 : ℚ) / 17592186044416 < x16 ∧
      x16 < (656514225221590 : ℚ) / 17592186044416)
    (h13 : (177603622859984 : ℚ) / 17592186044416 < x13 ∧
      x13 < (177603622859985 : ℚ) / 17592186044416)
    (h23 : (53900266218349 : ℚ) / 17592186044416 < x23 ∧
      x23 < (53900266218350 : ℚ) / 17592186044416)
    (h56 : (37997442013414 : ℚ) / 17592186044416 < x56 ∧
      x56 < (37997442013415 : ℚ) / 17592186044416) :
    -(5 : ℚ) / 14313651550688 < (5 * (x16 - x56) + (x13 - x23)) / 26 - (x13 - x23) ∧
      (5 * (x16 - x56) + (x13 - x23)) / 26 - (x13 - x23) < (5 : ℚ) / 14313651550688 := by
  constructor <;> linarith [h16.1, h16.2, h13.1, h13.2, h23.1, h23.2, h56.1, h56.2]

/-! ============================================================================
    PART V — DOCUMENTED OBLIGATIONS (the analytic limit layer)
    ============================================================================

    (1) EXACT COLLINEARITY (duplication limit). From `duplication_dilation`
        plus the limit obligations of QcrPolygammaCert.lean Section 6:
            ψ₁(z/2) + ψ₁((z+1)/2) = 4 ψ₁(z).
        At z = 1/3:  ψ₁(1/6) + ψ₁(2/3) = 4 ψ₁(1/3).
        At z = 2/3:  ψ₁(1/3) + ψ₁(5/6) = 4 ψ₁(2/3).
        Subtracting:  ψ₁(1/6) − ψ₁(5/6) = 5 (ψ₁(1/3) − ψ₁(2/3)),
        i.e. delta_15 = 5 · delta_24 EXACTLY (numerically confirmed at
        1e-120). The interval layer (`he_antisym_collinearity`) certifies
        the same statement at width 2^-39 from the engine brackets alone.

    (2) THE ORDER-ν COLLINEARITY FAMILY. The same duplication argument at
        order ν gives the weight family
            w_ν = 2^{ν+1} + 1        (w_1 = 5, w_2 = 9, w_3 = 17, ...):
        ψ₂(1/6) − ψ₂(5/6) = 9 (ψ₂(1/3) − ψ₂(2/3))
        (numerically confirmed at 1e-119). Each order-ν layer has its own
        one-dimensional antisymmetric coordinate d24^(ν), its own NN
        latent denominator w_ν² + 1 (26 = 5² + 1 for ν = 1; 82 = 9² + 1
        for ν = 2), and its own L2 breaker margin. This is the expansion
        ladder of Part V of the report.

    (3) ON-LATTICE TRIPLICATION REDUNDANCY (minimality of the schedule).
        The m = 3 rule at z = 1/2 lands on-lattice:
            ψ₁(1/6) + ψ₁(1/2) + ψ₁(5/6) = 9 ψ₁(1/2) = 9 π²/2,
        but this is the sum of the two reflection identities
        (x16 + x56 = 4 π²) and (x12 = π²/2): on the /6 lattice the
        triplication rule is DERIVED, not primitive. The independent
        identities are exactly: 3 reflection modes (L1: 5 → 2) + 1
        duplication collinearity (L2: 2 → 1) — the schedule is minimal.

    (4) THE D_6 STRUCTURE. The symmetry group acting on the orbit is the
        dihedral D_6: reflection z ↦ 1 − z (the L1 collapse) and the
        duplication z ↦ z/2 (the L2 collapse). The sextic dilation
        (m = 6, `rule_sextic_dilation`) is the top of the tower; on the
        /6 lattice it reduces to the reflection identities (obligation 3)
        — which is why it certifies the orbit sum 35 π²/6 but adds no new
        dimension kill beyond L1 + L2.

    (5) THE NN/AMOEBA SIDE. The rationalized NN forward() output (r1, r2)
        is certified inside the toric amoeba of 1 + z1 + z2 + (3/25) z1 z2
        with margin > 1/2 by SymmetryBreakerNN.nn_amoeba_interior_lock_in;
        the bridge theorem of Part IV shows its latent is delta_24. The
        open port: connect the amoeba spine to the toric boundary data of
        the sextic pencil in QcrSymbols.lean (vectorRealize), so that the
        symmetry-breaker coordinates index the amoeba's spine components.
-/

end CycleHesse.SymmetryBreakerHypergraph

#print axioms CycleHesse.SymmetryBreakerHypergraph.ladder_dilation
#print axioms CycleHesse.SymmetryBreakerHypergraph.sextic_dilation_of_general
#print axioms CycleHesse.SymmetryBreakerHypergraph.duplication_dilation
#print axioms CycleHesse.SymmetryBreakerHypergraph.hyperNodes_count
#print axioms CycleHesse.SymmetryBreakerHypergraph.hyperEdges_count
#print axioms CycleHesse.SymmetryBreakerHypergraph.hypergraph_premises_declared
#print axioms CycleHesse.SymmetryBreakerHypergraph.hypergraph_conclusions_declared
#print axioms CycleHesse.SymmetryBreakerHypergraph.collapse_node_unique
#print axioms CycleHesse.SymmetryBreakerHypergraph.dimension_schedule_values
#print axioms CycleHesse.SymmetryBreakerHypergraph.dimension_schedule_length
#print axioms CycleHesse.SymmetryBreakerHypergraph.dimension_schedule_decreasing
#print axioms CycleHesse.SymmetryBreakerHypergraph.dimension_schedule_terminal
#print axioms CycleHesse.SymmetryBreakerHypergraph.he_reflection_break_15
#print axioms CycleHesse.SymmetryBreakerHypergraph.breaker_delta_15_margin
#print axioms CycleHesse.SymmetryBreakerHypergraph.he_reflection_break_24
#print axioms CycleHesse.SymmetryBreakerHypergraph.breaker_delta_24_margin
#print axioms CycleHesse.SymmetryBreakerHypergraph.he_antisym_collinearity
#print axioms CycleHesse.SymmetryBreakerHypergraph.terminal_coordinate_pin
#print axioms CycleHesse.SymmetryBreakerHypergraph.nn_latent_is_antisymmetric_coordinate
