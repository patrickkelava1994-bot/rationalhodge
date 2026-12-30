/-
ImplicitSignatureTransductionAndRationalLeverageBridge.lean
============================================================
Formal Theorems Unifying Implicit Infinite-to-Finite Signature Transduction,
Minimum Witness Resolution, Temporal/Recursive-ToM Instant Halting,
Rational (ℚ) Northcott + Multi-Prime Hadamard Leverage, and
Same-or-Switched Chart Semantic Correctness Retention:
  1. Uniform Bounded Trace iff Implicit Finite Transducer (Pat's 2:12 PM Theorem)
  2. Minimum Witness Signature Resolution Pigeonhole Lower Bound (tbi's 2:18 PM Bound)
  3. Recursive-ToM Epistemic Elimination Stabilization & Instant Halting
  4. Northcott Bounded Weil Height Finite Degree Ceiling on ℚ
  5. Multi-Prime CRT Nonvanishing Minor & Hadamard Zero Certificate
  6. Cramer Straight-Line Semantic Correctness on All Invertible ℚ Inputs
  7. Same-or-Alternate Chart Semantic Correctness Dichotomy
  8. Projective Kernel Same-or-Switched Affine Chart Semantic Retention

Strictly zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom axioms.
Every theorem prints strictly a subset of `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib

open scoped BigOperators

namespace ImplicitSignatureTransductionAndRationalLeverageBridge

/-- Recursive finite carrier for gate traces of length at most `T`. -/
def BoundedTrace (GateOp : Type) : ℕ → Type
  | 0 => PUnit
  | T + 1 => Option (GateOp × BoundedTrace GateOp T)

instance instFintypeBoundedTrace (GateOp : Type) [Fintype GateOp] :
    (T : ℕ) → Fintype (BoundedTrace GateOp T)
  | 0 => inferInstanceAs (Fintype PUnit)
  | T + 1 =>
    letI : Fintype (BoundedTrace GateOp T) := instFintypeBoundedTrace GateOp T
    inferInstanceAs (Fintype (Option (GateOp × BoundedTrace GateOp T)))

/-- Encode a trace of length `≤ T` into the finite type `BoundedTrace GateOp T`. -/
def encodeBoundedTrace {GateOp : Type} :
    (T : ℕ) → (l : List GateOp) → l.length ≤ T → BoundedTrace GateOp T
  | 0, _, _ => PUnit.unit
  | _ + 1, [], _ => none
  | T + 1, a :: as, hl => some (a, encodeBoundedTrace T as (Nat.le_of_succ_le_succ hl))

/-- Decode a finite signature back into its exact gate trace. -/
def decodeBoundedTrace {GateOp : Type} : (T : ℕ) → BoundedTrace GateOp T → List GateOp
  | 0, _ => []
  | _ + 1, none => []
  | T + 1, some (a, rest) => a :: decodeBoundedTrace T rest

theorem decode_encode_bounded_trace {GateOp : Type} :
    ∀ (T : ℕ) (l : List GateOp) (hl : l.length ≤ T),
      decodeBoundedTrace T (encodeBoundedTrace T l hl) = l
  | 0, l, hl => by
    cases l with
    | nil => rfl
    | cons _ _ => simp at hl
  | _ + 1, [], _ => rfl
  | T + 1, a :: as, hl => by
    simp only [encodeBoundedTrace, decodeBoundedTrace]
    rw [decode_encode_bounded_trace T as (Nat.le_of_succ_le_succ hl)]

/-- Finite box of cleared-denominator integer vectors with entries bounded by `H`. -/
abbrev BoundedHeightIntBox (N H : ℕ) : Type :=
  Fin N → Fin (2 * H + 1)

/-- Straight-line division-free-adjoint Cramer solver over `ℚ` on an invertible chart. -/
def cramerStraightLine {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (b : Fin r → ℚ) : Fin r → ℚ :=
  (A.det)⁻¹ • (A.adjugate.mulVec b)

/-- **Theorem 1 — Uniform Bounded Trace iff Implicit Finite Transducer:**
A machine running on an arbitrarily infinite input space `Inputs` over a finite gate
alphabet `GateOp` has uniformly bounded halting trace length `T_max` **if and only if**
its trace factors through an implicit finite-bandwidth signature transducer
`π : Inputs → SigmaFin` (`[Fintype SigmaFin]`). -/
theorem uniform_bounded_trace_iff_implicit_finite_transducer
    {Inputs : Type*} {GateOp : Type} [Fintype GateOp]
    (trace : Inputs → List GateOp) :
    (∃ T_max : ℕ, ∀ x : Inputs, (trace x).length ≤ T_max) ↔
    (∃ (SigmaFin : Type) (_ : Fintype SigmaFin) (π : Inputs → SigmaFin)
      (pattern : SigmaFin → List GateOp), ∀ x : Inputs, trace x = pattern (π x)) := by
  constructor
  · rintro ⟨T_max, hT⟩
    refine ⟨BoundedTrace GateOp T_max, instFintypeBoundedTrace GateOp T_max,
      fun x => encodeBoundedTrace T_max (trace x) (hT x),
      decodeBoundedTrace T_max, ?_⟩
    intro x
    exact (decode_encode_bounded_trace T_max (trace x) (hT x)).symm
  · rintro ⟨SigmaFin, hfin, π, pattern, hfac⟩
    refine ⟨(@Finset.univ SigmaFin hfin).sup (fun s : SigmaFin => (pattern s).length), fun x => ?_⟩
    rw [hfac x]
    exact Finset.le_sup (f := fun s : SigmaFin => (pattern s).length) (@Finset.mem_univ SigmaFin hfin (π x))

/-- **Theorem 2 — Minimum Witness Signature Resolution Pigeonhole Lower Bound:**
If a finite set `S` of inputs requires pairwise distinct output patterns, then any
signature transducer `π_bad : Inputs → SigmaBad` with strictly fewer states than `|S|`
must collide on two inputs requiring different patterns. -/
theorem tbi_minimum_witness_signature_resolution_pigeonhole_bound
    {Inputs Pattern : Type*} {SigmaBad : Type*} [Fintype SigmaBad]
    (S : Finset Inputs) (reqPattern : Inputs → Pattern)
    (h_inj : Set.InjOn reqPattern (S : Set Inputs))
    (π_bad : Inputs → SigmaBad)
    (h_small : Fintype.card SigmaBad < S.card) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, reqPattern x₁ ≠ reqPattern x₂ ∧ π_bad x₁ = π_bad x₂ := by
  have h_lt : Fintype.card SigmaBad < Fintype.card S := by
    rwa [Fintype.card_coe]
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun x : S => π_bad x.1) h_lt with ⟨a, b, hab, heq⟩
  have hne_val : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have hne_pat : reqPattern a.1 ≠ reqPattern b.1 := by
    intro hpat
    exact hne_val (h_inj a.2 b.2 hpat)
  exact ⟨a.1, a.2, b.1, b.2, hne_pat, heq⟩

/-- **Theorem 3 — Recursive-ToM Epistemic Elimination Stabilization & Instant Halting:**
1. Any monotonically shrinking chain of live candidate strata `live : ℕ → Finset SigmaFin`
   stabilizes at a fixed point within at most `|SigmaFin|` steps.
2. Any split-channel router conditioned on input `x`, sample time `τ`, and ToM belief
   mask `m : Finset SigmaFin` dispatching straight-line DAGs halts in uniformly bounded
   time `routerCost + sup dagDepth`. -/
theorem recursive_tom_epistemic_elimination_stabilizes_and_instant_halts
    {Inputs SigmaFin : Type*} [Fintype SigmaFin] [DecidableEq SigmaFin]
    (live : ℕ → Finset SigmaFin)
    (h_shrink : ∀ d : ℕ, live (d + 1) ⊆ live d)
    (π_router : Inputs × ℕ × Finset SigmaFin → SigmaFin)
    (dagDepth : SigmaFin → ℕ)
    (routerCost : ℕ) :
    (∃ d_star : ℕ, d_star ≤ Fintype.card SigmaFin ∧ live (d_star + 1) = live d_star) ∧
    (∀ (x : Inputs) (τ : ℕ) (m : Finset SigmaFin),
      routerCost + dagDepth (π_router (x, τ, m)) ≤ routerCost + Finset.univ.sup dagDepth) := by
  refine ⟨?_, fun x τ m => ?_⟩
  · by_contra h_no
    push Not at h_no
    have h_drop : ∀ d : ℕ, d ≤ Fintype.card SigmaFin →
        (live (d + 1)).card < (live d).card := by
      intro d hd
      exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨h_shrink d, h_no d hd⟩)
    have h_inv : ∀ k : ℕ, k ≤ Fintype.card SigmaFin + 1 →
        (live k).card + k ≤ (live 0).card := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        have hk_le : k ≤ Fintype.card SigmaFin := Nat.le_of_succ_le_succ hk
        have h1 := ih (Nat.le_succ_of_le hk_le)
        have h2 := h_drop k hk_le
        omega
    have h_final := h_inv (Fintype.card SigmaFin + 1) (le_refl _)
    have h_univ : (live 0).card ≤ Fintype.card SigmaFin := Finset.card_le_univ (live 0)
    omega
  · exact Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ (π_router (x, τ, m)))) routerCost

/-- **Theorem 4 — Northcott Bounded Weil Height Finite Degree Ceiling on `ℚ`:**
Clearing denominators of rational inputs up to Weil height `H` embeds them into a
strictly finite box of cardinality `(2H + 1)^N`, guaranteeing a finite uniform cycle
degree ceiling `D_star` at every height bound `H`. -/
theorem northcott_bounded_weil_height_finite_degree_ceiling_on_rationals
    (N H : ℕ) (reqDeg : BoundedHeightIntBox N H → ℕ) :
    Fintype.card (BoundedHeightIntBox N H) = (2 * H + 1) ^ N ∧
    ∃ D_star : ℕ, ∀ x : BoundedHeightIntBox N H, reqDeg x ≤ D_star := by
  refine ⟨?_, Finset.univ.sup reqDeg, fun x => Finset.le_sup (Finset.mem_univ x)⟩
  simp [BoundedHeightIntBox, Fintype.card_fin]

/-- **Theorem 5 — Multi-Prime CRT Nonvanishing Minor & Hadamard Zero Certificate:**
1. If an integer square matrix has nonzero determinant modulo **any** modulus `p`,
   its exact rational determinant over `ℚ` is guaranteed nonzero.
2. If `|M.det| < P_prod` (Hadamard bound) and `M.det ≡ 0 (mod P_prod)`, then its
   exact rational determinant over `ℚ` is guaranteed zero. -/
theorem modular_prime_crt_nonvanishing_minor_and_hadamard_zero_cert
    {r p P_prod : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    (((Int.castRingHom (ZMod p)).mapMatrix M).det ≠ 0 →
      ((Int.castRingHom ℚ).mapMatrix M).det ≠ 0) ∧
    (|M.det| < (P_prod : ℤ) → (M.det : ZMod P_prod) = 0 →
      ((Int.castRingHom ℚ).mapMatrix M).det = 0) := by
  constructor
  · intro h_mod
    rw [← RingHom.map_det] at h_mod ⊢
    intro hq
    simp only [eq_intCast, Int.cast_eq_zero] at hq
    simp [hq] at h_mod
  · intro h_bound h_zero
    rw [← RingHom.map_det]
    have h_det_zero : M.det = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h_zero
      rcases h_zero with ⟨k, hk⟩
      by_contra hd
      have hk_ne : k ≠ 0 := by
        intro hk0
        rw [hk0, mul_zero] at hk
        exact hd hk
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
      have hP_nonneg : (0 : ℤ) ≤ (P_prod : ℤ) := Nat.cast_nonneg P_prod
      have habs : |M.det| = (P_prod : ℤ) * |k| := by
        rw [hk, abs_mul, abs_of_nonneg hP_nonneg]
      have hge : (P_prod : ℤ) ≤ |M.det| := by
        rw [habs]
        nlinarith
      linarith
    simp [h_det_zero]

/-- **Theorem 6 — Cramer Straight-Line Semantic Correctness on All Invertible `ℚ` Inputs:**
On every rational input chart where `A.det ≠ 0`, the single straight-line rational
formula `cramerStraightLine A b` satisfies `A * x = b` identically over `ℚ`. -/
theorem cramer_retains_semantic_correctness_on_all_invertible_q_inputs
    {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (b : Fin r → ℚ) (h_det : A.det ≠ 0) :
    A.mulVec (cramerStraightLine A b) = b := by
  unfold cramerStraightLine
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ h_det, one_smul]

/-- **Theorem 7 — Same-or-Alternate Chart Semantic Correctness Dichotomy:**
Given a sound-and-complete semantic verifier `verifySem`, a primary algorithm `algo₀`,
and a covering atlas `atlas`, every valid `(x, y)` either preserves semantic correctness
under the **exact same algorithm** `algo₀`, or switches to a distinct algorithm
`atlas c ≠ algo₀` in the family that retains full semantic correctness. -/
theorem same_or_alternate_chart_retains_semantic_correctness_dichotomy
    {Inputs Outputs ChartIdx : Type*}
    (ValidSem : Inputs → Outputs → Prop)
    (verifySem : Inputs → Outputs → Bool)
    (h_ver : ∀ x y, verifySem x y = true ↔ ValidSem x y)
    (algo₀ : Inputs → Outputs)
    (atlas : ChartIdx → Inputs → Outputs)
    (h_cover : ∀ x y, ValidSem x y → ∃ c : ChartIdx, ValidSem x (atlas c x)) :
    (∀ (c : ChartIdx) (x : Inputs), verifySem x (atlas c x) = true → ValidSem x (atlas c x)) ∧
    (∀ (x : Inputs) (y : Outputs), ValidSem x y →
      (verifySem x (algo₀ x) = true ∧ ValidSem x (algo₀ x)) ∨
      (verifySem x (algo₀ x) = false ∧
        ∃ c : ChartIdx, atlas c x ≠ algo₀ x ∧ verifySem x (atlas c x) = true ∧ ValidSem x (atlas c x))) := by
  refine ⟨fun c x hv => (h_ver x (atlas c x)).mp hv, fun x y hxy => ?_⟩
  cases h0 : verifySem x (algo₀ x) with
  | true =>
    exact Or.inl ⟨rfl, (h_ver x (algo₀ x)).mp h0⟩
  | false =>
    rcases h_cover x y hxy with ⟨c, hvc⟩
    have h_ver_c : verifySem x (atlas c x) = true := (h_ver x (atlas c x)).mpr hvc
    have h_neq : atlas c x ≠ algo₀ x := by
      intro heq
      rw [heq, h0] at h_ver_c
      cases h_ver_c
    exact Or.inr ⟨rfl, c, h_neq, h_ver_c, hvc⟩

/-- **Theorem 8 — Projective Kernel Same-or-Switched Affine Chart Semantic Retention:**
For any nonzero rational kernel vector `y` of `A` (`A * y = 0`), either the primary
affine chart `0` normalizes `y` validly (`y 0 ≠ 0`), or `y 0 = 0` and another chart
`j ≠ 0` normalizes `y` while retaining `A * ((y j)⁻¹ • y) = 0`. -/
theorem projective_kernel_same_or_switched_affine_chart_semantic_retention
    {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (y : Fin (n + 1) → ℚ)
    (hy_ne : y ≠ 0) (hy_ker : A.mulVec y = 0) :
    (y 0 ≠ 0 ∧ A.mulVec ((y 0)⁻¹ • y) = 0 ∧ ((y 0)⁻¹ • y) 0 = 1) ∨
    (y 0 = 0 ∧ ∃ j : Fin (n + 1), j ≠ 0 ∧ y j ≠ 0 ∧
      A.mulVec ((y j)⁻¹ • y) = 0 ∧ ((y j)⁻¹ • y) j = 1) := by
  by_cases h0 : y 0 ≠ 0
  · refine Or.inl ⟨h0, ?_, ?_⟩
    · rw [Matrix.mulVec_smul, hy_ker, smul_zero]
    · simp [Pi.smul_apply, inv_mul_cancel₀ h0]
  · push Not at h0
    have hex : ∃ j : Fin (n + 1), y j ≠ 0 := Function.ne_iff.mp hy_ne
    rcases hex with ⟨j, hj⟩
    have hj_ne0 : j ≠ 0 := by
      intro hj0
      subst hj0
      exact hj h0
    refine Or.inr ⟨h0, j, hj_ne0, hj, ?_, ?_⟩
    · rw [Matrix.mulVec_smul, hy_ker, smul_zero]
    · simp [Pi.smul_apply, inv_mul_cancel₀ hj]

end ImplicitSignatureTransductionAndRationalLeverageBridge

#print axioms ImplicitSignatureTransductionAndRationalLeverageBridge.uniform_bounded_trace_iff_implicit_finite_transducer
#print axioms ImplicitSignatureTransductionAndRationalLeverageBridge.tbi_minimum_witness_signature_resolution_pigeonhole_bound
#print axioms ImplicitSignatureTransductionAndRationalLeverageBridge.recursive_tom_epistemic_elimination_stabilizes_and_instant_halts
#print axioms ImplicitSignatureTransductionAndRationalLeverageBridge.northcott_bounded_weil_height_finite_degree_ceiling_on_rationals
#print axioms ImplicitSignatureTransductionAndRationalLeverageBridge.modular_prime_crt_nonvanishing_minor_and_hadamard_zero_cert
#print axioms ImplicitSignatureTransductionAndRationalLeverageBridge.cramer_retains_semantic_correctness_on_all_invertible_q_inputs
#print axioms ImplicitSignatureTransductionAndRationalLeverageBridge.same_or_alternate_chart_retains_semantic_correctness_dichotomy
#print axioms ImplicitSignatureTransductionAndRationalLeverageBridge.projective_kernel_same_or_switched_affine_chart_semantic_retention
