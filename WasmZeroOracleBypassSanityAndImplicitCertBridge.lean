/-
WasmZeroOracleBypassSanityAndImplicitCertBridge.lean
====================================================
Zero-Oracle Dual-Bypass WASM Neural Turing Machine, Mandatory `sanity_bit`
Hard-Reset Invariant, Cone-Guarded Plasticity Descent, and Forced Implicit
Algebraicity Certificate Soundness.

Strictly zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom axioms.
Every theorem prints strictly `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib

open scoped BigOperators

namespace WasmZeroOracleBypassSanityAndImplicitCertBridge

section AntiEncryptedOracle

/-- **Theorem 1 — Pigeonhole / Shannon Anti-Encrypted-Oracle & Input-Dependence Bound:**
1. Any lookup / decryption table `oracle : Seeds → Cert` indexed by a finite seed pool `Seeds`
   can emit at most `Seeds.card` distinct certificates (so if a frozen machine emits
   `C_emitted.card > Seeds.card` distinct verified certificates on post-commit challenges,
   no `Seeds`-indexed hardcoded or encrypted oracle table can cover `C_emitted`).
2. At any fixed frozen state `s₀`, emitting at least two distinct certificates across a
   challenge set `S` forces strict dependence on the challenge input. -/
theorem pigeonhole_anti_encrypted_oracle_input_dependence
    {State Input Cert : Type*} [DecidableEq Cert]
    (Seeds : Finset State)
    (C_emitted : Finset Cert)
    (h_cap : Seeds.card < C_emitted.card)
    (solve : State → Input → Cert)
    (s₀ : State)
    (S : Finset Input)
    (h_two : 2 ≤ (S.image (solve s₀)).card) :
    (∀ oracle : State → Cert, ¬ (C_emitted ⊆ Seeds.image oracle)) ∧
    (∃ x₁ ∈ S, ∃ x₂ ∈ S, solve s₀ x₁ ≠ solve s₀ x₂) := by
  constructor
  · intro oracle hsub
    have hle1 : C_emitted.card ≤ (Seeds.image oracle).card := Finset.card_le_card hsub
    have hle2 : (Seeds.image oracle).card ≤ Seeds.card := Finset.card_image_le
    omega
  · obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.image (solve s₀)).card)
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy₂
    exact ⟨x₁, hx₁, x₂, hx₂, hne⟩

end AntiEncryptedOracle

section DualSignalBypass

/-- Fenced residual dual-signal bypass: keeps raw Hodge input `x_raw` strictly separate
    from the self-modified neural channel `x_raw + γ * f_W(x_raw)`. -/
def dualBypass {d : ℕ} (f_W : (Fin d → ℝ) → (Fin d → ℝ)) (γ : ℝ)
    (x_raw : Fin d → ℝ) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (x_raw, fun i => x_raw i + γ * f_W x_raw i)

/-- **Theorem 2 — Fenced Dual-Signal Bypass Injectivity & Lossless Channel Recovery:**
Regardless of how arbitrarily or degenerately `f_W` is mutated (even rank-deficient or zero),
`dualBypass f_W γ` is strictly injective on `x_raw`, and subtracting the raw channel from
the fused channel recovers the exact neural modification `γ * f_W x_raw`. -/
theorem fenced_dual_signal_bypass_injectivity_and_recovery
    {d : ℕ} (f_W : (Fin d → ℝ) → (Fin d → ℝ)) (γ : ℝ) :
    Function.Injective (dualBypass f_W γ) ∧
    (∀ x_raw : Fin d → ℝ,
      (fun i => (dualBypass f_W γ x_raw).2 i - (dualBypass f_W γ x_raw).1 i) =
      (fun i => γ * f_W x_raw i)) := by
  constructor
  · intro x y hxy
    exact congrArg Prod.fst hxy
  · intro x_raw
    funext i
    simp [dualBypass]

end DualSignalBypass

section SanityBitHardReset

/-- State of Layer-1 self-modifying WASM neural Turing machine. -/
structure WasmNetState (α : Type*) where
  weights : α
  sanityBit : Bool
  overridden : Bool

/-- Guarded tick: any prior insanity, external override, or internal mutation fault
    unconditionally resets `weights` to `baseline` and suppresses emission (`false`). -/
def guardedStep {α : Type*} (baseline : α) (mutate : α → α × Bool)
    (s : WasmNetState α) : WasmNetState α × Bool :=
  if s.sanityBit = false ∨ s.overridden = true then
    ({ weights := baseline, sanityBit := true, overridden := false }, false)
  else
    let res := mutate s.weights
    if res.2 = false then
      ({ weights := baseline, sanityBit := true, overridden := false }, false)
    else
      ({ weights := res.1, sanityBit := true, overridden := false }, true)

/-- **Theorem 3 — Mandatory `sanity_bit` Hard-Reset Safety Invariant:**
1. If `s.sanityBit = false ∨ s.overridden = true ∨ (mutate s.weights).2 = false`,
   then `guardedStep` unconditionally resets to `{ weights := baseline, sanityBit := true, overridden := false }`
   and sets `allowEmit = false`.
2. Whenever `allowEmit = true`, no fault or external override occurred on that tick. -/
theorem sanity_bit_fault_or_override_mandatory_hard_reset
    {α : Type*} (baseline : α) (mutate : α → α × Bool) (s : WasmNetState α) :
    ((s.sanityBit = false ∨ s.overridden = true ∨ (mutate s.weights).2 = false) →
      guardedStep baseline mutate s =
        ({ weights := baseline, sanityBit := true, overridden := false }, false)) ∧
    ((guardedStep baseline mutate s).2 = true →
      s.sanityBit = true ∧ s.overridden = false ∧ (mutate s.weights).2 = true) := by
  constructor
  · intro hfault
    unfold guardedStep
    by_cases hpre : s.sanityBit = false ∨ s.overridden = true
    · simp [hpre]
    · have hmut : (mutate s.weights).2 = false := by
        rcases hfault with h1 | h2 | h3
        · exact absurd (Or.inl h1) hpre
        · exact absurd (Or.inr h2) hpre
        · exact h3
      simp [hpre, hmut]
  · intro hemit
    unfold guardedStep at hemit
    by_cases hpre : s.sanityBit = false ∨ s.overridden = true
    · simp [hpre] at hemit
    · push Not at hpre
      have hs : s.sanityBit = true := by cases h : s.sanityBit <;> simp_all
      have ho : s.overridden = false := by cases h : s.overridden <;> simp_all
      by_cases hm : (mutate s.weights).2 = false
      · simp [hpre, hm] at hemit
      · have hmt : (mutate s.weights).2 = true := by cases h : (mutate s.weights).2 <;> simp_all
        exact ⟨hs, ho, hmt⟩

end SanityBitHardReset

section ConeGuardedPlasticity

/-- **Theorem 4 — Cone-Guarded Plasticity Strict Descent vs. Sign-Flip Cheat:**
1. Under the cone guard `c * ∑ (g i)² ≤ ∑ g_mod i * g i` (`η > 0`, `c > 0`, `g ≠ 0`),
   the first-order directional update `-η * ∑ g_mod i * g i` is strictly negative (descent).
2. A sign-flip backprop cheat `g_mod i = -α * g i` (`α > 0`, `g ≠ 0`) has strictly negative
   inner product and strictly positive directional change (ascent), violating the cone guard. -/
theorem cone_guarded_plasticity_strict_descent_vs_sign_flip_cheat
    {n : ℕ} (g g_mod : Fin n → ℝ) (η c α : ℝ)
    (hη : 0 < η) (hc : 0 < c) (hα : 0 < α)
    (hnz : ∃ i : Fin n, g i ≠ 0)
    (hcone : c * (∑ i : Fin n, (g i) ^ 2) ≤ ∑ i : Fin n, g_mod i * g i) :
    (-η * (∑ i : Fin n, g_mod i * g i) ≤ -η * c * (∑ i : Fin n, (g i) ^ 2) ∧
      -η * c * (∑ i : Fin n, (g i) ^ 2) < 0) ∧
    (∑ i : Fin n, (-α * g i) * g i < 0 ∧
      ∑ i : Fin n, (-α * g i) * g i < c * (∑ i : Fin n, (g i) ^ 2)) := by
  have hsq_pos : 0 < ∑ i : Fin n, (g i) ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := hnz
    exact Finset.sum_pos' (fun i _ => sq_nonneg (g i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hcheat_eq : ∑ i : Fin n, (-α * g i) * g i = -α * ∑ i : Fin n, (g i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  refine ⟨⟨by nlinarith, by
      have hpos : 0 < η * c * ∑ i : Fin n, (g i) ^ 2 := mul_pos (mul_pos hη hc) hsq_pos
      linarith⟩, ⟨?_, ?_⟩⟩
  · rw [hcheat_eq]; nlinarith
  · rw [hcheat_eq]; nlinarith

end ConeGuardedPlasticity

section ForcedImplicitCert

/-- **Theorem 5 — Forced Implicit Algebraicity Certificate Soundness & Hodge Completeness Iff:**
1. **Unconditional Per-Output Soundness:** Over any commutative ring `R` (e.g. `ℚ[z₀..z₅]`),
   if `G = ∑ k, q k * f k` and `Σ_target - Σ_cycle = ∑ v, u v * dG v`, then
   `G ∈ Ideal.span (Set.range f)` (containment `Z ⊆ X`) AND `Σ_target ≡ Σ_cycle` in
   `R ⧸ Ideal.span (Set.range dG)` (exact cohomological equivalence modulo the Jacobian ideal).
2. **Conditional Universal Completeness Equivalence:** Having a total solver always emitting
   valid certificates for every Hodge class is logically equivalent to every Hodge class
   admitting an algebraic certificate. -/
theorem forced_implicit_certificate_algebraicity_soundness_and_hodge_iff
    {R : Type*} [CommRing R] {r : ℕ}
    (G sigTarget sigCycle : R)
    (f q : Fin r → R)
    (dG u : Fin 6 → R)
    (h_cont : G = ∑ k : Fin r, q k * f k)
    (h_coh : sigTarget - sigCycle = ∑ v : Fin 6, u v * dG v)
    {Class Cert : Type*}
    (IsHodge : Class → Prop)
    (ValidCert : Class → Cert → Prop)
    [Nonempty Cert] :
    (G ∈ Ideal.span (Set.range f) ∧
      Ideal.Quotient.mk (Ideal.span (Set.range dG)) sigTarget =
      Ideal.Quotient.mk (Ideal.span (Set.range dG)) sigCycle) ∧
    ((∃ solver : Class → Cert, ∀ γ, IsHodge γ → ValidCert γ (solver γ)) ↔
      (∀ γ, IsHodge γ → ∃ C, ValidCert γ C)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [h_cont]
    refine Submodule.sum_mem _ ?_
    intro k _
    exact Ideal.mul_mem_left _ (q k) (Ideal.subset_span ⟨k, rfl⟩)
  · rw [Ideal.Quotient.eq, h_coh]
    refine Submodule.sum_mem _ ?_
    intro v _
    exact Ideal.mul_mem_left _ (u v) (Ideal.subset_span ⟨v, rfl⟩)
  · constructor
    · rintro ⟨solver, hsol⟩ γ hγ
      exact ⟨solver γ, hsol γ hγ⟩
    · intro hex
      classical
      refine ⟨fun γ => if h : IsHodge γ then (hex γ h).choose else Classical.arbitrary Cert, ?_⟩
      intro γ hγ
      simp only [dif_pos hγ]
      exact (hex γ hγ).choose_spec

end ForcedImplicitCert

end WasmZeroOracleBypassSanityAndImplicitCertBridge

#print axioms WasmZeroOracleBypassSanityAndImplicitCertBridge.pigeonhole_anti_encrypted_oracle_input_dependence
#print axioms WasmZeroOracleBypassSanityAndImplicitCertBridge.fenced_dual_signal_bypass_injectivity_and_recovery
#print axioms WasmZeroOracleBypassSanityAndImplicitCertBridge.sanity_bit_fault_or_override_mandatory_hard_reset
#print axioms WasmZeroOracleBypassSanityAndImplicitCertBridge.cone_guarded_plasticity_strict_descent_vs_sign_flip_cheat
#print axioms WasmZeroOracleBypassSanityAndImplicitCertBridge.forced_implicit_certificate_algebraicity_soundness_and_hodge_iff
