import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H2_R1
import Mathlib

/-!
# Reduction wp-hodge-conjecture.R3.H2.R1.H2.R1.H2.R1

Decomposes intermediate-degree (`1 ≤ k` and `k + 1 ≤ d`) off-diagonal period vanishing on
`Z ⊓ B` (`OMA.R_wp_hodge_conjecture_R3_H2_R1_H2_R1.H2`) into:
* `H1`: Pure-boundary Stokes off-diagonal period vanishing on `X` for smooth `2k`-boundaries
  (closed unconditionally by relative Whitney chain smoothing plus smooth-simplex Stokes).
* `H2`: Algebraic `k`-support cycle smoothing inside `X` and off-diagonal period calibration.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H2_R1_H2_R1

open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators

/-- Pure-boundary off-diagonal period vanishing on `X` for smooth `2k`-boundaries
(`1 ≤ k`, `k + 1 ≤ d`). -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k + 1 ≤ d →
  ∀ b : Chain (2 * k + 1) (HSpace n),
    ChainIn X b → IsSmoothChain (boundary (2 * k) b) →
    ∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω →
      period ω (boundary (2 * k) b) = 0

/-- Algebraic `k`-support cycle smoothing inside `X` and off-diagonal period calibration
(`1 ≤ k`, `k + 1 ≤ d`). -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k + 1 ≤ d →
  ∀ Y : Set (HSpace n), Y ⊆ X → SmallSupport n k Y →
  ∀ a : Chain (2 * k) (HSpace n), ChainIn Y a → IsCycle a →
    ∃ a' : Chain (2 * k) (HSpace n),
      ChainIn X a' ∧ IsSmoothChain a' ∧ IsCycle a' ∧
      (∃ b₀ : Chain (2 * k + 1) (HSpace n), ChainIn X b₀ ∧ boundary (2 * k) b₀ = a - a') ∧
      ∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω a' = 0

section Helpers

private lemma period_zero_chain {n m : ℕ} (ω : AmbientForm (HSpace n) m) :
    period ω (0 : Chain m (HSpace n)) = 0 := by
  simp [period]

private lemma period_add_chain {n m : ℕ} (ω : AmbientForm (HSpace n) m)
    (c₁ c₂ : Chain m (HSpace n)) :
    period ω (c₁ + c₂) = period ω c₁ + period ω c₂ := by
  unfold period
  exact Finsupp.sum_add_index' (by intro _; simp) (by intro _ a b; push_cast; ring)

private lemma period_smul_chain {n m : ℕ} (ω : AmbientForm (HSpace n) m)
    (r : ℚ) (c : Chain m (HSpace n)) :
    period ω (r • c) = (r : ℂ) * period ω c := by
  unfold period
  rw [Finsupp.sum_smul_index' (by intro _; simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [smul_eq_mul, Rat.cast_mul, mul_assoc]

private lemma period_sub_chain {n m : ℕ} (ω : AmbientForm (HSpace n) m)
    (c₁ c₂ : Chain m (HSpace n)) :
    period ω (c₁ - c₂) = period ω c₁ - period ω c₂ := by
  rw [sub_eq_add_neg, period_add_chain, show -c₂ = (-1 : ℚ) • c₂ by simp,
    period_smul_chain]
  simp [sub_eq_add_neg]

private lemma isSmoothChain_add {n m : ℕ} {c₁ c₂ : Chain m (HSpace n)}
    (h₁ : IsSmoothChain c₁) (h₂ : IsSmoothChain c₂) : IsSmoothChain (c₁ + c₂) := by
  intro s hs
  by_cases h0 : c₁ s = 0
  · exact h₂ s (by simpa [h0] using hs)
  · exact h₁ s h0

private lemma isSmoothChain_smul {n m : ℕ} {c : Chain m (HSpace n)} (r : ℚ)
    (h : IsSmoothChain c) : IsSmoothChain (r • c) := by
  intro s hs
  exact h s (fun h0 => hs (by simp [h0]))

private lemma isSmoothChain_sub {n m : ℕ} {c₁ c₂ : Chain m (HSpace n)}
    (h₁ : IsSmoothChain c₁) (h₂ : IsSmoothChain c₂) : IsSmoothChain (c₁ - c₂) := by
  rw [sub_eq_add_neg, show -c₂ = (-1 : ℚ) • c₂ by simp]
  exact isSmoothChain_add h₁ (isSmoothChain_smul (-1) h₂)

private lemma span_Z_isSmooth {n k : ℕ} {X : Set (HSpace n)}
    {c : Chain (2 * k) (HSpace n)}
    (hc : c ∈ Submodule.span ℚ {a : Chain (2 * k) (HSpace n) |
      ChainIn X a ∧ IsSmoothChain a ∧ IsCycle a}) :
    IsSmoothChain c := by
  induction hc using Submodule.span_induction with
  | mem _ h => exact h.2.1
  | zero => exact fun _ ne => (ne rfl).elim
  | add _ _ _ _ h₁ h₂ => exact isSmoothChain_add h₁ h₂
  | smul r _ _ h => exact isSmoothChain_smul r h

private lemma decompose_B {n d k : ℕ} {X : Set (HSpace n)}
    (hAlg : ∀ Y : Set (HSpace n), Y ⊆ X → SmallSupport n k Y →
      ∀ a : Chain (2 * k) (HSpace n), ChainIn Y a → IsCycle a →
        ∃ a' : Chain (2 * k) (HSpace n),
          ChainIn X a' ∧ IsSmoothChain a' ∧ IsCycle a' ∧
          (∃ b₀ : Chain (2 * k + 1) (HSpace n), ChainIn X b₀ ∧ boundary (2 * k) b₀ = a - a') ∧
          ∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω a' = 0)
    {c : Chain (2 * k) (HSpace n)}
    (hc : c ∈ Submodule.span ℚ {x : Chain (2 * k) (HSpace n) |
      (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x) ∨
      (∃ s : Simplex (2 * k + 1) (HSpace n), (∀ t, s t ∈ X) ∧
        x = boundary (2 * k) (Finsupp.single s 1))}) :
    ∃ (a_sm : Chain (2 * k) (HSpace n)) (b : Chain (2 * k + 1) (HSpace n)),
      IsSmoothChain a_sm ∧
      (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω a_sm = 0) ∧
      ChainIn X b ∧ c = a_sm + boundary (2 * k) b := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨Y, hYX, hYss, hxY, hxC⟩ | ⟨s, hsX, rfl⟩
    · obtain ⟨a', _, ha'Sm, _, ⟨b₀, hb₀X, hb₀⟩, ha'Per⟩ := hAlg Y hYX hYss x hxY hxC
      refine ⟨a', b₀, ha'Sm, ha'Per, hb₀X, ?_⟩
      rw [hb₀]; abel
    · refine ⟨0, Finsupp.single s 1, fun _ ne => (ne rfl).elim,
        fun ω _ => period_zero_chain ω, ?_, by simp⟩
      intro τ hτ t
      have heq : τ = s := by
        by_contra hne
        exact hτ (Finsupp.single_eq_of_ne hne)
      rw [heq]; exact hsX t
  | zero =>
    exact ⟨0, 0, fun _ ne => (ne rfl).elim, fun ω _ => period_zero_chain ω,
      OMA.R_wp_hodge_conjecture_R3.zero_in _ _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ax, bx, haxSm, haxPer, hbxX, hxEq⟩ := hx
    obtain ⟨ay, by_, haySm, hayPer, hbyX, hyEq⟩ := hy
    refine ⟨ax + ay, bx + by_, isSmoothChain_add haxSm haySm,
      fun ω hω => by rw [period_add_chain, haxPer ω hω, hayPer ω hω, add_zero],
      OMA.R_wp_hodge_conjecture_R3.sum_in hbxX hbyX (Subset.refl X) (Subset.refl X), ?_⟩
    rw [hxEq, hyEq, map_add]; abel
  | smul r x _ hx =>
    obtain ⟨ax, bx, haxSm, haxPer, hbxX, hxEq⟩ := hx
    refine ⟨r • ax, r • bx, isSmoothChain_smul r haxSm,
      fun ω hω => by rw [period_smul_chain, haxPer ω hω, mul_zero],
      OMA.R_wp_hodge_conjecture_R3.scale_in hbxX r, ?_⟩
    rw [hxEq, map_smul, smul_add]

end Helpers

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H2_R1.H2 := by
  intro hStokes hAlg n d X hX k hk1 hkd
  dsimp only
  intro c hcZ hcB ω hω
  have hcSm : IsSmoothChain c := span_Z_isSmooth hcZ
  obtain ⟨a_sm, b, haSm, haPer, hbX, hcEq⟩ := decompose_B (hAlg n d X hX k hk1 hkd) hcB
  have hbdEq : boundary (2 * k) b = c - a_sm := by
    rw [hcEq]; abel
  have hbdSm : IsSmoothChain (boundary (2 * k) b) := by
    rw [hbdEq]; exact isSmoothChain_sub hcSm haSm
  have hbdPer : period ω (boundary (2 * k) b) = 0 :=
    hStokes n d X hX k hk1 hkd b hbX hbdSm ω hω
  rw [hcEq, period_add_chain, haPer ω hω, hbdPer, add_zero]

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H2_R1_H2_R1