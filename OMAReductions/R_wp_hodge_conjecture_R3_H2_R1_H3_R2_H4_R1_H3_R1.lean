import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1
import Mathlib

/-!
# Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H3.R1

Refines positive-degree (`1 ≤ k ≤ d`) Stokes off-diagonal period vanishing
(`OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1.H3`):
1. Collapses `c ∈ Submodule.span ℚ {x | ∃ b, ChainIn X b ∧ boundary (2 * k) b = x}` inline into a
   single bounding rational `(2 * k + 1)`-chain `b` in `X` (`ChainIn X b ∧ boundary (2 * k) b = c`).
2. Splits into:
   * `H1`: Unconditional top-degree (`k = d`, `1 ≤ d`, covering all smooth projective curves `d = 1`)
     off-diagonal period vanishing on smooth `2d`-chains in `X`.
   * `H2`: Intermediate-degree (`1 ≤ k` and `k + 1 ≤ d`) relative Whitney chain smoothing in `X`
     (replacing a continuous bounding `(2k+1)`-chain `b` in `X` whose boundary is smooth by a
     smooth `(2k+1)`-chain `b'` in `X` with the same boundary).
   * `H3`: Intermediate-degree (`1 ≤ k` and `k + 1 ≤ d`) smooth-chain simplex Stokes period
     vanishing on `X` for closed off-diagonal `(a, b)`-forms.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1_H3_R1

open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators

/-- Top-degree (`k = d`, `1 ≤ d`) unconditional off-diagonal period vanishing on smooth `2d`-chains
in `X`. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    ∀ c : Chain (2 * d) (HSpace n), ChainIn X c → IsSmoothChain c →
    ∀ ω : AmbientForm (HSpace n) (2 * d), OffDiagonalTest X d d ω → period ω c = 0

/-- Intermediate-degree (`1 ≤ k` and `k + 1 ≤ d`) relative Whitney smoothing of a continuous
`(2k + 1)`-chain in `X` with smooth boundary. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k + 1 ≤ d →
  ∀ b : Chain (2 * k + 1) (HSpace n), ChainIn X b → IsSmoothChain (boundary (2 * k) b) →
    ∃ b' : Chain (2 * k + 1) (HSpace n),
      ChainIn X b' ∧ IsSmoothChain b' ∧ boundary (2 * k) b' = boundary (2 * k) b

/-- Intermediate-degree (`1 ≤ k` and `k + 1 ≤ d`) smooth-chain simplex Stokes vanishing on `X` for
closed off-diagonal `(a, b)`-forms. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k + 1 ≤ d →
  ∀ b' : Chain (2 * k + 1) (HSpace n),
    ChainIn X b' → IsSmoothChain b' → IsSmoothChain (boundary (2 * k) b') →
    ∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω →
      period ω (boundary (2 * k) b') = 0

section Helpers

private lemma span_boundary_single {n m : ℕ} {X : Set (HSpace n)}
    {c : Chain m (HSpace n)}
    (hc : c ∈ Submodule.span ℚ {x : Chain m (HSpace n) |
      ∃ b : Chain (m + 1) (HSpace n), ChainIn X b ∧ boundary m b = x}) :
    ∃ b : Chain (m + 1) (HSpace n), ChainIn X b ∧ boundary m b = c := by
  induction hc using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, OMA.R_wp_hodge_conjecture_R3.zero_in _ _, map_zero (boundary m)⟩
  | add x y _ _ hx hy =>
    obtain ⟨bx, hbxX, hbx⟩ := hx
    obtain ⟨by_, hbyX, hby⟩ := hy
    refine ⟨bx + by_,
      OMA.R_wp_hodge_conjecture_R3.sum_in hbxX hbyX (Subset.refl X) (Subset.refl X), ?_⟩
    rw [map_add, hbx, hby]
  | smul q x _ hx =>
    obtain ⟨bx, hbxX, hbx⟩ := hx
    refine ⟨q • bx, OMA.R_wp_hodge_conjecture_R3.scale_in hbxX q, ?_⟩
    rw [map_smul, hbx]

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1.H3 := by
  intro hTop hSmooth hStokes n d X hX k hk1 hkd c hcX hcSm _ hcB ω hω
  rcases hkd.eq_or_lt with hkeq | hklt
  · cases hkeq
    exact hTop n d X hX hk1 c hcX hcSm ω hω
  · obtain ⟨b, hbX, hbd⟩ := span_boundary_single hcB
    have hbdSm : IsSmoothChain (boundary (2 * k) b) := by
      rw [hbd]; exact hcSm
    obtain ⟨b', hb'X, hb'Sm, hbd'⟩ := hSmooth n d X hX k hk1 hklt b hbX hbdSm
    have hbd'Sm : IsSmoothChain (boundary (2 * k) b') := by
      rw [hbd']; exact hbdSm
    rw [← hbd, ← hbd']
    exact hStokes n d X hX k hk1 hklt b' hb'X hb'Sm hbd'Sm ω hω

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1_H3_R1
