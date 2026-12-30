import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1
import Mathlib

/-!
# Reduction wp-hodge-conjecture.R3.H2.R1.H2.R1

Decomposes off-diagonal period vanishing on `Z ⊓ B` (`OMA.R_wp_hodge_conjecture_R3_H2_R1.H2`) into:
* `H1`: Unconditional boundary-degree (`k = 0 ∨ k = d`) off-diagonal period vanishing on all
  smooth `2k`-chains in `X` (settling `k = 0`, top degree `k = d`, and all `d ≤ 1` varieties).
* `H2`: Intermediate-degree (`1 ≤ k` and `k + 1 ≤ d`) off-diagonal period vanishing on smooth
  `2k`-cycles in `B`.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H2_R1

open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators

/-- Boundary-degree (`k = 0` or `k = d`) unconditional off-diagonal period vanishing on smooth
`2k`-chains in `X`. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
    (k = 0 ∨ k = d) →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c →
    ∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0

/-- Intermediate-degree (`1 ≤ k` and `k + 1 ≤ d`) off-diagonal period vanishing on `Z ⊓ B`. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, 1 ≤ k → k + 1 ≤ d →
    let Z := Submodule.span ℚ {c : Chain (2 * k) (HSpace n) |
      ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let B := Submodule.span ℚ {c : Chain (2 * k) (HSpace n) |
      (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
      (∃ s : Simplex (2 * k + 1) (HSpace n), (∀ t, s t ∈ X) ∧
        c = boundary (2 * k) (Finsupp.single s 1))}
    ∀ c ∈ Z, c ∈ B → ∀ ω, OffDiagonalTest X d k ω → period ω c = 0

section Helpers

private lemma span_in_and_smooth {n k : ℕ} {X : Set (HSpace n)}
    {c : Chain (2 * k) (HSpace n)}
    (hc : c ∈ Submodule.span ℚ {b : Chain (2 * k) (HSpace n) |
      ChainIn X b ∧ IsSmoothChain b ∧ IsCycle b}) :
    ChainIn X c ∧ IsSmoothChain c := by
  induction hc using Submodule.span_induction with
  | mem a h => exact ⟨h.1, h.2.1⟩
  | zero => exact ⟨OMA.R_wp_hodge_conjecture_R3.zero_in _ _, fun _ ne => (ne rfl).elim⟩
  | add a b _ _ ha hb =>
    refine ⟨OMA.R_wp_hodge_conjecture_R3.sum_in ha.1 hb.1 (Subset.refl X) (Subset.refl X), ?_⟩
    intro t ht
    by_cases he : a t = 0
    · exact hb.2 _ (by simpa [he] using ht)
    · exact ha.2 _ he
  | smul r a _ ha =>
    refine ⟨OMA.R_wp_hodge_conjecture_R3.scale_in ha.1 r, ?_⟩
    intro t ht
    exact ha.2 _ (fun e => ht (by simp [e]))

end Helpers

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1.H2 := by
  intro hBound hInter n d X hX k hkd
  dsimp only
  intro c hcZ hcB ω hω
  by_cases hbdry : k = 0 ∨ k = d
  · obtain ⟨hcX, hcSm⟩ := span_in_and_smooth hcZ
    exact hBound n d X hX k hkd hbdry c hcX hcSm ω hω
  · push Not at hbdry
    exact hInter n d X hX k (by omega) (by omega) c hcZ hcB ω hω

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H2_R1
