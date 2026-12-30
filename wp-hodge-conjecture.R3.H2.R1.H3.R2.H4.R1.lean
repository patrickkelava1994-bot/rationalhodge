import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2
import Mathlib

/-!
# Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1

Decomposes finite Betti rank and finite simultaneous off-diagonal period rank
(`OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2.H4`) into:
* `H1`: Unconditional degree-`0` (`k = 0`) Betti rank and off-diagonal period rank finiteness
  on connected smooth projective varieties.
* `H2`: Positive-degree (`1 ≤ k`) finite rational singular homology generation of smooth
  `2k`-cycles on `X` modulo `X`-boundaries.
* `H3`: Positive-degree (`1 ≤ k`) Stokes boundary period vanishing on `X` for closed
  off-diagonal `(a, b)`-forms.

Proves inline that for `1 ≤ k`, finite simplex generation (`H2`) bounds `range (B.mkQ ∘ Z.subtype)`
inside a finitely generated `ℚ`-subspace, and Stokes vanishing (`H3`) factors `LinearMap.pi F`
surjectively through `range (B.mkQ ∘ Z.subtype)` via `quotient_map`.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1

open OMA.S_wp_hodge_conjecture Set Module
open scoped Classical BigOperators

/-- Degree-zero (`k = 0`) Betti rank and off-diagonal period rank finiteness on connected
smooth projective varieties. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    let C := Chain (2 * 0) (HSpace n)
    let Z := Submodule.span ℚ {c : C | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let B := Submodule.span ℚ {c : C | ∃ b, ChainIn X b ∧ boundary (2 * 0) b = c}
    let F := fun ω : {ω // OffDiagonalTest X d 0 ω} =>
      (Finsupp.linearCombination ℚ (simplexPeriod ω.val)).comp Z.subtype
    Module.Finite ℚ (LinearMap.range (B.mkQ.comp Z.subtype)) ∧
    Module.Finite ℚ (LinearMap.range (LinearMap.pi F))

/-- Positive-degree (`1 ≤ k`) finite simplex generation of smooth `2k`-cycles on `X`
modulo `X`-boundaries. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k ≤ d →
    ∃ S : Finset (Simplex (2 * k) (HSpace n)),
      ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
        ∃ z : Chain (2 * k) (HSpace n), (∀ s, z s ≠ 0 → s ∈ S) ∧
          ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - z

/-- Positive-degree (`1 ≤ k`) Stokes vanishing of closed off-diagonal `(a, b)`-form periods
on smooth `2k`-cycles that bound in `X`. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    c ∈ Submodule.span ℚ {x : Chain (2 * k) (HSpace n) |
      ∃ b, ChainIn X b ∧ boundary (2 * k) b = x} →
    ∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0

section Helpers

private lemma mem_span_single_image {α : Type*} [DecidableEq α]
    (S : Finset α) (z : α →₀ ℚ) (hz : ∀ s, z s ≠ 0 → s ∈ S) :
    z ∈ Submodule.span ℚ ((S.image fun s => Finsupp.single s (1 : ℚ)) : Set (α →₀ ℚ)) := by
  have hrep : (∑ s ∈ z.support, z s • Finsupp.single s (1 : ℚ)) = z := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single z)
  rw [← hrep]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hz s (Finsupp.mem_support_iff.mp hs), rfl⟩)

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2.H4 := by
  intro hZero hFinGen hStokes n d X hX k hkd
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact hZero n d X hX
  · dsimp only
    let C := Chain (2 * k) (HSpace n)
    let Z := Submodule.span ℚ {c : C | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let B := Submodule.span ℚ {c : C | ∃ b, ChainIn X b ∧ boundary (2 * k) b = c}
    let F := fun ω : {ω // OffDiagonalTest X d k ω} =>
      (Finsupp.linearCombination ℚ (simplexPeriod ω.val)).comp Z.subtype
    obtain ⟨S, hS⟩ := hFinGen n d X hX k hkpos hkd
    let G : Finset C := S.image fun s => Finsupp.single s (1 : ℚ)
    let W : Submodule ℚ C := Submodule.span ℚ (G : Set C)
    let : Module.Finite ℚ W := Module.Finite.span_finset ℚ G
    let : Module.Finite ℚ (LinearMap.range (B.mkQ.comp W.subtype)) :=
      Module.Finite.of_surjective (B.mkQ.comp W.subtype).rangeRestrict
        (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)
    have hle : LinearMap.range (B.mkQ.comp Z.subtype) ≤ LinearMap.range (B.mkQ.comp W.subtype) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨hxX, hxSm, hxCyc⟩ :=
        OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2.cycle_span x.property
      obtain ⟨z, hzS, b, hbX, hbd⟩ := hS x.val hxX hxSm hxCyc
      have hzW : z ∈ W := mem_span_single_image S z hzS
      have hdiffB : x.val - z ∈ B := Submodule.subset_span ⟨b, hbX, hbd⟩
      have hmk_eq : B.mkQ z = B.mkQ x.val := by
        symm
        rw [← sub_eq_zero, ← map_sub]
        exact (Submodule.Quotient.mk_eq_zero B).mpr hdiffB
      exact ⟨⟨z, hzW⟩, hmk_eq⟩
    have hFinBetti : Module.Finite ℚ (LinearMap.range (B.mkQ.comp Z.subtype)) :=
      Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    let : Module.Finite ℚ (LinearMap.range (B.mkQ.comp Z.subtype)) := hFinBetti
    have hkill : ∀ x : Z, (B.mkQ.comp Z.subtype) x = 0 → (LinearMap.pi F) x = 0 := by
      intro x hx0
      have hxB : x.val ∈ B := (Submodule.Quotient.mk_eq_zero B).mp hx0
      obtain ⟨hxX, hxSm, hxCyc⟩ :=
        OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2.cycle_span x.property
      funext ω
      have hper : period ω.val x.val = 0 :=
        hStokes n d X hX k hkpos hkd x.val hxX hxSm hxCyc hxB ω.val ω.property
      change Finsupp.linearCombination ℚ (simplexPeriod ω.val) x.val = 0
      simpa only [Finsupp.linearCombination_apply, period, Rat.smul_def] using hper
    obtain ⟨u, hu_surj⟩ :=
      OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2.quotient_map
        (B.mkQ.comp Z.subtype) (LinearMap.pi F) hkill
    exact ⟨hFinBetti, Module.Finite.of_surjective u hu_surj⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1
