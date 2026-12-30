import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1
import Mathlib

/-!
# Reduction wp-hodge-conjecture.R3.H2.R1.H1.R1

Decomposes smooth-cycle quotient finiteness modulo algebraic `k`-supports and `X`-boundaries
(`OMA.R_wp_hodge_conjecture_R3_H2_R1.H1`) into:
* `H1`: Unconditional boundary-degree algebraic cycle support realization (`k = 0 ∨ k = d`),
  showing every `0`-cycle and every `2d`-cycle in `X` is already carried by a `SmallSupport n k`
  subset `Y ⊆ X` (so `LinearMap.range (B.mkQ ∘ Z.subtype) = ⊥`, settling all `d ≤ 1` varieties).
* `H2`: Intermediate-degree (`1 ≤ k` and `k + 1 ≤ d`) finite simplex generation of smooth
  `2k`-cycles on `X` modulo `X`-boundaries.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H1_R1

open OMA.S_wp_hodge_conjecture Set Module
open scoped Classical BigOperators

/-- Boundary-degree (`k = 0` or `k = d`) algebraic support realization of `2k`-cycles on `X`. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
    (k = 0 ∨ k = d) →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsCycle c →
      ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c

/-- Intermediate-degree (`1 ≤ k` and `k + 1 ≤ d`) finite simplex generation of smooth `2k`-cycles
on `X` modulo `X`-boundaries. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k + 1 ≤ d →
    ∃ S : Finset (Simplex (2 * k) (HSpace n)),
      ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
        ∃ z : Chain (2 * k) (HSpace n), (∀ s, z s ≠ 0 → s ∈ S) ∧
          ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - z

section Helpers

private lemma cycle_span_local {n k : ℕ} {X : Set (HSpace n)}
    {c : Chain (2 * k) (HSpace n)}
    (hc : c ∈ Submodule.span ℚ {b : Chain (2 * k) (HSpace n) |
      ChainIn X b ∧ IsSmoothChain b ∧ IsCycle b}) :
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c := by
  induction hc using Submodule.span_induction with
  | mem a h => exact h
  | zero =>
    exact ⟨OMA.R_wp_hodge_conjecture_R3.zero_in _ _, fun _ ne => (ne rfl).elim,
      OMA.R_wp_hodge_conjecture_R3.zero_cycle _⟩
  | add a b _ _ ha hb =>
    refine ⟨OMA.R_wp_hodge_conjecture_R3.sum_in ha.1 hb.1 (Subset.refl X) (Subset.refl X), ?_,
      by simpa using OMA.R_wp_hodge_conjecture_R3.cycles_linear ha.2.2 hb.2.2 1⟩
    intro t ht
    by_cases he : a t = 0
    · exact hb.2.1 _ (by simpa [he] using ht)
    · exact ha.2.1 _ he
  | smul r a _ ha =>
    have hcyc : IsCycle (r • a) := by
      simpa using
        OMA.R_wp_hodge_conjecture_R3.cycles_linear ha.2.2
          (OMA.R_wp_hodge_conjecture_R3.zero_cycle _) r
    refine ⟨OMA.R_wp_hodge_conjecture_R3.scale_in ha.1 r, ?_, hcyc⟩
    intro t ht
    exact ha.2.1 _ (fun e => ht (by simp [e]))

private lemma boundary_mem_B {n k : ℕ} {X : Set (HSpace n)}
    (b : Chain (2 * k + 1) (HSpace n)) (hb : ChainIn X b) :
    boundary (2 * k) b ∈ Submodule.span ℚ {c : Chain (2 * k) (HSpace n) |
      (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
      (∃ s : Simplex (2 * k + 1) (HSpace n), (∀ t, s t ∈ X) ∧
        c = boundary (2 * k) (Finsupp.single s 1))} := by
  have rep : (∑ s ∈ b.support, b s • Finsupp.single s (1 : ℚ)) = b := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using
      (Finsupp.sum_single b)
  rw [← rep, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ?_))
  exact ⟨s, hb s (Finsupp.mem_support_iff.mp hs), rfl⟩

private lemma mem_span_single_image {α : Type*} [DecidableEq α]
    (S : Finset α) (z : α →₀ ℚ) (hz : ∀ s, z s ≠ 0 → s ∈ S) :
    z ∈ Submodule.span ℚ ((S.image fun s => Finsupp.single s (1 : ℚ)) : Set (α →₀ ℚ)) := by
  have hrep : (∑ s ∈ z.support, z s • Finsupp.single s (1 : ℚ)) = z := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using
      (Finsupp.sum_single z)
  rw [← hrep]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hz s (Finsupp.mem_support_iff.mp hs), rfl⟩)

end Helpers

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1.H1 := by
  intro hBound hInter n d X hX k hkd
  dsimp only
  let C := Chain (2 * k) (HSpace n)
  let Z := Submodule.span ℚ {c : C | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let B := Submodule.span ℚ {c : C |
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
    (∃ s : Simplex (2 * k + 1) (HSpace n), (∀ t, s t ∈ X) ∧
      c = boundary (2 * k) (Finsupp.single s 1))}
  by_cases hbdry : k = 0 ∨ k = d
  · refine Module.Finite.of_surjective
      (0 : ℚ →ₗ[ℚ] LinearMap.range (B.mkQ.comp Z.subtype)) ?_
    rintro ⟨_, x, rfl⟩
    obtain ⟨hxX, _, hxCyc⟩ := cycle_span_local x.property
    obtain ⟨Y, hYX, hYss, hxY, hxC⟩ := hBound n d X hX k hkd hbdry x.val hxX hxCyc
    have hxB : x.val ∈ B := Submodule.subset_span (Or.inl ⟨Y, hYX, hYss, hxY, hxC⟩)
    refine ⟨0, Subtype.ext ?_⟩
    change (0 : C ⧸ B) = B.mkQ x.val
    symm
    exact (Submodule.Quotient.mk_eq_zero B).mpr hxB
  · push Not at hbdry
    have hk1 : 1 ≤ k := by omega
    have hkd1 : k + 1 ≤ d := by omega
    obtain ⟨S, hS⟩ := hInter n d X hX k hk1 hkd1
    let G : Finset C := S.image fun s => Finsupp.single s (1 : ℚ)
    let W : Submodule ℚ C := Submodule.span ℚ (G : Set C)
    let : Module.Finite ℚ W := Module.Finite.span_finset ℚ G
    let : Module.Finite ℚ (LinearMap.range (B.mkQ.comp W.subtype)) :=
      Module.Finite.of_surjective (B.mkQ.comp W.subtype).rangeRestrict
        (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)
    have hle : LinearMap.range (B.mkQ.comp Z.subtype) ≤ LinearMap.range (B.mkQ.comp W.subtype) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨hxX, hxSm, hxCyc⟩ := cycle_span_local x.property
      obtain ⟨z, hzS, b, hbX, hbd⟩ := hS x.val hxX hxSm hxCyc
      have hzW : z ∈ W := mem_span_single_image S z hzS
      have hdiffB : x.val - z ∈ B := by
        rw [← hbd]
        exact boundary_mem_B b hbX
      have hmk_eq : B.mkQ z = B.mkQ x.val := by
        symm
        rw [← sub_eq_zero, ← map_sub]
        exact (Submodule.Quotient.mk_eq_zero B).mpr hdiffB
      exact ⟨⟨z, hzW⟩, hmk_eq⟩
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H1_R1
