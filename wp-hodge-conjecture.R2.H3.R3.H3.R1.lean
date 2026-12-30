import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3
import Mathlib

/-!
# Reduction wp-hodge-conjecture.R2.H3.R3.H3.R1

Reduces compact projective pair neighborhood cochain vanishing (`R2.H3.R3.H3`):
1. Discharges degenerate pairs `T = ∅` (via `V = ∅` and simplex nonemptiness) and whole-variety
   pairs `T = X` (via `V = Set.univ`) unconditionally inline.
2. Splits proper nonempty projective algebraic pairs `T ⊆ X` into:
   * `H1`: Unconditional topological prism chain-homotopy homology transport for arbitrary
     topological spaces `E` and all homological degrees `j : ℕ` (including `j = 0`).
   * `H2`: Projective algebraic pair neighborhood deformation retraction into `T` within `X`
     (independent of homological degree `j` and cochain `L`).
-/

open Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical

namespace OMA.R_wp_hodge_conjecture_R2_H3_R3_H3_R1

/-- Topological prism chain-homotopy transport: any continuous homotopy `H` inside `X` from the
identity on `W` at `t = 0` to a map into `T` at `t = 1` carries every `j`-cycle in `W` to a
homologous `j`-cycle in `T` via a `(j + 1)`-chain in `X`. -/
def H1 : Prop :=
  ∀ (E : Type) [TopologicalSpace E] (X T W : Set E)
    (H : C(↥(Set.Icc (0 : ℝ) 1) × E, E)),
    (∀ (t : ↥(Set.Icc (0 : ℝ) 1)) (x : E), x ∈ W → H (t, x) ∈ X) →
    (∀ x : E, x ∈ W → H (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, x) = x) →
    (∀ x : E, x ∈ W → H (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, x) ∈ T) →
    ∀ (j : ℕ) (u : Chain j E), ChainIn W u → IsCycle u →
      ∃ a : Chain j E, ChainIn T a ∧ IsCycle a ∧
        ∃ b : Chain (j + 1) E, ChainIn X b ∧ boundary j b = u - a

/-- Neighborhood deformation into a nonempty proper projective algebraic subset `T ⊆ X` inside a
smooth projective variety `X`. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ T : Set (HSpace n), T ⊆ X → ProjAlg n T → T.Nonempty → (∃ x ∈ X, x ∉ T) →
    ∃ (V : Set (HSpace n)) (H : C(↥(Set.Icc (0 : ℝ) 1) × HSpace n, HSpace n)),
      IsOpen V ∧ T ⊆ V ∧
      (∀ (t : ↥(Set.Icc (0 : ℝ) 1)) (x : HSpace n), x ∈ X ∩ V → H (t, x) ∈ X) ∧
      (∀ x : HSpace n, x ∈ X ∩ V → H (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, x) = x) ∧
      (∀ x : HSpace n, x ∈ X ∩ V → H (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, x) ∈ T)

section Helpers

private lemma nonempty_barySimplex (j : ℕ) : Nonempty (BarySimplex j) :=
  ⟨⟨Pi.single (0 : Fin (j + 1)) (1 : ℝ),
    ⟨fun i => by by_cases h : i = 0 <;> simp [h], by simp⟩⟩⟩

private lemma chain_eq_zero_of_chainIn_empty {j : ℕ} {E : Type*} [TopologicalSpace E]
    {u : Chain j E} (hu : ChainIn (∅ : Set E) u) : u = 0 := by
  obtain ⟨t₀⟩ := nonempty_barySimplex j
  ext s
  by_contra hne
  exact False.elim (hu s hne t₀)

end Helpers

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R3.H3 := by
  intro hPrism hDeform n d X hX T hTX hTalg j L hLX hLT
  by_cases hTne : T.Nonempty
  · by_cases hProper : ∃ x ∈ X, x ∉ T
    · obtain ⟨V, H, hVopen, hTV, hHX, hH0, hH1⟩ := hDeform n d X hX T hTX hTalg hTne hProper
      refine ⟨V, hVopen, hTV, ?_⟩
      intro u huXV huCyc
      obtain ⟨a, haT, _, b, hbX, hbd⟩ := hPrism (HSpace n) X T (X ∩ V) H hHX hH0 hH1 j u huXV huCyc
      have h0 : L (boundary j b) = 0 := hLX b hbX
      rw [hbd, map_sub, hLT a haT, sub_zero] at h0
      exact h0
    · refine ⟨Set.univ, isOpen_univ, Set.subset_univ T, ?_⟩
      intro u huX _
      have hXT : X ⊆ T := fun x hx => Classical.not_not.mp fun hxT => hProper ⟨x, hx, hxT⟩
      have huT : ChainIn T u := fun s hs t => hXT (huX s hs t).1
      exact hLT u huT
  · refine ⟨∅, isOpen_empty, fun x hx => False.elim (hTne ⟨x, hx⟩), ?_⟩
    intro u huEmp _
    have hu0 : u = 0 :=
      chain_eq_zero_of_chainIn_empty (fun s hs t => (huEmp s hs t).2)
    rw [hu0, map_zero]

end OMA.R_wp_hodge_conjecture_R2_H3_R3_H3_R1
