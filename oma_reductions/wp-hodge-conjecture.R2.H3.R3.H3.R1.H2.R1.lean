import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H3_R1
import Mathlib

/-!
# Reduction wp-hodge-conjecture.R2.H3.R3.H3.R1.H2.R1

Factors the projective pair neighborhood deformation retraction (`R2.H3.R3.H3.R1.H2`)
by sandwiching an ambient deformation retraction onto `T` inside a smooth tubular
retraction onto `X`:
1. `H1`: Ambient open tubular retraction onto any connected smooth projective variety `X`
   in `HSpace n` (proved unconditionally via compact closest-point tubular projection).
2. `H2`: Variety-free ambient strong neighborhood deformation retraction onto a nonempty
   projective algebraic subset `T` in `HSpace n` (independent of `X` and `d`).
-/

open Set OMA.S_wp_hodge_conjecture
open scoped Classical

namespace OMA.R_wp_hodge_conjecture_R2_H3_R3_H3_R1_H2_R1

/-- Ambient open neighborhood retraction onto a smooth projective variety `X` in `HSpace n`. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∃ (U : Set (HSpace n)) (ρ : C(HSpace n, HSpace n)),
      IsOpen U ∧ X ⊆ U ∧ (∀ y ∈ U, ρ y ∈ X) ∧ (∀ x ∈ X, ρ x = x)

/-- Variety-free ambient strong neighborhood deformation retraction onto a nonempty projective
algebraic subset `T` in `HSpace n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (T : Set (HSpace n)), ProjAlg n T → T.Nonempty →
    ∃ (W : Set (HSpace n)) (G : C(↥(Set.Icc (0 : ℝ) 1) × HSpace n, HSpace n)),
      IsOpen W ∧ T ⊆ W ∧
      (∀ y ∈ W, G (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, y) = y) ∧
      (∀ y ∈ W, G (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, y) ∈ T) ∧
      (∀ (t : ↥(Set.Icc (0 : ℝ) 1)) (p : HSpace n), p ∈ T → G (t, p) = p)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R3_H3_R1.H2 := by
  intro hTube hNdr n d X hX T hTX hTalg hTne _
  obtain ⟨U, ρ, hUopen, hXU, hρX, hρid⟩ := hTube n d X hX
  obtain ⟨W, G, hWopen, hTW, hG0, hG1, hGfix⟩ := hNdr n T hTalg hTne
  let U' : Set (HSpace n) := {x : HSpace n | ∀ t : ↥(Set.Icc (0 : ℝ) 1), G (t, x) ∈ U}
  have hU'open : IsOpen U' := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hsub : (Set.univ : Set ↥(Set.Icc (0 : ℝ) 1)) ×ˢ {x} ⊆ G ⁻¹' U := by
      rintro ⟨t, y⟩ ⟨_, hy⟩
      change G (t, y) ∈ U
      rw [show y = x from Set.mem_singleton_iff.mp hy]
      exact hx t
    obtain ⟨u, v, _, hvopen, huu, hxv, huv⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton (hUopen.preimage G.continuous) hsub
    have hvsub : v ⊆ U' := by
      intro y hy t
      exact huv ⟨huu (Set.mem_univ t), hy⟩
    exact Filter.mem_of_superset (hvopen.mem_nhds (hxv (Set.mem_singleton x))) hvsub
  have hTU' : T ⊆ U' := by
    intro p hp t
    rw [hGfix t p hp]
    exact hXU (hTX hp)
  refine ⟨W ∩ U', ρ.comp G, hWopen.inter hU'open, Set.subset_inter hTW hTU', ?_, ?_, ?_⟩
  · intro t x hx
    exact hρX (G (t, x)) (hx.2.2 t)
  · intro x hx
    change ρ (G (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, x)) = x
    rw [hG0 x hx.2.1, hρid x hx.1]
  · intro x hx
    change ρ (G (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, x)) ∈ T
    have hmemT : G (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, x) ∈ T := hG1 x hx.2.1
    rw [hρid _ (hTX hmemT)]
    exact hmemT

end OMA.R_wp_hodge_conjecture_R2_H3_R3_H3_R1_H2_R1
