import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1_H2_R2

/-!
# Reduction wp-hodge-conjecture.R2.H1.R1.H2.R2.H1.R1

Decomposes Deligne's image comparison and cycle-lifting step `R2.H1.R1.H2.R2.H1` into:
* `H1`: Unconditional finite `SmallSupport` union assembly in `HSpace n` (including `r = 0`).
* `H2`: Single-component proper morphism `SmallSupport` preservation and smooth cycle lifting
  into smooth projective `(k+1)`-folds `(Z i, F i)`.
-/

open Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical

namespace OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2_H1_R1

/-- Finite unions of `SmallSupport` projective algebraic subsets preserve `SmallSupport`
of the same dimension. -/
def H1 : Prop :=
  ∀ (r n k : ℕ) (B : Fin r → Set (HSpace n)),
    (∀ i, SmallSupport n k (B i)) →
    SmallSupport n k (⋃ i : Fin r, B i)

/-- Deligne resolution and cycle lifting on `(k+1)`-dimensional projective supports with
single-component `SmallSupport` preservation along each morphism `F i`. -/
def H2 : Prop :=
  ∀ (n d k : ℕ) (X : Set (HSpace n)), 1 ≤ k → k + 2 ≤ d → SmoothProj n d X →
    ∀ Y, Y ⊆ X → SmallSupport n (k + 1) Y →
    ∃ (r m : ℕ) (Z : Fin r → Set (HSpace m)) (F : Fin r → C(HSpace m, HSpace n)),
      (∀ i, SmoothProj m (k + 1) (Z i) ∧ MapsTo (F i) (Z i) X ∧
        (∀ l : ℕ, ContDiff ℝ l (F i)) ∧
        ∀ (U : Set (HChartSpace (k + 1))) (g : HChartSpace (k + 1) → (Fin (m + 1) → ℂ)),
        HolLiftInto (Z i) U g → ∀ u ∈ U,
        ∃ (V : Set (HChartSpace d)) (h : HChartSpace d → (Fin (n + 1) → ℂ)),
          HolLiftInto X V h ∧ ∃ w ∈ V, projPt (h w) = (F i) (projPt (g u)) ∧
            ∃ L : HChartSpace (k + 1) →ₗ[ℂ] HChartSpace d, ∀ v,
              fderiv ℝ (F i) (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
                fderiv ℝ (fun t => projPt (h t)) w (L v)) ∧
      (∀ (i : Fin r) (A : Set (HSpace m)), A ⊆ Z i →
        SmallSupport m k A → SmallSupport n k ((F i) '' A)) ∧
      ∀ a : Chain (2 * k) (HSpace n), ChainIn Y a → IsCycle a →
        ∃ u : Fin r → Chain (2 * k) (HSpace m),
          (∀ i, ChainIn (Z i) (u i) ∧ IsSmoothChain (u i) ∧ IsCycle (u i)) ∧
          ∃ b, ChainIn X b ∧ boundary (2 * k) b = a -
            ∑ i, Finsupp.mapDomain (fun s : Simplex (2 * k) (HSpace m) => (F i).comp s) (u i)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2.H1 := by
  intro hUnion hLift n d k X hk hkd hX Y hYX hY
  obtain ⟨r, m, Z, F, hSmooth, hImg, hOnto⟩ := hLift n d k X hk hkd hX Y hYX hY
  refine ⟨r, m, Z, F, hSmooth, ?_, hOnto⟩
  intro A hAZ hASm
  exact hUnion r n k (fun i => (F i) '' (A i)) (fun i => hImg i (A i) (hAZ i) (hASm i))

end OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2_H1_R1
