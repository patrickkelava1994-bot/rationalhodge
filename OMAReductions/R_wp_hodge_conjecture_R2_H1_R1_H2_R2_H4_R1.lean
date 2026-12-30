import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1_H2_R2

/-!
# Reduction wp-hodge-conjecture.R2.H1.R1.H2.R2.H4.R1

Decomposes the smooth (k+1)-fold Lefschetz (1,1) step `R2.H1.R1.H2.R2.H4` into:
* `H1`: Unconditional multi-component `C¹` smooth-image `SmallSupport` assembly from
  componentwise projective algebraicity.
* `H2`: Classical divisor-resolution Lefschetz (1,1) homology decomposition of smooth
  `2k`-cycles with vanishing off-diagonal periods on a smooth projective `(k+1)`-fold into
  pushforwards of `2k`-cycles from smooth projective `k`-folds with projectively algebraic images.
-/

open Set OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R2 (chainIn_mono)
open scoped BigOperators Classical

namespace OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2_H4_R1

/-- Any finite union of `C¹` images of smooth projective `k`-folds whose individual
component images are projectively algebraic has `SmallSupport` of dimension `k`. -/
def H1 : Prop :=
  ∀ (r p m k : ℕ) (W : Fin r → Set (HSpace p)) (F : Fin r → C(HSpace p, HSpace m)),
    (∀ i, SmoothProj p k (W i)) →
    (∀ i, ContDiff ℝ 1 (F i)) →
    (∀ i, ProjAlg m ((F i) '' (W i))) →
    SmallSupport m k (⋃ i : Fin r, (F i) '' (W i))

/-- Divisor-resolution Lefschetz (1,1) decomposition on a smooth projective `(k+1)`-fold:
every smooth `2k`-cycle whose off-diagonal periods vanish is homologous in `Z` to a finite
sum of pushforwards of `2k`-cycles from smooth projective `k`-folds with projectively
algebraic images in `Z`. -/
def H2 : Prop :=
  ∀ (m k : ℕ) (Z : Set (HSpace m)), 1 ≤ k → SmoothProj m (k + 1) Z →
    ∀ u : Chain (2 * k) (HSpace m), ChainIn Z u → IsSmoothChain u → IsCycle u →
    (∀ ω, OffDiagonalTest Z (k + 1) k ω → period ω u = 0) →
    ∃ (r p : ℕ) (W : Fin r → Set (HSpace p)) (F : Fin r → C(HSpace p, HSpace m))
      (v : Fin r → Chain (2 * k) (HSpace p)),
      (∀ i, SmoothProj p k (W i) ∧ MapsTo (F i) (W i) Z ∧
        ContDiff ℝ 1 (F i) ∧ ProjAlg m ((F i) '' (W i))) ∧
      (∀ i, ChainIn (W i) (v i) ∧ IsCycle (v i)) ∧
      ∃ b : Chain (2 * k + 1) (HSpace m), ChainIn Z b ∧
        boundary (2 * k) b =
          u - ∑ i : Fin r, Finsupp.mapDomain (fun s : Simplex (2 * k) (HSpace p) => (F i).comp s) (v i)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2.H4 := by
  intro hUnion hLef m k Z hk hZ u huZ huSm huCyc hPer
  obtain ⟨r, p, W, F, v, hWF, hv, b, hbZ, hbd⟩ := hLef m k Z hk hZ u huZ huSm huCyc hPer
  refine ⟨⋃ i : Fin r, (F i) '' (W i),
    iUnion_subset (fun i => (hWF i).2.1.image_subset),
    hUnion r p m k W F (fun i => (hWF i).1) (fun i => (hWF i).2.2.1) (fun i => (hWF i).2.2.2),
    ∑ i : Fin r, Finsupp.mapDomain (fun s : Simplex (2 * k) (HSpace p) => (F i).comp s) (v i),
    OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2.sum_in (fun i =>
      chainIn_mono (subset_iUnion (fun j => (F j) '' (W j)) i)
        (OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2.push_in (F i) (hv i).1)),
    OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2.sum_cycle (fun i =>
      OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2.push_cycle (F i) (hv i).2),
    b, hbZ, hbd⟩

end OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2_H4_R1
