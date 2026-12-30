import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H1.R1.H1.R1.H1

/-!
# Global Chern-Normalized Fubini-Study Closed `(k,k)`-Form and Stokes Annihilation

Constructs the global smooth Fubini-Study `(k,k)`-form `fsForm n k` recursively on
`HSpace n` via `ContinuousAlternatingMap.alternatizeUncurryFinCLM`, proves:
1. Smoothness `∀ r : ℕ, ContDiff ℝ r (fsForm n k)` from continuous multilinearity;
2. Closedness `extDeriv (fsForm n k) = 0` and `(k,k)` `S¹`-invariance on every holomorphic lift;
3. Stokes boundary annihilation on every smooth projective variety `X` with `1 ≤ k ≤ d`;
4. Exact orthonormal `k`-frame calibration `k! / π^k` via `alternatizeUncurryFin` pairing.
-/

open OMA.S_wp_hodge_conjecture Set Filter Metric MeasureTheory
open scoped BigOperators Topology Classical

namespace TubularCore

open scoped ContDiff


open OMA.S_wp_hodge_conjecture Set Filter Metric MeasureTheory
open scoped BigOperators Topology ContDiff

/-! ## Section 1. Unconditional Compactness of `ProjAlg n X` and `SmoothProj n d X` -/

section ProjectiveCompactness

open scoped Classical

private theorem continuous_eval_mvPoly {σ : Type*} (f : MvPolynomial σ ℂ) :
    Continuous (fun z : σ → ℂ => MvPolynomial.eval z f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h : (fun z : σ → ℂ => MvPolynomial.eval z (MvPolynomial.C a)) = fun _ => a := by
      funext z; simp only [MvPolynomial.eval_C]
    rw [h]; exact continuous_const
  | add p q hp hq =>
    have h : (fun z : σ → ℂ => MvPolynomial.eval z (p + q)) =
        fun z => MvPolynomial.eval z p + MvPolynomial.eval z q := by
      funext z; exact map_add (MvPolynomial.eval z) p q
    rw [h]; exact hp.add hq
  | mul_X p i hp =>
    have h : (fun z : σ → ℂ => MvPolynomial.eval z (p * MvPolynomial.X i)) =
        fun z => MvPolynomial.eval z p * z i := by
      funext z; simp only [map_mul, MvPolynomial.eval_X]
    rw [h]; exact hp.mul (continuous_apply i)

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem mul_star_eq_ofReal_norm_sq (w : ℂ) :
    w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem normSum_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; exact hz (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re =
      ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_star_eq_ofReal_norm_sq, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

private theorem projPt_smul_unit {n : ℕ} {z : Fin (n + 1) → ℂ} {c : ℂ} (hc : c ≠ 0) :
    projPt (c • z) = projPt z := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul]
  have hnum : (c * z ij.1) * star (c * z ij.2) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    rw [star_mul']; ring
  have hden : (∑ j : Fin (n + 1), (c * z j) * star (c * z j)) =
      (c * star c) * ∑ j : Fin (n + 1), z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [star_mul']; ring
  have hcc : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  rw [hnum, hden, mul_div_mul_left _ _ hcc]

private theorem eval_smul_homogeneous {n e : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f.IsHomogeneous e)
    (c : ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : (Finsupp.weight 1) d = e := hf (MvPolynomial.mem_support_iff.mp hd)
  have hsum : ∑ i ∈ d.support, d i = e := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
  simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, Finsupp.prod]
  have hprod : (∏ i ∈ d.support, (c * z i) ^ d i) = c ^ e * ∏ i ∈ d.support, z i ^ d i := by
    calc
      (∏ i ∈ d.support, (c * z i) ^ d i)
          = ∏ i ∈ d.support, (c ^ d i * z i ^ d i) :=
            Finset.prod_congr rfl fun i _ => mul_pow c (z i) (d i)
      _ = (∏ i ∈ d.support, c ^ d i) * ∏ i ∈ d.support, z i ^ d i := Finset.prod_mul_distrib
      _ = c ^ (∑ i ∈ d.support, d i) * ∏ i ∈ d.support, z i ^ d i := by rw [Finset.prod_pow_eq_pow_sum]
      _ = c ^ e * ∏ i ∈ d.support, z i ^ d i := by rw [hsum]
  rw [hprod]; ring

/-- Every projective algebraic subset `ProjAlg n X` in `HSpace n` is compact. -/
theorem isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨E, hEhom, hEiff⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) :=
    {z | (∑ j : Fin (n + 1), ‖z j‖ ^ 2) = 1} ∩
      ⋂ f ∈ E, {z | MvPolynomial.eval z f = 0}
  let box : Set (Fin (n + 1) → ℂ) :=
    Set.pi Set.univ (fun _ : Fin (n + 1) => Metric.closedBall (0 : ℂ) 1)
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hS_sub : S ⊆ box := by
    intro z hz i _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z i‖ ^ 2 ≤ 1 := by
      rw [← hz.1]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (z i)]
  have hS_closed : IsClosed S := by
    refine (isClosed_eq ?_ continuous_const).inter
      (isClosed_biInter fun f _ => isClosed_eq (continuous_eval_mvPoly f) continuous_const)
    exact continuous_finset_sum_real Finset.univ (fun j (z : Fin (n + 1) → ℂ) => ‖z j‖ ^ 2)
      fun j _ => (continuous_norm.comp (continuous_apply j)).pow 2
  have hS_compact : IsCompact S := hbox_compact.of_isClosed_subset hS_closed hS_sub
  let q : (Fin (n + 1) → ℂ) → HSpace n := fun z ij => z ij.1 * star (z ij.2)
  have hq_cont : Continuous q :=
    continuous_pi fun ij =>
      (continuous_apply ij.1).mul (continuous_star.comp (continuous_apply ij.2))
  have hq_eq : ∀ z ∈ S, projPt z = q z := by
    intro z hz
    have hden : (∑ j : Fin (n + 1), z j * star (z j)) = 1 := by
      have h1 : (∑ j : Fin (n + 1), z j * star (z j)) =
          ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [mul_star_eq_ofReal_norm_sq]; push_cast; rfl
      rw [h1, hz.1, Complex.ofReal_one]
    funext ij; simp only [projPt, hden, div_one, q]
  have himg : q '' S = X := by
    ext x
    constructor
    · rintro ⟨z, hzS, rfl⟩
      rw [← hq_eq z hzS]
      have hz_ne : z ≠ 0 := by
        intro h0; have := hzS.1; simp [h0] at this
      refine (hEiff _).mpr ⟨z, hz_ne, rfl, fun f hf => ?_⟩
      exact (Set.mem_iInter₂.mp hzS.2) f hf
    · intro hxX
      obtain ⟨z, hz_ne, rfl, hz_eq⟩ := (hEiff x).mp hxX
      have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
        by_contra h; exact hz_ne (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
      obtain ⟨i₀, hi₀⟩ := hex
      have hpos : 0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 :=
        Finset.sum_pos' (fun j _ => sq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
      let r : ℝ := Real.sqrt (∑ j : Fin (n + 1), ‖z j‖ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      let c : ℂ := ((r : ℂ))⁻¹
      have hc_ne : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos))
      let w : Fin (n + 1) → ℂ := c • z
      have hwS : w ∈ S := by
        refine ⟨?_, Set.mem_iInter₂.mpr fun f hf => ?_⟩
        · change (∑ j : Fin (n + 1), ‖w j‖ ^ 2) = 1
          have hnorm_c : ‖c‖ = r⁻¹ := by
            simp [c, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
          have hsum_w : (∑ j : Fin (n + 1), ‖w j‖ ^ 2) =
              (r ^ 2)⁻¹ * ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [w, Pi.smul_apply, smul_eq_mul, norm_mul, hnorm_c]
            ring
          have hr_sq : r ^ 2 = ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := Real.sq_sqrt (le_of_lt hpos)
          rw [hsum_w, hr_sq, inv_mul_cancel₀ (ne_of_gt hpos)]
        · obtain ⟨e, he⟩ := hEhom f hf
          change MvPolynomial.eval (c • z) f = 0
          rw [eval_smul_homogeneous he c z, hz_eq f hf, mul_zero]
      refine ⟨w, hwS, ?_⟩
      rw [← hq_eq w hwS, projPt_smul_unit hc_ne]
  rw [← himg]
  exact hS_compact.image hq_cont

theorem isCompact_of_smoothProj {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    IsCompact X :=
  isCompact_of_projAlg hX.1

end ProjectiveCompactness

/-! ## Section 2. Uniqueness of Closest-Point Tubular Projection -/

section TubularClosestPoint

/-- Elementary closest-point uniqueness criterion on a submanifold with quadratic
    normal-component Taylor bound `‖(x₁ - x₂) - v_∥‖ ≤ C * ‖x₁ - x₂‖ ^ 2`. -/
theorem unique_closest_point_of_normal_quadratic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x₁ x₂ y : E} {T₂ : Submodule ℝ E} {C δ₀ : ℝ}
    (hdist_eq : ‖y - x₁‖ = ‖y - x₂‖)
    (hdist_le : ‖y - x₂‖ ≤ δ₀)
    (horth : ∀ v ∈ T₂, inner ℝ (y - x₂) v = 0)
    (hquad : ∃ v ∈ T₂, ‖(x₁ - x₂) - v‖ ≤ C * ‖x₁ - x₂‖ ^ 2)
    (hsmall : 2 * C * δ₀ < 1) :
    x₁ = x₂ := by
  obtain ⟨v, hvT, hv_bound⟩ := hquad
  have hexpand : ‖y - x₁‖ ^ 2 =
      ‖y - x₂‖ ^ 2 - 2 * inner ℝ (y - x₂) (x₁ - x₂) + ‖x₁ - x₂‖ ^ 2 := by
    have hsub : y - x₁ = (y - x₂) - (x₁ - x₂) := by abel
    rw [hsub, norm_sub_sq_real]
  have hsq_eq : ‖x₁ - x₂‖ ^ 2 = 2 * inner ℝ (y - x₂) (x₁ - x₂) := by
    rw [hdist_eq] at hexpand; linarith
  have hinner_split : inner ℝ (y - x₂) (x₁ - x₂) = inner ℝ (y - x₂) ((x₁ - x₂) - v) := by
    have hdecomp : x₁ - x₂ = v + ((x₁ - x₂) - v) := by abel
    conv_lhs => rw [hdecomp]
    rw [inner_add_right, horth v hvT, zero_add]
  have hinner_le : inner ℝ (y - x₂) ((x₁ - x₂) - v) ≤ δ₀ * (C * ‖x₁ - x₂‖ ^ 2) := by
    calc
      inner ℝ (y - x₂) ((x₁ - x₂) - v)
          ≤ ‖y - x₂‖ * ‖(x₁ - x₂) - v‖ := real_inner_le_norm _ _
      _ ≤ δ₀ * (C * ‖x₁ - x₂‖ ^ 2) :=
            mul_le_mul hdist_le hv_bound (norm_nonneg _)
              (le_trans (norm_nonneg _) hdist_le)
  have hcontr : ‖x₁ - x₂‖ ^ 2 ≤ (2 * C * δ₀) * ‖x₁ - x₂‖ ^ 2 := by
    nlinarith [hsq_eq, hinner_split, hinner_le]
  have hzero_sq : ‖x₁ - x₂‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖x₁ - x₂‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    nlinarith
  have hzero : ‖x₁ - x₂‖ = 0 := sq_eq_zero_iff.mp hzero_sq
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end TubularClosestPoint

/-! ## Section 3. Deterministic Face Coordinates -/

section FaceCoord

theorem stdSimplex_map_val {a b : ℕ}
    (f : Fin (a + 1) → Fin (b + 1)) (u : BarySimplex a) (r : Fin (b + 1)) :
    (_root_.stdSimplex.map f u).val r =
      ∑ x : Fin (a + 1), if f x = r then u.val x else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ f u.val) r = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

private noncomputable def faceIncl (k : ℕ) (i : Fin (k + 2)) :
    C(BarySimplex k, BarySimplex (k + 1)) :=
  simplexFace (ContinuousMap.id (BarySimplex (k + 1))) i

private theorem faceIncl_succAbove_ne {k : ℕ} (i : Fin (k + 2)) (a : Fin (k + 1)) :
    i.succAbove a ≠ i :=
  Fin.succAbove_ne i a

private theorem faceIncl_succAbove_inj {k : ℕ} (i : Fin (k + 2)) (a b : Fin (k + 1))
    (h : i.succAbove a = i.succAbove b) : a = b :=
  Fin.succAbove_right_injective h

private theorem eq_or_eq_succAbove {k : ℕ} (i r : Fin (k + 2)) :
    r = i ∨ ∃ a : Fin (k + 1), r = i.succAbove a := by
  refine Fin.succAboveCases i (Or.inl rfl) (fun a => Or.inr ⟨a, rfl⟩) r

theorem sum_fin_succAbove {k : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (k + 2) → M) (i : Fin (k + 2)) :
    (∑ r : Fin (k + 2), f r) = f i + ∑ a : Fin (k + 1), f (i.succAbove a) := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  congr 1
  symm
  refine Finset.sum_nbij (fun a : Fin (k + 1) => i.succAbove a) ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_erase.mpr ⟨faceIncl_succAbove_ne i a, Finset.mem_univ _⟩
  · intro a₁ _ a₂ _ h; exact faceIncl_succAbove_inj i a₁ a₂ h
  · intro r hr
    rcases eq_or_eq_succAbove i r with rfl | ⟨a, rfl⟩
    · exact absurd rfl (Finset.mem_erase.mp hr).1
    · exact ⟨a, Finset.mem_univ a, rfl⟩
  · intro _ _; rfl

theorem faceIncl_coord (k : ℕ) (i : Fin (k + 2)) (t : BarySimplex k) :
    (faceIncl k i t).val i = 0 ∧
      ∀ a : Fin (k + 1), (faceIncl k i t).val (i.succAbove a) = t.val a := by
  constructor
  · change (_root_.stdSimplex.map i.succAbove t).val i = 0
    rw [stdSimplex_map_val]
    exact Finset.sum_eq_zero fun b _ => if_neg (faceIncl_succAbove_ne i b)
  · intro a
    change (_root_.stdSimplex.map i.succAbove t).val (i.succAbove a) = t.val a
    rw [stdSimplex_map_val, Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      exact if_neg fun h => hba (faceIncl_succAbove_inj i b a h)
    · intro ha; exact (ha (Finset.mem_univ a)).elim

end FaceCoord

/-! ## Section 4. Functorial Snapped Affine-Secant Smoothing & Finite Net Generation -/

section SnappedSecantEngine

open scoped Classical

noncomputable def baryVertex (k : ℕ) (i : Fin (k + 1)) : BarySimplex k :=
  ⟨Pi.single i (1 : ℝ), by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    · simp⟩

theorem simplexFace_baryVertex {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (i : Fin (k + 2)) (j : Fin (k + 1)) :
    simplexFace s i (baryVertex k j) = s (baryVertex (k + 1) (i.succAbove j)) := by
  change s (faceIncl k i (baryVertex k j)) = s (baryVertex (k + 1) (i.succAbove j))
  congr 1
  apply Subtype.ext
  funext r
  obtain ⟨hi0, hisucc⟩ := faceIncl_coord k i (baryVertex k j)
  rcases eq_or_eq_succAbove i r with hri | ⟨a, hra⟩
  · rw [hri, hi0]
    have hne : i ≠ i.succAbove j := (faceIncl_succAbove_ne i j).symm
    simp [baryVertex, hne]
  · rw [hra, hisucc a]
    by_cases haj : a = j
    · subst haj; simp [baryVertex]
    · have hne : i.succAbove a ≠ i.succAbove j :=
        fun h => haj (faceIncl_succAbove_inj i a j h)
      simp [baryVertex, haj, hne]

theorem continuous_finset_sum_vec {α ι E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem contDiff_finset_sum_vec {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (s : Finset ι) (f : ι → E → F) (hf : ∀ i ∈ s, ContDiff ℝ r (f i)) :
    ContDiff ℝ r (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact contDiff_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Affine vertex-secant map on `BarySimplex k` with vertex snapping `ν`. -/
noncomputable def secantBary {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : E → E) (s : Simplex k E) (t : BarySimplex k) : E :=
  ∑ j : Fin (k + 1), t.val j • ν (s (baryVertex k j))

/-- Canonical `C^∞` affine extension of `secantBary ν s` to `Param k = Fin k → ℝ`. -/
noncomputable def secantParam {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : E → E) (s : Simplex k E) (u : Param k) : E :=
  ((1 : ℝ) - ∑ i : Fin k, u i) • ν (s (baryVertex k 0)) +
    ∑ i : Fin k, u i • ν (s (baryVertex k i.succ))

theorem secantParam_contDiff {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : E → E) (s : Simplex k E) (r : ℕ) :
    ContDiff ℝ r (secantParam ν s) := by
  have hproj : ∀ i : Fin k, ContDiff ℝ r (fun u : Param k => u i) :=
    fun i => ((LinearMap.proj i : Param k →ₗ[ℝ] ℝ).toContinuousLinearMap).contDiff
  have hsum_u : ContDiff ℝ r (fun u : Param k => ∑ i : Fin k, u i) :=
    contDiff_finset_sum_vec r Finset.univ (fun i (u : Param k) => u i) (fun i _ => hproj i)
  refine ((contDiff_const.sub hsum_u).smul contDiff_const).add ?_
  exact contDiff_finset_sum_vec r Finset.univ
    (fun i (u : Param k) => u i • ν (s (baryVertex k i.succ)))
    (fun i _ => (hproj i).smul contDiff_const)

theorem secantParam_eq_secantBary {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : E → E) (s : Simplex k E) (t : BarySimplex k) :
    secantParam ν s (fun i => t.val i.succ) = secantBary ν s t := by
  unfold secantParam secantBary
  rw [Fin.sum_univ_succ]
  have ht0 : (1 : ℝ) - (∑ i : Fin k, t.val i.succ) = t.val 0 := by
    have hsum := t.2.2
    rw [Fin.sum_univ_succ] at hsum
    linarith
  rw [ht0]

/-- Retracted snapped-secant simplex `t ↦ ρ (∑_j t_j • ν (s (e_j)))`. -/
noncomputable def retractedSecantSimplex {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ)
    (ν : E → E) (s : Simplex k E) : Simplex k E :=
  ⟨fun t => ρ (secantBary ν s t),
   (hρ 0).continuous.comp (continuous_finset_sum_vec Finset.univ
     (fun j (t : BarySimplex k) => t.val j • ν (s (baryVertex k j)))
     fun j _ => ((continuous_apply j).comp continuous_subtype_val).smul continuous_const)⟩

/-- Every `retractedSecantSimplex` is `IsSmoothSimplex`. -/
theorem retractedSecantSimplex_isSmooth {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ)
    (ν : E → E) (s : Simplex k E) :
    IsSmoothSimplex (retractedSecantSimplex ρ hρ ν s) := by
  refine ⟨fun u => ρ (secantParam ν s u), fun r => (hρ r).comp (secantParam_contDiff ν s r), ?_⟩
  intro t
  change ρ (secantParam ν s (fun i => t.val i.succ)) = ρ (secantBary ν s t)
  rw [secantParam_eq_secantBary]

/-- Strict commutation of `retractedSecantSimplex` with all face maps `simplexFace`. -/
theorem retractedSecantSimplex_face {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ)
    (ν : E → E) (s : Simplex (k + 1) E) (i : Fin (k + 2)) :
    simplexFace (retractedSecantSimplex ρ hρ ν s) i =
      retractedSecantSimplex ρ hρ ν (simplexFace s i) := by
  ext t
  change ρ (secantBary ν s (faceIncl k i t)) =
    ρ (secantBary ν (simplexFace s i) t)
  congr 1
  unfold secantBary
  rw [sum_fin_succAbove _ i]
  obtain ⟨hi0, hisucc⟩ := faceIncl_coord k i t
  rw [hi0, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hisucc a, simplexFace_baryVertex]

/-- Linearly extended retracted-secant chain operator `Chain k E →ₗ[ℚ] Chain k E`. -/
noncomputable def retractedSecantChain {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (ν : E → E) :
    Chain k E →ₗ[ℚ] Chain k E where
  toFun := Finsupp.mapDomain (retractedSecantSimplex ρ hρ ν)
  map_add' _ _ := Finsupp.mapDomain_add
  map_smul' _ _ := Finsupp.mapDomain_smul _ _

theorem retractedSecantChain_single {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (ν : E → E)
    (s : Simplex k E) (q : ℚ) :
    retractedSecantChain ρ hρ ν (Finsupp.single s q) =
      Finsupp.single (retractedSecantSimplex ρ hρ ν s) q :=
  Finsupp.mapDomain_single

/-- Exact chain-map property: `retractedSecantChain` commutes strictly with `boundary`. -/
theorem retractedSecantChain_boundary {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (ν : E → E)
    (b : Chain (k + 1) E) :
    retractedSecantChain ρ hρ ν (boundary k b) =
      boundary k (retractedSecantChain ρ hρ ν b) := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [boundary, retractedSecantChain_single, Finsupp.linearCombination_single,
      map_smul, map_sum, retractedSecantSimplex_face]

/-- Every image chain of `retractedSecantChain` is `IsSmoothChain`. -/
theorem retractedSecantChain_isSmooth {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (ν : E → E)
    (c : Chain k E) :
    IsSmoothChain (retractedSecantChain ρ hρ ν c) := by
  intro σ hσ
  have hmem : σ ∈ (Finsupp.mapDomain (retractedSecantSimplex ρ hρ ν) c).support :=
    Finsupp.mem_support_iff.mpr hσ
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hmem) with ⟨s, _, rfl⟩
  exact retractedSecantSimplex_isSmooth ρ hρ ν s

/-- Convex proximity bound: `dist (s t) (secantBary ν s t) ≤ δ + ε` whenever `diam(s) ≤ δ`
    and `dist x (ν x) ≤ ε` on the vertices of `s`. -/
theorem dist_secantBary_le {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : E → E) (s : Simplex k E) {δ ε : ℝ}
    (hdiam : ∀ t₁ t₂ : BarySimplex k, dist (s t₁) (s t₂) ≤ δ)
    (hsnap : ∀ j : Fin (k + 1), dist (s (baryVertex k j)) (ν (s (baryVertex k j))) ≤ ε)
    (t : BarySimplex k) :
    dist (s t) (secantBary ν s t) ≤ δ + ε := by
  rw [dist_eq_norm]
  have hst : s t = ∑ j : Fin (k + 1), t.val j • s t := by
    rw [← Finset.sum_smul, t.2.2, one_smul]
  conv_lhs => rw [hst]
  unfold secantBary
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ j : Fin (k + 1), (t.val j • s t - t.val j • ν (s (baryVertex k j)))‖
        ≤ ∑ j : Fin (k + 1), ‖t.val j • (s t - ν (s (baryVertex k j)))‖ := by
          simp_rw [← smul_sub]
          exact norm_sum_le _ _
    _ ≤ ∑ j : Fin (k + 1), t.val j * (δ + ε) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (t.2.1 j), ← dist_eq_norm]
          have htri : dist (s t) (ν (s (baryVertex k j))) ≤ δ + ε :=
            (dist_triangle (s t) (s (baryVertex k j)) _).trans
              (add_le_add (hdiam t (baryVertex k j)) (hsnap j))
          exact mul_le_mul_of_nonneg_left htri (t.2.1 j)
    _ = δ + ε := by rw [← Finset.sum_mul, t.2.2, one_mul]

/-- Fixed finite palette of smooth `k`-simplices determined by a finite net `F_net ⊆ E`. -/
noncomputable def netSimplexFinset (k : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (F_net : Finset E) :
    Finset (Simplex k E) :=
  (Fintype.piFinset (fun _ : Fin (k + 1) => F_net)).image fun w =>
    ⟨fun t => ρ (∑ j : Fin (k + 1), t.val j • w j),
     (hρ 0).continuous.comp (continuous_finset_sum_vec Finset.univ
       (fun j (t : BarySimplex k) => t.val j • w j)
       fun j _ => ((continuous_apply j).comp continuous_subtype_val).smul continuous_const)⟩

/-- Whenever `ν` maps `X` into a finite net `F_net`, `retractedSecantChain ρ hρ ν c` is
    supported inside the fixed finite set `netSimplexFinset k ρ hρ F_net` (size `≤ |F_net|^(k+1)`). -/
theorem retractedSecantChain_support_subset_net {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ)
    (ν : E → E) (F_net : Finset E) (hν : ∀ x ∈ X, ν x ∈ F_net)
    {c : Chain k E} (hc : ChainIn X c) :
    (retractedSecantChain ρ hρ ν c).support ⊆ netSimplexFinset k ρ hρ F_net := by
  intro σ hσ
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hσ) with ⟨s, hs, rfl⟩
  refine Finset.mem_image.mpr ⟨fun j => ν (s (baryVertex k j)), ?_, rfl⟩
  rw [Fintype.mem_piFinset]
  intro j
  exact hν _ (hc s (Finsupp.mem_support_iff.mp hs) (baryVertex k j))

end SnappedSecantEngine

/-! ## Section 5. Multivariable Holomorphicity ⇒ `C^∞` Smoothness of `projPt (g u)` -/

section MultivariableHolomorphic

private theorem norm_fderiv_le_sum_basis {d : ℕ} {f : HChartSpace d → ℂ} {u : HChartSpace d}
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ i : Fin d, ‖fderiv ℂ f u (Pi.single i (1 : ℂ))‖ ≤ B) :
    ‖fderiv ℂ f u‖ ≤ (d : ℝ) * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = ∑ i : Fin d, v i • (Pi.single i (1 : ℂ) : HChartSpace d) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    ‖fderiv ℂ f u v‖
        = ‖∑ i : Fin d, v i • fderiv ℂ f u (Pi.single i (1 : ℂ))‖ := by
          conv_lhs => rw [hv]
          rw [map_sum]
          simp_rw [map_smul]
    _ ≤ ∑ i : Fin d, ‖v i • fderiv ℂ f u (Pi.single i (1 : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ‖v‖ * B := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul]
          exact mul_le_mul (norm_le_pi_norm v i) (hbound i) (norm_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * B * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private theorem fderiv_single_eq_cauchy_integral {d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (i : Fin d) {w : HChartSpace d} {R : ℝ} (hR : 0 < R)
    (hsub : ∀ z ∈ closedBall (w i) R, w + (z - w i) • (Pi.single i (1 : ℂ)) ∈ U) :
    fderiv ℂ g w (Pi.single i (1 : ℂ)) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.I / circleMap 0 R θ) *
            g (w + circleMap 0 R θ • Pi.single i (1 : ℂ)) := by
  let e_i : HChartSpace d := Pi.single i (1 : ℂ)
  let line : ℂ → HChartSpace d := fun z => w + (z - w i) • e_i
  let φ : ℂ → ℂ := fun z => g (line z)
  have hline_diff : ∀ z : ℂ,
      HasFDerivAt line ((ContinuousLinearMap.id ℂ ℂ).smulRight e_i) z :=
    fun z => (((hasFDerivAt_id z).sub_const (w i)).smul_const e_i).const_add w
  have hline_wi : line (w i) = w := by simp [line]
  have hV_open : IsOpen (line ⁻¹' U) :=
    hU.preimage (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
  have hφ_diff : DifferentiableOn ℂ φ (line ⁻¹' U) := fun z hz =>
    ((hg.differentiableAt (hU.mem_nhds hz)).comp z (hline_diff z).differentiableAt).differentiableWithinAt
  have hcauchy : Complex.cderiv R φ (w i) = deriv φ (w i) :=
    Complex.cderiv_eq_deriv hV_open hφ_diff hR hsub
  have hφ_deriv : deriv φ (w i) = fderiv ℂ g w e_i := by
    have hgw : HasFDerivAt g (fderiv ℂ g w) (line (w i)) := by
      have hwU : w ∈ U := by simpa [line] using hsub (w i) (mem_closedBall_self hR.le)
      rw [hline_wi]
      exact (hg.differentiableAt (hU.mem_nhds hwU)).hasFDerivAt
    have hcomp : HasFDerivAt φ
        ((fderiv ℂ g w).comp ((ContinuousLinearMap.id ℂ ℂ).smulRight e_i)) (w i) :=
      hgw.comp (w i) (hline_diff (w i))
    have hd : HasDerivAt φ (fderiv ℂ g w e_i) (w i) := by
      simpa [ContinuousLinearMap.smulRight_apply] using hcomp.hasDerivAt
    exact hd.deriv
  rw [← hφ_deriv, ← hcauchy]
  simp only [Complex.cderiv, circleIntegral, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hc_eq : circleMap (w i) R θ - w i = circleMap 0 R θ := circleMap_sub_center (w i) R θ
  have hc_ne : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR.ne'
  have hline_eq : φ (circleMap (w i) R θ) = g (w + circleMap 0 R θ • e_i) := by
    simp only [φ, line, hc_eq]
  have hderiv_eq : deriv (circleMap (w i) R) θ = circleMap 0 R θ * Complex.I := by
    simp [deriv_circleMap, circleMap_zero]
  rw [hline_eq, hc_eq, hderiv_eq]
  change (circleMap 0 R θ * Complex.I) * ((circleMap 0 R θ ^ 2)⁻¹ * g (w + circleMap 0 R θ • e_i)) =
    Complex.I / circleMap 0 R θ * g (w + circleMap 0 R θ • e_i)
  field_simp [hc_ne]

private theorem partial_deriv_norm_le {d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (i : Fin d) {w : HChartSpace d} {R M : ℝ} (hR : 0 < R)
    (hsub : ∀ z ∈ closedBall (w i) R, w + (z - w i) • (Pi.single i (1 : ℂ)) ∈ U)
    (hM : ∀ z ∈ sphere (w i) R, ‖g (w + (z - w i) • Pi.single i (1 : ℂ))‖ ≤ M) :
    ‖fderiv ℂ g w (Pi.single i (1 : ℂ))‖ ≤ M / R := by
  let e_i : HChartSpace d := Pi.single i (1 : ℂ)
  let line : ℂ → HChartSpace d := fun z => w + (z - w i) • e_i
  let φ : ℂ → ℂ := fun z => g (line z)
  have hline_diff : ∀ z : ℂ,
      HasFDerivAt line ((ContinuousLinearMap.id ℂ ℂ).smulRight e_i) z :=
    fun z => (((hasFDerivAt_id z).sub_const (w i)).smul_const e_i).const_add w
  have hline_wi : line (w i) = w := by simp [line]
  have hV_open : IsOpen (line ⁻¹' U) :=
    hU.preimage (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
  have hφ_diff : DifferentiableOn ℂ φ (line ⁻¹' U) := fun z hz =>
    ((hg.differentiableAt (hU.mem_nhds hz)).comp z (hline_diff z).differentiableAt).differentiableWithinAt
  have hcauchy : Complex.cderiv R φ (w i) = deriv φ (w i) :=
    Complex.cderiv_eq_deriv hV_open hφ_diff hR hsub
  have hφ_deriv : deriv φ (w i) = fderiv ℂ g w e_i := by
    have hgw : HasFDerivAt g (fderiv ℂ g w) (line (w i)) := by
      have hwU : w ∈ U := by simpa [line] using hsub (w i) (mem_closedBall_self hR.le)
      rw [hline_wi]
      exact (hg.differentiableAt (hU.mem_nhds hwU)).hasFDerivAt
    have hcomp : HasFDerivAt φ
        ((fderiv ℂ g w).comp ((ContinuousLinearMap.id ℂ ℂ).smulRight e_i)) (w i) :=
      hgw.comp (w i) (hline_diff (w i))
    have hd : HasDerivAt φ (fderiv ℂ g w e_i) (w i) := by
      simpa [ContinuousLinearMap.smulRight_apply] using hcomp.hasDerivAt
    exact hd.deriv
  rw [← hφ_deriv, ← hcauchy]
  exact Complex.norm_cderiv_le hR hM

/-- Every partial derivative of a holomorphic function on an open subset of `HChartSpace d`
    is again holomorphic on `U`. -/
theorem differentiableOn_fderiv_single {d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) (i : Fin d) :
    DifferentiableOn ℂ (fun u => fderiv ℂ g u (Pi.single i (1 : ℂ))) U := by
  intro u₀ hu₀
  apply DifferentiableAt.differentiableWithinAt
  obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let R : ℝ := ε / 4
  have hR : 0 < R := by positivity
  let K : Set (HChartSpace d) := closedBall u₀ (3 * R)
  have hK_sub : K ⊆ U := (closedBall_subset_ball (by change 3 * (ε / 4) < ε; linarith)).trans hball_sub
  have hK_comp : IsCompact K := isCompact_closedBall u₀ (3 * R)
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hg.continuousOn.mono hK_sub)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM u₀ (mem_closedBall_self (by positivity)))
  have hslice_mem : ∀ (w : HChartSpace d), w ∈ ball u₀ (3 * R / 2) → ∀ (j : Fin d),
      ∀ z ∈ closedBall (w j) R, w + (z - w j) • (Pi.single j (1 : ℂ) : HChartSpace d) ∈ K := by
    intro w hw j z hz
    rw [mem_closedBall, dist_pi_le_iff (by positivity)]
    intro r
    by_cases hrj : r = j
    · subst hrj
      have h1 : (w + (z - w r) • (Pi.single r (1 : ℂ) : HChartSpace d)) r = z := by
        simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
      rw [h1]
      have hdw : dist (w r) (u₀ r) < 3 * R / 2 :=
        lt_of_le_of_lt (dist_le_pi_dist w u₀ r) (mem_ball.mp hw)
      have hdz : dist z (w r) ≤ R := mem_closedBall.mp hz
      linarith [dist_triangle z (w r) (u₀ r)]
    · have h1 : (w + (z - w j) • (Pi.single j (1 : ℂ) : HChartSpace d)) r = w r := by
        simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hrj]
      rw [h1]
      have hdw : dist (w r) (u₀ r) < 3 * R / 2 :=
        lt_of_le_of_lt (dist_le_pi_dist w u₀ r) (mem_ball.mp hw)
      linarith
  have hshift_in_big : ∀ (u : HChartSpace d), u ∈ ball u₀ (R / 2) → ∀ (j : Fin d) (θ : ℝ),
      u + circleMap 0 R θ • (Pi.single j (1 : ℂ) : HChartSpace d) ∈ ball u₀ (3 * R / 2) := by
    intro u hu j θ
    rw [mem_ball, dist_pi_lt_iff (by positivity)]
    intro r
    by_cases hrj : r = j
    · subst hrj
      have h1 : dist ((u + circleMap 0 R θ • (Pi.single r (1 : ℂ) : HChartSpace d)) r) (u r) = R := by
        simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, dist_eq_norm,
          norm_circleMap_zero, abs_of_pos hR]
      have hdu : dist (u r) (u₀ r) < R / 2 :=
        lt_of_le_of_lt (dist_le_pi_dist u u₀ r) (mem_ball.mp hu)
      linarith [dist_triangle ((u + circleMap 0 R θ • (Pi.single r (1 : ℂ) : HChartSpace d)) r) (u r) (u₀ r)]
    · have h1 : (u + circleMap 0 R θ • (Pi.single j (1 : ℂ) : HChartSpace d)) r = u r := by
        simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hrj]
      rw [h1]
      have hdu : dist (u r) (u₀ r) < R / 2 :=
        lt_of_le_of_lt (dist_le_pi_dist u u₀ r) (mem_ball.mp hu)
      linarith
  have hfderiv_bound : ∀ w ∈ ball u₀ (3 * R / 2), ‖fderiv ℂ g w‖ ≤ (d : ℝ) * (M / R) := by
    intro w hw
    refine norm_fderiv_le_sum_basis (div_nonneg hM0 hR.le) fun j => ?_
    exact partial_deriv_norm_le hU hg j hR
      (fun z hz => hK_sub (hslice_mem w hw j z hz))
      (fun z hz => hM _ (hslice_mem w hw j z (sphere_subset_closedBall hz)))
  -- Continuity of every partial derivative on ball u₀ (3 * R / 2) via parametric Cauchy integral
  have hpart_cont : ∀ j : Fin d,
      ContinuousOn (fun w => fderiv ℂ g w (Pi.single j (1 : ℂ))) (ball u₀ (3 * R / 2)) := by
    intro j
    let ej : HChartSpace d := Pi.single j (1 : ℂ)
    let ker : ℝ → ℂ := fun θ => Complex.I / circleMap 0 R θ
    have hker_cont : Continuous ker :=
      continuous_const.div (continuous_circleMap 0 R) fun θ => circleMap_ne_center hR.ne'
    have hker_norm : ∀ θ : ℝ, ‖ker θ‖ = 1 / R := fun θ => by
      simp [ker, Complex.norm_I, norm_circleMap_zero, abs_of_pos hR]
    have hpt_K : ∀ w ∈ ball u₀ (3 * R / 2), ∀ θ : ℝ, w + circleMap 0 R θ • ej ∈ K := by
      intro w hw θ
      have hz : w j + circleMap 0 R θ ∈ closedBall (w j) R := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        simp [norm_circleMap_zero, abs_of_pos hR]
      have hpt : w + (w j + circleMap 0 R θ - w j) • ej = w + circleMap 0 R θ • ej := by
        simp [add_sub_cancel_left]
      rw [← hpt]; exact hslice_mem w hw j _ hz
    have heq : EqOn (fun w => fderiv ℂ g w ej)
        (fun w => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ker θ * g (w + circleMap 0 R θ • ej))
        (ball u₀ (3 * R / 2)) := fun w hw =>
      fderiv_single_eq_cauchy_integral hU hg j hR (fun z hz => hK_sub (hslice_mem w hw j z hz))
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_const.mul ?_
    intro w₀ hw₀
    have hmeas : ∀ᶠ w in 𝓝[ball u₀ (3 * R / 2)] w₀,
        AEStronglyMeasurable (fun θ => ker θ * g (w + circleMap 0 R θ • ej))
          (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hcw : Continuous (fun θ => ker θ * g (w + circleMap 0 R θ • ej)) :=
        hker_cont.mul ((hg.continuousOn.mono hK_sub).comp_continuous
          (continuous_const.add ((continuous_circleMap 0 R).smul continuous_const))
          (hpt_K w hw))
      exact hcw.aestronglyMeasurable
    have hdom : ∀ᶠ w in 𝓝[ball u₀ (3 * R / 2)] w₀, ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (2 * Real.pi) →
        ‖ker θ * g (w + circleMap 0 R θ • ej)‖ ≤ M / R := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      refine ae_of_all _ fun θ _ => ?_
      rw [norm_mul, hker_norm]
      calc (1 / R) * ‖g (w + circleMap 0 R θ • ej)‖ ≤ (1 / R) * M :=
            mul_le_mul_of_nonneg_left (hM _ (hpt_K w hw θ)) (by positivity)
        _ = M / R := by ring
    have hlim : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (2 * Real.pi) →
        Tendsto (fun w => ker θ * g (w + circleMap 0 R θ • ej))
          (𝓝[ball u₀ (3 * R / 2)] w₀)
          (𝓝 (ker θ * g (w₀ + circleMap 0 R θ • ej))) := by
      refine ae_of_all _ fun θ _ => ?_
      have hc : ContinuousOn (fun w : HChartSpace d => g (w + circleMap 0 R θ • ej))
          (ball u₀ (3 * R / 2)) :=
        (hg.continuousOn.mono hK_sub).comp
          (continuous_id.add continuous_const).continuousOn
          (fun w hw => hpt_K w hw θ)
      exact (hc.continuousWithinAt hw₀).const_mul (ker θ)
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M / R)
      hmeas hdom intervalIntegrable_const hlim
  have hfderiv_cont : ContinuousOn (fderiv ℂ g) (ball u₀ (3 * R / 2)) := by
    have hsum : EqOn (fderiv ℂ g)
        (fun w => ∑ j : Fin d, (ContinuousLinearMap.proj j : HChartSpace d →L[ℂ] ℂ).smulRight
          (fderiv ℂ g w (Pi.single j (1 : ℂ))))
        (ball u₀ (3 * R / 2)) := by
      intro w _
      ext v
      have hv : v = ∑ j : Fin d, v j • (Pi.single j (1 : ℂ) : HChartSpace d) := by
        funext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      simp [ContinuousLinearMap.smulRight_apply]
    refine ContinuousOn.congr ?_ hsum
    refine continuousOn_finsetSum Finset.univ fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℂ (HChartSpace d) ℂ
      (ContinuousLinearMap.proj j)).continuous.comp_continuousOn (hpart_cont j)
  -- Differentiate the Cauchy integral representation under the integral sign on ball u₀ (R / 2)
  let ei : HChartSpace d := Pi.single i (1 : ℂ)
  let F : HChartSpace d → ℝ → ℂ := fun u θ =>
    (Complex.I / circleMap 0 R θ) * g (u + circleMap 0 R θ • ei)
  let F' : HChartSpace d → ℝ → HChartSpace d →L[ℂ] ℂ := fun u θ =>
    (Complex.I / circleMap 0 R θ) • fderiv ℂ g (u + circleMap 0 R θ • ei)
  have hs_nhds : ball u₀ (R / 2) ∈ 𝓝 u₀ := ball_mem_nhds u₀ (by positivity)
  have hker_cont : Continuous (fun θ : ℝ => Complex.I / circleMap 0 R θ) :=
    continuous_const.div (continuous_circleMap 0 R) fun θ => circleMap_ne_center hR.ne'
  have hF_meas : ∀ᶠ u in 𝓝 u₀,
      AEStronglyMeasurable (F u) (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))) := by
    filter_upwards [hs_nhds] with u hu
    have hcu : Continuous (F u) := by
      refine hker_cont.mul ?_
      refine hg.continuousOn.comp_continuous
        (continuous_const.add ((continuous_circleMap 0 R).smul continuous_const)) fun θ => ?_
      have hz : u i + circleMap 0 R θ ∈ closedBall (u i) R := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        simp [norm_circleMap_zero, abs_of_pos hR]
      have hpt : u + (u i + circleMap 0 R θ - u i) • ei = u + circleMap 0 R θ • ei := by
        simp [add_sub_cancel_left]
      exact hK_sub (by rw [← hpt]; exact hslice_mem u (ball_subset_ball (by linarith) hu) i _ hz)
    exact hcu.aestronglyMeasurable
  have hF_int : IntervalIntegrable (F u₀) volume (0 : ℝ) (2 * Real.pi) := by
    have hcu : Continuous (F u₀) := by
      refine hker_cont.mul ?_
      refine hg.continuousOn.comp_continuous
        (continuous_const.add ((continuous_circleMap 0 R).smul continuous_const)) fun θ => ?_
      have hz : u₀ i + circleMap 0 R θ ∈ closedBall (u₀ i) R := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        simp [norm_circleMap_zero, abs_of_pos hR]
      have hpt : u₀ + (u₀ i + circleMap 0 R θ - u₀ i) • ei = u₀ + circleMap 0 R θ • ei := by
        simp [add_sub_cancel_left]
      exact hK_sub (by rw [← hpt]; exact hslice_mem u₀ (mem_ball_self (by positivity)) i _ hz)
    exact hcu.intervalIntegrable _ _
  have hF'_meas : AEStronglyMeasurable (F' u₀) (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))) := by
    have hcu : Continuous (F' u₀) :=
      hker_cont.smul (hfderiv_cont.comp_continuous
        (continuous_const.add ((continuous_circleMap 0 R).smul continuous_const))
        fun θ => hshift_in_big u₀ (mem_ball_self (by positivity)) i θ)
    exact hcu.aestronglyMeasurable
  have hF'_bound : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (2 * Real.pi) → ∀ u ∈ ball u₀ (R / 2),
      ‖F' u θ‖ ≤ (1 / R) * ((d : ℝ) * (M / R)) := by
    refine ae_of_all _ fun θ _ u hu => ?_
    change ‖(Complex.I / circleMap 0 R θ) • fderiv ℂ g (u + circleMap 0 R θ • ei)‖ ≤ _
    rw [norm_smul, norm_div, Complex.norm_I, norm_circleMap_zero, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (hfderiv_bound _ (hshift_in_big u hu i θ)) (by positivity)
  have hF_hasDeriv : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (2 * Real.pi) → ∀ u ∈ ball u₀ (R / 2),
      HasFDerivAt (fun x => F x θ) (F' u θ) u := by
    refine ae_of_all _ fun θ _ u hu => ?_
    have hmem : u + circleMap 0 R θ • ei ∈ U := by
      have hz : u i + circleMap 0 R θ ∈ closedBall (u i) R := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        simp [norm_circleMap_zero, abs_of_pos hR]
      have hpt : u + (u i + circleMap 0 R θ - u i) • ei = u + circleMap 0 R θ • ei := by
        simp [add_sub_cancel_left]
      exact hK_sub (by rw [← hpt]; exact hslice_mem u (ball_subset_ball (by linarith) hu) i _ hz)
    have h1 : HasFDerivAt (fun x : HChartSpace d => x + circleMap 0 R θ • ei)
        (ContinuousLinearMap.id ℂ (HChartSpace d)) u :=
      (hasFDerivAt_id u).add_const _
    have h2 : HasFDerivAt (fun x => g (x + circleMap 0 R θ • ei))
        (fderiv ℂ g (u + circleMap 0 R θ • ei)) u := by
      have hg_at : HasFDerivAt g (fderiv ℂ g (u + circleMap 0 R θ • ei))
          (u + circleMap 0 R θ • ei) :=
        (hg.differentiableAt (hU.mem_nhds hmem)).hasFDerivAt
      simpa [Function.comp_def] using hg_at.comp u h1
    exact h2.const_mul (Complex.I / circleMap 0 R θ)
  have hdiff_int : HasFDerivAt (fun x => ∫ θ in (0 : ℝ)..(2 * Real.pi), F x θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F' u₀ θ) u₀ :=
    intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      hs_nhds hF_meas hF_int hF'_meas hF'_bound intervalIntegrable_const hF_hasDeriv
  have hdiff_eq : (fun u => fderiv ℂ g u (Pi.single i (1 : ℂ))) =ᶠ[𝓝 u₀]
      fun u => (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F u θ := by
    filter_upwards [hs_nhds] with u hu
    exact fderiv_single_eq_cauchy_integral hU hg i hR
      (fun z hz => hK_sub (hslice_mem u (ball_subset_ball (by linarith) hu) i z hz))
  exact (hdiff_int.differentiableAt.const_mul _).congr_of_eventuallyEq hdiff_eq

/-- Every holomorphic scalar function on an open subset of `HChartSpace d` is `C^∞`. -/
theorem holomorphic_contDiffOn_nat {d : ℕ} (r : ℕ) :
    ∀ {U : Set (HChartSpace d)} {g : HChartSpace d → ℂ},
      IsOpen U → DifferentiableOn ℂ g U → ContDiffOn ℂ r g U := by
  induction r with
  | zero =>
    intro U g _ hg
    exact contDiffOn_zero.mpr hg.continuousOn
  | succ r ih =>
    intro U g hU hg
    rw [show ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hg, by simp, ?_⟩
    have hsum : EqOn (fderiv ℂ g)
        (fun u => ∑ i : Fin d, (ContinuousLinearMap.proj i : HChartSpace d →L[ℂ] ℂ).smulRight
          (fderiv ℂ g u (Pi.single i (1 : ℂ)))) U := by
      intro u _
      ext v
      have hv : v = ∑ i : Fin d, v i • (Pi.single i (1 : ℂ) : HChartSpace d) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      simp [ContinuousLinearMap.smulRight_apply]
    refine ContDiffOn.congr ?_ hsum
    refine ContDiffOn.sum fun i _ => ?_
    exact (ContinuousLinearMap.smulRightL ℂ (HChartSpace d) ℂ
      (ContinuousLinearMap.proj i)).contDiff.comp_contDiffOn
      (ih hU (differentiableOn_fderiv_single hU hg i))

theorem holomorphic_contDiffOn_top {d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) :
    ContDiffOn ℂ (⊤ : ℕ∞) g U :=
  contDiffOn_infty.mpr fun r => holomorphic_contDiffOn_nat r hU hg

/-- Any holomorphic homogeneous coordinate lift `HolLiftInto X U g` yields a `C^∞` map
    `u ↦ projPt (g u)` on `U`. -/
theorem contDiffOn_real_projPt_of_holLiftInto {n d : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n + 1) → ℂ)}
    (hHol : HolLiftInto X U g) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => projPt (g u)) U := by
  obtain ⟨hU, hg_hol, hg_ne⟩ := hHol
  have hcoord : ∀ r : Fin (n + 1), ContDiffOn ℝ (⊤ : ℕ∞) (fun u => g u r) U := fun r =>
    (holomorphic_contDiffOn_top hU (differentiableOn_pi.mp hg_hol r)).restrict_scalars ℝ
  have hconj : ∀ r : Fin (n + 1), ContDiffOn ℝ (⊤ : ℕ∞) (fun u => star (g u r)) U := fun r =>
    Complex.conjCLE.contDiff.comp_contDiffOn (hcoord r)
  have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => ∑ j : Fin (n + 1), g u j * star (g u j)) U :=
    ContDiffOn.sum fun j _ => (hcoord j).mul (hconj j)
  rw [contDiffOn_pi]
  intro ij
  change ContDiffOn ℝ (⊤ : ℕ∞)
    (fun u => (g u ij.1 * star (g u ij.2)) * (∑ j : Fin (n + 1), g u j * star (g u j))⁻¹) U
  exact ((hcoord ij.1).mul (hconj ij.2)).mul
    (hden.inv fun u hu => normSum_ne_zero (hg_ne u hu).1)

end MultivariableHolomorphic

/-! ## Section 6. Global Smooth Tubular Retraction on `SmoothProj n d X` -/

section GlobalTubularRetraction

open scoped Classical

private abbrev EucIdx (n : ℕ) := (Fin (n + 1) × Fin (n + 1)) × Bool
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (EucIdx n)
private abbrev ChartIdx (d : ℕ) := Fin d × Bool
private abbrev ChartEuc (d : ℕ) := EuclideanSpace ℝ (ChartIdx d)

private noncomputable def toEuc (n : ℕ) : HSpace n ≃L[ℝ] Euc n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A => (WithLp.equiv 2 (EucIdx n → ℝ)).symm
        (fun p => if p.2 then (A p.1).im else (A p.1).re)
      invFun := fun v ij => ⟨v (ij, false), v (ij, true)⟩
      map_add' := fun A B => by
        ext p; rcases p with ⟨ij, b⟩; cases b <;> simp
      map_smul' := fun c A => by
        ext p; rcases p with ⟨ij, b⟩; cases b <;> simp
      left_inv := fun A => by
        funext ij; apply Complex.ext <;> simp
      right_inv := fun v => by
        ext p; rcases p with ⟨ij, b⟩; cases b <;> simp }

private noncomputable def toChartEuc (d : ℕ) : HChartSpace d ≃L[ℝ] ChartEuc d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => (WithLp.equiv 2 (ChartIdx d → ℝ)).symm
        (fun p => if p.2 then (u p.1).im else (u p.1).re)
      invFun := fun v i => ⟨v (i, false), v (i, true)⟩
      map_add' := fun u v => by
        ext p; rcases p with ⟨i, b⟩; cases b <;> simp
      map_smul' := fun c u => by
        ext p; rcases p with ⟨i, b⟩; cases b <;> simp
      left_inv := fun u => by
        funext i; apply Complex.ext <;> simp
      right_inv := fun v => by
        ext p; rcases p with ⟨i, b⟩; cases b <;> simp }

private lemma continuousLinearEquiv_isInvertible_of_injective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →L[ℝ] E) (hinj : Function.Injective L) :
    L.IsInvertible := by
  have hbij : Function.Bijective L.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv, by ext v; rfl⟩

private lemma fderiv_sq_dist_eq_zero_of_isMinOn
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → E} {y : E} {u₀ : F} {U : Set F}
    (hU : IsOpen U) (hu₀ : u₀ ∈ U)
    (hf : DifferentiableAt ℝ f u₀)
    (hmin : IsMinOn (fun u => ‖y - f u‖ ^ 2) U u₀) (v : F) :
    inner ℝ (y - f u₀) (fderiv ℝ f u₀ v) = 0 := by
  have hsub : HasFDerivAt (fun u => y - f u) (-(fderiv ℝ f u₀)) u₀ :=
    hf.hasFDerivAt.const_sub y
  have hsq : HasFDerivAt (fun u => ‖y - f u‖ ^ 2)
      ((fderivInnerCLM ℝ (y - f u₀, y - f u₀)).comp
        ((-(fderiv ℝ f u₀)).prod (-(fderiv ℝ f u₀)))) u₀ := by
    have heq : (fun u => ‖y - f u‖ ^ 2) = fun u => inner ℝ (y - f u) (y - f u) := by
      funext u; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact hsub.inner ℝ hsub
  have hloc : IsLocalMin (fun u => ‖y - f u‖ ^ 2) u₀ := hmin.isLocalMin (hU.mem_nhds hu₀)
  have h0 := hloc.hasFDerivAt_eq_zero hsq
  have hv := congrArg (fun L : F →L[ℝ] ℝ => L v) h0
  change inner ℝ (y - f u₀) (-(fderiv ℝ f u₀ v)) +
    inner ℝ (-(fderiv ℝ f u₀ v)) (y - f u₀) = 0 at hv
  rw [inner_neg_right, inner_neg_left] at hv
  have hc := real_inner_comm (fderiv ℝ f u₀ v) (y - f u₀)
  linarith

set_option maxHeartbeats 400000 in
/-- Uniform local normal-orthogonality implicit function & quadratic Taylor bound
    around any point `x₀ ∈ X'` of a smooth projective variety `X' = toEuc '' X`. -/
private theorem local_tubular_chart {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {x₀ : HSpace n} (hx₀ : x₀ ∈ X) :
    let X' : Set (Euc n) := toEuc n '' X
    let x₀' : Euc n := toEuc n x₀
    ∃ (r_y C_loc : ℝ) (f : ChartEuc d → Euc n) (U' : Set (ChartEuc d))
      (ψ : Euc n → ChartEuc d) (h' : Euc n → ChartEuc d),
      0 < r_y ∧ 0 ≤ C_loc ∧ IsOpen U' ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f U' ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ψ (ball x₀' r_y) ∧
      (∀ u ∈ U', f u ∈ X') ∧
      (∀ y ∈ ball x₀' r_y, f (ψ y) ∈ X') ∧
      (∀ x ∈ X' ∩ closedBall x₀' r_y, h' x ∈ U' ∧ f (h' x) = x) ∧
      (∀ y ∈ ball x₀' r_y, ∀ x ∈ X' ∩ closedBall x₀' r_y,
        (∀ v : ChartEuc d, inner ℝ (y - x) (fderiv ℝ f (h' x) v) = 0) →
        ψ y = h' x) ∧
      (∀ x₁ ∈ X' ∩ closedBall x₀' (r_y / 2), ∀ x₂ ∈ X' ∩ closedBall x₀' (r_y / 2),
        ∃ v ∈ LinearMap.range (fderiv ℝ f (h' x₂)).toLinearMap,
          ‖(x₁ - x₂) - v‖ ≤ C_loc * ‖x₁ - x₂‖ ^ 2) := by
  dsimp only
  let X' : Set (Euc n) := toEuc n '' X
  let x₀' : Euc n := toEuc n x₀
  obtain ⟨U, V, g, h, hHol, hVopen, hx₀V, himg, hh_cont, hh_left, hfinj⟩ := hX.2.2 x₀ hx₀
  have hx₀_inter : x₀ ∈ X ∩ V := ⟨hx₀, hx₀V⟩
  rw [← himg] at hx₀_inter
  obtain ⟨u₀_raw, hu₀_raw, hu₀_eq⟩ := hx₀_inter
  let U' : Set (ChartEuc d) := (toChartEuc d) '' U
  let u₀ : ChartEuc d := toChartEuc d u₀_raw
  let f : ChartEuc d → Euc n := fun u => toEuc n (projPt (g ((toChartEuc d).symm u)))
  let h' : Euc n → ChartEuc d := fun y => toChartEuc d (h ((toEuc n).symm y))
  have hU_open : IsOpen U := hHol.1
  have hU'_open : IsOpen U' := (toChartEuc d).toHomeomorph.isOpenMap U hU_open
  have hu₀_mem : u₀ ∈ U' := ⟨u₀_raw, hu₀_raw, rfl⟩
  have hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f U' := by
    have hp := contDiffOn_real_projPt_of_holLiftInto hHol
    exact (toEuc n).contDiff.comp_contDiffOn
      (hp.comp (toChartEuc d).symm.contDiff.contDiffOn
        (fun u hu => by
          rcases hu with ⟨t, ht, rfl⟩
          simpa using ht))
  have hfx₀ : f u₀ = x₀' := by
    simp only [f, u₀, x₀', ContinuousLinearEquiv.symm_apply_apply, hu₀_eq]
  have hf_in_X' : ∀ u ∈ U', f u ∈ X' := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨projPt (g t), (hHol.2.2 t ht).2, by simp [f]⟩
  have hh'_left : ∀ u ∈ U', h' (f u) = u := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [h', f, ContinuousLinearEquiv.symm_apply_apply, hh_left t ht]
  have hf_inj_deriv : ∀ u ∈ U', Function.Injective (fderiv ℝ f u) := by
    rintro _ ⟨t, ht, rfl⟩
    have hcomp : HasFDerivAt f
        ((toEuc n).toContinuousLinearMap.comp
          ((fderiv ℝ (fun s => projPt (g s)) t).comp (toChartEuc d).symm.toContinuousLinearMap))
        (toChartEuc d t) := by
      have hp_diff : DifferentiableAt ℝ (fun s => projPt (g s)) t :=
        ((contDiffOn_real_projPt_of_holLiftInto hHol).differentiableOn (by simp)).differentiableAt
          (hHol.1.mem_nhds ht)
      have h1 := (toChartEuc d).symm.hasFDerivAt (x := toChartEuc d t)
      have h2 : HasFDerivAt (fun s => projPt (g s)) (fderiv ℝ (fun s => projPt (g s)) t)
          ((toChartEuc d).symm (toChartEuc d t)) := by
        simpa [ContinuousLinearEquiv.symm_apply_apply] using hp_diff.hasFDerivAt
      exact ((toEuc n).hasFDerivAt.comp _ (h2.comp _ h1))
    rw [hcomp.fderiv]
    exact (toEuc n).injective.comp ((hfinj t ht).comp (toChartEuc d).symm.injective)
  -- Normal-orthogonality map F : Euc n × ChartEuc d → ChartEuc d
  let F : Euc n × ChartEuc d → ChartEuc d := fun p =>
    (WithLp.equiv 2 (ChartIdx d → ℝ)).symm
      (fun a => inner ℝ (p.1 - f p.2) (fderiv ℝ f p.2 (EuclideanSpace.single a 1)))
  have hF_zero_iff : ∀ y u, F (y, u) = 0 ↔
      ∀ v : ChartEuc d, inner ℝ (y - f u) (fderiv ℝ f u v) = 0 := by
    intro y u
    constructor
    · intro h0 v
      have hv : v = ∑ a : ChartIdx d, v a • EuclideanSpace.single a (1 : ℝ) := by
        ext a; simp [Pi.single_apply, Finset.sum_apply]
      rw [hv, map_sum, inner_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_smul, inner_smul_right]
      have ha : (F (y, u)) a = 0 := by rw [h0]; rfl
      change inner ℝ (y - f u) (fderiv ℝ f u (EuclideanSpace.single a 1)) = 0 at ha
      rw [ha, mul_zero]
    · intro hall
      ext a
      exact hall (EuclideanSpace.single a 1)
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) F (univ ×ˢ U') := by
    have hpi : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Euc n × ChartEuc d =>
          fun a : ChartIdx d => inner ℝ (p.1 - f p.2) (fderiv ℝ f p.2 (EuclideanSpace.single a 1)))
        (univ ×ˢ U') := by
      rw [contDiffOn_pi]
      intro a
      have hf2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Euc n × ChartEuc d => f p.2) (univ ×ˢ U') :=
        hf_smooth.comp contDiffOn_snd (fun _ hp => hp.2)
      have hdf2 : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : Euc n × ChartEuc d => fderiv ℝ f p.2 (EuclideanSpace.single a 1)) (univ ×ˢ U') := by
        have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U' :=
          hf_smooth.fderiv_of_isOpen hU'_open (by simp)
        have hfd_a : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => fderiv ℝ f u (EuclideanSpace.single a 1)) U' :=
          (ContinuousLinearMap.apply ℝ (Euc n) (EuclideanSpace.single a (1 : ℝ))).contDiff.comp_contDiffOn hfd
        exact hfd_a.comp contDiffOn_snd (fun _ hp => hp.2)
      exact (contDiffOn_fst.sub hf2).inner ℝ hdf2
    exact (EuclideanSpace.equiv (ChartIdx d) ℝ).symm.contDiff.comp_contDiffOn hpi
  have hF_at : ContDiffAt ℝ (⊤ : ℕ∞) F (x₀', u₀) :=
    hF_smooth.contDiffAt ((isOpen_univ.prod hU'_open).mem_nhds ⟨mem_univ _, hu₀_mem⟩)
  -- Invertibility of ∂₂F(x₀', u₀)
  have hF_inv : (fderiv ℝ F (x₀', u₀) ∘L ContinuousLinearMap.inr ℝ (Euc n) (ChartEuc d)).IsInvertible := by
    refine continuousLinearEquiv_isInvertible_of_injective _ ?_
    have hD2 : HasFDerivAt (fun u => F (x₀', u))
        (fderiv ℝ F (x₀', u₀) ∘L ContinuousLinearMap.inr ℝ (Euc n) (ChartEuc d)) u₀ := by
      have h1 := (hF_at.differentiableAt (by simp)).hasFDerivAt
      exact h1.comp u₀ ((hasFDerivAt_const x₀' u₀).prodMk (hasFDerivAt_id u₀))
    have hcoord_D2 : ∀ (a : ChartIdx d) (du : ChartEuc d),
        ((fderiv ℝ F (x₀', u₀) ∘L ContinuousLinearMap.inr ℝ (Euc n) (ChartEuc d)) du) a =
          - inner ℝ (fderiv ℝ f u₀ du) (fderiv ℝ f u₀ (EuclideanSpace.single a 1)) := by
      intro a du
      have hf_diff : DifferentiableAt ℝ f u₀ :=
        (hf_smooth.differentiableOn (by simp)).differentiableAt (hU'_open.mem_nhds hu₀_mem)
      have hfd_diff : DifferentiableAt ℝ (fun u => fderiv ℝ f u (EuclideanSpace.single a 1)) u₀ := by
        have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U' :=
          hf_smooth.fderiv_of_isOpen hU'_open (by simp)
        have hfd_a : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => fderiv ℝ f u (EuclideanSpace.single a 1)) U' :=
          (ContinuousLinearMap.apply ℝ (Euc n) (EuclideanSpace.single a (1 : ℝ))).contDiff.comp_contDiffOn hfd
        exact (hfd_a.differentiableOn (by simp)).differentiableAt (hU'_open.mem_nhds hu₀_mem)
      have hinner_d := (hf_diff.hasFDerivAt.const_sub x₀').inner ℝ hfd_diff.hasFDerivAt
      have hLHS : HasFDerivAt (fun u => (F (x₀', u)) a)
          ((EuclideanSpace.proj a).comp (fderiv ℝ F (x₀', u₀) ∘L ContinuousLinearMap.inr ℝ (Euc n) (ChartEuc d))) u₀ :=
        ((EuclideanSpace.proj a : ChartEuc d →L[ℝ] ℝ).hasFDerivAt).comp u₀ hD2
      have heq := hLHS.unique hinner_d
      have happ := congrArg (fun L : ChartEuc d →L[ℝ] ℝ => L du) heq
      change ((fderiv ℝ F (x₀', u₀) ∘L ContinuousLinearMap.inr ℝ (Euc n) (ChartEuc d)) du) a =
        inner ℝ (x₀' - f u₀) _ + inner ℝ (-(fderiv ℝ f u₀ du)) (fderiv ℝ f u₀ (EuclideanSpace.single a 1)) at happ
      rw [hfx₀, sub_self, inner_zero_left, zero_add, inner_neg_left] at happ
      exact happ
    intro du₁ du₂ h_eq
    have h0 : (fderiv ℝ F (x₀', u₀) ∘L ContinuousLinearMap.inr ℝ (Euc n) (ChartEuc d)) (du₁ - du₂) = 0 := by
      rw [map_sub, h_eq, sub_self]
    set dv := du₁ - du₂
    have hself : inner ℝ (fderiv ℝ f u₀ dv) (fderiv ℝ f u₀ dv) = 0 := by
      have hdv_exp : dv = ∑ a : ChartIdx d, dv a • EuclideanSpace.single a (1 : ℝ) := by
        ext a; simp [Pi.single_apply, Finset.sum_apply]
      calc
        inner ℝ (fderiv ℝ f u₀ dv) (fderiv ℝ f u₀ dv)
            = ∑ a : ChartIdx d, dv a * inner ℝ (fderiv ℝ f u₀ dv)
                (fderiv ℝ f u₀ (EuclideanSpace.single a 1)) := by
              conv_lhs => arg 2; rw [hdv_exp]
              rw [map_sum, sum_inner]
              refine Finset.sum_congr rfl fun a _ => by
                rw [map_smul, inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm]
        _ = 0 := by
              refine Finset.sum_eq_zero fun a _ => ?_
              have ha := congrArg (fun w : ChartEuc d => w a) h0
              rw [hcoord_D2] at ha
              change -inner ℝ (fderiv ℝ f u₀ dv) (fderiv ℝ f u₀ (EuclideanSpace.single a 1)) = 0 at ha
              have : inner ℝ (fderiv ℝ f u₀ dv) (fderiv ℝ f u₀ (EuclideanSpace.single a 1)) = 0 := by
                linarith
              rw [this, mul_zero]
    have hfdv0 : fderiv ℝ f u₀ dv = 0 := inner_self_eq_zero.mp hself
    have hdv0 : dv = 0 := hf_inj_deriv u₀ hu₀_mem (hfdv0.trans (map_zero _).symm)
    exact sub_eq_zero.mp hdv0
  let ψ : Euc n → ChartEuc d := hF_at.implicitFunction (by simp) hF_inv
  have hψ_at : ContDiffAt ℝ (⊤ : ℕ∞) ψ x₀' := hF_at.contDiffAt_implicitFunction (by simp) hF_inv
  have hψ_self : ψ x₀' = u₀ := hF_at.implicitFunction_apply_self (by simp) hF_inv
  have hψ_iff : ∀ᶠ p in 𝓝 (x₀', u₀), F p = 0 ↔ ψ p.1 = p.2 := by
    have hF0 : F (x₀', u₀) = 0 := by
      rw [hF_zero_iff]; intro v; rw [hfx₀, sub_self, inner_zero_left]
    filter_upwards [hF_at.eventually_apply_eq_iff_implicitFunction (by simp) hF_inv] with p hp
    have hp' : F p = F (x₀', u₀) ↔ ψ p.1 = p.2 := hp
    rwa [hF0] at hp'
  -- Extract uniform radii r_y, r_u and local C^∞ smoothness of ψ via e₀.nhds + implicit uniqueness
  have hF_fd_cont : ContinuousAt
      (fun p : Euc n × ChartEuc d => fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ (Euc n) (ChartEuc d))
      (x₀', u₀) := by
    have hfd_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) (univ ×ˢ U') :=
      hF_smooth.fderiv_of_isOpen (isOpen_univ.prod hU'_open) (by norm_num)
    have hfd_cont : ContinuousAt (fderiv ℝ F) (x₀', u₀) :=
      hfd_sm.continuousOn.continuousAt ((isOpen_univ.prod hU'_open).mem_nhds ⟨mem_univ _, hu₀_mem⟩)
    exact (ContinuousLinearMap.compL ℝ (ChartEuc d) (Euc n × ChartEuc d) (ChartEuc d)).flip
      (ContinuousLinearMap.inr ℝ (Euc n) (ChartEuc d)) |>.continuous.continuousAt.comp hfd_cont
  have hinv_ev : ∀ᶠ p in 𝓝 (x₀', u₀),
      (fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ (Euc n) (ChartEuc d)).IsInvertible := by
    rcases hF_inv with ⟨e₀, he₀⟩
    have hnhds : {L : ChartEuc d →L[ℝ] ChartEuc d | ∃ e : ChartEuc d ≃L[ℝ] ChartEuc d, ↑e = L} ∈
        𝓝 (fderiv ℝ F (x₀', u₀) ∘L ContinuousLinearMap.inr ℝ (Euc n) (ChartEuc d)) := by
      rw [← he₀]; exact e₀.nhds
    filter_upwards [hF_fd_cont.preimage_mem_nhds hnhds] with p hp
    exact hp
  have hprod_ev : ∀ᶠ p in 𝓝 (x₀', u₀),
      (F p = 0 ↔ ψ p.1 = p.2) ∧ p.2 ∈ U' ∧
        (fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ (Euc n) (ChartEuc d)).IsInvertible :=
    hψ_iff.and ((Filter.eventually_of_mem
      ((isOpen_univ.prod hU'_open).mem_nhds ⟨mem_univ _, hu₀_mem⟩)
      (fun _ hp => hp.2)).and hinv_ev)
  obtain ⟨r₂, hr₂, hiff_all_r₂⟩ := Metric.eventually_nhds_iff.mp hprod_ev
  have hiff_r₂ : ∀ ⦃p : Euc n × ChartEuc d⦄, dist p (x₀', u₀) < r₂ → (F p = 0 ↔ ψ p.1 = p.2) :=
    fun _ hp => (hiff_all_r₂ hp).1
  obtain ⟨r₁', hr₁', hψ_close⟩ := Metric.eventually_nhds_iff.mp
    (hψ_at.continuousAt.eventually (ball_mem_nhds (ψ x₀') (show 0 < r₂ / 2 by positivity)))
  let r₁ : ℝ := min r₁' (r₂ / 2)
  have hr₁ : 0 < r₁ := by positivity
  have hψ_r₁ : ∀ ⦃y : Euc n⦄, dist y x₀' < r₁ → ContDiffAt ℝ (⊤ : ℕ∞) ψ y ∧ ψ y ∈ U' := by
    intro y hy
    have hdy_r2 : dist y x₀' < r₂ := lt_of_lt_of_le hy (le_trans (min_le_right _ _) (by linarith))
    have hdu_r2 : dist (ψ y) u₀ < r₂ := by
      have := hψ_close (lt_of_lt_of_le hy (min_le_left _ _))
      rw [hψ_self] at this
      linarith [mem_ball.mp this]
    have hp_r2 : dist (y, ψ y) (x₀', u₀) < r₂ := by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨hdy_r2, hdu_r2⟩
    obtain ⟨hiff_p, hψy_U, hinv_p⟩ := hiff_all_r₂ hp_r2
    have hF_yp : F (y, ψ y) = 0 := hiff_p.mpr rfl
    have hFat_p : ContDiffAt ℝ (⊤ : ℕ∞) F (y, ψ y) :=
      hF_smooth.contDiffAt ((isOpen_univ.prod hU'_open).mem_nhds ⟨mem_univ _, hψy_U⟩)
    let ψ_y : Euc n → ChartEuc d := hFat_p.implicitFunction (by simp) hinv_p
    have hψy_sm : ContDiffAt ℝ (⊤ : ℕ∞) ψ_y y := hFat_p.contDiffAt_implicitFunction (by simp) hinv_p
    have hψy_self : ψ_y y = ψ y := hFat_p.implicitFunction_apply_self (by simp) hinv_p
    have heq_y : ψ =ᶠ[𝓝 y] ψ_y := by
      have h1 : ∀ᶠ z in 𝓝 y, F (z, ψ_y z) = 0 := by
        filter_upwards [hFat_p.eventually_apply_implicitFunction (by simp) hinv_p] with z hz
        have hz' : F (z, ψ_y z) = F (y, ψ y) := hz
        rwa [hF_yp] at hz'
      have h2 : ∀ᶠ z in 𝓝 y, dist (z, ψ_y z) (x₀', u₀) < r₂ := by
        have hcont_pair : ContinuousAt (fun z => (z, ψ_y z)) y :=
          continuousAt_id.prodMk hψy_sm.continuousAt
        have hmem_nhds : ball (x₀', u₀) r₂ ∈ 𝓝 (y, ψ_y y) := by
          rw [hψy_self]; exact isOpen_ball.mem_nhds hp_r2
        exact hcont_pair.preimage_mem_nhds hmem_nhds
      filter_upwards [h1, h2] with z hz1 hz2
      exact (hiff_r₂ hz2).mp hz1
    exact ⟨hψy_sm.congr_of_eventuallyEq heq_y, hψy_U⟩
  have hh'_cont_at : ContinuousWithinAt h' X' x₀' := by
    have h1 : ContinuousWithinAt (toEuc n).symm X' x₀' := (toEuc n).symm.continuous.continuousWithinAt
    have h2 : MapsTo (toEuc n).symm (X' ∩ (toEuc n).symm ⁻¹' V) (X ∩ V) := by
      rintro _ ⟨⟨x, hx, rfl⟩, hxV⟩; exact ⟨by simpa using hx, hxV⟩
    have hV'_nhds : (toEuc n).symm ⁻¹' V ∈ 𝓝 x₀' :=
      ((toEuc n).symm.continuous.isOpen_preimage V hVopen).mem_nhds (by simpa [x₀'] using hx₀V)
    have h3 : ContinuousWithinAt (fun y => h ((toEuc n).symm y)) (X' ∩ (toEuc n).symm ⁻¹' V) x₀' :=
      (hh_cont x₀ ⟨hx₀, hx₀V⟩).comp (toEuc n).symm.continuous.continuousWithinAt h2
    have h4 : ContinuousWithinAt (fun y => h ((toEuc n).symm y)) X' x₀' :=
      h3.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hV'_nhds))
    exact (toChartEuc d).continuous.continuousAt.comp_continuousWithinAt h4
  -- Pick r_u so closedBall u₀ r_u ⊆ U' and f has bounded C² derivative on closedBall u₀ r_u
  obtain ⟨r_u0, hr_u0, hcu0⟩ := Metric.isOpen_iff.mp hU'_open u₀ hu₀_mem
  let r_u : ℝ := min (r_u0 / 2) (r₂ / 2)
  have hr_u : 0 < r_u := by positivity
  have hcu_sub : closedBall u₀ r_u ⊆ U' :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans hcu0
  have hhh'_self : h' x₀' = u₀ := by rw [← hfx₀]; exact hh'_left u₀ hu₀_mem
  have hV'_open : IsOpen ((toEuc n).symm ⁻¹' V) := (toEuc n).symm.continuous.isOpen_preimage V hVopen
  obtain ⟨r₃, hr₃, hX'_r₃⟩ := Metric.mem_nhdsWithin_iff.mp
    (hh'_cont_at.eventually (ball_mem_nhds (h' x₀') (show 0 < r_u from hr_u)))
  obtain ⟨r₄, hr₄, hV'_r₄⟩ := Metric.isOpen_iff.mp hV'_open x₀' (by simpa [x₀'] using hx₀V)
  -- Pick r_y small enough so everything holds on closedBall x₀' r_y
  let r_y : ℝ := min (min (r₁ / 2) (r₂ / 2)) (min (r₃ / 2) (r₄ / 2))
  have hr_y : 0 < r_y := by positivity
  have hψ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) ψ (ball x₀' r_y) := by
    intro y hy
    have hd : dist y x₀' < r₁ := lt_of_lt_of_le (mem_ball.mp hy)
      (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith)))
    exact (hψ_r₁ hd).1.contDiffWithinAt
  have hψ_in_U' : ∀ y ∈ ball x₀' r_y, ψ y ∈ U' := by
    intro y hy
    have hd : dist y x₀' < r₁ := lt_of_lt_of_le (mem_ball.mp hy)
      (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith)))
    exact (hψ_r₁ hd).2
  have hh'_props : ∀ x ∈ X' ∩ closedBall x₀' r_y, h' x ∈ ball u₀ r_u ∧ f (h' x) = x := by
    intro x ⟨hxX', hxd⟩
    have hd3 : dist x x₀' < r₃ := lt_of_le_of_lt (mem_closedBall.mp hxd)
      (lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
    have hd4 : dist x x₀' < r₄ := lt_of_le_of_lt (mem_closedBall.mp hxd)
      (lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_right _ _) (by linarith)))
    have hmem_ball : h' x ∈ ball u₀ r_u := by
      rw [← hhh'_self]; exact hX'_r₃ ⟨mem_ball.mpr hd3, hxX'⟩
    have hmem_V : (toEuc n).symm x ∈ V := hV'_r₄ hd4
    have hmem_X : (toEuc n).symm x ∈ X := by
      rcases hxX' with ⟨p, hp, rfl⟩; simpa using hp
    have hinter : (toEuc n).symm x ∈ X ∩ V := ⟨hmem_X, hmem_V⟩
    rw [← himg] at hinter
    obtain ⟨t, htU, ht_eq⟩ := hinter
    have hfx : f (h' x) = x := by
      change toEuc n (projPt (g ((toChartEuc d).symm (toChartEuc d (h ((toEuc n).symm x)))))) = x
      have ht_eq' : projPt (g t) = (toEuc n).symm x := ht_eq
      rw [ContinuousLinearEquiv.symm_apply_apply, ← ht_eq', hh_left t htU, ht_eq',
        ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hmem_ball, hfx⟩
  have huniq_ψ : ∀ y ∈ ball x₀' r_y, ∀ x ∈ X' ∩ closedBall x₀' r_y,
      (∀ v : ChartEuc d, inner ℝ (y - x) (fderiv ℝ f (h' x) v) = 0) → ψ y = h' x := by
    intro y hy x hx horth
    obtain ⟨hhx_ball, hfx⟩ := hh'_props x hx
    have hdist_p : dist (y, h' x) (x₀', u₀) < r₂ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨lt_of_lt_of_le (mem_ball.mp hy)
        (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith))),
        lt_of_lt_of_le (mem_ball.mp hhx_ball) (le_trans (min_le_right _ _) (by linarith))⟩
    have hF0 : F (y, h' x) = 0 := by
      rw [hF_zero_iff]; rw [hfx]; exact horth
    exact (hiff_r₂ hdist_p).mp hF0
  -- Lipschitz bound on h' = ψ over closedBall x₀' (r_y / 2) and C² Taylor bound on f
  have hψ_eq_h' : ∀ x ∈ X' ∩ closedBall x₀' (r_y / 2), ψ x = h' x := by
    intro x hx
    have hxb : x ∈ ball x₀' r_y := closedBall_subset_ball (by linarith) hx.2
    have hxc : x ∈ X' ∩ closedBall x₀' r_y := ⟨hx.1, closedBall_subset_closedBall (by linarith) hx.2⟩
    exact huniq_ψ x hxb x hxc (fun v => by rw [sub_self, inner_zero_left])
  have hK_ψ : IsCompact (closedBall x₀' (r_y / 2)) := isCompact_closedBall x₀' (r_y / 2)
  have hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) (closedBall x₀' (r_y / 2)) :=
    ((hψ_smooth.fderiv_of_isOpen (m := (⊤ : ℕ∞)) isOpen_ball (by simp)).continuousOn).mono
      (closedBall_subset_ball (by linarith))
  obtain ⟨L_ψ, hL_ψ⟩ := hK_ψ.exists_bound_of_continuousOn hψ_fderiv_cont
  have hL_ψ0 : 0 ≤ L_ψ := le_trans (norm_nonneg _) (hL_ψ x₀' (mem_closedBall_self (by positivity)))
  have hK_u : IsCompact (closedBall u₀ r_u) := isCompact_closedBall u₀ r_u
  have hfd_f : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U' :=
    hf_smooth.fderiv_of_isOpen (m := (⊤ : ℕ∞)) hU'_open (by simp)
  have hfd2_f : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ f)) U' :=
    hfd_f.fderiv_of_isOpen (m := (⊤ : ℕ∞)) hU'_open (by simp)
  have hM₂_entry : ∀ a b : ChartIdx d, ∃ C_ab : ℝ, 0 ≤ C_ab ∧
      ∀ u ∈ closedBall u₀ r_u,
        ‖fderiv ℝ (fderiv ℝ f) u (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)‖ ≤ C_ab := by
    intro a b
    have hcont_ab : ContinuousOn
        (fun u => fderiv ℝ (fderiv ℝ f) u (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))
        (closedBall u₀ r_u) := by
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
          ((ContinuousLinearMap.apply ℝ (ChartEuc d →L[ℝ] Euc n) (EuclideanSpace.single a (1 : ℝ))) ∘
            fderiv ℝ (fderiv ℝ f)) U' :=
        (ContinuousLinearMap.apply ℝ (ChartEuc d →L[ℝ] Euc n)
          (EuclideanSpace.single a (1 : ℝ))).contDiff.comp_contDiffOn hfd2_f
      have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
          ((ContinuousLinearMap.apply ℝ (Euc n) (EuclideanSpace.single b (1 : ℝ))) ∘
            (fun u => fderiv ℝ (fderiv ℝ f) u (EuclideanSpace.single a (1 : ℝ)))) U' :=
        (ContinuousLinearMap.apply ℝ (Euc n)
          (EuclideanSpace.single b (1 : ℝ))).contDiff.comp_contDiffOn h1
      exact h2.continuousOn.mono hcu_sub
    obtain ⟨C_ab, hCab⟩ := hK_u.exists_bound_of_continuousOn hcont_ab
    exact ⟨max C_ab 0, le_max_right _ _, fun u hu => le_trans (hCab u hu) (le_max_left _ _)⟩
  choose C_ab hCab_nn hCab_le using hM₂_entry
  let M₂ : ℝ := ∑ a : ChartIdx d, ∑ b : ChartIdx d, C_ab a b
  have hM₂0 : 0 ≤ M₂ := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hCab_nn a b
  have hM₂ : ∀ u ∈ closedBall u₀ r_u, ∀ v w : ChartEuc d,
      ‖fderiv ℝ (fderiv ℝ f) u v w‖ ≤ M₂ * ‖v‖ * ‖w‖ := by
    intro u hu v w
    have hv : v = ∑ a : ChartIdx d, v a • EuclideanSpace.single a (1 : ℝ) := by
      ext a; simp [Pi.single_apply, Finset.sum_apply]
    have hw : w = ∑ b : ChartIdx d, w b • EuclideanSpace.single b (1 : ℝ) := by
      ext b; simp [Pi.single_apply, Finset.sum_apply]
    have hcoord_le : ∀ (z : ChartEuc d) (a : ChartIdx d), |z a| ≤ ‖z‖ := fun z a => by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z a
    calc
      ‖fderiv ℝ (fderiv ℝ f) u v w‖
          = ‖∑ a : ChartIdx d, ∑ b : ChartIdx d,
              (v a * w b) • fderiv ℝ (fderiv ℝ f) u (EuclideanSpace.single a 1)
                (EuclideanSpace.single b 1)‖ := by
            congr 1
            conv_lhs => rw [hv, hw]
            simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [mul_comm]
      _ ≤ ∑ a : ChartIdx d, ∑ b : ChartIdx d,
            |v a * w b| * ‖fderiv ℝ (fderiv ℝ f) u (EuclideanSpace.single a 1)
              (EuclideanSpace.single b 1)‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ a : ChartIdx d, ∑ b : ChartIdx d, (‖v‖ * ‖w‖) * C_ab a b := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul]
            exact mul_le_mul (mul_le_mul (hcoord_le v a) (hcoord_le w b) (abs_nonneg _) (norm_nonneg _))
              (hCab_le a b u hu) (norm_nonneg _) (by positivity)
      _ = M₂ * ‖v‖ * ‖w‖ := by
            simp_rw [← Finset.mul_sum]; dsimp only [M₂]; ring
  let C_loc : ℝ := M₂ * L_ψ ^ 2
  refine ⟨r_y, C_loc, f, U', ψ, h', hr_y, by positivity, hU'_open, hf_smooth, hψ_smooth,
    hf_in_X',
    fun y hy => hf_in_X' _ (hψ_in_U' y hy),
    fun x hx => ⟨ball_subset_closedBall (hh'_props x hx).1 |> hcu_sub, (hh'_props x hx).2⟩,
    huniq_ψ, ?_⟩
  intro x₁ hx₁ x₂ hx₂
  have hx₁' : x₁ ∈ X' ∩ closedBall x₀' r_y := ⟨hx₁.1, closedBall_subset_closedBall (by linarith) hx₁.2⟩
  have hx₂' : x₂ ∈ X' ∩ closedBall x₀' r_y := ⟨hx₂.1, closedBall_subset_closedBall (by linarith) hx₂.2⟩
  obtain ⟨hu₁_ball, hfu₁⟩ := hh'_props x₁ hx₁'
  obtain ⟨hu₂_ball, hfu₂⟩ := hh'_props x₂ hx₂'
  set u₁ := h' x₁; set u₂ := h' x₂
  refine ⟨fderiv ℝ f u₂ (u₁ - u₂), ⟨u₁ - u₂, rfl⟩, ?_⟩
  have hlip_u : ‖u₁ - u₂‖ ≤ L_ψ * ‖x₁ - x₂‖ := by
    dsimp only [u₁, u₂]
    rw [← hψ_eq_h' x₁ hx₁, ← hψ_eq_h' x₂ hx₂]
    exact (convex_closedBall x₀' (r_y / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hψ_smooth.differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hx)))
      hL_ψ hx₂.2 hx₁.2
  -- First-order Taylor remainder via 1D mean value theorem along segment u₂ → u₁
  have hseg_cb : ∀ t ∈ Set.Icc (0 : ℝ) 1, u₂ + t • (u₁ - u₂) ∈ closedBall u₀ r_u := fun t ht => by
    have : u₂ + t • (u₁ - u₂) = (1 - t) • u₂ + t • u₁ := by rw [sub_smul, one_smul, smul_sub]; abel
    rw [this]
    exact (convex_closedBall u₀ r_u) (ball_subset_closedBall hu₂_ball)
      (ball_subset_closedBall hu₁_ball) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hrem_bound : ∀ u ∈ closedBall u₀ r_u,
      ‖(fderiv ℝ f u - fderiv ℝ f u₂) (u₁ - u₂)‖ ≤ M₂ * ‖u - u₂‖ * ‖u₁ - u₂‖ := by
    intro u hu
    let ψ_1 : ℝ → Euc n := fun s => fderiv ℝ f (u₂ + s • (u - u₂)) (u₁ - u₂)
    have hψ1_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ψ_1 (fderiv ℝ (fderiv ℝ f) (u₂ + s • (u - u₂)) (u - u₂) (u₁ - u₂)) s := by
      intro s hs
      have hs_cb : u₂ + s • (u - u₂) ∈ closedBall u₀ r_u := by
        have : u₂ + s • (u - u₂) = (1 - s) • u₂ + s • u := by rw [sub_smul, one_smul, smul_sub]; abel
        rw [this]
        exact (convex_closedBall u₀ r_u) (ball_subset_closedBall hu₂_ball) hu
          (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have hline : HasDerivAt (fun s : ℝ => u₂ + s • (u - u₂)) (u - u₂) s := by
        simpa using ((hasDerivAt_id s).smul_const (u - u₂)).const_add u₂
      have hfd_at : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (u₂ + s • (u - u₂)))
          (u₂ + s • (u - u₂)) :=
        ((hfd_f.differentiableOn (by simp)).differentiableAt (hU'_open.mem_nhds (hcu_sub hs_cb))).hasFDerivAt
      exact (ContinuousLinearMap.apply ℝ (Euc n) (u₁ - u₂)).hasFDerivAt.comp_hasDerivAt s
        (hfd_at.comp_hasDerivAt s hline)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ_1) (s := Set.Icc (0 : ℝ) 1) (C := M₂ * ‖u - u₂‖ * ‖u₁ - u₂‖)
      (fun s hs => (hψ1_deriv s hs).hasDerivWithinAt)
      (fun s hs => hM₂ _ (by
        have : u₂ + s • (u - u₂) = (1 - s) • u₂ + s • u := by rw [sub_smul, one_smul, smul_sub]; abel
        rw [this]
        exact (convex_closedBall u₀ r_u) (ball_subset_closedBall hu₂_ball) hu
          (sub_nonneg.mpr hs.2) hs.1 (by ring)) (u - u₂) (u₁ - u₂))
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simpa [ψ_1] using hmvt
  let rem_1 : ℝ → Euc n := fun t => f (u₂ + t • (u₁ - u₂)) - t • fderiv ℝ f u₂ (u₁ - u₂)
  have hrem1_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt rem_1 ((fderiv ℝ f (u₂ + t • (u₁ - u₂)) - fderiv ℝ f u₂) (u₁ - u₂)) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ => u₂ + s • (u₁ - u₂)) (u₁ - u₂) t := by
      simpa using ((hasDerivAt_id t).smul_const (u₁ - u₂)).const_add u₂
    have hf_at : HasFDerivAt f (fderiv ℝ f (u₂ + t • (u₁ - u₂))) (u₂ + t • (u₁ - u₂)) :=
      ((hf_smooth.differentiableOn (by simp)).differentiableAt
        (hU'_open.mem_nhds (hcu_sub (hseg_cb t ht)))).hasFDerivAt
    have h1 := hf_at.comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ => s • fderiv ℝ f u₂ (u₁ - u₂)) (fderiv ℝ f u₂ (u₁ - u₂)) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ f u₂ (u₁ - u₂))
    exact h1.sub h2
  have hrem_lip : ‖rem_1 1 - rem_1 0‖ ≤ M₂ * ‖u₁ - u₂‖ ^ 2 := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := rem_1) (s := Set.Icc (0 : ℝ) 1) (C := M₂ * ‖u₁ - u₂‖ ^ 2)
      (fun t ht => (hrem1_deriv t ht).hasDerivWithinAt)
      (fun t ht => by
        have h1 := hrem_bound _ (hseg_cb t ht)
        have hdt : ‖(u₂ + t • (u₁ - u₂)) - u₂‖ ≤ ‖u₁ - u₂‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          nlinarith [ht.2, norm_nonneg (u₁ - u₂)]
        calc ‖(fderiv ℝ f (u₂ + t • (u₁ - u₂)) - fderiv ℝ f u₂) (u₁ - u₂)‖
            ≤ M₂ * ‖(u₂ + t • (u₁ - u₂)) - u₂‖ * ‖u₁ - u₂‖ := h1
          _ ≤ M₂ * ‖u₁ - u₂‖ * ‖u₁ - u₂‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt hM₂0) (norm_nonneg _)
          _ = M₂ * ‖u₁ - u₂‖ ^ 2 := by ring)
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simpa using hmvt
  have hrem_eq : rem_1 1 - rem_1 0 = (x₁ - x₂) - fderiv ℝ f u₂ (u₁ - u₂) := by
    simp only [rem_1, one_smul, zero_smul, add_zero, sub_zero, add_sub_cancel, hfu₁, hfu₂]; abel
  rw [← hrem_eq]
  calc
    ‖rem_1 1 - rem_1 0‖ ≤ M₂ * ‖u₁ - u₂‖ ^ 2 := hrem_lip
    _ ≤ M₂ * (L_ψ * ‖x₁ - x₂‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlip_u 2) hM₂0
    _ = C_loc * ‖x₁ - x₂‖ ^ 2 := by simp only [C_loc]; ring

/-- **Global Smooth Tubular Retraction Theorem:**
    Every smooth projective complex variety `SmoothProj n d X` in `HSpace n` admits a globally
    `C^∞` map `ρ : HSpace n → HSpace n` and a positive tubular radius `δ_tube > 0` such that
    `ρ` fixes `X` pointwise and maps the entire `δ_tube`-neighborhood of `X` into `X`. -/
theorem exists_smooth_tubular_retraction {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) :
    ∃ (ρ : HSpace n → HSpace n) (δ_tube : ℝ),
      0 < δ_tube ∧
      (∀ r : ℕ, ContDiff ℝ r ρ) ∧
      (∀ x ∈ X, ρ x = x) ∧
      (∀ y : HSpace n, (∃ x ∈ X, dist y x < δ_tube) → ρ y ∈ X) := by
  let X' : Set (Euc n) := toEuc n '' X
  have hX'_comp : IsCompact X' := (isCompact_of_smoothProj hX).image (toEuc n).continuous
  have hX'_ne : X'.Nonempty := hX.2.1.nonempty.image (toEuc n)
  -- Local charts indexed by points of X
  choose r_y C_loc f U' ψ h' hr_y hC_loc hU'_open hf_sm hψ_sm hf_in_X' hfψ_mem hh'_prop huniq_ψ hquad
    using fun x : X => local_tubular_chart hX x.2
  have hcov : X' ⊆ ⋃ x : X, ball (toEuc n x.1) (r_y x / 4) := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by linarith [hr_y ⟨x, hx⟩])⟩
  obtain ⟨S_fin, hS_cov⟩ := hX'_comp.elim_finite_subcover
    (fun x : X => ball (toEuc n x.1) (r_y x / 4))
    (fun _ => isOpen_ball) hcov
  have hS_ne : S_fin.Nonempty := by
    obtain ⟨p, hp⟩ := hX'_ne
    obtain ⟨x, hxS, _⟩ := mem_iUnion₂.mp (hS_cov hp)
    exact ⟨x, hxS⟩
  let C_max : ℝ := S_fin.sup' hS_ne C_loc + 1
  have hC_pos : 0 < C_max := by
    have ⟨x₀, hx₀⟩ := hS_ne
    have h0 : 0 ≤ S_fin.sup' hS_ne C_loc :=
      le_trans (hC_loc x₀) (Finset.le_sup' C_loc hx₀)
    linarith
  let r_min : ℝ := S_fin.inf' hS_ne (fun x => r_y x / 16)
  have hr_min_pos : 0 < r_min := by
    rw [Finset.lt_inf'_iff]
    intro x _; linarith [hr_y x]
  let δ₁ : ℝ := min (r_min / 2) (1 / (4 * C_max))
  have hδ₁_pos : 0 < δ₁ := by positivity
  let U_tube : Set (Euc n) := {y : Euc n | ∃ x ∈ X', dist y x < δ₁}
  have hU_tube_open : IsOpen U_tube := by
    have heq : U_tube = ⋃ x ∈ X', ball x δ₁ := by ext y; simp [U_tube, mem_ball]
    rw [heq]; exact isOpen_biUnion fun _ _ => isOpen_ball
  -- Closest-point projection π : Euc n → Euc n (well-defined on U_tube, smooth on U_tube)
  have hex_closest : ∀ y : Euc n, ∃ x ∈ X', IsMinOn (dist y) X' x := fun y =>
    hX'_comp.exists_isMinOn hX'_ne (continuous_const.dist continuous_id).continuousOn
  let π : Euc n → Euc n := fun y => Classical.choose (hex_closest y)
  have hπ_mem : ∀ y, π y ∈ X' := fun y => (Classical.choose_spec (hex_closest y)).1
  have hπ_min : ∀ y, IsMinOn (dist y) X' (π y) := fun y => (Classical.choose_spec (hex_closest y)).2
  have hπ_dist : ∀ y ∈ U_tube, dist y (π y) < δ₁ := by
    rintro y ⟨x, hx, hlt⟩
    exact lt_of_le_of_lt (hπ_min y hx) hlt
  have hπ_id : ∀ x ∈ X', π x = x := by
    intro x hx
    have hd : dist x (π x) ≤ dist x x := hπ_min x hx
    rw [dist_self] at hd
    exact (dist_eq_zero.mp (le_antisymm hd dist_nonneg)).symm
  -- Uniqueness of closest points in U_tube
  have hπ_uniq : ∀ y ∈ U_tube, ∀ x ∈ X', dist y x = dist y (π y) → x = π y := by
    intro y hy x₁ hx₁ hdeq
    obtain ⟨i, hiS, hπ_in_ball⟩ := mem_iUnion₂.mp (hS_cov (hπ_mem y))
    have hδ_ri : δ₁ < r_y i / 16 := by
      have h1 : δ₁ ≤ r_min / 2 := min_le_left _ _
      have h2 : r_min ≤ r_y i / 16 := Finset.inf'_le (fun x => r_y x / 16) hiS
      linarith
    have hπ_cb : π y ∈ X' ∩ closedBall (toEuc n i.1) (r_y i / 2) :=
      ⟨hπ_mem y, ball_subset_closedBall (ball_subset_ball (by linarith [hr_y i]) hπ_in_ball)⟩
    have hx₁_cb : x₁ ∈ X' ∩ closedBall (toEuc n i.1) (r_y i / 2) := by
      refine ⟨hx₁, ?_⟩
      rw [mem_closedBall]
      have h1 : dist x₁ y = dist y (π y) := by rw [dist_comm, hdeq]
      have h2 : dist y (π y) < δ₁ := hπ_dist y hy
      have h3 : dist (π y) (toEuc n i.1) < r_y i / 4 := mem_ball.mp hπ_in_ball
      linarith [dist_triangle x₁ y (toEuc n i.1), dist_triangle y (π y) (toEuc n i.1)]
    have hπ_cb_full : π y ∈ X' ∩ closedBall (toEuc n i.1) (r_y i) :=
      ⟨hπ_cb.1, closedBall_subset_closedBall (by linarith [hr_y i]) hπ_cb.2⟩
    obtain ⟨hu₂_U, hfu₂⟩ := hh'_prop i (π y) hπ_cb_full
    have horth : ∀ v ∈ LinearMap.range (fderiv ℝ (f i) (h' i (π y))).toLinearMap,
        inner ℝ (y - π y) v = 0 := by
      rintro _ ⟨w, rfl⟩
      have hmin_at := fderiv_sq_dist_eq_zero_of_isMinOn (hU'_open i) hu₂_U
        (((hf_sm i).differentiableOn (by simp)).differentiableAt ((hU'_open i).mem_nhds hu₂_U))
        (fun u hu => by
          change ‖y - f i (h' i (π y))‖ ^ 2 ≤ ‖y - f i u‖ ^ 2
          rw [hfu₂, ← dist_eq_norm, ← dist_eq_norm]
          exact pow_le_pow_left₀ dist_nonneg (hπ_min y (hf_in_X' i u hu)) 2) w
      rwa [hfu₂] at hmin_at
    obtain ⟨v, hvT, hv_bd⟩ := hquad i x₁ hx₁_cb (π y) hπ_cb
    have hCi : C_loc i ≤ C_max :=
      le_trans (Finset.le_sup' C_loc hiS) (by linarith)
    have hsmall : 2 * C_max * δ₁ < 1 := by
      have hle : δ₁ ≤ 1 / (4 * C_max) := min_le_right _ _
      calc 2 * C_max * δ₁ ≤ 2 * C_max * (1 / (4 * C_max)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 / 2 := by field_simp; ring
        _ < 1 := by norm_num
    exact unique_closest_point_of_normal_quadratic
      (by simpa [dist_eq_norm] using hdeq)
      (by simpa [dist_eq_norm] using (hπ_dist y hy).le)
      horth
      ⟨v, hvT, hv_bd.trans (mul_le_mul_of_nonneg_right hCi (sq_nonneg _))⟩
      hsmall
  -- Smoothness of π on U_tube: locally π = f i ∘ ψ i
  have hπ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) π U_tube := by
    intro y hy
    obtain ⟨i, hiS, hπ_in_ball⟩ := mem_iUnion₂.mp (hS_cov (hπ_mem y))
    have hδ_ri : δ₁ < r_y i / 16 := by
      have h1 : δ₁ ≤ r_min / 2 := min_le_left _ _
      have h2 : r_min ≤ r_y i / 16 := Finset.inf'_le (fun x => r_y x / 16) hiS
      linarith
    have hnhds : U_tube ∩ ball y (r_y i / 8) ∈ 𝓝 y :=
      (hU_tube_open.inter isOpen_ball).mem_nhds ⟨hy, mem_ball_self (by linarith [hr_y i])⟩
    have heq_loc : EqOn π (fun y' => f i (ψ i y')) (U_tube ∩ ball y (r_y i / 8)) := by
      intro y' ⟨hy'U, hy'b⟩
      have h1 : dist y' (π y') < δ₁ := hπ_dist y' hy'U
      have h2 : dist y' y < r_y i / 8 := mem_ball.mp hy'b
      have h3 : dist y (π y) < δ₁ := hπ_dist y hy
      have h4 : dist (π y) (toEuc n i.1) < r_y i / 4 := mem_ball.mp hπ_in_ball
      have hπy'_cb : π y' ∈ X' ∩ closedBall (toEuc n i.1) (r_y i) := by
        refine ⟨hπ_mem y', mem_closedBall.mpr ?_⟩
        have t1 := dist_triangle (π y') y' (toEuc n i.1)
        have t2 := dist_triangle y' y (toEuc n i.1)
        have t3 := dist_triangle y (π y) (toEuc n i.1)
        rw [dist_comm (π y') y'] at t1
        linarith
      have hy'_ball : y' ∈ ball (toEuc n i.1) (r_y i) := by
        rw [mem_ball]
        linarith [dist_triangle y' y (toEuc n i.1), dist_triangle y (π y) (toEuc n i.1)]
      obtain ⟨hu'_U, hfu'⟩ := hh'_prop i (π y') hπy'_cb
      have horth' : ∀ v : ChartEuc d, inner ℝ (y' - π y') (fderiv ℝ (f i) (h' i (π y')) v) = 0 := by
        intro v
        have hmin_at := fderiv_sq_dist_eq_zero_of_isMinOn (hU'_open i) hu'_U
          (((hf_sm i).differentiableOn (by simp)).differentiableAt ((hU'_open i).mem_nhds hu'_U))
          (fun u hu => by
            change ‖y' - f i (h' i (π y'))‖ ^ 2 ≤ ‖y' - f i u‖ ^ 2
            rw [hfu', ← dist_eq_norm, ← dist_eq_norm]
            exact pow_le_pow_left₀ dist_nonneg (hπ_min y' (hf_in_X' i u hu)) 2) v
        rwa [hfu'] at hmin_at
      have hψ_eq := huniq_ψ i y' hy'_ball (π y') hπy'_cb horth'
      change π y' = f i (ψ i y')
      rw [hψ_eq, hfu']
    have hcomp_sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y' => f i (ψ i y')) y := by
      have hy_ball : y ∈ ball (toEuc n i.1) (r_y i) := by
        rw [mem_ball]
        linarith [hπ_dist y hy, mem_ball.mp hπ_in_ball, dist_triangle y (π y) (toEuc n i.1)]
      have hψ_at : ContDiffAt ℝ (⊤ : ℕ∞) (ψ i) y :=
        (hψ_sm i).contDiffAt (isOpen_ball.mem_nhds hy_ball)
      have hψy_U : ψ i y ∈ U' i := by
        have hπ_cb : π y ∈ X' ∩ closedBall (toEuc n i.1) (r_y i) :=
          ⟨hπ_mem y, ball_subset_closedBall (ball_subset_ball (by linarith [hr_y i]) hπ_in_ball)⟩
        obtain ⟨hu_U, hfu⟩ := hh'_prop i (π y) hπ_cb
        have horth : ∀ v : ChartEuc d, inner ℝ (y - π y) (fderiv ℝ (f i) (h' i (π y)) v) = 0 := by
          intro v
          have hmin_at := fderiv_sq_dist_eq_zero_of_isMinOn (hU'_open i) hu_U
            (((hf_sm i).differentiableOn (by simp)).differentiableAt ((hU'_open i).mem_nhds hu_U))
            (fun u hu => by
              change ‖y - f i (h' i (π y))‖ ^ 2 ≤ ‖y - f i u‖ ^ 2
              rw [hfu, ← dist_eq_norm, ← dist_eq_norm]
              exact pow_le_pow_left₀ dist_nonneg (hπ_min y (hf_in_X' i u hu)) 2) v
          rwa [hfu] at hmin_at
        rw [huniq_ψ i y hy_ball (π y) hπ_cb horth]
        exact hu_U
      exact ((hf_sm i).contDiffAt ((hU'_open i).mem_nhds hψy_U)).comp y hψ_at
    exact (hcomp_sm.congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds heq_loc)).contDiffWithinAt
  -- Smooth cutoff χ equal to 1 on {dist(y, X') ≤ δ₁ / 3} and supported inside U_tube
  let K_inner : Set (Euc n) := {y : Euc n | ∃ x ∈ X', dist y x ≤ δ₁ / 3}
  have hK_inner_comp : IsCompact K_inner := by
    have heq : K_inner = (fun p : Euc n × Euc n => p.1 + p.2) '' (X' ×ˢ closedBall (0 : Euc n) (δ₁ / 3)) := by
      ext y; constructor
      · rintro ⟨x, hx, hd⟩
        refine ⟨(x, y - x), ⟨hx, ?_⟩, add_sub_cancel x y⟩
        rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact hd
      · rintro ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        rw [dist_eq_norm, add_sub_cancel_left]; simpa [mem_closedBall, dist_zero_right] using hv
    rw [heq]
    exact (hX'_comp.prod (isCompact_closedBall 0 (δ₁ / 3))).image (continuous_fst.add continuous_snd)
  let bump : Euc n → ContDiffBump (0 : Euc n) := fun _ =>
    { rIn := δ₁ / 4, rOut := δ₁ / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let φ : Euc n → Euc n → ℝ := fun c y => (bump c) (y - c)
  have hcov_in : K_inner ⊆ ⋃ c ∈ K_inner, ball c (δ₁ / 4) := fun y hy =>
    mem_iUnion₂.mpr ⟨y, hy, mem_ball_self (by positivity)⟩
  obtain ⟨T_set, hT_sub, hT_fin, hT_cov⟩ := hK_inner_comp.elim_finite_subcover_image
    (fun c _ => isOpen_ball) hcov_in
  let T_fin : Finset (Euc n) := hT_fin.toFinset
  let χ : Euc n → ℝ := fun y => 1 - ∏ c ∈ T_fin, (1 - φ c y)
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ := by
    have hprod_sm : ∀ s : Finset (Euc n), ContDiff ℝ (⊤ : ℕ∞) (fun y => ∏ c ∈ s, (1 - φ c y)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact contDiff_const
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (contDiff_const.sub ((bump a).contDiff.comp (contDiff_id.sub contDiff_const))).mul ih
    exact contDiff_const.sub (hprod_sm T_fin)
  have hχ_one : ∀ y ∈ K_inner, χ y = 1 := by
    intro y hy
    obtain ⟨c, hcT, hyc⟩ := mem_iUnion₂.mp (hT_cov hy)
    have hcF : c ∈ T_fin := hT_fin.mem_toFinset.mpr hcT
    have hφ1 : φ c y = 1 := (bump c).one_of_mem_closedBall
      (by rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact (mem_ball.mp hyc).le)
    simp only [χ]
    rw [Finset.prod_eq_zero hcF (by simp [hφ1]), sub_zero]
  have hχ_zero_outside : ∀ y, (∀ x ∈ X', 5 * δ₁ / 6 ≤ dist y x) → χ y = 0 := by
    intro y hfar
    have hprod1 : (∏ c ∈ T_fin, (1 - φ c y)) = 1 := by
      refine Finset.prod_eq_one fun c hcF => ?_
      have hcT : c ∈ T_set := hT_fin.mem_toFinset.mp hcF
      obtain ⟨x, hx, hcx⟩ := hT_sub hcT
      have hdist_yc : δ₁ / 2 ≤ dist y c := by
        linarith [hfar x hx, dist_triangle y c x]
      have hφ0 : φ c y = 0 := (bump c).zero_of_le_dist
        (by rw [dist_zero_right, ← dist_eq_norm]; exact hdist_yc)
      simp [hφ0]
    simp only [χ, hprod1, sub_self]
  let ρ_euc : Euc n → Euc n := fun y => if y ∈ U_tube then χ y • π y else 0
  have hρ_euc_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ_euc := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U_tube
    · have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => χ z • π z) y :=
        hχ_smooth.contDiffAt.smul (hπ_smooth.contDiffAt (hU_tube_open.mem_nhds hy))
      refine hsm.congr_of_eventuallyEq ?_
      filter_upwards [hU_tube_open.mem_nhds hy] with z hz
      simp [ρ_euc, hz]
    · have hfar : ∀ x ∈ X', δ₁ ≤ dist y x := fun x hx =>
        not_lt.mp fun hlt => hy ⟨x, hx, hlt⟩
      have hV_far : {z : Euc n | ∀ x ∈ X', 5 * δ₁ / 6 < dist z x} ∈ 𝓝 y := by
        have : ball y (δ₁ / 6) ⊆ {z : Euc n | ∀ x ∈ X', 5 * δ₁ / 6 < dist z x} := by
          intro z hz x hx
          have hdz : dist z y < δ₁ / 6 := mem_ball.mp hz
          have htri : dist y x ≤ dist y z + dist z x := dist_triangle y z x
          rw [dist_comm y z] at htri
          linarith [hfar x hx]
        exact mem_of_superset (ball_mem_nhds y (by positivity)) this
      refine (contDiffAt_const (c := (0 : Euc n))).congr_of_eventuallyEq ?_
      filter_upwards [hV_far] with z hz
      by_cases hzU : z ∈ U_tube
      · simp [ρ_euc, hzU, hχ_zero_outside z (fun x hx => (hz x hx).le)]
      · simp [ρ_euc, hzU]
  -- Conjugate back to HSpace n
  let ρ : HSpace n → HSpace n := fun y => (toEuc n).symm (ρ_euc (toEuc n y))
  have hL_norm : 0 < ‖(toEuc n).toContinuousLinearMap‖ + 1 := by positivity
  let δ_tube : ℝ := (δ₁ / 3) / (‖(toEuc n).toContinuousLinearMap‖ + 1)
  refine ⟨ρ, δ_tube, by positivity, ?_, ?_, ?_⟩
  · intro r
    exact ((toEuc n).symm.contDiff.comp (hρ_euc_smooth.comp (toEuc n).contDiff)).of_le (mod_cast le_top)
  · intro x hx
    have hx' : toEuc n x ∈ X' := ⟨x, hx, rfl⟩
    have hxU : toEuc n x ∈ U_tube := ⟨toEuc n x, hx', by simpa using hδ₁_pos⟩
    have hxIn : toEuc n x ∈ K_inner := ⟨toEuc n x, hx', by simpa using (by positivity : (0 : ℝ) ≤ δ₁ / 3)⟩
    simp only [ρ, ρ_euc, if_pos hxU, hχ_one _ hxIn, one_smul, hπ_id _ hx',
      ContinuousLinearEquiv.symm_apply_apply]
  · rintro y ⟨x, hx, hd⟩
    have hx' : toEuc n x ∈ X' := ⟨x, hx, rfl⟩
    have hd_euc : dist (toEuc n y) (toEuc n x) < δ₁ / 3 := by
      rw [dist_eq_norm, ← map_sub]
      calc
        ‖toEuc n (y - x)‖ ≤ ‖(toEuc n).toContinuousLinearMap‖ * ‖y - x‖ :=
          (toEuc n).toContinuousLinearMap.le_opNorm (y - x)
        _ ≤ (‖(toEuc n).toContinuousLinearMap‖ + 1) * dist y x := by
          rw [dist_eq_norm]; nlinarith [norm_nonneg (y - x)]
        _ < (‖(toEuc n).toContinuousLinearMap‖ + 1) * δ_tube :=
          mul_lt_mul_of_pos_left hd hL_norm
        _ = δ₁ / 3 := by
          simp only [δ_tube]; field_simp [ne_of_gt hL_norm]
    have hyU : toEuc n y ∈ U_tube := ⟨toEuc n x, hx', by linarith⟩
    have hyIn : toEuc n y ∈ K_inner := ⟨toEuc n x, hx', hd_euc.le⟩
    simp only [ρ, ρ_euc, if_pos hyU, hχ_one _ hyIn, one_smul]
    rcases hπ_mem (toEuc n y) with ⟨p, hpX, hp_eq⟩
    rw [← hp_eq, ContinuousLinearEquiv.symm_apply_apply]
    exact hpX

end GlobalTubularRetraction


theorem secantBary_face {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : E → E) (s : Simplex (k + 1) E) (i : Fin (k + 2)) (t : BarySimplex k) :
    secantBary ν s (_root_.stdSimplex.map i.succAbove t) =
      secantBary ν (simplexFace s i) t := by
  change secantBary ν s (faceIncl k i t) = secantBary ν (simplexFace s i) t
  unfold secantBary
  rw [sum_fin_succAbove _ i]
  obtain ⟨hi0, hisucc⟩ := faceIncl_coord k i t
  rw [hi0, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hisucc a, simplexFace_baryVertex]

theorem differentiableAt_projPt_entry {n : ℕ} {z₀ : Fin (n + 1) → ℂ} (hz₀ : z₀ ≠ 0)
    (ij : Fin (n + 1) × Fin (n + 1)) :
    DifferentiableAt ℝ (fun z : Fin (n + 1) → ℂ => projPt z ij) z₀ := by
  have hcoord : ∀ r : Fin (n + 1), DifferentiableAt ℝ (fun z : Fin (n + 1) → ℂ => z r) z₀ :=
    fun r => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) r).differentiableAt
  have hconj : ∀ r : Fin (n + 1), DifferentiableAt ℝ (fun z : Fin (n + 1) → ℂ => star (z r)) z₀ :=
    fun r => Complex.conjCLE.differentiableAt.comp z₀ (hcoord r)
  have hden : DifferentiableAt ℝ (fun z : Fin (n + 1) → ℂ => ∑ r : Fin (n + 1), z r * star (z r)) z₀ := by
    have hfin : ∀ s : Finset (Fin (n + 1)),
        DifferentiableAt ℝ (fun z : Fin (n + 1) → ℂ => ∑ r ∈ s, z r * star (z r)) z₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact differentiableAt_const 0
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hcoord a).mul (hconj a)).add ih
    exact hfin Finset.univ
  have hdiv : (fun z : Fin (n + 1) → ℂ => projPt z ij) =
      fun z => (z ij.1 * star (z ij.2)) * (∑ r : Fin (n + 1), z r * star (z r))⁻¹ := by
    funext z; simp [projPt, div_eq_mul_inv]
  rw [hdiv]
  exact ((hcoord ij.1).mul (hconj ij.2)).mul (hden.inv (normSum_ne_zero hz₀))

end TubularCore

namespace BarySubdiv

open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators

theorem chainIn_zero_loc {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) :
    ChainIn X (0 : Chain k E) := by
  intro _ hs; exact absurd rfl hs

theorem chainIn_add_loc {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {b e : Chain j E} (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · exact he s (by simpa [h] using hs) t
  · exact hb s h t

theorem atom_decomp_loc {j : ℕ} {E : Type*} [TopologicalSpace E] (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem sign_pair_loc {j : ℕ} (i : Fin (j + 3)) (k : Fin (j + 2)) :
    (-1 : ℚ) ^ (i.succAbove k).val * (-1 : ℚ) ^ (k.predAbove i).val =
      - ((-1 : ℚ) ^ i.val * (-1 : ℚ) ^ k.val) := by
  rw [← pow_add, ← pow_add]
  rcases lt_or_ge k.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have he : k.castSucc.val + (i.pred (by intro e; rw [e] at h; exact (Fin.not_lt_zero _) h)).val + 1 =
        i.val + k.val := by
      simp only [Fin.val_castSucc, Fin.val_pred]; omega
    rw [← he, pow_succ]; ring
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    have he : k.succ.val + (i.castPred (by
        intro e; rw [e] at h; exact (not_lt.mpr h) (Fin.castSucc_lt_last k))).val =
        i.val + k.val + 1 := by
      simp only [Fin.val_succ, Fin.coe_castPred]; omega
    rw [he, pow_succ]; ring

/-! ## Section 1. General-Dimension Affine Simplices and Barycentric Subdivision -/

section AffineBarycentric

private noncomputable def baryVertex (k : ℕ) (i : Fin (k + 1)) : BarySimplex k :=
  ⟨Pi.single i (1 : ℝ), by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    · simp⟩

theorem mem_support_linearCombination {α β : Type*}
    (F : α → β →₀ ℚ) (c : α →₀ ℚ) (y : β)
    (hy : y ∈ (Finsupp.linearCombination ℚ F c).support) :
    ∃ x ∈ c.support, y ∈ (F x).support := by
  by_contra h
  push Not at h
  have hy0 : (Finsupp.linearCombination ℚ F c) y = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_apply]
    apply Finset.sum_eq_zero
    intro x hx
    simp [Finsupp.notMem_support_iff.mp (h x hx)]
  exact Finsupp.mem_support_iff.mp hy hy0

def affFun {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (t : BarySimplex k) :
    BarySimplex m :=
  ⟨fun r => ∑ j : Fin (k + 1), t.val j * (v j).val r, by
    refine ⟨fun r => Finset.sum_nonneg fun j _ => mul_nonneg (t.2.1 j) ((v j).2.1 r), ?_⟩
    rw [Finset.sum_comm]
    calc
      (∑ j : Fin (k + 1), ∑ r : Fin (m + 1), t.val j * (v j).val r)
          = ∑ j : Fin (k + 1), t.val j * ∑ r : Fin (m + 1), (v j).val r := by
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ j : Fin (k + 1), t.val j := by
            refine Finset.sum_congr rfl fun j _ => by rw [(v j).2.2, mul_one]
      _ = 1 := t.2.2⟩

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

def affMap {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    C(BarySimplex k, BarySimplex m) :=
  ⟨affFun v, Continuous.subtype_mk (continuous_pi fun r =>
    continuous_finset_sum_real Finset.univ (fun j (t : BarySimplex k) => t.val j * (v j).val r)
      fun j _ => ((continuous_apply j).comp continuous_subtype_val).mul continuous_const) _⟩

private theorem affMap_id (k : ℕ) : affMap (baryVertex k) = ContinuousMap.id (BarySimplex k) := by
  ext t r
  change (∑ j : Fin (k + 1), t.val j * (Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ) r) = t.val r
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

private theorem affMap_comp {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m)
    (w : Fin (k + 1) → BarySimplex l) :
    (affMap v).comp (affMap w) = affMap (fun j => affMap v (w j)) := by
  ext t r
  change (∑ i : Fin (l + 1), (∑ j : Fin (k + 1), t.val j * (w j).val i) * (v i).val r) =
    ∑ j : Fin (k + 1), t.val j * ∑ i : Fin (l + 1), (w j).val i * (v i).val r
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem affMap_baryVertex {k m : ℕ} (w : Fin (k + 1) → BarySimplex m) (a : Fin (k + 1)) :
    affMap w (baryVertex k a) = w a := by
  apply Subtype.ext
  funext r
  change (∑ j : Fin (k + 1), (Pi.single a (1 : ℝ) : Fin (k + 1) → ℝ) j * (w j).val r) = (w a).val r
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hja; simp [Pi.single_eq_of_ne hja]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private theorem affMap_face {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affMap v) i = affMap (v ∘ i.succAbove) := by
  ext t r
  change (affFun v (_root_.stdSimplex.map i.succAbove t)).val r =
    (affFun (v ∘ i.succAbove) t).val r
  simp only [affFun, _root_.stdSimplex.map, FunOnFinite.linearMap_apply_apply, Function.comp_apply]
  simp_rw [Finset.sum_mul]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a ha => ?_).trans
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _)
  rw [(Finset.mem_filter.mp ha).2]
  rfl

private abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

private noncomputable def toChain {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (affMap v) (1 : ℚ))

noncomputable def pushChain {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) : Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (φ.comp s) (1 : ℚ))

private theorem pushChain_single {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) (s : Simplex k E) (q : ℚ) :
    pushChain φ (Finsupp.single s q) = Finsupp.single (φ.comp s) q := by
  simp [pushChain, Finsupp.linearCombination_single]

private theorem pushChain_boundary {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) (c : Chain (k + 1) E) :
    pushChain φ (boundary k c) = boundary k (pushChain φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [boundary, pushChain_single, Finsupp.linearCombination_single, map_smul, map_sum]
    rfl

private noncomputable def affBoundary (k m : ℕ) : AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)

private theorem toChain_boundary {k m : ℕ} (c : AffChain (k + 1) m) :
    boundary k (toChain c) = toChain (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    rw [toChain, Finsupp.linearCombination_single, map_smul, boundary,
      Finsupp.linearCombination_single, one_smul, affBoundary, Finsupp.linearCombination_single,
      map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toChain, Finsupp.linearCombination_single]
    simp [affMap_face, Finsupp.smul_single]

private noncomputable def affCone {k m : ℕ} (p : BarySimplex m) :
    AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.linearCombination ℚ fun v => Finsupp.single (Fin.cons p v) (1 : ℚ)

private theorem succ_succAbove_zero {n : ℕ} (j : Fin (n + 1)) :
    j.succ.succAbove (0 : Fin (n + 1)) = 0 := by
  apply Fin.ext
  simp [Fin.succAbove]

private theorem succ_succAbove_succ {n : ℕ} (j : Fin (n + 1)) (a : Fin n) :
    j.succ.succAbove a.succ = (j.succAbove a).succ := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp_all

private theorem affBoundary_cone {k m : ℕ} (p : BarySimplex m) (c : AffChain (k + 1) m) :
    affBoundary (k + 1) m (affCone p c) = c - affCone p (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single v q =>
    have hsq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hsq, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    have hL : affCone p (Finsupp.single v 1) = Finsupp.single (Fin.cons p v) 1 := by
      rw [affCone, Finsupp.linearCombination_single, one_smul]
    rw [hL, affBoundary, Finsupp.linearCombination_single, one_smul,
      affBoundary, Finsupp.linearCombination_single, one_smul, map_sum, Fin.sum_univ_succ]
    simp only [pow_zero, Fin.val_zero, Fin.val_succ, pow_succ']
    have h0 : (Fin.cons p v ∘ Fin.succAbove (0 : Fin (k + 3))) = v := by
      funext j; simp [Fin.succAbove_zero]
    have hs : ∀ j : Fin (k + 2),
        (Fin.cons p v ∘ Fin.succAbove j.succ) = Fin.cons p (v ∘ j.succAbove) := by
      intro j
      funext r
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨a, rfl⟩
      · dsimp; rw [succ_succAbove_zero]; rfl
      · dsimp; rw [succ_succAbove_succ]; rfl
    rw [h0]
    conv_lhs =>
      arg 2
      arg 2
      ext j
      rw [hs j]
    have hcone_sum :
        (∑ j : Fin (k + 2),
            (affCone p) (Finsupp.single (v ∘ j.succAbove) ((-1 : ℚ) ^ (j : ℕ)))) =
          ∑ j : Fin (k + 2),
            Finsupp.single (Fin.cons p (v ∘ j.succAbove)) ((-1 : ℚ) ^ (j : ℕ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [affCone, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hcone_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by simp [Finsupp.single_neg]

private theorem affBoundary_cone_zero {m : ℕ} (p : BarySimplex m)
    (v₀ v₁ : BarySimplex m) :
    affBoundary 1 m (affCone p (Finsupp.single ![v₀, v₁] 1)) =
      Finsupp.single ![v₀, v₁] 1 -
        (Finsupp.single ![p, v₁] 1 - Finsupp.single ![p, v₀] 1) := by
  rw [affCone, Finsupp.linearCombination_single, one_smul, affBoundary,
    Finsupp.linearCombination_single, one_smul, Fin.sum_univ_three]
  have hf0 : (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (0 : Fin 3)) = ![v₀, v₁] := by
    funext i; fin_cases i <;> rfl
  have hf1 : (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (1 : Fin 3)) = ![p, v₁] := by
    funext i; fin_cases i <;> rfl
  have hf2 : (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (2 : Fin 3)) = ![p, v₀] := by
    funext i; fin_cases i <;> rfl
  change Finsupp.single (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (0 : Fin 3)) ((-1 : ℚ) ^ (0 : ℕ)) +
      Finsupp.single (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (1 : Fin 3)) ((-1 : ℚ) ^ (1 : ℕ)) +
      Finsupp.single (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (2 : Fin 3)) ((-1 : ℚ) ^ (2 : ℕ)) =
    Finsupp.single ![v₀, v₁] 1 - (Finsupp.single ![p, v₁] 1 - Finsupp.single ![p, v₀] 1)
  rw [hf0, hf1, hf2]
  norm_num
  abel

private noncomputable def pushAff {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m) :
    AffChain k l →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ fun w => Finsupp.single (fun i => affMap v (w i)) (1 : ℚ)

private theorem pushAff_comp {k n l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (n + 1) → BarySimplex l)
    (c : AffChain k n) :
    pushAff v (pushAff w c) = pushAff (fun i => affMap v (w i)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single u c' =>
    have hu1 : pushAff w (Finsupp.single u c') =
        c' • Finsupp.single (fun j => affMap w (u j)) 1 := by
      rw [pushAff, Finsupp.linearCombination_single]
    have hu2 : pushAff (fun i => affMap v (w i)) (Finsupp.single u c') =
        c' • Finsupp.single (fun j => affMap (fun i => affMap v (w i)) (u j)) 1 := by
      rw [pushAff, Finsupp.linearCombination_single]
    rw [hu1, hu2, map_smul, pushAff, Finsupp.linearCombination_single, one_smul]
    congr 1
    apply congrArg (fun f => Finsupp.single f (1 : ℚ))
    funext j
    exact DFunLike.congr_fun (affMap_comp v w) (u j)

private theorem pushAff_baryVertex {l m : ℕ} (v : Fin (l + 1) → BarySimplex m) :
    pushAff v (Finsupp.single (baryVertex l) 1) = Finsupp.single v 1 := by
  rw [pushAff, Finsupp.linearCombination_single, one_smul]
  apply congrArg (fun f => Finsupp.single f (1 : ℚ))
  funext i
  exact affMap_baryVertex v i

private theorem pushAff_boundary {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m)
    (c : AffChain (k + 1) l) :
    pushAff v (affBoundary k l c) = affBoundary k m (pushAff v c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w q =>
    have h1 : affBoundary k l (Finsupp.single w q) =
        q • ∑ i : Fin (k + 2), Finsupp.single (w ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
      rw [affBoundary, Finsupp.linearCombination_single]
    have h2 : pushAff v (Finsupp.single w q) =
        q • Finsupp.single (fun j => affMap v (w j)) 1 := by
      rw [pushAff, Finsupp.linearCombination_single]
    rw [h1, h2, map_smul, map_sum, map_smul,
      affBoundary, Finsupp.linearCombination_single, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pushAff, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

private theorem toChain_pushAff {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m)
    (c : AffChain k l) :
    toChain (pushAff v c) = pushChain (affMap v) (toChain c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w q =>
    simp only [toChain, pushAff, pushChain, Finsupp.linearCombination_single, map_smul,
      affMap_comp]

private theorem affBoundary_affBoundary {k m : ℕ} (c : AffChain (k + 2) m) :
    affBoundary k m (affBoundary (k + 1) m c) = 0 := by

  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    have h1 : affBoundary (k + 1) m (Finsupp.single v q) =
        q • ∑ x : Fin (k + 3), Finsupp.single (v ∘ x.succAbove) ((-1 : ℚ) ^ x.val) := by
      rw [affBoundary, Finsupp.linearCombination_single]
    rw [h1, map_smul, map_sum]
    suffices (∑ i : Fin (k + 3), ∑ j : Fin (k + 2),
        Finsupp.single ((v ∘ i.succAbove) ∘ j.succAbove)
          ((-1 : ℚ) ^ i.val * (-1 : ℚ) ^ j.val)) = 0 by
      have hinner :
          (∑ x : Fin (k + 3),
              affBoundary k m (Finsupp.single (v ∘ x.succAbove) ((-1 : ℚ) ^ (x : ℕ)))) =
            ∑ i : Fin (k + 3), ∑ j : Fin (k + 2),
              Finsupp.single ((v ∘ i.succAbove) ∘ j.succAbove)
                ((-1 : ℚ) ^ i.val * (-1 : ℚ) ^ j.val) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [affBoundary, Finsupp.linearCombination_single, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Finsupp.smul_single]
      rw [hinner, this, smul_zero]
    let f : Fin (k + 3) × Fin (k + 2) → AffChain k m := fun p =>
      ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) •
        Finsupp.single ((v ∘ p.1.succAbove) ∘ p.2.succAbove) 1
    have hconv : (∑ i : Fin (k + 3), ∑ j : Fin (k + 2),
        Finsupp.single ((v ∘ i.succAbove) ∘ j.succAbove)
          ((-1 : ℚ) ^ i.val * (-1 : ℚ) ^ j.val)) = ∑ p, f p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [f, Finsupp.smul_single]
    rw [hconv]
    apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
    · rintro ⟨i, j⟩ _
      have hcomp : ((v ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove) =
          ((v ∘ i.succAbove) ∘ j.succAbove) := by
        funext a
        simp only [Function.comp_apply, Fin.succAbove_succAbove_succAbove_predAbove]
      simp only [f, hcomp, sign_pair_loc, neg_smul, add_neg_cancel]
    · rintro ⟨i, j⟩ _ _ he
      exact Fin.succAbove_ne i j (congrArg Prod.fst he)
    · rintro ⟨i, j⟩ _
      simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
    · intro p _; exact Finset.mem_univ _

private noncomputable def barycenter (k : ℕ) : BarySimplex k :=
  ⟨fun _ => (1 : ℝ) / (k + 1 : ℝ), by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]
    push_cast
    ring⟩

/-! ### Recursive Barycentric Subdivision `sdAff n` and Prism Homotopy `HAff n` -/

private noncomputable def sdAff : ∀ n : ℕ, AffChain n n
  | 0 => Finsupp.single (baryVertex 0) 1
  | n + 1 =>
      affCone (barycenter (n + 1))
        ((Finsupp.linearCombination ℚ fun v => pushAff v (sdAff n))
          (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1)))

private noncomputable def sdOp (n m : ℕ) : AffChain n m →ₗ[ℚ] AffChain n m :=
  Finsupp.linearCombination ℚ fun v => pushAff v (sdAff n)

private theorem sdAff_succ (n : ℕ) :
    sdAff (n + 1) =
      affCone (barycenter (n + 1))
        (sdOp n (n + 1) (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1))) :=
  rfl

private theorem sdOp_zero (m : ℕ) (c : AffChain 0 m) : sdOp 0 m c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    have hsq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hsq, map_smul, sdOp, Finsupp.linearCombination_single, one_smul]
    change q • pushAff v (Finsupp.single (baryVertex 0) 1) = _
    rw [pushAff_baryVertex]

private theorem pushAff_sdOp {n l m : ℕ} (v : Fin (l + 1) → BarySimplex m) (d : AffChain n l) :
    pushAff v (sdOp n l d) = sdOp n m (pushAff v d) := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w r =>
    have h1 : sdOp n l (Finsupp.single w r) = r • pushAff w (sdAff n) := by
      rw [sdOp, Finsupp.linearCombination_single]
    have h2 : pushAff v (Finsupp.single w r) =
        r • Finsupp.single (fun i => affMap v (w i)) 1 := by
      rw [pushAff, Finsupp.linearCombination_single]
    rw [h1, h2, map_smul, map_smul, sdOp, Finsupp.linearCombination_single,
      one_smul, pushAff_comp]

private theorem sdAff_one_eq :
    sdAff 1 =
      Finsupp.single ![barycenter 1, baryVertex 1 1] 1 -
        Finsupp.single ![barycenter 1, baryVertex 1 0] 1 := by
  rw [sdAff_succ 0, sdOp_zero]
  have hbd : affBoundary 0 1 (Finsupp.single (baryVertex 1) 1) =
      Finsupp.single ![baryVertex 1 1] 1 - Finsupp.single ![baryVertex 1 0] 1 := by
    rw [affBoundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two]
    have h0 : (baryVertex 1 ∘ Fin.succAbove (0 : Fin 2)) = ![baryVertex 1 1] := by
      funext i; fin_cases i; rfl
    have h1 : (baryVertex 1 ∘ Fin.succAbove (1 : Fin 2)) = ![baryVertex 1 0] := by
      funext i; fin_cases i; rfl
    rw [h0, h1]
    simp only [Fin.val_zero, Fin.val_one]
    norm_num
    abel
  rw [hbd, map_sub, affCone, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul]
  rfl

private theorem affBoundary_sdAff_and_sdOp :
    ∀ n : ℕ,
      affBoundary n (n + 1) (sdAff (n + 1)) =
        sdOp n (n + 1) (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1)) ∧
      (∀ (m : ℕ) (c : AffChain (n + 1) m),
        affBoundary n m (sdOp (n + 1) m c) = sdOp n m (affBoundary n m c)) := by
  have hlift : ∀ (n : ℕ),
      affBoundary n (n + 1) (sdAff (n + 1)) =
        sdOp n (n + 1) (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1)) →
      ∀ (m : ℕ) (c : AffChain (n + 1) m),
        affBoundary n m (sdOp (n + 1) m c) = sdOp n m (affBoundary n m c) := by
    intro n hbase m c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single v q =>
      have hsq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
        simp [Finsupp.smul_single]
      rw [hsq, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [sdOp, Finsupp.linearCombination_single, one_smul, ← pushAff_boundary,
        hbase, pushAff_sdOp, pushAff_boundary, pushAff_baryVertex]
  intro n
  induction n with
  | zero =>
    have hbase0 : affBoundary 0 1 (sdAff 1) =
        sdOp 0 1 (affBoundary 0 1 (Finsupp.single (baryVertex 1) 1)) := by
      rw [sdOp_zero, sdAff_one_eq, map_sub]
      have hedge : ∀ a b : BarySimplex 1,
          affBoundary 0 1 (Finsupp.single ![a, b] 1) =
            Finsupp.single ![b] 1 - Finsupp.single ![a] 1 := by
        intro a b
        rw [affBoundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two]
        have h0 : (![a, b] ∘ Fin.succAbove (0 : Fin 2)) = ![b] := by
          funext i; fin_cases i; rfl
        have h1 : (![a, b] ∘ Fin.succAbove (1 : Fin 2)) = ![a] := by
          funext i; fin_cases i; rfl
        rw [h0, h1]
        simp only [Fin.val_zero, Fin.val_one]
        norm_num
        abel
      have hid : baryVertex 1 = ![baryVertex 1 0, baryVertex 1 1] := by
        funext i; fin_cases i <;> rfl
      rw [hedge, hedge, hid, hedge]
      abel
    exact ⟨hbase0, hlift 0 hbase0⟩
  | succ k ih =>
    have hbase : affBoundary (k + 1) (k + 2) (sdAff (k + 2)) =
        sdOp (k + 1) (k + 2)
          (affBoundary (k + 1) (k + 2) (Finsupp.single (baryVertex (k + 2)) 1)) := by
      rw [sdAff_succ (k + 1), affBoundary_cone, ih.2, affBoundary_affBoundary,
        map_zero, map_zero, sub_zero]
    exact ⟨hbase, hlift (k + 1) hbase⟩

private noncomputable def HAff : ∀ n : ℕ, AffChain (n + 1) n
  | 0 => 0
  | n + 1 =>
      affCone (barycenter (n + 1))
        (Finsupp.single (baryVertex (n + 1)) 1 -
          (Finsupp.linearCombination ℚ fun v => pushAff v (HAff n))
            (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1)))

private noncomputable def HOp (n m : ℕ) : AffChain n m →ₗ[ℚ] AffChain (n + 1) m :=
  Finsupp.linearCombination ℚ fun v => pushAff v (HAff n)

private theorem HAff_succ (n : ℕ) :
    HAff (n + 1) =
      affCone (barycenter (n + 1))
        (Finsupp.single (baryVertex (n + 1)) 1 -
          HOp n (n + 1) (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1))) :=
  rfl

private theorem HOp_zero (m : ℕ) (c : AffChain 0 m) : HOp 0 m c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    rw [HOp, Finsupp.linearCombination_single]
    change q • pushAff v (0 : AffChain 1 0) = 0
    simp

private theorem pushAff_HOp {n l m : ℕ} (v : Fin (l + 1) → BarySimplex m) (d : AffChain n l) :
    pushAff v (HOp n l d) = HOp n m (pushAff v d) := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w r =>
    have h1 : HOp n l (Finsupp.single w r) = r • pushAff w (HAff n) := by
      rw [HOp, Finsupp.linearCombination_single]
    have h2 : pushAff v (Finsupp.single w r) =
        r • Finsupp.single (fun i => affMap v (w i)) 1 := by
      rw [pushAff, Finsupp.linearCombination_single]
    rw [h1, h2, map_smul, map_smul, HOp, Finsupp.linearCombination_single,
      one_smul, pushAff_comp]

private theorem affBoundary_HAff_and_HOp :
    ∀ n : ℕ,
      affBoundary (n + 1) (n + 1) (HAff (n + 1)) =
        Finsupp.single (baryVertex (n + 1)) 1 - sdAff (n + 1) -
          HOp n (n + 1) (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1)) ∧
      (∀ (m : ℕ) (c : AffChain (n + 1) m),
        affBoundary (n + 1) m (HOp (n + 1) m c) =
          c - sdOp (n + 1) m c - HOp n m (affBoundary n m c)) := by
  have hlift : ∀ (n : ℕ),
      affBoundary (n + 1) (n + 1) (HAff (n + 1)) =
        Finsupp.single (baryVertex (n + 1)) 1 - sdAff (n + 1) -
          HOp n (n + 1) (affBoundary n (n + 1) (Finsupp.single (baryVertex (n + 1)) 1)) →
      ∀ (m : ℕ) (c : AffChain (n + 1) m),
        affBoundary (n + 1) m (HOp (n + 1) m c) =
          c - sdOp (n + 1) m c - HOp n m (affBoundary n m c) := by
    intro n hbase m c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | single v q =>
      have hsq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
        simp [Finsupp.smul_single]
      rw [hsq, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub, ← smul_sub]
      congr 1
      rw [HOp, Finsupp.linearCombination_single, one_smul, ← pushAff_boundary,
        hbase, map_sub, map_sub, pushAff_baryVertex, pushAff_HOp, pushAff_boundary,
        pushAff_baryVertex]
      have hsd : pushAff v (sdAff (n + 1)) = sdOp (n + 1) m (Finsupp.single v 1) := by
        rw [sdOp, Finsupp.linearCombination_single, one_smul]
      rw [hsd]
  intro n
  induction n with
  | zero =>
    have hbase0 : affBoundary 1 1 (HAff 1) =
        Finsupp.single (baryVertex 1) 1 - sdAff 1 -
          HOp 0 1 (affBoundary 0 1 (Finsupp.single (baryVertex 1) 1)) := by
      rw [HAff_succ 0, HOp_zero, sub_zero, sub_zero, sdAff_one_eq]
      have hid : baryVertex 1 = ![baryVertex 1 0, baryVertex 1 1] := by
        funext i; fin_cases i <;> rfl
      conv_lhs => rw [hid]
      rw [affBoundary_cone_zero, ← hid]
    exact ⟨hbase0, hlift 0 hbase0⟩
  | succ k ih =>
    have hbase : affBoundary (k + 2) (k + 2) (HAff (k + 2)) =
        Finsupp.single (baryVertex (k + 2)) 1 - sdAff (k + 2) -
          HOp (k + 1) (k + 2)
            (affBoundary (k + 1) (k + 2) (Finsupp.single (baryVertex (k + 2)) 1)) := by
      rw [HAff_succ (k + 1), affBoundary_cone, map_sub, ih.2,
        affBoundary_affBoundary, map_zero, sub_zero, sub_sub_cancel, ← sdAff_succ (k + 1)]
      abel
    exact ⟨hbase, hlift (k + 1) hbase⟩

/-! ### Singular Chain Operators `sdChain n` and `HChain n` -/

noncomputable def sdChain (n : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain n E →ₗ[ℚ] Chain n E :=
  Finsupp.linearCombination ℚ fun s => pushChain s (toChain (sdAff n))

noncomputable def HChain (n : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain n E →ₗ[ℚ] Chain (n + 1) E :=
  Finsupp.linearCombination ℚ fun s => pushChain s (toChain (HAff n))

private theorem pushChain_comp_simp {k : ℕ} {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    (ψ : C(F, G)) (φ : C(E, F)) (c : Chain k E) :
    pushChain ψ (pushChain φ c) = pushChain (ψ.comp φ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q => simp [pushChain_single]

private theorem pushChain_toChain_op {k l m : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex m E) (c : AffChain l m) (std : AffChain k l) :
    pushChain s (toChain (Finsupp.linearCombination ℚ (fun v => pushAff v std) c)) =
      Finsupp.linearCombination ℚ (fun t : Simplex l E => pushChain t (toChain std))
        (pushChain s (toChain c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    have h1 : toChain (Finsupp.single v q) = q • Finsupp.single (affMap v) 1 := by
      rw [toChain, Finsupp.linearCombination_single]
    rw [Finsupp.linearCombination_single, map_smul, map_smul, toChain_pushAff,
      pushChain_comp_simp, h1, map_smul, pushChain_single, map_smul,
      Finsupp.linearCombination_single, one_smul]

theorem sdChain_boundary (n : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (n + 1) E) :
    boundary n (sdChain (n + 1) c) = sdChain n (boundary n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    have hsq : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hsq, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [sdChain, Finsupp.linearCombination_single, one_smul, ← pushChain_boundary,
      toChain_boundary, (affBoundary_sdAff_and_sdOp n).1, sdOp,
      pushChain_toChain_op, ← toChain_boundary, pushChain_boundary]
    have hto : pushChain s (toChain (Finsupp.single (baryVertex (n + 1)) 1)) =
        Finsupp.single s 1 := by
      simp only [toChain, Finsupp.linearCombination_single, one_smul, pushChain_single, affMap_id]
      rfl
    rw [hto, sdChain]

private theorem HChain_boundary (n : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (n + 1) E) :
    boundary (n + 1) (HChain (n + 1) c) =
      c - sdChain (n + 1) c - HChain n (boundary n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single s q =>
    have hsq : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hsq, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub, ← smul_sub]
    congr 1
    rw [HChain, Finsupp.linearCombination_single, one_smul, ← pushChain_boundary,
      toChain_boundary, (affBoundary_HAff_and_HOp n).1, map_sub, map_sub,
      map_sub, map_sub, HOp, pushChain_toChain_op, ← toChain_boundary, pushChain_boundary]
    have hto : pushChain s (toChain (Finsupp.single (baryVertex (n + 1)) 1)) =
        Finsupp.single s 1 := by
      simp only [toChain, Finsupp.linearCombination_single, one_smul, pushChain_single, affMap_id]
      rfl
    rw [hto]
    simp only [sdChain, HChain, Finsupp.linearCombination_single, one_smul]

private theorem sdChain_isCycle {n : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain (n + 1) E} (hc : IsCycle c) :
    IsCycle (sdChain (n + 1) c) := by
  change boundary n (sdChain (n + 1) c) = 0
  change boundary n c = 0 at hc
  rw [sdChain_boundary, hc, map_zero]

theorem sdChain_isCycle_iter (n m : ℕ) {E : Type*} [TopologicalSpace E]
    {c : Chain (n + 1) E} (hc : IsCycle c) :
    IsCycle ((sdChain (n + 1))^[m] c) := by
  induction m with
  | zero => exact hc
  | succ m ih => rw [Function.iterate_succ_apply']; exact sdChain_isCycle ih

theorem mem_support_pushChain_toChain {k m : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex m E) (c : AffChain k m) (t : Simplex k E)
    (ht : t ∈ (pushChain s (toChain c)).support) :
    ∃ v ∈ c.support, t = s.comp (affMap v) := by
  obtain ⟨u, hu, hut⟩ := mem_support_linearCombination _ (toChain c) t ht
  obtain ⟨v, hv, huv⟩ := mem_support_linearCombination _ c u hu
  have h1 : u = affMap v := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp huv (Finsupp.single_eq_of_ne hne)
  have h2 : t = s.comp u := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hut (Finsupp.single_eq_of_ne hne)
  exact ⟨v, hv, by rw [h2, h1]⟩

private theorem sdChain_chainIn (n : ℕ) {E : Type*} [TopologicalSpace E]
    {Y : Set E} {c : Chain n E} (hc : ChainIn Y c) :
    ChainIn Y (sdChain n c) := by
  intro t ht x
  obtain ⟨s, hs, hst⟩ := mem_support_linearCombination _ c t (Finsupp.mem_support_iff.mpr ht)
  obtain ⟨v, _, rfl⟩ := mem_support_pushChain_toChain s (sdAff n) t hst
  exact hc s (Finsupp.mem_support_iff.mp hs) (affMap v x)

theorem sdChain_chainIn_iter (n m : ℕ) {E : Type*} [TopologicalSpace E]
    {Y : Set E} {c : Chain n E} (hc : ChainIn Y c) :
    ChainIn Y ((sdChain n)^[m] c) := by
  induction m with
  | zero => exact hc
  | succ m ih => rw [Function.iterate_succ_apply']; exact sdChain_chainIn n ih

private theorem HChain_chainIn (n : ℕ) {E : Type*} [TopologicalSpace E]
    {Y : Set E} {c : Chain n E} (hc : ChainIn Y c) :
    ChainIn Y (HChain n c) := by
  intro t ht x
  obtain ⟨s, hs, hst⟩ := mem_support_linearCombination _ c t (Finsupp.mem_support_iff.mpr ht)
  obtain ⟨v, _, rfl⟩ := mem_support_pushChain_toChain s (HAff n) t hst
  exact hc s (Finsupp.mem_support_iff.mp hs) (affMap v x)

noncomputable def HChainIter (n M : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (n + 1) E) : Chain (n + 2) E :=
  ∑ r ∈ Finset.range M, HChain (n + 1) ((sdChain (n + 1))^[r] c)

theorem HChainIter_chainIn (n M : ℕ) {E : Type*} [TopologicalSpace E]
    {Y : Set E} {c : Chain (n + 1) E} (hc : ChainIn Y c) :
    ChainIn Y (HChainIter n M c) := by
  induction M with
  | zero =>
    unfold HChainIter
    simp only [Finset.range_zero, Finset.sum_empty]
    exact chainIn_zero_loc Y
  | succ M ih =>
    unfold HChainIter at ih ⊢
    rw [Finset.sum_range_succ]
    exact chainIn_add_loc ih
      (HChain_chainIn (n + 1) (sdChain_chainIn_iter (n + 1) M hc))

theorem HChainIter_boundary (n M : ℕ) {E : Type*} [TopologicalSpace E]
    {c : Chain (n + 1) E} (hc : IsCycle c) :
    boundary (n + 1) (HChainIter n M c) = c - (sdChain (n + 1))^[M] c := by
  induction M with
  | zero =>
    unfold HChainIter
    simp
  | succ M ih =>
    unfold HChainIter at ih ⊢
    rw [Finset.sum_range_succ, map_add, ih, HChain_boundary]
    have hcycM : boundary n ((sdChain (n + 1))^[M] c) = 0 := sdChain_isCycle_iter n M hc
    rw [hcycM, map_zero, sub_zero, Function.iterate_succ_apply']
    abel

/-! ## Section 2. Diameter Contraction in Arbitrary Dimension `n = k + 1` -/

theorem dist_affMap_le {k m : ℕ} (w : Fin (k + 1) → BarySimplex m) {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ a b : Fin (k + 1), dist (w a) (w b) ≤ D)
    (t₁ t₂ : BarySimplex k) :
    dist (affMap w t₁) (affMap w t₂) ≤ D := by
  change dist (affFun w t₁).val (affFun w t₂).val ≤ D
  rw [dist_pi_le_iff hD]
  intro r
  rw [Real.dist_eq]
  have hdiff : (affFun w t₁).val r - (affFun w t₂).val r =
      ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * ((w a).val r - (w b).val r) := by
    have h1 : (affFun w t₁).val r =
        ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * (w a).val r := by
      change (∑ a : Fin (k + 1), t₁.val a * (w a).val r) = _
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul]
      have : (∑ b : Fin (k + 1), t₁.val a * t₂.val b) = t₁.val a := by
        rw [← Finset.mul_sum, t₂.2.2, mul_one]
      rw [this]
    have h2 : (affFun w t₂).val r =
        ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * (w b).val r := by
      change (∑ b : Fin (k + 1), t₂.val b * (w b).val r) = _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul]
      have : (∑ a : Fin (k + 1), t₁.val a * t₂.val b) = t₂.val b := by
        rw [← Finset.sum_mul, t₁.2.2, one_mul]
      rw [this]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hdiff]
  calc
    |∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * ((w a).val r - (w b).val r)|
        ≤ ∑ a : Fin (k + 1), |∑ b : Fin (k + 1), t₁.val a * t₂.val b * ((w a).val r - (w b).val r)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), |t₁.val a * t₂.val b * ((w a).val r - (w b).val r)| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * D := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (t₁.2.1 a), abs_of_nonneg (t₂.2.1 b)]
          have hab : |(w a).val r - (w b).val r| ≤ D := by
            rw [← Real.dist_eq]
            exact (dist_le_pi_dist (w a).val (w b).val r).trans (hw a b)
          exact mul_le_mul_of_nonneg_left hab (mul_nonneg (t₁.2.1 a) (t₂.2.1 b))
    _ = D := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, t₂.2.2, mul_one, t₁.2.2, one_mul]

private theorem dist_nested_avg_le_gen {k : ℕ}
    {w : Fin (k + 2) → BarySimplex (k + 1)} {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ a b : Fin (k + 2), dist (w a) (w b) ≤ D)
    (S T : Finset (Fin (k + 2))) (hS : S.Nonempty) (hST : S ⊆ T)
    (p q : BarySimplex (k + 1))
    (hp : ∀ r, p.val r = (∑ i ∈ S, (w i).val r) / (S.card : ℝ))
    (hq : ∀ r, q.val r = (∑ j ∈ T, (w j).val r) / (T.card : ℝ)) :
    dist p q ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) * D := by
  change dist p.val q.val ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) * D
  rw [dist_pi_le_iff (by positivity)]
  intro r
  rw [Real.dist_eq, hp r, hq r]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hS.card_pos (Finset.card_le_card hST))
  have hTle : T.card ≤ k + 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ T
  have hSleT : S.card ≤ T.card := Finset.card_le_card hST
  have hSge1 : 1 ≤ S.card := hS.card_pos
  have hsplit : (∑ j ∈ T, (w j).val r) = (∑ j ∈ T \ S, (w j).val r) + (∑ i ∈ S, (w i).val r) := by
    rw [Finset.sum_sdiff hST]
  have hcard_sdiff : ((T \ S).card : ℝ) = (T.card : ℝ) - (S.card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hST, Nat.cast_sub hSleT]
  have hrewrite :
      (∑ i ∈ S, (w i).val r) / (S.card : ℝ) - (∑ j ∈ T, (w j).val r) / (T.card : ℝ) =
        (∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)) / ((S.card : ℝ) * (T.card : ℝ)) := by
    rw [hsplit]
    have hsum_expand :
        (∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)) =
          ((T \ S).card : ℝ) * (∑ i ∈ S, (w i).val r) -
          (S.card : ℝ) * (∑ j ∈ T \ S, (w j).val r) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hsum_expand, hcard_sdiff]
    field_simp [ne_of_gt hSpos, ne_of_gt hTpos]
    ring
  rw [hrewrite, abs_div, abs_of_pos (mul_pos hSpos hTpos)]
  have hnum : |∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)| ≤
      ((T \ S).card : ℝ) * (S.card : ℝ) * D := by
    calc
      |∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)|
          ≤ ∑ j ∈ T \ S, |∑ i ∈ S, ((w i).val r - (w j).val r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ T \ S, ∑ i ∈ S, |(w i).val r - (w j).val r| :=
            Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ T \ S, ∑ _i ∈ S, D := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
            rw [← Real.dist_eq]
            exact (dist_le_pi_dist (w i).val (w j).val r).trans (hw i j)
      _ = ((T \ S).card : ℝ) * (S.card : ℝ) * D := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hfrac : ((T \ S).card : ℝ) / (T.card : ℝ) ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [hcard_sdiff, div_le_div_iff₀ hTpos hk2]
    have hT_r : (T.card : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hTle
    have hS_r : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSge1
    nlinarith
  calc
    |∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)| / ((S.card : ℝ) * (T.card : ℝ))
        ≤ (((T \ S).card : ℝ) * (S.card : ℝ) * D) / ((S.card : ℝ) * (T.card : ℝ)) :=
          div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hSpos hTpos))
    _ = (((T \ S).card : ℝ) / (T.card : ℝ)) * D := by field_simp [ne_of_gt hSpos, ne_of_gt hTpos]
    _ ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) * D := mul_le_mul_of_nonneg_right hfrac hD

private theorem sdAff_support_nested :
    ∀ (n : ℕ), ∀ u ∈ (sdAff n).support,
      ∃ S : Fin (n + 1) → Finset (Fin (n + 1)),
        (∀ a, (S a).Nonempty) ∧
        (∀ a b : Fin (n + 1), a ≤ b → S b ⊆ S a) ∧
        ∀ (a : Fin (n + 1)) (r : Fin (n + 1)),
          (u a).val r = (∑ i ∈ S a, (baryVertex n i).val r) / ((S a).card : ℝ) := by
  have hsingle_eq : ∀ {α : Type} {x y : α} {q : ℚ},
      y ∈ (Finsupp.single x q).support → y = x := fun hy => by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hy (Finsupp.single_eq_of_ne hne)
  have hcone_supp : ∀ {k m : ℕ} (p : BarySimplex m) (c : AffChain k m)
      (u : Fin (k + 2) → BarySimplex m),
      u ∈ (affCone p c).support → ∃ w ∈ c.support, u = Fin.cons p w := by
    intro k m p c u hu
    obtain ⟨w, hw, hwu⟩ := mem_support_linearCombination _ c u hu
    exact ⟨w, hw, hsingle_eq hwu⟩
  have hpush_supp : ∀ {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m) (c : AffChain k l)
      (u : Fin (k + 1) → BarySimplex m),
      u ∈ (pushAff v c).support → ∃ w ∈ c.support, u = fun j => affMap v (w j) := by
    intro k l m v c u hu
    obtain ⟨w, hw, hwu⟩ := mem_support_linearCombination _ c u hu
    exact ⟨w, hw, hsingle_eq hwu⟩
  have hbd_supp : ∀ {k m : ℕ} (v : Fin (k + 2) → BarySimplex m)
      (u : Fin (k + 1) → BarySimplex m),
      u ∈ (affBoundary k m (Finsupp.single v 1)).support →
        ∃ i : Fin (k + 2), u = v ∘ i.succAbove := by
    intro k m v u hu
    rw [affBoundary, Finsupp.linearCombination_single, one_smul] at hu
    by_contra h
    push Not at h
    have h0 : (∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)) u = 0 := by
      rw [Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro i _
      exact Finsupp.single_eq_of_ne (h i)
    exact Finsupp.mem_support_iff.mp hu h0
  have hpush_avg : ∀ {k l m : ℕ} (f : Fin (l + 1) → Fin (m + 1)) (hf : Function.Injective f)
      (u : Fin (k + 1) → BarySimplex l) (S : Fin (k + 1) → Finset (Fin (l + 1)))
      (havg : ∀ a r, (u a).val r = (∑ i ∈ S a, (baryVertex l i).val r) / ((S a).card : ℝ))
      (a : Fin (k + 1)) (r : Fin (m + 1)),
      (affMap (baryVertex m ∘ f) (u a)).val r =
        (∑ i ∈ (S a).image f, (baryVertex m i).val r) / (((S a).image f).card : ℝ) := by
    intro k l m f hf u S havg a r
    rw [Finset.card_image_of_injective _ hf, Finset.sum_image (fun _ _ _ _ h => hf h)]
    change (∑ j : Fin (l + 1), (u a).val j * (baryVertex m (f j)).val r) = _
    simp_rw [havg, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    calc
      (∑ j : Fin (l + 1), (∑ i ∈ S a, (baryVertex l i).val j) * (baryVertex m (f j)).val r)
          = ∑ j : Fin (l + 1), ∑ i ∈ S a, (baryVertex l i).val j * (baryVertex m (f j)).val r := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      _ = ∑ i ∈ S a, ∑ j : Fin (l + 1), (baryVertex l i).val j * (baryVertex m (f j)).val r :=
            Finset.sum_comm
      _ = ∑ i ∈ S a, (baryVertex m (f i)).val r := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp [baryVertex]
            · intro j _ hji; simp [baryVertex, Pi.single_eq_of_ne hji]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
  intro n
  induction n with
  | zero =>
    intro u hu
    have hu_eq : u = baryVertex 0 := hsingle_eq hu
    subst hu_eq
    refine ⟨fun _ => Finset.univ, fun _ => ⟨0, Finset.mem_univ 0⟩,
      fun _ _ _ => Finset.subset_univ _, fun a r => ?_⟩
    fin_cases a; fin_cases r
    simp [baryVertex]
  | succ k ih =>
    intro u hu
    rw [sdAff_succ k] at hu
    obtain ⟨w₁, hw₁, rfl⟩ := hcone_supp _ _ u hu
    obtain ⟨v₁, hv₁, hw₁'⟩ := mem_support_linearCombination _ _ w₁ hw₁
    obtain ⟨i₁, rfl⟩ := hbd_supp (baryVertex (k + 1)) v₁ hv₁
    obtain ⟨u₁, hu₁, rfl⟩ := hpush_supp _ _ w₁ hw₁'
    obtain ⟨S₁, hne₁, hmono₁, havg₁⟩ := ih u₁ hu₁
    refine ⟨Fin.cons Finset.univ (fun a => (S₁ a).image i₁.succAbove), ?_, ?_, ?_⟩
    · intro a; refine Fin.cases ⟨0, Finset.mem_univ 0⟩ (fun j => (hne₁ j).image _) a
    · intro a b hab
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · simp only [Fin.cons_zero]; exact Finset.subset_univ _
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · exfalso; change a'.succ.val ≤ (0 : Fin (k + 2)).val at hab; simp at hab
        · simp only [Fin.cons_succ]
          exact Finset.image_subset_image (hmono₁ a' b' (Fin.succ_le_succ_iff.mp hab))
    · intro a r
      refine Fin.cases ?_ (fun j => ?_) a
      · simp only [Fin.cons_zero, barycenter, Finset.card_univ, Fintype.card_fin]
        congr 1
        · rw [Finset.sum_eq_single r]
          · simp [baryVertex]
          · intro j _ hj; simp [baryVertex, Pi.single_eq_of_ne (Ne.symm hj)]
          · intro hr; exact (hr (Finset.mem_univ r)).elim
        · push_cast; ring
      · simpa only [Fin.cons_succ] using
          hpush_avg i₁.succAbove Fin.succAbove_right_injective u₁ S₁ havg₁ j r

theorem sdChain_contracts {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s₀ : Simplex (k + 1) E) (m : ℕ) (τ : Simplex (k + 1) E)
    (hτ : τ ∈ ((sdChain (k + 1))^[m] (Finsupp.single s₀ 1)).support) :
    ∃ w : Fin (k + 2) → BarySimplex (k + 1),
      τ = s₀.comp (affMap w) ∧
      ∀ a b : Fin (k + 2), dist (w a) (w b) ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ m := by
  induction m generalizing τ with
  | zero =>
    have hτ' : τ = s₀ := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hτ (Finsupp.single_eq_of_ne hne)
    subst hτ'
    refine ⟨baryVertex (k + 1), ?_, fun a b => ?_⟩
    · rw [affMap_id]; rfl
    · rw [pow_zero]
      change dist (baryVertex (k + 1) a).val (baryVertex (k + 1) b).val ≤ 1
      rw [dist_pi_le_iff zero_le_one]
      intro r
      rw [Real.dist_eq]
      have ha := (baryVertex (k + 1) a).2.1 r
      have hb := (baryVertex (k + 1) b).2.1 r
      have ha1 : (baryVertex (k + 1) a).val r ≤ 1 := by
        calc (baryVertex (k + 1) a).val r ≤ ∑ j : Fin (k + 2), (baryVertex (k + 1) a).val j :=
              Finset.single_le_sum (fun j _ => (baryVertex (k + 1) a).2.1 j) (Finset.mem_univ r)
          _ = 1 := (baryVertex (k + 1) a).2.2
      have hb1 : (baryVertex (k + 1) b).val r ≤ 1 := by
        calc (baryVertex (k + 1) b).val r ≤ ∑ j : Fin (k + 2), (baryVertex (k + 1) b).val j :=
              Finset.single_le_sum (fun j _ => (baryVertex (k + 1) b).2.1 j) (Finset.mem_univ r)
          _ = 1 := (baryVertex (k + 1) b).2.2
      rw [abs_le]; constructor <;> linarith
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at hτ
    obtain ⟨σ, hσ, hστ⟩ := mem_support_linearCombination _ _ τ hτ
    obtain ⟨u, hu, rfl⟩ := mem_support_pushChain_toChain σ (sdAff (k + 1)) τ hστ
    obtain ⟨w, rfl, hw⟩ := ih σ hσ
    obtain ⟨S, hne, hmono, havg⟩ := sdAff_support_nested (k + 1) u hu
    let w' : Fin (k + 2) → BarySimplex (k + 1) := fun a => affMap w (u a)
    refine ⟨w', ?_, ?_⟩
    · change (s₀.comp (affMap w)).comp (affMap u) = s₀.comp (affMap w')
      rw [ContinuousMap.comp_assoc, affMap_comp]
    · have hw'_avg : ∀ a r, (w' a).val r = (∑ i ∈ S a, (w i).val r) / ((S a).card : ℝ) := by
        intro a r
        change (∑ j : Fin (k + 2), (u a).val j * (w j).val r) = _
        simp_rw [havg a, div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1
        calc
          (∑ j : Fin (k + 2), (∑ i ∈ S a, (baryVertex (k + 1) i).val j) * (w j).val r)
              = ∑ j : Fin (k + 2), ∑ i ∈ S a, (baryVertex (k + 1) i).val j * (w j).val r := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
          _ = ∑ i ∈ S a, ∑ j : Fin (k + 2), (baryVertex (k + 1) i).val j * (w j).val r :=
                Finset.sum_comm
          _ = ∑ i ∈ S a, (w i).val r := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_eq_single i]
                · simp [baryVertex]
                · intro j _ hji; simp [baryVertex, Pi.single_eq_of_ne hji]
                · intro hi; exact (hi (Finset.mem_univ i)).elim
      intro a b
      rw [pow_succ']
      rcases le_total a b with hab | hba
      · rw [dist_comm]
        exact dist_nested_avg_le_gen (by positivity) hw (S b) (S a) (hne b) (hmono a b hab)
          (w' b) (w' a) (hw'_avg b) (hw'_avg a)
      · exact dist_nested_avg_le_gen (by positivity) hw (S a) (S b) (hne a) (hmono b a hba)
          (w' a) (w' b) (hw'_avg a) (hw'_avg b)

end AffineBarycentric
theorem sdChain_iter_zero {n : ℕ} {E : Type*} [TopologicalSpace E] (m : ℕ) :
    (sdChain n)^[m] (0 : Chain n E) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem sdChain_iter_add {n : ℕ} {E : Type*} [TopologicalSpace E]
    (m : ℕ) (x y : Chain n E) :
    (sdChain n)^[m] (x + y) = (sdChain n)^[m] x + (sdChain n)^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

theorem sdChain_iter_smul {n : ℕ} {E : Type*} [TopologicalSpace E]
    (m : ℕ) (q : ℚ) (x : Chain n E) :
    (sdChain n)^[m] (q • x) = q • (sdChain n)^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

theorem sdChain_iter_sum {n : ℕ} {E : Type*} [TopologicalSpace E] {ι : Type*}
    (m : ℕ) (s : Finset ι) (f : ι → Chain n E) :
    (sdChain n)^[m] (∑ i ∈ s, f i) = ∑ i ∈ s, (sdChain n)^[m] (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, sdChain_iter_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sdChain_iter_add, ih]


theorem compactSpace_barySimplex_loc (n : ℕ) : CompactSpace (BarySimplex n) := by
  let S : Set (Fin (n + 1) → ℝ) := _root_.stdSimplex ℝ (Fin (n + 1))
  have hS_closed : IsClosed S := by
    have heq : S = (⋂ i : Fin (n + 1), {x : Fin (n + 1) → ℝ | 0 ≤ x i}) ∩
        {x : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), x i = 1} := by
      ext x; simp [S, _root_.stdSimplex]
    rw [heq]
    refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
    exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    exact ⟨hx.1 i, by
      calc x i ≤ ∑ j : Fin (n + 1), x j :=
            Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
        _ = 1 := hx.2⟩
  exact isCompact_iff_compactSpace.mp
    ((isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      hS_closed hS_sub)

theorem isSmoothSimplex_comp_affMap {k m n : ℕ} {s : Simplex m (HSpace n)}
    (hs : IsSmoothSimplex s) (v : Fin (k + 1) → BarySimplex m) :
    IsSmoothSimplex (s.comp (affMap v)) := by
  obtain ⟨G, hG_sm, hG_eq⟩ := hs
  let affTail : Param k → Param m := fun x i =>
    (1 - ∑ a : Fin k, x a) * (v 0).val i.succ + ∑ a : Fin k, x a * (v a.succ).val i.succ
  have haff_sm : ∀ r : ℕ, ContDiff ℝ r affTail := by
    intro r; rw [contDiff_pi]; intro i
    have hproj : ∀ a : Fin k, ContDiff ℝ r (fun x : Param k => x a) :=
      fun a => ((LinearMap.proj a : Param k →ₗ[ℝ] ℝ).toContinuousLinearMap).contDiff
    have hsum_x : ContDiff ℝ r (fun x : Param k => ∑ a : Fin k, x a) :=
      TubularCore.contDiff_finset_sum_vec r Finset.univ (fun a (x : Param k) => x a)
        (fun a _ => hproj a)
    exact ((contDiff_const.sub hsum_x).mul contDiff_const).add
      (TubularCore.contDiff_finset_sum_vec r Finset.univ
        (fun a (x : Param k) => x a * (v a.succ).val i.succ)
        (fun a _ => (hproj a).mul contDiff_const))
  refine ⟨fun x => G (affTail x), fun r => (hG_sm r).comp (haff_sm r), fun t => ?_⟩
  have htail : affTail (fun a => t.val a.succ) = fun i => (affMap v t).val i.succ := by
    funext i
    have ht0 : 1 - ∑ a : Fin k, t.val a.succ = t.val 0 := by
      have hsum := t.2.2; rw [Fin.sum_univ_succ] at hsum; linarith
    change (1 - ∑ a : Fin k, t.val a.succ) * (v 0).val i.succ +
        ∑ a : Fin k, t.val a.succ * (v a.succ).val i.succ =
      ∑ j : Fin (k + 1), t.val j * (v j).val i.succ
    rw [ht0, Fin.sum_univ_succ]
  change G (affTail (fun a => t.val a.succ)) = s (affMap v t)
  rw [htail, hG_eq]

theorem isSmoothChain_add_loc {n k : ℕ} {c₁ c₂ : Chain k (HSpace n)}
    (h₁ : IsSmoothChain c₁) (h₂ : IsSmoothChain c₂) : IsSmoothChain (c₁ + c₂) := by
  intro s hs
  by_cases h0 : c₁ s = 0
  · exact h₂ s (by simpa [h0] using hs)
  · exact h₁ s h0

theorem isSmoothChain_sum_loc {n k : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Chain k (HSpace n)) (hf : ∀ i ∈ S, IsSmoothChain (f i)) :
    IsSmoothChain (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => intro _ h; simp at h
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact isSmoothChain_add_loc (hf a (Finset.mem_insert_self a S))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem sdChain_isSmooth {n m : ℕ} {c : Chain m (HSpace n)} (hc : IsSmoothChain c) :
    IsSmoothChain (sdChain m c) := by
  intro t ht
  obtain ⟨s, hs, hst⟩ := mem_support_linearCombination _ c t (Finsupp.mem_support_iff.mpr ht)
  obtain ⟨v, _, rfl⟩ := mem_support_pushChain_toChain s (sdAff m) t hst
  exact isSmoothSimplex_comp_affMap (hc s (Finsupp.mem_support_iff.mp hs)) v

theorem sdChain_isSmooth_iter {n m : ℕ} (M : ℕ) {c : Chain m (HSpace n)}
    (hc : IsSmoothChain c) : IsSmoothChain ((sdChain m)^[M] c) := by
  induction M with
  | zero => exact hc
  | succ M ih => rw [Function.iterate_succ_apply']; exact sdChain_isSmooth ih

theorem HChain_isSmooth {n m : ℕ} {c : Chain m (HSpace n)} (hc : IsSmoothChain c) :
    IsSmoothChain (HChain m c) := by
  intro t ht
  obtain ⟨s, hs, hst⟩ := mem_support_linearCombination _ c t (Finsupp.mem_support_iff.mpr ht)
  obtain ⟨v, _, rfl⟩ := mem_support_pushChain_toChain s (HAff m) t hst
  exact isSmoothSimplex_comp_affMap (hc s (Finsupp.mem_support_iff.mp hs)) v

theorem HChainIter_isSmooth {n m : ℕ} (M : ℕ) {c : Chain (m + 1) (HSpace n)}
    (hc : IsSmoothChain c) : IsSmoothChain (HChainIter m M c) :=
  isSmoothChain_sum_loc _ _ fun r _ => HChain_isSmooth (sdChain_isSmooth_iter r hc)

theorem boundary_boundary_loc {n j : ℕ} (c : Chain (j + 2) (HSpace n)) :
    boundary j (boundary (j + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single σ q =>
    have hsq : Finsupp.single σ q = q • Finsupp.single σ (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hsq, map_smul, map_smul]
    suffices h0 : boundary j (boundary (j + 1) (Finsupp.single σ (1 : ℚ))) = 0 by
      rw [h0, smul_zero]
    simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum, Finset.smul_sum]
    let f : Fin (j + 3) × Fin (j + 2) → Chain j (HSpace n) := fun p =>
      ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) •
        Finsupp.single (simplexFace (simplexFace σ p.1) p.2) (1 : ℚ)
    have hconv :
        (∑ i : Fin (j + 3), ∑ k : Fin (j + 2),
          (-1 : ℚ) ^ i.val • Finsupp.single (simplexFace (simplexFace σ i) k) ((-1 : ℚ) ^ k.val)) =
          ∑ p, f p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      simp [f, Finsupp.smul_single]
    rw [hconv]
    apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
    · rintro ⟨i, k⟩ _
      have hface : simplexFace (simplexFace σ (i.succAbove k)) (k.predAbove i) =
          simplexFace (simplexFace σ i) k := by
        apply ContinuousMap.ext; intro u
        change σ (_root_.stdSimplex.map (i.succAbove k).succAbove
            (_root_.stdSimplex.map (k.predAbove i).succAbove u)) =
          σ (_root_.stdSimplex.map i.succAbove (_root_.stdSimplex.map k.succAbove u))
        congr 1; apply Subtype.ext; funext r
        change (FunOnFinite.linearMap ℝ ℝ (i.succAbove k).succAbove
            (FunOnFinite.linearMap ℝ ℝ (k.predAbove i).succAbove u.val)) r =
          (FunOnFinite.linearMap ℝ ℝ i.succAbove
            (FunOnFinite.linearMap ℝ ℝ k.succAbove u.val)) r
        simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
        symm
        calc
          (∑ x : Fin (j + 2), if i.succAbove x = r then
              ∑ y : Fin (j + 1), if k.succAbove y = x then u.val y else 0 else 0)
              = ∑ x : Fin (j + 2), ∑ y : Fin (j + 1),
                  if i.succAbove x = r ∧ k.succAbove y = x then u.val y else 0 := by
                refine Finset.sum_congr rfl fun x _ => by
                  by_cases hx : i.succAbove x = r <;> simp [hx]
          _ = ∑ y : Fin (j + 1), ∑ x : Fin (j + 2),
                if i.succAbove x = r ∧ k.succAbove y = x then u.val y else 0 :=
                Finset.sum_comm
          _ = ∑ y : Fin (j + 1), if i.succAbove (k.succAbove y) = r then u.val y else 0 := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.sum_eq_single (k.succAbove y)]
                · simp
                · intro x _ hx; simp [Ne.symm hx]
                · intro h; exact (h (Finset.mem_univ _)).elim
          _ = ∑ y : Fin (j + 1),
                if (i.succAbove k).succAbove ((k.predAbove i).succAbove y) = r then u.val y else 0 := by
                refine Finset.sum_congr rfl fun y _ => by
                  rw [Fin.succAbove_succAbove_succAbove_predAbove]
          _ = ∑ y : Fin (j + 1), ∑ x : Fin (j + 2),
                if (i.succAbove k).succAbove x = r ∧ (k.predAbove i).succAbove y = x then u.val y else 0 := by
                refine Finset.sum_congr rfl fun y _ => ?_
                symm
                rw [Finset.sum_eq_single ((k.predAbove i).succAbove y)]
                · simp
                · intro x _ hx; simp [Ne.symm hx]
                · intro h; exact (h (Finset.mem_univ _)).elim
          _ = ∑ x : Fin (j + 2), ∑ y : Fin (j + 1),
                if (i.succAbove k).succAbove x = r ∧ (k.predAbove i).succAbove y = x then u.val y else 0 :=
                Finset.sum_comm
          _ = ∑ x : Fin (j + 2), if (i.succAbove k).succAbove x = r then
                ∑ y : Fin (j + 1), if (k.predAbove i).succAbove y = x then u.val y else 0 else 0 := by
                refine Finset.sum_congr rfl fun x _ => by
                  by_cases hx : (i.succAbove k).succAbove x = r <;> simp [hx]
      simp only [f, hface, sign_pair_loc, neg_smul, add_neg_cancel]
    · rintro ⟨i, k⟩ _ _ he
      exact Fin.succAbove_ne i k (congrArg Prod.fst he)
    · rintro ⟨i, k⟩ _
      simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
    · intro p _; exact Finset.mem_univ _

theorem exists_uniform_subdiv_depth {m n : ℕ} {c : Chain m (HSpace n)} {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ m_iter ≥ M, ∀ τ ∈ ((sdChain m)^[m_iter] c).support,
      ∀ t₁ t₂ : BarySimplex m, dist (τ t₁) (τ t₂) ≤ δ := by
  have : CompactSpace (BarySimplex m) := compactSpace_barySimplex_loc m
  cases m with
  | zero =>
    refine ⟨0, fun _ _ τ _ t₁ t₂ => ?_⟩
    have heq : t₁ = t₂ := by
      apply Subtype.ext; funext i; fin_cases i
      have h1 : t₁.val 0 = 1 := by simpa using t₁.2.2
      have h2 : t₂.val 0 = 1 := by simpa using t₂.2.2
      exact h1.trans h2.symm
    rw [heq, dist_self]; exact hδ.le
  | succ k =>
    have hsingle : ∀ s₀ ∈ c.support, ∃ M : ℕ, ∀ m ≥ M,
        ∀ τ ∈ ((sdChain (k + 1))^[m] (Finsupp.single s₀ 1)).support,
          ∀ t₁ t₂ : BarySimplex (k + 1), dist (τ t₁) (τ t₂) ≤ δ := by
      intro s₀ _
      have huc : UniformContinuous s₀ := CompactSpace.uniformContinuous_of_continuous s₀.continuous
      obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp huc δ hδ
      have hlt1 : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have hnn : 0 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hη_pos hlt1
      refine ⟨M, fun m hm τ hτ t₁ t₂ => ?_⟩
      obtain ⟨w, rfl, hw⟩ := sdChain_contracts s₀ m τ hτ
      have hpow : (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ m ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ M :=
        pow_le_pow_of_le_one hnn hlt1.le hm
      have hd : dist (affMap w t₁) (affMap w t₂) < η :=
        lt_of_le_of_lt ((dist_affMap_le w (pow_nonneg hnn m) hw t₁ t₂).trans hpow) hM
      exact (hη hd).le
    let f : {s₀ // s₀ ∈ c.support} → ℕ := fun s₀ => Classical.choose (hsingle s₀.1 s₀.2)
    let M : ℕ := Finset.univ.sup f
    refine ⟨M, fun m_iter hm_iter τ hτ t₁ t₂ => ?_⟩
    have hex : ∃ s₀ : {s₀ // s₀ ∈ c.support},
        τ ∈ ((sdChain (k + 1))^[m_iter] (Finsupp.single s₀.1 1)).support := by
      by_contra hnone; push Not at hnone
      have hc_sum : c = ∑ s₀ : {s₀ // s₀ ∈ c.support}, (c s₀.1) • Finsupp.single s₀.1 (1 : ℚ) := by
        conv_lhs => rw [← atom_decomp_loc c]
        exact (Finset.sum_coe_sort c.support (fun s₀ => (c s₀) • Finsupp.single s₀ (1 : ℚ))).symm
      have h0 : ((sdChain (k + 1))^[m_iter] c) τ = 0 := by
        rw [hc_sum, sdChain_iter_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun s₀ _ => ?_
        rw [sdChain_iter_smul, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp (hnone s₀), smul_zero]
      exact (Finsupp.mem_support_iff.mp hτ) h0
    obtain ⟨s₀, hτ_s₀⟩ := hex
    exact Classical.choose_spec (hsingle s₀.1 s₀.2) m_iter
      ((Finset.le_sup (f := f) (Finset.mem_univ s₀)).trans hm_iter)
      τ hτ_s₀ t₁ t₂

end BarySubdiv


namespace SecantPrism

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators Classical

private def collapse {j : ℕ} (p : Fin (j + 1)) (r : Fin (j + 2)) : Fin (j + 1) :=
  if h : r.val ≤ p.val then ⟨r.val, Nat.lt_of_le_of_lt h p.isLt⟩
  else ⟨r.val - 1, by omega⟩

private theorem val_collapse {j : ℕ} (p : Fin (j + 1)) (r : Fin (j + 2)) :
    (collapse p r).val = if r.val ≤ p.val then r.val else r.val - 1 := by
  unfold collapse; split_ifs <;> rfl

private theorem val_succAbove {m : ℕ} (p : Fin (m + 2)) (x : Fin (m + 1)) :
    (p.succAbove x).val = if x.val < p.val then x.val else x.val + 1 := by
  unfold Fin.succAbove
  by_cases h : x.castSucc < p
  · rw [if_pos h, Fin.val_castSucc]; rw [if_pos (show x.val < p.val from h)]
  · rw [if_neg h, Fin.val_succ]; rw [if_neg (show ¬ x.val < p.val from h)]

private def upperVal {j : ℕ} (p : Fin (j + 1)) (w : BarySimplex (j + 1)) : ℝ :=
  ∑ r : Fin (j + 2), if p.val < r.val then w.val r else 0

private theorem upperVal_mem_Icc {j : ℕ} (p : Fin (j + 1)) (w : BarySimplex (j + 1)) :
    upperVal p w ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun r _ => by split_ifs; exact w.2.1 r; exact le_rfl, ?_⟩
  calc
    upperVal p w ≤ ∑ r : Fin (j + 2), w.val r :=
      Finset.sum_le_sum fun r _ => by split_ifs; exact le_rfl; exact w.2.1 r
    _ = 1 := w.2.2

private theorem continuous_upperVal {j : ℕ} (p : Fin (j + 1)) :
    Continuous (upperVal p) := by
  unfold upperVal
  refine TubularCore.continuous_finset_sum_vec Finset.univ
    (fun (r : Fin (j + 2)) (w : BarySimplex (j + 1)) => if p.val < r.val then w.val r else 0)
    fun r _ => ?_
  by_cases h : p.val < r.val
  · simp only [if_pos h]; exact (continuous_apply r).comp continuous_subtype_val
  · simp only [if_neg h]; exact continuous_const

private noncomputable def collapseMap {j : ℕ} (p : Fin (j + 1)) :
    C(BarySimplex (j + 1), BarySimplex j) :=
  ContinuousMap.mk (_root_.stdSimplex.map (collapse p)) (_root_.stdSimplex.continuous_map (collapse p))

private theorem stdSimplex_map_id {m : ℕ} (u : BarySimplex m) :
    _root_.stdSimplex.map (fun x : Fin (m + 1) => x) u = u := by
  apply Subtype.ext; funext r
  rw [TubularCore.stdSimplex_map_val, Finset.sum_eq_single r]
  · simp
  · intro x _ hxr; exact if_neg hxr
  · intro hr; exact (hr (Finset.mem_univ r)).elim

private theorem stdSimplex_map_comp {a b c : ℕ}
    (g : Fin (b + 1) → Fin (c + 1)) (f : Fin (a + 1) → Fin (b + 1)) (u : BarySimplex a) :
    _root_.stdSimplex.map g (_root_.stdSimplex.map f u) = _root_.stdSimplex.map (g ∘ f) u := by
  apply Subtype.ext; funext r
  rw [TubularCore.stdSimplex_map_val, TubularCore.stdSimplex_map_val]
  calc
    (∑ x : Fin (b + 1), if g x = r then (_root_.stdSimplex.map f u).val x else 0)
        = ∑ x : Fin (b + 1), if g x = r then ∑ y : Fin (a + 1), if f y = x then u.val y else 0 else 0 := by
          refine Finset.sum_congr rfl fun x _ => by rw [TubularCore.stdSimplex_map_val]
    _ = ∑ x : Fin (b + 1), ∑ y : Fin (a + 1), if g x = r ∧ f y = x then u.val y else 0 := by
          refine Finset.sum_congr rfl fun x _ => by by_cases hx : g x = r <;> simp [hx]
    _ = ∑ y : Fin (a + 1), ∑ x : Fin (b + 1), if g x = r ∧ f y = x then u.val y else 0 :=
          Finset.sum_comm
    _ = ∑ y : Fin (a + 1), if g (f y) = r then u.val y else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single (f y)]
          · simp
          · intro x _ hxy; simp [Ne.symm hxy]
          · intro hf; exact (hf (Finset.mem_univ _)).elim

private theorem upperVal_map {j m : ℕ} (p : Fin (j + 1)) (g : Fin (m + 1) → Fin (j + 2))
    (u : BarySimplex m) :
    upperVal p (_root_.stdSimplex.map g u) =
      ∑ x : Fin (m + 1), if p.val < (g x).val then u.val x else 0 := by
  unfold upperVal
  calc
    (∑ r : Fin (j + 2), if p.val < r.val then (_root_.stdSimplex.map g u).val r else 0)
        = ∑ r : Fin (j + 2), if p.val < r.val then
            ∑ x : Fin (m + 1), if g x = r then u.val x else 0 else 0 := by
          refine Finset.sum_congr rfl fun r _ => by rw [TubularCore.stdSimplex_map_val]
    _ = ∑ r : Fin (j + 2), ∑ x : Fin (m + 1), if p.val < r.val ∧ g x = r then u.val x else 0 := by
          refine Finset.sum_congr rfl fun r _ => by by_cases h : p.val < r.val <;> simp [h]
    _ = ∑ x : Fin (m + 1), ∑ r : Fin (j + 2), if p.val < r.val ∧ g x = r then u.val x else 0 :=
          Finset.sum_comm
    _ = ∑ x : Fin (m + 1), if p.val < (g x).val then u.val x else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (g x)]
          · simp
          · intro r _ hrg; simp [Ne.symm hrg]
          · intro hg; exact (hg (Finset.mem_univ _)).elim

private theorem collapse_succAbove_castSucc {j : ℕ} (p : Fin (j + 1)) :
    collapse p ∘ p.castSucc.succAbove = fun x : Fin (j + 1) => x := by
  funext x; apply Fin.ext; simp only [Function.comp_apply]
  rw [val_collapse, val_succAbove, Fin.val_castSucc]; split_ifs <;> omega

private theorem collapse_succAbove_succ {j : ℕ} (p : Fin (j + 1)) :
    collapse p ∘ p.succ.succAbove = fun x : Fin (j + 1) => x := by
  funext x; apply Fin.ext; simp only [Function.comp_apply]
  rw [val_collapse, val_succAbove, Fin.val_succ]; split_ifs <;> omega

noncomputable def secantBlend {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : E → E) (s : Simplex j E) (p : Fin (j + 1)) (w : BarySimplex (j + 1)) : E :=
  (1 - upperVal p w) • s (collapseMap p w) +
    upperVal p w • TubularCore.secantBary ν s (collapseMap p w)

noncomputable def secantPrismSimplex {j : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ)
    (ν : E → E) (s : Simplex j E) (p : Fin (j + 1)) : Simplex (j + 1) E :=
  ⟨fun w => ρ (secantBlend ν s p w), by
    refine (hρ 0).continuous.comp (Continuous.add ?_ ?_)
    · exact (continuous_const.sub (continuous_upperVal p)).smul (s.continuous.comp (collapseMap p).continuous)
    · refine (continuous_upperVal p).smul ?_
      exact TubularCore.continuous_finset_sum_vec Finset.univ
        (fun a (w : BarySimplex (j + 1)) =>
          (collapseMap p w).val a • ν (s (TubularCore.baryVertex j a)))
        fun a _ => ((continuous_apply a).comp
          (continuous_subtype_val.comp (collapseMap p).continuous)).smul continuous_const⟩

noncomputable def secantPrismChain (j : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (ν : E → E) :
    Chain j E →ₗ[ℚ] Chain (j + 1) E :=
  Finsupp.linearCombination ℚ fun s =>
    ∑ p : Fin (j + 1), Finsupp.single (secantPrismSimplex ρ hρ ν s p) ((-1 : ℚ) ^ p.val)

noncomputable def retractedSimplexMap {j : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (s : Simplex j E) : Simplex j E :=
  ⟨fun u => ρ (s u), (hρ 0).continuous.comp s.continuous⟩

noncomputable def retractedChain {j : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) : Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s => Finsupp.single (retractedSimplexMap ρ hρ s) (1 : ℚ)

private theorem secantPrism_face_top {j : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (ν : E → E) (s : Simplex j E) :
    simplexFace (secantPrismSimplex ρ hρ ν s (0 : Fin (j + 1))) (0 : Fin (j + 2)) =
      TubularCore.retractedSecantSimplex ρ hρ ν s := by
  ext u
  change ρ ((1 - upperVal 0 (_root_.stdSimplex.map (0 : Fin (j + 2)).succAbove u)) •
        s (_root_.stdSimplex.map (collapse 0) (_root_.stdSimplex.map (0 : Fin (j + 2)).succAbove u)) +
      upperVal 0 (_root_.stdSimplex.map (0 : Fin (j + 2)).succAbove u) •
        TubularCore.secantBary ν s
          (_root_.stdSimplex.map (collapse 0) (_root_.stdSimplex.map (0 : Fin (j + 2)).succAbove u))) =
    ρ (TubularCore.secantBary ν s u)
  have h0 : (0 : Fin (j + 2)) = (0 : Fin (j + 1)).castSucc := rfl
  have hmap : _root_.stdSimplex.map (collapse (0 : Fin (j + 1)))
      (_root_.stdSimplex.map (0 : Fin (j + 2)).succAbove u) = u := by
    rw [stdSimplex_map_comp, h0, collapse_succAbove_castSucc, stdSimplex_map_id]
  have ht1 : upperVal (0 : Fin (j + 1)) (_root_.stdSimplex.map (0 : Fin (j + 2)).succAbove u) = 1 := by
    rw [upperVal_map]
    have hall : ∀ x : Fin (j + 1), (0 : Fin (j + 1)).val < ((0 : Fin (j + 2)).succAbove x).val := by
      intro x; rw [val_succAbove, Fin.val_zero, Fin.val_zero]; split_ifs <;> omega
    simp only [hall, ↓reduceIte, u.2.2]
  rw [hmap, ht1, sub_self, zero_smul, zero_add, one_smul]

private theorem secantPrism_face_bot {j : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (ν : E → E) (s : Simplex j E) :
    simplexFace (secantPrismSimplex ρ hρ ν s (Fin.last j)) (Fin.last (j + 1)) =
      retractedSimplexMap ρ hρ s := by
  ext u
  change ρ ((1 - upperVal (Fin.last j) (_root_.stdSimplex.map (Fin.last (j + 1)).succAbove u)) •
        s (_root_.stdSimplex.map (collapse (Fin.last j))
            (_root_.stdSimplex.map (Fin.last (j + 1)).succAbove u)) +
      upperVal (Fin.last j) (_root_.stdSimplex.map (Fin.last (j + 1)).succAbove u) •
        TubularCore.secantBary ν s (_root_.stdSimplex.map (collapse (Fin.last j))
            (_root_.stdSimplex.map (Fin.last (j + 1)).succAbove u))) =
    ρ (s u)
  have hlast : (Fin.last (j + 1)) = (Fin.last j).succ := by apply Fin.ext; simp [Fin.last]
  have hmap : _root_.stdSimplex.map (collapse (Fin.last j))
      (_root_.stdSimplex.map (Fin.last (j + 1)).succAbove u) = u := by
    rw [stdSimplex_map_comp, hlast, collapse_succAbove_succ, stdSimplex_map_id]
  have ht0 : upperVal (Fin.last j) (_root_.stdSimplex.map (Fin.last (j + 1)).succAbove u) = 0 := by
    rw [upperVal_map]
    refine Finset.sum_eq_zero fun x _ => if_neg ?_
    rw [val_succAbove, Fin.val_last, Fin.val_last]; split_ifs <;> omega
  rw [hmap, ht0, sub_zero, one_smul, zero_smul, add_zero]

private theorem secantPrism_face_diag_cancel {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (ν : E → E)
    (s : Simplex (k + 1) E) (q : Fin (k + 1)) :
    simplexFace (secantPrismSimplex ρ hρ ν s q.castSucc) q.castSucc.succ =
      simplexFace (secantPrismSimplex ρ hρ ν s q.succ) q.succ.castSucc := by
  ext u
  change ρ ((1 - upperVal q.castSucc (_root_.stdSimplex.map q.castSucc.succ.succAbove u)) •
        s (_root_.stdSimplex.map (collapse q.castSucc)
            (_root_.stdSimplex.map q.castSucc.succ.succAbove u)) +
      upperVal q.castSucc (_root_.stdSimplex.map q.castSucc.succ.succAbove u) •
        TubularCore.secantBary ν s (_root_.stdSimplex.map (collapse q.castSucc)
            (_root_.stdSimplex.map q.castSucc.succ.succAbove u))) =
    ρ ((1 - upperVal q.succ (_root_.stdSimplex.map q.succ.castSucc.succAbove u)) •
        s (_root_.stdSimplex.map (collapse q.succ)
            (_root_.stdSimplex.map q.succ.castSucc.succAbove u)) +
      upperVal q.succ (_root_.stdSimplex.map q.succ.castSucc.succAbove u) •
        TubularCore.secantBary ν s (_root_.stdSimplex.map (collapse q.succ)
            (_root_.stdSimplex.map q.succ.castSucc.succAbove u)))
  have hmap1 : _root_.stdSimplex.map (collapse q.castSucc)
      (_root_.stdSimplex.map q.castSucc.succ.succAbove u) = u := by
    rw [stdSimplex_map_comp, collapse_succAbove_succ, stdSimplex_map_id]
  have hmap2 : _root_.stdSimplex.map (collapse q.succ)
      (_root_.stdSimplex.map q.succ.castSucc.succAbove u) = u := by
    rw [stdSimplex_map_comp, collapse_succAbove_castSucc, stdSimplex_map_id]
  have htime : upperVal q.castSucc (_root_.stdSimplex.map q.castSucc.succ.succAbove u) =
      upperVal q.succ (_root_.stdSimplex.map q.succ.castSucc.succAbove u) := by
    rw [upperVal_map, upperVal_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : q.castSucc.val < (q.castSucc.succ.succAbove x).val ↔
        q.succ.val < (q.succ.castSucc.succAbove x).val := by
      simp only [val_succAbove, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
    by_cases h : q.succ.val < (q.succ.castSucc.succAbove x).val
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  rw [hmap1, hmap2, htime]

private theorem secantPrism_face_offDiag_le {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (ν : E → E)
    (s : Simplex (k + 1) E) (q : Fin (k + 1)) (r : Fin (k + 2)) (hrq : r.val ≤ q.val) :
    simplexFace (secantPrismSimplex ρ hρ ν s q.succ) r.castSucc =
      secantPrismSimplex ρ hρ ν (simplexFace s r) q := by
  ext u
  change ρ ((1 - upperVal q.succ (_root_.stdSimplex.map r.castSucc.succAbove u)) •
        s (_root_.stdSimplex.map (collapse q.succ)
            (_root_.stdSimplex.map r.castSucc.succAbove u)) +
      upperVal q.succ (_root_.stdSimplex.map r.castSucc.succAbove u) •
        TubularCore.secantBary ν s (_root_.stdSimplex.map (collapse q.succ)
            (_root_.stdSimplex.map r.castSucc.succAbove u))) =
    ρ ((1 - upperVal q u) • s (_root_.stdSimplex.map r.succAbove (_root_.stdSimplex.map (collapse q) u)) +
      upperVal q u • TubularCore.secantBary ν (simplexFace s r) (_root_.stdSimplex.map (collapse q) u))
  have hcol : collapse q.succ ∘ r.castSucc.succAbove = r.succAbove ∘ collapse q := by
    funext x; apply Fin.ext; simp only [Function.comp_apply]
    rw [val_collapse, val_succAbove, val_succAbove, val_collapse, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  have hmap : _root_.stdSimplex.map (collapse q.succ) (_root_.stdSimplex.map r.castSucc.succAbove u) =
      _root_.stdSimplex.map r.succAbove (_root_.stdSimplex.map (collapse q) u) := by
    rw [stdSimplex_map_comp, stdSimplex_map_comp, hcol]
  have htime : upperVal q.succ (_root_.stdSimplex.map r.castSucc.succAbove u) = upperVal q u := by
    rw [upperVal_map, upperVal]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : q.succ.val < (r.castSucc.succAbove x).val ↔ q.val < x.val := by
      rw [val_succAbove, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
    by_cases h : q.val < x.val
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  rw [hmap, htime, TubularCore.secantBary_face]

private theorem secantPrism_face_offDiag_gt {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (ν : E → E)
    (s : Simplex (k + 1) E) (q : Fin (k + 1)) (r : Fin (k + 2)) (hqr : q.val < r.val) :
    simplexFace (secantPrismSimplex ρ hρ ν s q.castSucc) r.succ =
      secantPrismSimplex ρ hρ ν (simplexFace s r) q := by
  ext u
  change ρ ((1 - upperVal q.castSucc (_root_.stdSimplex.map r.succ.succAbove u)) •
        s (_root_.stdSimplex.map (collapse q.castSucc)
            (_root_.stdSimplex.map r.succ.succAbove u)) +
      upperVal q.castSucc (_root_.stdSimplex.map r.succ.succAbove u) •
        TubularCore.secantBary ν s (_root_.stdSimplex.map (collapse q.castSucc)
            (_root_.stdSimplex.map r.succ.succAbove u))) =
    ρ ((1 - upperVal q u) • s (_root_.stdSimplex.map r.succAbove (_root_.stdSimplex.map (collapse q) u)) +
      upperVal q u • TubularCore.secantBary ν (simplexFace s r) (_root_.stdSimplex.map (collapse q) u))
  have hcol : collapse q.castSucc ∘ r.succ.succAbove = r.succAbove ∘ collapse q := by
    funext x; apply Fin.ext; simp only [Function.comp_apply]
    rw [val_collapse, val_succAbove, val_succAbove, val_collapse, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  have hmap : _root_.stdSimplex.map (collapse q.castSucc) (_root_.stdSimplex.map r.succ.succAbove u) =
      _root_.stdSimplex.map r.succAbove (_root_.stdSimplex.map (collapse q) u) := by
    rw [stdSimplex_map_comp, stdSimplex_map_comp, hcol]
  have htime : upperVal q.castSucc (_root_.stdSimplex.map r.succ.succAbove u) = upperVal q u := by
    rw [upperVal_map, upperVal]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : q.castSucc.val < (r.succ.succAbove x).val ↔ q.val < x.val := by
      rw [val_succAbove, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
    by_cases h : q.val < x.val
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  rw [hmap, htime, TubularCore.secantBary_face]

private def prismIndexEquiv (k : ℕ) :
    ((Fin (k + 2) ⊕ Fin (k + 2)) ⊕ (Fin (k + 1) × Fin (k + 2))) ≃
      (Fin (k + 2) × Fin (k + 3)) where
  toFun
    | .inl (.inl p) => (p, p.castSucc)
    | .inl (.inr p) => (p, p.succ)
    | .inr (q, r) => if r.val ≤ q.val then (q.succ, r.castSucc) else (q.castSucc, r.succ)
  invFun pi :=
    if h1 : pi.2.val = pi.1.val then
      .inl (.inl pi.1)
    else if h2 : pi.2.val = pi.1.val + 1 then
      .inl (.inr pi.1)
    else if h3 : pi.2.val < pi.1.val then
      .inr (⟨pi.1.val - 1, by omega⟩, ⟨pi.2.val, by omega⟩)
    else
      .inr (⟨pi.1.val, by omega⟩, ⟨pi.2.val - 1, by omega⟩)
  left_inv x := by
    rcases x with (p | p) | ⟨q, r⟩
    · dsimp only [Fin.val_castSucc]; rw [dif_pos rfl]
    · have hne : p.val + 1 ≠ p.val := by omega
      dsimp only [Fin.val_succ]; rw [dif_neg hne, dif_pos rfl]
    · by_cases hrq : r.val ≤ q.val
      · have h1 : r.val ≠ q.val + 1 := by omega
        have h2 : r.val ≠ q.val + 1 + 1 := by omega
        have h3 : r.val < q.val + 1 := by omega
        dsimp only; rw [if_pos hrq]; dsimp only [Fin.val_castSucc, Fin.val_succ]
        rw [dif_neg h1, dif_neg h2, dif_pos h3]
        exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl))
      · have h1 : r.val + 1 ≠ q.val := by omega
        have h2 : r.val + 1 ≠ q.val + 1 := by omega
        have h3 : ¬ (r.val + 1 < q.val) := by omega
        dsimp only; rw [if_neg hrq]; dsimp only [Fin.val_castSucc, Fin.val_succ]
        rw [dif_neg h1, dif_neg h2, dif_neg h3]
        exact congrArg Sum.inr (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega)))
  right_inv pi := by
    rcases pi with ⟨p, i⟩
    by_cases h1 : i.val = p.val
    · dsimp only; rw [dif_pos h1]; exact Prod.ext rfl (Fin.ext h1.symm)
    · by_cases h2 : i.val = p.val + 1
      · dsimp only; rw [dif_neg h1, dif_pos h2]; exact Prod.ext rfl (Fin.ext h2.symm)
      · by_cases h3 : i.val < p.val
        · have hrq : i.val ≤ p.val - 1 := by omega
          dsimp only; rw [dif_neg h1, dif_neg h2, dif_pos h3]; dsimp only; rw [if_pos hrq]
          exact Prod.ext (Fin.ext (by dsimp only [Fin.val_succ]; omega)) (Fin.ext rfl)
        · have hnrq : ¬ (i.val - 1 ≤ p.val) := by omega
          dsimp only; rw [dif_neg h1, dif_neg h2, dif_neg h3]; dsimp only; rw [if_neg hnrq]
          exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only [Fin.val_succ]; omega))

theorem boundary_secantPrismChain_succ (k : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (ν : E → E) (c : Chain (k + 1) E) :
    boundary (k + 1) (secantPrismChain (k + 1) ρ hρ ν c) =
      TubularCore.retractedSecantChain ρ hρ ν c -
      retractedChain ρ hρ c -
      secantPrismChain k ρ hρ ν (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single s a =>
    have hsa : Finsupp.single s a = a • Finsupp.single s (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hsa]
    simp only [map_smul, ← smul_sub]
    congr 1
    rw [secantPrismChain, Finsupp.linearCombination_single, one_smul, map_sum,
      TubularCore.retractedSecantChain_single, retractedChain, Finsupp.linearCombination_single, one_smul]
    let F : Fin (k + 2) × Fin (k + 3) → Chain (k + 1) E := fun pi =>
      Finsupp.single (simplexFace (secantPrismSimplex ρ hρ ν s pi.1) pi.2)
        ((-1 : ℚ) ^ pi.1.val * (-1 : ℚ) ^ pi.2.val)
    have hLHS :
        (∑ p : Fin (k + 2),
            boundary (k + 1) (Finsupp.single (secantPrismSimplex ρ hρ ν s p) ((-1 : ℚ) ^ p.val))) =
          ∑ pi : Fin (k + 2) × Fin (k + 3), F pi := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp : Finsupp.single (secantPrismSimplex ρ hρ ν s p) ((-1 : ℚ) ^ p.val) =
          ((-1 : ℚ) ^ p.val) • Finsupp.single (secantPrismSimplex ρ hρ ν s p) 1 := by
        simp [Finsupp.smul_single]
      rw [hp, map_smul, boundary, Finsupp.linearCombination_single, one_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [F, Finsupp.smul_single, smul_eq_mul]
    rw [hLHS, ← Equiv.sum_comp (prismIndexEquiv k) F, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hDiag :
        (∑ p : Fin (k + 2), F (prismIndexEquiv k (.inl (.inl p)))) +
        (∑ p : Fin (k + 2), F (prismIndexEquiv k (.inl (.inr p)))) =
          Finsupp.single (TubularCore.retractedSecantSimplex ρ hρ ν s) 1 -
          Finsupp.single (retractedSimplexMap ρ hρ s) 1 := by
      rw [Fin.sum_univ_succ (fun p : Fin (k + 2) => F (prismIndexEquiv k (.inl (.inl p)))),
        Fin.sum_univ_castSucc (fun p : Fin (k + 2) => F (prismIndexEquiv k (.inl (.inr p))))]
      have hcancel :
          (∑ q : Fin (k + 1), F (prismIndexEquiv k (.inl (.inl q.succ)))) +
          (∑ q : Fin (k + 1), F (prismIndexEquiv k (.inl (.inr q.castSucc)))) = 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro q _
        dsimp only [prismIndexEquiv, F, Equiv.coe_fn_mk]
        rw [secantPrism_face_diag_cancel ρ hρ ν s q, ← Finsupp.single_add]
        have hsign : (-1 : ℚ) ^ q.succ.val * (-1 : ℚ) ^ q.succ.castSucc.val +
            (-1 : ℚ) ^ q.castSucc.val * (-1 : ℚ) ^ q.castSucc.succ.val = 0 := by
          simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
        rw [hsign, Finsupp.single_zero]
      have h0 : F (prismIndexEquiv k (.inl (.inl 0))) =
          Finsupp.single (TubularCore.retractedSecantSimplex ρ hρ ν s) 1 := by
        dsimp only [prismIndexEquiv, F, Equiv.coe_fn_mk]
        rw [Fin.castSucc_zero, secantPrism_face_top ρ hρ ν s]; simp
      have hlast : F (prismIndexEquiv k (.inl (.inr (Fin.last (k + 1))))) =
          - Finsupp.single (retractedSimplexMap ρ hρ s) 1 := by
        dsimp only [prismIndexEquiv, F, Equiv.coe_fn_mk]
        have hl : (Fin.last (k + 1)).succ = Fin.last (k + 2) := by apply Fin.ext; simp [Fin.last]
        rw [hl, secantPrism_face_bot ρ hρ ν s, ← Finsupp.single_neg]
        congr 1; simp only [Fin.val_last, ← pow_add]
        have hodd : (k + 1) + (k + 2) = 2 * (k + 1) + 1 := by omega
        rw [hodd, pow_succ, pow_mul]; norm_num
      rw [h0, hlast]
      calc
        (Finsupp.single (TubularCore.retractedSecantSimplex ρ hρ ν s) 1 +
            ∑ q : Fin (k + 1), F (prismIndexEquiv k (.inl (.inl q.succ)))) +
          ((∑ q : Fin (k + 1), F (prismIndexEquiv k (.inl (.inr q.castSucc)))) +
            -Finsupp.single (retractedSimplexMap ρ hρ s) 1)
          = Finsupp.single (TubularCore.retractedSecantSimplex ρ hρ ν s) 1 +
              ((∑ q : Fin (k + 1), F (prismIndexEquiv k (.inl (.inl q.succ)))) +
               (∑ q : Fin (k + 1), F (prismIndexEquiv k (.inl (.inr q.castSucc))))) -
              Finsupp.single (retractedSimplexMap ρ hρ s) 1 := by abel
        _ = Finsupp.single (TubularCore.retractedSecantSimplex ρ hρ ν s) 1 -
              Finsupp.single (retractedSimplexMap ρ hρ s) 1 := by rw [hcancel, add_zero]
    have hOff :
        (∑ qr : Fin (k + 1) × Fin (k + 2), F (prismIndexEquiv k (.inr qr))) =
          - secantPrismChain k ρ hρ ν (boundary k (Finsupp.single s 1)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm,
        boundary, Finsupp.linearCombination_single, one_smul, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr : Finsupp.single (simplexFace s r) ((-1 : ℚ) ^ r.val) =
          ((-1 : ℚ) ^ r.val) • Finsupp.single (simplexFace s r) 1 := by
        simp [Finsupp.smul_single]
      rw [hr, map_smul, secantPrismChain, Finsupp.linearCombination_single, one_smul,
        Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_neg]
      by_cases hrq : r.val ≤ q.val
      · dsimp only [prismIndexEquiv, F, Equiv.coe_fn_mk]
        simp only [if_pos hrq, secantPrism_face_offDiag_le ρ hρ ν s q r hrq]
        congr 1; simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
      · have hqr : q.val < r.val := Nat.lt_of_not_ge hrq
        dsimp only [prismIndexEquiv, F, Equiv.coe_fn_mk]
        simp only [if_neg hrq, secantPrism_face_offDiag_gt ρ hρ ν s q r hqr]
        congr 1; simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
    rw [hDiag, hOff]; abel

theorem retractedChain_eq_self {j : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ)
    (hρ_fix : ∀ x ∈ X, ρ x = x) {c : Chain j E} (hc : ChainIn X c) :
    retractedChain ρ hρ c = c := by
  have hrep : c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ) :=
    (BarySubdiv.atom_decomp_loc c).symm
  conv_lhs => rw [hrep]
  conv_rhs => rw [hrep]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_smul, retractedChain, Finsupp.linearCombination_single, one_smul]
  have hseq : retractedSimplexMap ρ hρ s = s := by
    ext u; exact hρ_fix _ (hc s (Finsupp.mem_support_iff.mp hs) u)
  rw [hseq]

theorem chainIn_neg_secantPrismChain {j : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (ν : E → E)
    {δ_tube δ ε : ℝ}
    (hρ_map : ∀ y : E, (∃ x ∈ X, dist y x < δ_tube) → ρ y ∈ X)
    (hsum_lt : δ + ε < δ_tube)
    {c : Chain j E} (hc : ChainIn X c)
    (hdiam : ∀ s ∈ c.support, ∀ t₁ t₂ : BarySimplex j, dist (s t₁) (s t₂) ≤ δ)
    (hsnap : ∀ s ∈ c.support, ∀ a : Fin (j + 1),
      dist (s (TubularCore.baryVertex j a)) (ν (s (TubularCore.baryVertex j a))) ≤ ε) :
    ChainIn X (- secantPrismChain j ρ hρ ν c) := by
  intro τ hτ w
  have hτ' : secantPrismChain j ρ hρ ν c τ ≠ 0 := fun h0 => hτ (by simp [h0])
  obtain ⟨s, hs, hst⟩ := BarySubdiv.mem_support_linearCombination
    (fun s => ∑ p : Fin (j + 1), Finsupp.single (secantPrismSimplex ρ hρ ν s p) ((-1 : ℚ) ^ p.val))
    c τ (Finsupp.mem_support_iff.mpr hτ')
  have hex_p : ∃ p : Fin (j + 1),
      (Finsupp.single (secantPrismSimplex ρ hρ ν s p) ((-1 : ℚ) ^ p.val)) τ ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hsum0 : (∑ p : Fin (j + 1),
        Finsupp.single (secantPrismSimplex ρ hρ ν s p) ((-1 : ℚ) ^ p.val)) τ = 0 := by
      rw [Finsupp.finsetSum_apply]; exact Finset.sum_eq_zero fun p _ => hnone p
    exact (Finsupp.mem_support_iff.mp hst) hsum0
  obtain ⟨p, hp⟩ := hex_p
  have hτ_eq : τ = secantPrismSimplex ρ hρ ν s p := by
    by_contra hne; exact hp (Finsupp.single_eq_of_ne hne)
  rw [hτ_eq]
  apply hρ_map
  refine ⟨s (collapseMap p w), hc s (Finsupp.mem_support_iff.mp hs) (collapseMap p w), ?_⟩
  have hu_mem := upperVal_mem_Icc p w
  have hdiff : secantBlend ν s p w - s (collapseMap p w) =
      upperVal p w • (TubularCore.secantBary ν s (collapseMap p w) - s (collapseMap p w)) := by
    unfold secantBlend; rw [sub_smul, one_smul, smul_sub]; abel
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hu_mem.1, ← dist_eq_norm, dist_comm]
  have hb := TubularCore.dist_secantBary_le ν s (hdiam s hs) (hsnap s hs) (collapseMap p w)
  have h1 : upperVal p w * dist (s (collapseMap p w)) (TubularCore.secantBary ν s (collapseMap p w)) ≤
      1 * (δ + ε) :=
    mul_le_mul hu_mem.2 hb dist_nonneg zero_le_one
  linarith

theorem chainIn_retractedSecantChain {j : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (ρ : E → E) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (ν : E → E)
    {δ_tube δ ε : ℝ}
    (hρ_map : ∀ y : E, (∃ x ∈ X, dist y x < δ_tube) → ρ y ∈ X)
    (hsum_lt : δ + ε < δ_tube)
    {c : Chain j E} (hc : ChainIn X c)
    (hdiam : ∀ s ∈ c.support, ∀ t₁ t₂ : BarySimplex j, dist (s t₁) (s t₂) ≤ δ)
    (hsnap : ∀ s ∈ c.support, ∀ a : Fin (j + 1),
      dist (s (TubularCore.baryVertex j a)) (ν (s (TubularCore.baryVertex j a))) ≤ ε) :
    ChainIn X (TubularCore.retractedSecantChain ρ hρ ν c) := by
  intro τ hτ t
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hτ)) with
    ⟨s, hs, rfl⟩
  apply hρ_map
  refine ⟨s t, hc s (Finsupp.mem_support_iff.mp hs) t, ?_⟩
  rw [dist_comm]
  exact lt_of_le_of_lt (TubularCore.dist_secantBary_le ν s (hdiam s hs) (hsnap s hs) t) hsum_lt

theorem secantPrismSimplex_isSmooth {j n : ℕ}
    (ρ : HSpace n → HSpace n) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ)
    (ν : HSpace n → HSpace n) {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s)
    (p : Fin (j + 1)) :
    IsSmoothSimplex (secantPrismSimplex ρ hρ ν s p) := by
  obtain ⟨G, hG_sm, hG_eq⟩ := hs
  let upperP : Param (j + 1) → ℝ := fun x =>
    ∑ a : Fin (j + 1), if p.val < a.succ.val then x a else 0
  let collapseP : Param (j + 1) → Param j := fun x i =>
    ∑ a : Fin (j + 1), if collapse p a.succ = i.succ then x a else 0
  have hproj : ∀ r : ℕ, ∀ a : Fin (j + 1), ContDiff ℝ r (fun x : Param (j + 1) => x a) :=
    fun r a => ((LinearMap.proj a : Param (j + 1) →ₗ[ℝ] ℝ).toContinuousLinearMap).contDiff
  have hupper_sm : ∀ r : ℕ, ContDiff ℝ r upperP := fun r =>
    TubularCore.contDiff_finset_sum_vec r Finset.univ
      (fun a (x : Param (j + 1)) => if p.val < a.succ.val then x a else 0)
      fun a _ => by
        by_cases h : p.val < a.succ.val
        · simpa only [if_pos h] using hproj r a
        · simpa only [if_neg h] using (contDiff_const : ContDiff ℝ r (fun _ : Param (j + 1) => (0 : ℝ)))
  have hcol_sm : ∀ r : ℕ, ContDiff ℝ r collapseP := fun r => by
    rw [contDiff_pi]; intro i
    exact TubularCore.contDiff_finset_sum_vec r Finset.univ
      (fun a (x : Param (j + 1)) => if collapse p a.succ = i.succ then x a else 0)
      fun a _ => by
        by_cases h : collapse p a.succ = i.succ
        · simpa only [if_pos h] using hproj r a
        · simpa only [if_neg h] using (contDiff_const : ContDiff ℝ r (fun _ : Param (j + 1) => (0 : ℝ)))
  refine ⟨fun x => ρ ((1 - upperP x) • G (collapseP x) +
      upperP x • TubularCore.secantParam ν s (collapseP x)),
    fun r => (hρ r).comp (((contDiff_const.sub (hupper_sm r)).smul ((hG_sm r).comp (hcol_sm r))).add
      ((hupper_sm r).smul ((TubularCore.secantParam_contDiff ν s r).comp (hcol_sm r)))),
    fun w => ?_⟩
  have hup_eq : upperP (fun a => w.val a.succ) = upperVal p w := by
    change (∑ a : Fin (j + 1), if p.val < a.succ.val then w.val a.succ else 0) =
      ∑ r : Fin (j + 2), if p.val < r.val then w.val r else 0
    conv_rhs => rw [Fin.sum_univ_succ]
    simp
  have hcol_eq : collapseP (fun a => w.val a.succ) = fun i => (collapseMap p w).val i.succ := by
    funext i
    change (∑ a : Fin (j + 1), if collapse p a.succ = i.succ then w.val a.succ else 0) =
      (_root_.stdSimplex.map (collapse p) w).val i.succ
    rw [TubularCore.stdSimplex_map_val]
    conv_rhs => rw [Fin.sum_univ_succ]
    have h0 : collapse p 0 ≠ i.succ := by
      intro h; have := congrArg Fin.val h; simp [val_collapse] at this
    rw [if_neg h0, zero_add]
  change ρ ((1 - upperP (fun a => w.val a.succ)) • G (collapseP (fun a => w.val a.succ)) +
      upperP (fun a => w.val a.succ) • TubularCore.secantParam ν s (collapseP (fun a => w.val a.succ))) =
    ρ ((1 - upperVal p w) • s (collapseMap p w) +
      upperVal p w • TubularCore.secantBary ν s (collapseMap p w))
  rw [hup_eq, hcol_eq, hG_eq, TubularCore.secantParam_eq_secantBary]

theorem isSmoothChain_neg_secantPrismChain {j n : ℕ}
    (ρ : HSpace n → HSpace n) (hρ : ∀ r : ℕ, ContDiff ℝ r ρ) (ν : HSpace n → HSpace n)
    {c : Chain j (HSpace n)} (hc : IsSmoothChain c) :
    IsSmoothChain (- secantPrismChain j ρ hρ ν c) := by
  intro τ hτ
  have hτ' : secantPrismChain j ρ hρ ν c τ ≠ 0 := fun h0 => hτ (by simp [h0])
  obtain ⟨s, hs, hst⟩ := BarySubdiv.mem_support_linearCombination
    (fun s => ∑ p : Fin (j + 1), Finsupp.single (secantPrismSimplex ρ hρ ν s p) ((-1 : ℚ) ^ p.val))
    c τ (Finsupp.mem_support_iff.mpr hτ')
  have hex_p : ∃ p : Fin (j + 1),
      (Finsupp.single (secantPrismSimplex ρ hρ ν s p) ((-1 : ℚ) ^ p.val)) τ ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hsum0 : (∑ p : Fin (j + 1),
        Finsupp.single (secantPrismSimplex ρ hρ ν s p) ((-1 : ℚ) ^ p.val)) τ = 0 := by
      rw [Finsupp.finsetSum_apply]; exact Finset.sum_eq_zero fun p _ => hnone p
    exact (Finsupp.mem_support_iff.mp hst) hsum0
  obtain ⟨p, hp⟩ := hex_p
  have hτ_eq : τ = secantPrismSimplex ρ hρ ν s p := by
    by_contra hne; exact hp (Finsupp.single_eq_of_ne hne)
  rw [hτ_eq]
  exact secantPrismSimplex_isSmooth ρ hρ ν (hc s (Finsupp.mem_support_iff.mp hs)) p

theorem exists_finite_net {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (F_net : Finset (HSpace n)) (ν : HSpace n → HSpace n),
      (∀ x ∈ X, ν x ∈ F_net) ∧ (∀ x ∈ X, dist x (ν x) ≤ ε) := by
  have hcomp : IsCompact X := TubularCore.isCompact_of_smoothProj hX
  obtain ⟨x₀, hx₀⟩ := hX.2.1.nonempty
  obtain ⟨F_set, hF_sub, hF_fin, hF_cov⟩ :=
    hcomp.elim_finite_subcover_image (fun c _ => Metric.isOpen_ball (x := c) (ε := ε))
      (fun x hx => Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hε⟩)
  let F_net : Finset (HSpace n) := hF_fin.toFinset
  let ν : HSpace n → HSpace n := fun x =>
    if hx : ∃ c ∈ F_net, dist x c < ε then Classical.choose hx else x₀
  refine ⟨F_net, ν, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp (hF_cov hx)
    have hex : ∃ c ∈ F_net, dist x c < ε :=
      ⟨c, hF_fin.mem_toFinset.mpr hcF, Metric.mem_ball.mp hxc⟩
    simp only [ν, dif_pos hex]; exact (Classical.choose_spec hex).1
  · obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp (hF_cov hx)
    have hex : ∃ c ∈ F_net, dist x c < ε :=
      ⟨c, hF_fin.mem_toFinset.mpr hcF, Metric.mem_ball.mp hxc⟩
    simp only [ν, dif_pos hex]; exact (Classical.choose_spec hex).2.le

theorem sdChain_boundary_iter (n M : ℕ) {E : Type*} [TopologicalSpace E] (c : Chain (n + 1) E) :
    boundary n ((BarySubdiv.sdChain (n + 1))^[M] c) = (BarySubdiv.sdChain n)^[M] (boundary n c) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      BarySubdiv.sdChain_boundary, ih]

theorem finite_simplex_gen {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (hk : 1 ≤ k) :
    ∃ S : Finset (Simplex (2 * k) (HSpace n)),
      ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
        ∃ z : Chain (2 * k) (HSpace n), (∀ s, z s ≠ 0 → s ∈ S) ∧
          ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - z := by
  obtain ⟨ρ, δ_tube, hδ_pos, hρ_sm, hρ_fix, hρ_map⟩ := TubularCore.exists_smooth_tubular_retraction hX
  obtain ⟨F_net, ν, hν_mem, hν_dist⟩ := exists_finite_net hX (show 0 < δ_tube / 3 by positivity)
  refine ⟨TubularCore.netSimplexFinset (2 * k) ρ hρ_sm F_net, fun c hcX _ hcCyc => ?_⟩
  obtain ⟨M, hM⟩ := BarySubdiv.exists_uniform_subdiv_depth (c := c) (δ := δ_tube / 3) (by positivity)
  have hM' := hM M le_rfl
  let cM : Chain (2 * k) (HSpace n) := (BarySubdiv.sdChain (2 * k))^[M] c
  have hcM_in : ChainIn X cM := BarySubdiv.sdChain_chainIn_iter (2 * k) M hcX
  let z : Chain (2 * k) (HSpace n) := TubularCore.retractedSecantChain ρ hρ_sm ν cM
  have hzS : ∀ s, z s ≠ 0 → s ∈ TubularCore.netSimplexFinset (2 * k) ρ hρ_sm F_net :=
    fun s hs => TubularCore.retractedSecantChain_support_subset_net ρ hρ_sm ν F_net hν_mem hcM_in
      (Finsupp.mem_support_iff.mpr hs)
  have hsum_lt : δ_tube / 3 + δ_tube / 3 < δ_tube := by linarith
  have hcast : ∀ (m : ℕ) (hm : ∃ q, m = q + 2) (c' : Chain m (HSpace n)),
      ChainIn X c' → IsCycle c' →
      (∀ s ∈ ((BarySubdiv.sdChain m)^[M] c').support,
        ∀ t₁ t₂ : BarySimplex m, dist (s t₁) (s t₂) ≤ δ_tube / 3) →
      ∃ b : Chain (m + 1) (HSpace n), ChainIn X b ∧
        boundary m b = c' - TubularCore.retractedSecantChain ρ hρ_sm ν ((BarySubdiv.sdChain m)^[M] c') := by
    rintro m ⟨q, rfl⟩ c' hc'X hc'Cyc hdiam'
    let cM' := (BarySubdiv.sdChain (q + 2))^[M] c'
    have hcM'X : ChainIn X cM' := BarySubdiv.sdChain_chainIn_iter (q + 2) M hc'X
    have hcM'_cyc : IsCycle cM' := BarySubdiv.sdChain_isCycle_iter (q + 1) M hc'Cyc
    have hsnap' : ∀ s ∈ cM'.support, ∀ a : Fin (q + 3),
        dist (s (TubularCore.baryVertex (q + 2) a)) (ν (s (TubularCore.baryVertex (q + 2) a))) ≤ δ_tube / 3 :=
      fun s hs a => hν_dist _ (hcM'X s (Finsupp.mem_support_iff.mp hs) _)
    refine ⟨BarySubdiv.HChainIter (q + 1) M c' + (- secantPrismChain (q + 2) ρ hρ_sm ν cM'),
      BarySubdiv.chainIn_add_loc
        (BarySubdiv.HChainIter_chainIn (q + 1) M hc'X)
        (chainIn_neg_secantPrismChain ρ hρ_sm ν hρ_map hsum_lt hcM'X hdiam' hsnap'), ?_⟩
    rw [map_add, BarySubdiv.HChainIter_boundary (q + 1) M hc'Cyc,
      map_neg, boundary_secantPrismChain_succ (q + 1) ρ hρ_sm ν cM',
      retractedChain_eq_self ρ hρ_sm hρ_fix hcM'X,
      show boundary (q + 1) cM' = 0 from hcM'_cyc, map_zero, sub_zero]
    abel
  obtain ⟨b, hbX, hbd⟩ := hcast (2 * k) ⟨2 * k - 2, by omega⟩ c hcX hcCyc hM'
  exact ⟨z, hzS, b, hbX, hbd⟩

theorem relative_chain_smoothing {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (hk : 1 ≤ k) (b : Chain (2 * k + 1) (HSpace n)) (hbX : ChainIn X b)
    (hcSm : IsSmoothChain (boundary (2 * k) b)) :
    ∃ b' : Chain (2 * k + 1) (HSpace n),
      ChainIn X b' ∧ IsSmoothChain b' ∧ boundary (2 * k) b' = boundary (2 * k) b := by
  obtain ⟨ρ, δ_tube, hδ_pos, hρ_sm, hρ_fix, hρ_map⟩ := TubularCore.exists_smooth_tubular_retraction hX
  have hsum_lt : δ_tube / 2 + 0 < δ_tube := by linarith
  have hcast : ∀ (m : ℕ) (hm : ∃ q, m = q + 2)
      (b0 : Chain (m + 1) (HSpace n)), ChainIn X b0 → IsSmoothChain (boundary m b0) →
      ∃ b' : Chain (m + 1) (HSpace n),
        ChainIn X b' ∧ IsSmoothChain b' ∧ boundary m b' = boundary m b0 := by
    rintro m ⟨q, rfl⟩ b0 hb0X hc0Sm
    let c0 : Chain (q + 2) (HSpace n) := boundary (q + 2) b0
    have hc0X : ChainIn X c0 := by
      intro τ hτ t
      obtain ⟨s, hs, hst⟩ := BarySubdiv.mem_support_linearCombination
        (fun (s : Simplex (q + 3) (HSpace n)) =>
          ∑ i : Fin (q + 4), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))
        b0 τ (Finsupp.mem_support_iff.mpr hτ)
      have hex_i : ∃ i : Fin (q + 4), (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) τ ≠ 0 := by
        by_contra hnone; push Not at hnone
        have hsum0 : (∑ i : Fin (q + 4), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) τ = 0 := by
          rw [Finsupp.finsetSum_apply]; exact Finset.sum_eq_zero fun i _ => hnone i
        exact (Finsupp.mem_support_iff.mp hst) hsum0
      obtain ⟨i, hi⟩ := hex_i
      have hτ_eq : τ = simplexFace s i := by
        by_contra hne; exact hi (Finsupp.single_eq_of_ne hne)
      rw [hτ_eq]; exact hb0X s (Finsupp.mem_support_iff.mp hs) _
    have hc0Cyc : IsCycle c0 := BarySubdiv.boundary_boundary_loc b0
    obtain ⟨Mb, hMb⟩ := BarySubdiv.exists_uniform_subdiv_depth (c := b0) (δ := δ_tube / 2) (by positivity)
    obtain ⟨Mc, hMc⟩ := BarySubdiv.exists_uniform_subdiv_depth (c := c0) (δ := δ_tube / 2) (by positivity)
    let M : ℕ := max Mb Mc
    let bM := (BarySubdiv.sdChain (q + 3))^[M] b0
    let cM := (BarySubdiv.sdChain (q + 2))^[M] c0
    have hbM_in : ChainIn X bM := BarySubdiv.sdChain_chainIn_iter (q + 3) M hb0X
    have hcM_in : ChainIn X cM := BarySubdiv.sdChain_chainIn_iter (q + 2) M hc0X
    have hcM_sm : IsSmoothChain cM := BarySubdiv.sdChain_isSmooth_iter M hc0Sm
    have hcM_cyc : IsCycle cM := BarySubdiv.sdChain_isCycle_iter (q + 1) M hc0Cyc
    have hbd_bM : boundary (q + 2) bM = cM := sdChain_boundary_iter (q + 2) M b0
    let p1 := BarySubdiv.HChainIter (q + 1) M c0
    let p2 := - secantPrismChain (q + 2) ρ hρ_sm id cM
    let p3 := TubularCore.retractedSecantChain ρ hρ_sm id bM
    refine ⟨p1 + p2 + p3, ?_, ?_, ?_⟩
    · exact BarySubdiv.chainIn_add_loc
        (BarySubdiv.chainIn_add_loc
          (BarySubdiv.HChainIter_chainIn (q + 1) M hc0X)
          (chainIn_neg_secantPrismChain ρ hρ_sm id hρ_map hsum_lt hcM_in
            (hMc M (le_max_right _ _)) (fun _ _ _ => by simp)))
        (chainIn_retractedSecantChain ρ hρ_sm id hρ_map hsum_lt hbM_in
          (hMb M (le_max_left _ _)) (fun _ _ _ => by simp))
    · exact BarySubdiv.isSmoothChain_add_loc
        (BarySubdiv.isSmoothChain_add_loc
          (BarySubdiv.HChainIter_isSmooth M hc0Sm)
          (isSmoothChain_neg_secantPrismChain ρ hρ_sm id hcM_sm))
        (TubularCore.retractedSecantChain_isSmooth ρ hρ_sm id bM)
    · rw [map_add, map_add,
        show p1 = BarySubdiv.HChainIter (q + 1) M c0 from rfl,
        BarySubdiv.HChainIter_boundary (q + 1) M hc0Cyc,
        show p2 = - secantPrismChain (q + 2) ρ hρ_sm id cM from rfl,
        map_neg, boundary_secantPrismChain_succ (q + 1) ρ hρ_sm id cM,
        retractedChain_eq_self ρ hρ_sm hρ_fix hcM_in,
        show boundary (q + 1) cM = 0 from hcM_cyc, map_zero, sub_zero,
        show p3 = TubularCore.retractedSecantChain ρ hρ_sm id bM from rfl,
        ← TubularCore.retractedSecantChain_boundary ρ hρ_sm id bM, hbd_bM]
      abel
  exact hcast (2 * k) ⟨2 * k - 2, by omega⟩ b hbX hcSm

end SecantPrism

namespace SmoothStokes


open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter
open scoped Classical BigOperators Topology

noncomputable section

private abbrev stdBasis (N : ℕ) (a : Fin N) : Param N :=
  Pi.single (M := fun _ : Fin N => ℝ) a (1 : ℝ)

private def insertCoord {m : ℕ} (j : Fin (m + 1)) (t : ℝ) (v : Param m) : Param (m + 1) :=
  @Fin.insertNth m (fun _ => ℝ) j t v

@[simp]
private theorem insertCoord_same {m : ℕ} (j : Fin (m + 1)) (t : ℝ) (v : Param m) :
    insertCoord j t v j = t :=
  @Fin.insertNth_apply_same m (fun _ => ℝ) j t v

@[simp]
private theorem insertCoord_succAbove {m : ℕ} (j : Fin (m + 1)) (t : ℝ) (v : Param m) (b : Fin m) :
    insertCoord j t v (j.succAbove b) = v b :=
  @Fin.insertNth_apply_succAbove m (fun _ => ℝ) j t v b

private theorem insertCoord_zero {m : ℕ} (t : ℝ) (v : Param m) :
    insertCoord (0 : Fin (m + 1)) t v = Fin.cons t v :=
  Fin.insertNth_zero' t v

private def face0Param {m : ℕ} (v : Param m) : Param (m + 1) :=
  Fin.cons (1 - ∑ b : Fin m, v b) v

private def face0Linear (m : ℕ) : Param m →L[ℝ] Param (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Fin.cons (- ∑ b : Fin m, v b) v
      map_add' := fun x y => by
        funext i
        refine Fin.cases ?_ (fun _ => rfl) i
        simp only [Fin.cons_zero, Pi.add_apply, Finset.sum_add_distrib, neg_add_rev]
        ring
      map_smul' := fun c x => by
        funext i
        refine Fin.cases ?_ (fun _ => rfl) i
        simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
        ring }

private def faceSuccLinear {m : ℕ} (j : Fin (m + 1)) : Param m →L[ℝ] Param (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => insertCoord j 0 v
      map_add' := fun x y => by
        funext a
        refine Fin.succAboveCases j ?_ (fun b => ?_) a
        · simp
        · simp
      map_smul' := fun c x => by
        funext a
        refine Fin.succAboveCases j ?_ (fun b => ?_) a
        · simp
        · simp }

private theorem hasFDerivAt_face0Param {m : ℕ} (v : Param m) :
    HasFDerivAt (face0Param (m := m)) (face0Linear m) v := by
  have heq : (face0Param (m := m)) = fun w => stdBasis (m + 1) 0 + face0Linear m w := by
    funext w i
    refine Fin.cases ?_ (fun _ => ?_) i
    · simp [face0Param, face0Linear, stdBasis, sub_eq_add_neg]
    · simp [face0Param, face0Linear, stdBasis]
  rw [heq]
  exact ((face0Linear m).hasFDerivAt (x := v)).const_add (stdBasis (m + 1) 0)

private theorem contDiff_face0Param {m : ℕ} (r : ℕ) :
    ContDiff ℝ r (face0Param (m := m)) := by
  have heq : (face0Param (m := m)) = fun w => stdBasis (m + 1) 0 + face0Linear m w := by
    funext w i
    refine Fin.cases ?_ (fun _ => ?_) i
    · simp [face0Param, face0Linear, stdBasis, sub_eq_add_neg]
    · simp [face0Param, face0Linear, stdBasis]
  rw [heq]
  exact contDiff_const.add (face0Linear m).contDiff

private theorem face0Linear_stdBasis {m : ℕ} (b : Fin m) :
    face0Linear m (stdBasis m b) = stdBasis (m + 1) b.succ - stdBasis (m + 1) 0 := by
  funext i
  refine Fin.cases ?_ (fun c => ?_) i
  · simp [face0Linear, stdBasis]
  · simp only [face0Linear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Fin.cons_succ, Pi.sub_apply, stdBasis]
    rw [Pi.single_eq_of_ne (M := fun _ : Fin (m + 1) => ℝ) (Fin.succ_ne_zero c), sub_zero]
    by_cases hcb : c = b
    · subst hcb; simp
    · rw [Pi.single_eq_of_ne (M := fun _ : Fin m => ℝ) hcb,
        Pi.single_eq_of_ne (M := fun _ : Fin (m + 1) => ℝ)
          (fun h => hcb (Fin.succ_inj.mp h))]

private theorem faceSuccLinear_stdBasis {m : ℕ} (j : Fin (m + 1)) (b : Fin m) :
    faceSuccLinear j (stdBasis m b) = (j.removeNth (stdBasis (m + 1))) b := by
  change insertCoord j 0 (stdBasis m b) = stdBasis (m + 1) (j.succAbove b)
  funext a
  refine Fin.succAboveCases j ?_ (fun c => ?_) a
  · rw [insertCoord_same, stdBasis,
      Pi.single_eq_of_ne (M := fun _ : Fin (m + 1) => ℝ) (Fin.succAbove_ne j b).symm]
  · rw [insertCoord_succAbove]
    by_cases hcb : c = b
    · subst hcb; simp [stdBasis]
    · rw [stdBasis, stdBasis,
        Pi.single_eq_of_ne (M := fun _ : Fin m => ℝ) hcb,
        Pi.single_eq_of_ne (M := fun _ : Fin (m + 1) => ℝ)
          (fun h => hcb (Fin.succAbove_right_injective h))]

private theorem normSum_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re =
      ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

private theorem differentiableAt_real_projPt {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)}
    (hU : IsOpen U) (hg_hol : DifferentiableOn ℂ g U) (hg_ne : ∀ u ∈ U, g u ≠ 0)
    {u : HChartSpace d} (hu : u ∈ U) :
    DifferentiableAt ℝ (fun t => projPt (g t)) u := by
  have hgu : DifferentiableAt ℝ g u :=
    (hg_hol.differentiableAt (hU.mem_nhds hu)).restrictScalars ℝ
  have hcoord : ∀ r : Fin (n + 1), DifferentiableAt ℝ (fun x => g x r) u :=
    fun r => differentiableAt_pi.mp hgu r
  have hconj : ∀ r : Fin (n + 1), DifferentiableAt ℝ (fun x => star (g x r)) u :=
    fun r => Complex.conjCLE.differentiableAt.comp u (hcoord r)
  have hden : DifferentiableAt ℝ (fun x => ∑ j : Fin (n + 1), g x j * star (g x j)) u := by
    have hfin : ∀ s : Finset (Fin (n + 1)),
        DifferentiableAt ℝ (fun x => ∑ j ∈ s, g x j * star (g x j)) u := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact differentiableAt_const 0
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hcoord a).mul (hconj a)).add ih
    exact hfin Finset.univ
  have hden_ne : (∑ j : Fin (n + 1), g u j * star (g u j)) ≠ 0 :=
    normSum_ne_zero (hg_ne u hu)
  rw [differentiableAt_pi]
  intro ij
  change DifferentiableAt ℝ
    (fun x => (g x ij.1 * star (g x ij.2)) * (∑ j : Fin (n + 1), g x j * star (g x j))⁻¹) u
  exact ((hcoord ij.1).mul (hconj ij.2)).mul (hden.inv hden_ne)

private theorem closed_domain (m : ℕ) :
    IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex m) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex m =
      (⋂ j : Fin m, {u : Param m | 0 ≤ u j}) ∩ {u : Param m | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

private theorem isCompact_stdSimplex (m : ℕ) :
    IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex m) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin m => isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (closed_domain m) ?_
  intro u hu i _
  exact ⟨hu.1 i, (Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2⟩

private theorem convex_domain (m : ℕ) :
    Convex ℝ (OMA.S_wp_hodge_conjecture.stdSimplex m) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

private theorem inside_ae (m : ℕ) :
    ∀ᵐ x ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex m),
      x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex m) := by
  rw [ae_restrict_iff' (closed_domain m).measurableSet]
  have hf : ∀ᵐ x : Param m, x ∉ frontier (OMA.S_wp_hodge_conjecture.stdSimplex m) := by
    rw [ae_iff]
    simpa using (convex_domain m).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx, hn⟩

private def paramToBary {m : ℕ} (x : Param m)
    (hx : x ∈ OMA.S_wp_hodge_conjecture.stdSimplex m) : BarySimplex m :=
  ⟨Fin.cons (1 - ∑ i, x i) x,
    ⟨fun i => Fin.cases (sub_nonneg.mpr hx.2) (fun i => hx.1 i) i, by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel _ _⟩⟩

private theorem paramToBary_tail {m : ℕ} (x : Param m)
    (hx : x ∈ OMA.S_wp_hodge_conjecture.stdSimplex m) :
    (fun i : Fin m => (paramToBary x hx).val i.succ) = x := by
  funext i
  exact Fin.cons_succ (α := fun _ : Fin (m + 1) => ℝ) (1 - ∑ j, x j) x i

private theorem simplex_compute {n m : ℕ} (ω : AmbientForm (HSpace n) m)
    (s : Simplex m (HSpace n)) (g : Param m → HSpace n)
    (hg : ∀ r : ℕ, ContDiff ℝ r g)
    (he : ∀ t : BarySimplex m, g (fun i => t.val i.succ) = s t) :
    simplexPeriod ω s =
      ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex m,
        ω (g x) (fun i => fderiv ℝ g x (Pi.single i (1 : ℝ))) := by
  have hs : IsSmoothSimplex s := ⟨g, hg, he⟩
  have on : EqOn (simplexExtension s) g (OMA.S_wp_hodge_conjecture.stdSimplex m) := by
    intro x hx
    rw [simplexExtension, dif_pos hs]
    have h1 := ((Classical.choose_spec hs).2 (paramToBary x hx)).trans (he (paramToBary x hx)).symm
    rwa [paramToBary_tail x hx] at h1
  apply integral_congr_ae
  filter_upwards [inside_ae m] with x hx
  have germ : simplexExtension s =ᶠ[𝓝 x] g :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx)
      fun _ h => on (interior_subset h)
  simp only [germ.eq_of_nhds, germ.fderiv_eq]

private theorem fderiv_mem_chart_range {n d m : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {V : Set (HSpace n)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {h : HSpace n → HChartSpace d}
    (hHol : HolLiftInto X U g) (hVopen : IsOpen V)
    (himg : (fun u => projPt (g u)) '' U = X ∩ V)
    (hcont_h : ContinuousOn h (X ∩ V))
    (hleft : ∀ u ∈ U, h (projPt (g u)) = u)
    {u₀ : HChartSpace d} (hu₀ : u₀ ∈ U)
    (hinj : Function.Injective (fderiv ℝ (fun u => projPt (g u)) u₀))
    {gs : Param m → HSpace n} (hgs_diff : Differentiable ℝ gs)
    (hgs_inX : ∀ x ∈ OMA.S_wp_hodge_conjecture.stdSimplex m, gs x ∈ X)
    {x₀ : Param m} (hx₀ : x₀ ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex m))
    (hgs_x₀ : gs x₀ = projPt (g u₀))
    (v : Param m) :
    ∃ w : HChartSpace d, fderiv ℝ (fun u => projPt (g u)) u₀ w = fderiv ℝ gs x₀ v := by
  let f : HChartSpace d → HSpace n := fun u => projPt (g u)
  let D : HChartSpace d →L[ℝ] HSpace n := fderiv ℝ f u₀
  have hf_diff : HasFDerivAt f D u₀ :=
    (differentiableAt_real_projPt hHol.1 hHol.2.1 (fun u hu => (hHol.2.2 u hu).1) hu₀).hasFDerivAt
  let Llin := D.toLinearMap.leftInverse
  have hL_left : Llin.comp D.toLinearMap = LinearMap.id :=
    LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr hinj)
  let L : HSpace n →L[ℝ] HChartSpace d := Llin.toContinuousLinearMap
  have hLD : ∀ q : HChartSpace d, L (D q) = q := fun q =>
    LinearMap.congr_fun hL_left q
  let w : HChartSpace d := L (fderiv ℝ gs x₀ v)
  refine ⟨w, ?_⟩
  let τ : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hτ_pos : ∀ k : ℕ, 0 < τ k := fun k => by dsimp only [τ]; positivity
  have hτ_tend : Tendsto τ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hτ_gt : Tendsto τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within τ hτ_tend
      (Eventually.of_forall fun k => hτ_pos k)
  let xk : ℕ → Param m := fun k => x₀ + τ k • v
  have hxk_tend : Tendsto xk atTop (𝓝 x₀) := by
    have h0 : x₀ + (0 : ℝ) • v = x₀ := by simp
    rw [← h0]
    exact tendsto_const_nhds.add (hτ_tend.smul_const v)
  have hy₀_inV : gs x₀ ∈ V := by
    have hmem : gs x₀ ∈ (fun u => projPt (g u)) '' U := ⟨u₀, hu₀, hgs_x₀.symm⟩
    rw [himg] at hmem
    exact hmem.2
  have hxk_in_int : ∀ᶠ k in atTop, xk k ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex m) :=
    hxk_tend.eventually (isOpen_interior.mem_nhds hx₀)
  have hgs_inV : ∀ᶠ k in atTop, gs (xk k) ∈ V :=
    (hgs_diff.continuous.tendsto x₀ |>.comp hxk_tend).eventually (hVopen.mem_nhds hy₀_inV)
  have hgs_XV : ∀ᶠ k in atTop, gs (xk k) ∈ X ∩ V := by
    filter_upwards [hxk_in_int, hgs_inV] with k hk_int hk_V
    exact ⟨hgs_inX (xk k) (interior_subset hk_int), hk_V⟩
  let uk : ℕ → HChartSpace d := fun k => h (gs (xk k))
  have hf_uk : ∀ᶠ k in atTop, f (uk k) = gs (xk k) := by
    filter_upwards [hgs_XV] with k hkXV
    rw [← himg] at hkXV
    rcases hkXV with ⟨u', hu', hfu'⟩
    dsimp only [uk, f]
    rw [← hfu', hleft u' hu']
  have hh_y₀ : h (gs x₀) = u₀ := by rw [hgs_x₀, hleft u₀ hu₀]
  have hy₀_XV : gs x₀ ∈ X ∩ V := ⟨hgs_inX x₀ (interior_subset hx₀), hy₀_inV⟩
  have huk_tend : Tendsto uk atTop (𝓝 u₀) := by
    rw [← hh_y₀]
    refine (hcont_h (gs x₀) hy₀_XV).tendsto.comp ?_
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hgs_diff.continuous.tendsto x₀).comp hxk_tend) hgs_XV
  have hslope_gs : Tendsto (fun k => (τ k)⁻¹ • (gs (xk k) - gs x₀)) atTop (𝓝 (fderiv ℝ gs x₀ v)) :=
    ((hgs_diff x₀).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.comp hτ_gt
  have hslope_f : Tendsto (fun k => (τ k)⁻¹ • (f (uk k) - f u₀)) atTop (𝓝 (fderiv ℝ gs x₀ v)) := by
    refine hslope_gs.congr' ?_
    filter_upwards [hf_uk] with k hfk
    dsimp only [f] at hfk ⊢
    rw [hfk, hgs_x₀]
  have ho : (fun u => f u - f u₀ - D (u - u₀)) =o[𝓝 u₀] (fun u => u - u₀) :=
    hf_diff.isLittleO
  have ho_k : (fun k => f (uk k) - f u₀ - D (uk k - u₀)) =o[atTop] (fun k => uk k - u₀) :=
    ho.comp_tendsto huk_tend
  have hbound_u : ∀ᶠ k in atTop, ‖uk k - u₀‖ ≤ (2 * (‖L‖ + 1)) * ‖f (uk k) - f u₀‖ := by
    have hε : 0 < (2 * (‖L‖ + 1))⁻¹ := by positivity
    filter_upwards [ho_k.bound hε] with k hk
    have h1 : ‖uk k - u₀‖ ≤ ‖L‖ * ‖D (uk k - u₀)‖ := by
      have hq : uk k - u₀ = L (D (uk k - u₀)) := (hLD (uk k - u₀)).symm
      conv_lhs => rw [hq]
      exact L.le_opNorm (D (uk k - u₀))
    have h2 : ‖D (uk k - u₀)‖ ≤ ‖f (uk k) - f u₀‖ + (2 * (‖L‖ + 1))⁻¹ * ‖uk k - u₀‖ := by
      have hdecomp : D (uk k - u₀) = (f (uk k) - f u₀) - (f (uk k) - f u₀ - D (uk k - u₀)) := by
        abel
      calc
        ‖D (uk k - u₀)‖
            ≤ ‖f (uk k) - f u₀‖ + ‖f (uk k) - f u₀ - D (uk k - u₀)‖ := by
              conv_lhs => rw [hdecomp]
              exact norm_sub_le _ _
        _ ≤ ‖f (uk k) - f u₀‖ + (2 * (‖L‖ + 1))⁻¹ * ‖uk k - u₀‖ :=
              add_le_add_right hk _
    have hprod_lt : ‖L‖ * (2 * (‖L‖ + 1))⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [norm_nonneg L]
    have hmul_half : (‖L‖ * (2 * (‖L‖ + 1))⁻¹) * ‖uk k - u₀‖ ≤ (1 / 2) * ‖uk k - u₀‖ :=
      mul_le_mul_of_nonneg_right hprod_lt (norm_nonneg _)
    have h3 : ‖uk k - u₀‖ ≤ ‖L‖ * ‖f (uk k) - f u₀‖ + (1 / 2) * ‖uk k - u₀‖ := by
      have h12 := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg L))
      linarith
    linarith [norm_nonneg (f (uk k) - f u₀)]
  let rk : ℕ → HSpace n := fun k => (τ k)⁻¹ • (f (uk k) - f u₀ - D (uk k - u₀))
  have hrk_tend : Tendsto rk atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := (2 * (‖L‖ + 1)) * (‖fderiv ℝ gs x₀ v‖ + 1) + 1
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hslope_norm : ∀ᶠ k in atTop,
        ‖(τ k)⁻¹ • (f (uk k) - f u₀)‖ < ‖fderiv ℝ gs x₀ v‖ + 1 := by
      have hnt := hslope_f.norm
      exact hnt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [ho_k.bound (by positivity : 0 < ε / (2 * M)), hbound_u, hslope_norm] with
      k hok hbu hsn
    rw [dist_zero_right]
    dsimp only [rk]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hτ_pos k).le)]
    have hu_scaled : (τ k)⁻¹ * ‖uk k - u₀‖ ≤ M := by
      have h1 : (τ k)⁻¹ * ‖uk k - u₀‖ ≤
          (2 * (‖L‖ + 1)) * ((τ k)⁻¹ * ‖f (uk k) - f u₀‖) := by
        calc
          (τ k)⁻¹ * ‖uk k - u₀‖
              ≤ (τ k)⁻¹ * ((2 * (‖L‖ + 1)) * ‖f (uk k) - f u₀‖) :=
                mul_le_mul_of_nonneg_left hbu (inv_nonneg.mpr (hτ_pos k).le)
          _ = (2 * (‖L‖ + 1)) * ((τ k)⁻¹ * ‖f (uk k) - f u₀‖) := by ring
      have h2 : (τ k)⁻¹ * ‖f (uk k) - f u₀‖ ≤ ‖fderiv ℝ gs x₀ v‖ + 1 := by
        have heq_n : (τ k)⁻¹ * ‖f (uk k) - f u₀‖ = ‖(τ k)⁻¹ • (f (uk k) - f u₀)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hτ_pos k).le)]
        linarith
      have h3 : (2 * (‖L‖ + 1)) * ((τ k)⁻¹ * ‖f (uk k) - f u₀‖) ≤
          (2 * (‖L‖ + 1)) * (‖fderiv ℝ gs x₀ v‖ + 1) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      dsimp only [M]
      linarith
    calc
      (τ k)⁻¹ * ‖f (uk k) - f u₀ - D (uk k - u₀)‖
          ≤ (τ k)⁻¹ * ((ε / (2 * M)) * ‖uk k - u₀‖) :=
            mul_le_mul_of_nonneg_left hok (inv_nonneg.mpr (hτ_pos k).le)
      _ = (ε / (2 * M)) * ((τ k)⁻¹ * ‖uk k - u₀‖) := by ring
      _ ≤ (ε / (2 * M)) * M :=
            mul_le_mul_of_nonneg_left hu_scaled (by positivity)
      _ = ε / 2 := by field_simp [hM_pos.ne']
      _ < ε := half_lt_self hε
  have hLrk_tend : Tendsto (fun k => L (rk k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (L.continuous.tendsto 0).comp hrk_tend
  have huk_slope_tend : Tendsto (fun k => (τ k)⁻¹ • (uk k - u₀)) atTop (𝓝 w) := by
    have hLslope : Tendsto (fun k => L ((τ k)⁻¹ • (f (uk k) - f u₀))) atTop (𝓝 w) :=
      (L.continuous.tendsto (fderiv ℝ gs x₀ v)).comp hslope_f
    have hdiff := hLslope.sub hLrk_tend
    rw [sub_zero] at hdiff
    refine hdiff.congr fun k => ?_
    dsimp only [rk]
    rw [← map_sub L, ← smul_sub, sub_sub_cancel, map_smul, hLD]
  have hDuk_tend : Tendsto (fun k => D ((τ k)⁻¹ • (uk k - u₀))) atTop (𝓝 (D w)) :=
    (D.continuous.tendsto w).comp huk_slope_tend
  have hsum_tend : Tendsto (fun k => (τ k)⁻¹ • (f (uk k) - f u₀)) atTop (𝓝 (D w)) := by
    have hadd := hDuk_tend.add hrk_tend
    rw [add_zero] at hadd
    refine hadd.congr fun k => ?_
    dsimp only [rk]
    rw [map_smul, smul_sub]
    abel
  exact tendsto_nhds_unique hsum_tend hslope_f

/-! ## Coordinate Fubini Slice and Upper-Facet Change of Variables on `stdSimplex` -/

private def simplexSliceSet (m : ℕ) : Set (ℝ × Param m) :=
  {p | p.2 ∈ OMA.S_wp_hodge_conjecture.stdSimplex m ∧ p.1 ∈ Icc (0 : ℝ) (1 - ∑ b : Fin m, p.2 b)}

private theorem isClosed_simplexSliceSet (m : ℕ) : IsClosed (simplexSliceSet m) := by
  have heq : simplexSliceSet m =
      (Prod.snd ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex m) ∩
      ({p : ℝ × Param m | 0 ≤ p.1} ∩ {p : ℝ × Param m | p.1 ≤ 1 - ∑ b : Fin m, p.2 b}) := by
    ext p
    rfl
  rw [heq]
  refine ((closed_domain m).preimage continuous_snd).inter ((isClosed_le continuous_const continuous_fst).inter ?_)
  exact isClosed_le continuous_fst
    (continuous_const.sub (continuous_finsetSum Finset.univ fun b _ => (continuous_apply b).comp continuous_snd))

private theorem isCompact_simplexSliceSet (m : ℕ) : IsCompact (simplexSliceSet m) := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_stdSimplex m))
    (isClosed_simplexSliceSet m) ?_
  rintro ⟨t, v⟩ ⟨hv, ht0, htle⟩
  have hsum_nonneg : 0 ≤ ∑ b : Fin m, v b := Finset.sum_nonneg fun b _ => hv.1 b
  exact ⟨⟨ht0, htle.trans (by linarith)⟩, hv⟩

private theorem preimage_insertNth_stdSimplex {m : ℕ} (j : Fin (m + 1)) :
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm) ⁻¹'
      OMA.S_wp_hodge_conjecture.stdSimplex (m + 1) = simplexSliceSet m := by
  ext ⟨t, v⟩
  change ((∀ a : Fin (m + 1), 0 ≤ insertCoord j t v a) ∧ ∑ a : Fin (m + 1), insertCoord j t v a ≤ 1) ↔
    ((∀ b : Fin m, 0 ≤ v b) ∧ ∑ b : Fin m, v b ≤ 1) ∧ (0 ≤ t ∧ t ≤ 1 - ∑ b : Fin m, v b)
  simp only [j.forall_iff_succAbove, insertCoord_same, insertCoord_succAbove,
    Fin.sum_univ_succAbove _ j]
  constructor
  · rintro ⟨⟨ht0, hv0⟩, hsum⟩
    exact ⟨⟨hv0, by linarith⟩, ⟨ht0, by linarith⟩⟩
  · rintro ⟨⟨hv0, _⟩, ⟨ht0, htle⟩⟩
    exact ⟨⟨ht0, hv0⟩, by linarith⟩

private theorem continuous_insertCoord_pair {m : ℕ} (j : Fin (m + 1)) :
    Continuous (fun p : ℝ × Param m => insertCoord j p.1 p.2) := by
  rw [continuous_pi_iff]
  intro a
  refine Fin.succAboveCases j ?_ (fun b => ?_) a
  · simpa only [insertCoord_same] using continuous_fst
  · have hb : Continuous (fun p : ℝ × Param m => p.2 b) :=
      (continuous_apply b).comp continuous_snd
    simpa only [insertCoord_succAbove] using hb

private theorem setIntegral_stdSimplex_slice {m : ℕ} (j : Fin (m + 1))
    {h : Param (m + 1) → ℂ} (hh : Continuous h) :
    (∫ u in OMA.S_wp_hodge_conjecture.stdSimplex (m + 1), h u) =
      ∫ v in OMA.S_wp_hodge_conjecture.stdSimplex m,
        ∫ t in (0 : ℝ)..(1 - ∑ b : Fin m, v b), h (insertCoord j t v) := by
  let ej := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
  have hej_eq : ∀ p : ℝ × Param m, ej p = insertCoord j p.1 p.2 := fun _ => rfl
  have hmp : MeasurePreserving ej (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
  rw [← hmp.setIntegral_preimage_emb ej.measurableEmbedding h
    (OMA.S_wp_hodge_conjecture.stdSimplex (m + 1)), preimage_insertNth_stdSimplex j]
  have hcont_comp : Continuous (fun p : ℝ × Param m => h (ej p)) :=
    hh.comp (continuous_insertCoord_pair j)
  have hint_ind : Integrable ((simplexSliceSet m).indicator (fun p => h (ej p)))
      (volume.prod volume) := by
    rw [integrable_indicator_iff (isClosed_simplexSliceSet m).measurableSet]
    exact hcont_comp.continuousOn.integrableOn_compact (isCompact_simplexSliceSet m)
  rw [← integral_indicator (isClosed_simplexSliceSet m).measurableSet,
    integral_prod_symm _ hint_ind, ← integral_indicator (closed_domain m).measurableSet]
  congr 1 with v
  by_cases hv : v ∈ OMA.S_wp_hodge_conjecture.stdSimplex m
  · rw [indicator_of_mem hv]
    have hslice : (fun t : ℝ => (simplexSliceSet m).indicator (fun p => h (ej p)) (t, v)) =
        (Icc (0 : ℝ) (1 - ∑ b : Fin m, v b)).indicator (fun t => h (insertCoord j t v)) := by
      funext t
      by_cases ht : t ∈ Icc (0 : ℝ) (1 - ∑ b : Fin m, v b)
      · have hmem : (t, v) ∈ simplexSliceSet m := ⟨hv, ht⟩
        rw [indicator_of_mem hmem, indicator_of_mem ht, hej_eq]
      · have hnmem : (t, v) ∉ simplexSliceSet m := fun hm => ht hm.2
        rw [indicator_of_notMem hnmem, indicator_of_notMem ht]
    rw [hslice, integral_indicator isClosed_Icc.measurableSet, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr hv.2)]
  · rw [indicator_of_notMem hv]
    have hzero : ∀ t : ℝ, (simplexSliceSet m).indicator (fun p => h (ej p)) (t, v) = 0 :=
      fun t => indicator_of_notMem (fun hm => hv hm.1) _
    simp only [hzero, integral_zero]

private theorem insertCoord_succ_cons {q : ℕ} (r : Fin (q + 1)) (α t : ℝ) (u : Param q) :
    insertCoord r.succ α (Fin.cons t u) = Fin.cons t (insertCoord r α u) := by
  funext i
  refine Fin.cases ?_ (fun a => ?_) i
  · have h0 : (0 : Fin (q + 2)) = (r.succ).succAbove 0 := (Fin.succ_succAbove_zero r).symm
    rw [h0, insertCoord_succAbove]
    rfl
  · refine Fin.succAboveCases r ?_ (fun b => ?_) a
    · simp only [Fin.cons_succ, insertCoord_same]
    · have hs : (r.succAbove b).succ = (r.succ).succAbove b.succ :=
        (Fin.succ_succAbove_succ r b).symm
      rw [Fin.cons_succ, insertCoord_succAbove, hs, insertCoord_succAbove, Fin.cons_succ]

private theorem setIntegral_insertCoord_top_eq_face0 {q : ℕ} (j : Fin (q + 2))
    {H : Param (q + 2) → ℂ} (hH : Continuous H) :
    (∫ v in OMA.S_wp_hodge_conjecture.stdSimplex (q + 1),
        H (insertCoord j (1 - ∑ b : Fin (q + 1), v b) v)) =
      ∫ w in OMA.S_wp_hodge_conjecture.stdSimplex (q + 1), H (face0Param w) := by
  refine Fin.cases ?_ (fun r => ?_) j
  · congr 1 with v
    rw [insertCoord_zero]
    rfl
  · have hcontL : Continuous (fun v : Param (q + 1) =>
        H (insertCoord r.succ (1 - ∑ b : Fin (q + 1), v b) v)) :=
      hH.comp ((continuous_insertCoord_pair r.succ).comp
        ((continuous_const.sub (continuous_finsetSum Finset.univ fun c _ => continuous_apply c)).prodMk
          continuous_id))
    have hcontR : Continuous (fun w : Param (q + 1) => H (face0Param w)) :=
      hH.comp (contDiff_face0Param 0).continuous
    rw [setIntegral_stdSimplex_slice (0 : Fin (q + 1)) hcontL,
      setIntegral_stdSimplex_slice r hcontR]
    congr 1 with u
    have hL : ∀ t : ℝ,
        H (insertCoord r.succ (1 - ∑ b : Fin (q + 1), insertCoord (0 : Fin (q + 1)) t u b)
          (insertCoord (0 : Fin (q + 1)) t u)) =
        H (Fin.cons t (insertCoord r ((1 - ∑ c : Fin q, u c) - t) u)) := by
      intro t
      have hsum : (∑ b : Fin (q + 1), insertCoord (0 : Fin (q + 1)) t u b) =
          t + ∑ c : Fin q, u c := by
        rw [Fin.sum_univ_succAbove _ (0 : Fin (q + 1)), insertCoord_same]
        simp only [insertCoord_succAbove]
      rw [hsum, insertCoord_zero, insertCoord_succ_cons]
      have hsub_eq : 1 - (t + ∑ c : Fin q, u c) = (1 - ∑ c : Fin q, u c) - t := by ring
      rw [hsub_eq]
    have hR : ∀ s : ℝ,
        H (face0Param (insertCoord r s u)) =
        H (Fin.cons ((1 - ∑ c : Fin q, u c) - s) (insertCoord r s u)) := by
      intro s
      unfold face0Param
      have hsum : (∑ b : Fin (q + 1), insertCoord r s u b) = s + ∑ c : Fin q, u c := by
        rw [Fin.sum_univ_succAbove _ r, insertCoord_same]
        simp only [insertCoord_succAbove]
      rw [hsum]
      have hsub_eq : 1 - (s + ∑ c : Fin q, u c) = (1 - ∑ c : Fin q, u c) - s := by ring
      rw [hsub_eq]
    simp_rw [hL, hR]
    let c : ℝ := 1 - ∑ c : Fin q, u c
    let φ : ℝ → ℂ := fun t => H (Fin.cons t (insertCoord r (c - t) u))
    have hsub := intervalIntegral.integral_comp_sub_left φ c (a := (0 : ℝ)) (b := c)
    rw [sub_self, sub_zero] at hsub
    refine hsub.symm.trans ?_
    congr 1 with s
    dsimp only [φ, c]
    rw [sub_sub_cancel]

/-! ## Alternating Form Recombination Identity -/

private theorem alternating_vecCons_add_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (α : E [⋀^Fin (m + 1)]→L[ℝ] ℂ) (x : E) (v : Fin m → E) (S : Finset (Fin m)) :
    α (Matrix.vecCons x (fun i : Fin m => if i ∈ S then v i + x else v i)) =
      α (Matrix.vecCons x v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    let w : Fin (m + 1) → E := Matrix.vecCons x (fun i : Fin m => if i ∈ S then v i + x else v i)
    have hupd : Matrix.vecCons x (fun i : Fin m => if i ∈ insert a S then v i + x else v i) =
        Function.update w a.succ (v a + x) := by
      funext k
      refine Fin.cases ?_ (fun b => ?_) k
      · rw [Matrix.cons_val_zero, Function.update_of_ne (Fin.succ_ne_zero a).symm]
        exact (Matrix.cons_val_zero x _).symm
      · rw [Matrix.cons_val_succ]
        by_cases hba : b = a
        · subst hba
          rw [Function.update_self]
          simp
        · rw [Function.update_of_ne (fun h => hba (Fin.succ_inj.mp h))]
          simp [w, Matrix.cons_val_succ, hba]
    rw [hupd]
    have hmap : α (Function.update w a.succ (v a + x)) =
        α (Function.update w a.succ (v a)) + α (Function.update w a.succ x) :=
      α.toAlternatingMap.map_update_add w a.succ (v a) x
    have hback : Function.update w a.succ (v a) = w := by
      funext k
      by_cases hka : k = a.succ
      · subst hka
        rw [Function.update_self]
        simp [w, Matrix.cons_val_succ, ha]
      · rw [Function.update_of_ne hka]
    have hkill : α (Function.update w a.succ x) = 0 := by
      refine α.map_eq_zero_of_eq (Function.update w a.succ x) ?_ (Fin.succ_ne_zero a).symm
      have h0 : Function.update w a.succ x 0 = x := by
        rw [Function.update_of_ne (Fin.succ_ne_zero a).symm]
        exact Matrix.cons_val_zero x _
      rw [h0, Function.update_self]
    rw [hmap, hkill, add_zero, hback, ih]

private theorem alternating_vecCons_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (α : E [⋀^Fin (m + 1)]→L[ℝ] ℂ) (x : E) (v : Fin m → E) :
    α (Matrix.vecCons x (fun i : Fin m => v i + x)) = α (Matrix.vecCons x v) := by
  simpa using alternating_vecCons_add_finset α x v Finset.univ

private theorem alternating_sub_head_eq_sum_removeNth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) (α : E [⋀^Fin m]→L[ℝ] ℂ) (e : Fin (m + 1) → E),
      α (fun b : Fin m => e b.succ - e 0) =
        ∑ j : Fin (m + 1), (-1 : ℂ) ^ j.val * α (j.removeNth e)
  | 0, α, e => by
    rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul]
    congr 1
    funext b
    exact Fin.elim0 b
  | m + 1, α, e => by
    have hvec : (fun b : Fin (m + 1) => e b.succ - e 0) =
        Matrix.vecCons (e 1 - e 0) (fun i : Fin m => (e i.succ.succ - e 1) + (e 1 - e 0)) := by
      funext b
      refine Fin.cases ?_ (fun i => ?_) b
      · simp
      · rw [Matrix.cons_val_succ]
        abel
    rw [hvec, alternating_vecCons_add_const α (e 1 - e 0) (fun i : Fin m => e i.succ.succ - e 1),
      ← ContinuousAlternatingMap.curryLeft_apply_apply, map_sub]
    change α.curryLeft (e 1) (fun i : Fin m => e i.succ.succ - e 1) -
      α.curryLeft (e 0) (fun i : Fin m => e i.succ.succ - e 1) = _
    have hfirst : α.curryLeft (e 1) (fun i : Fin m => e i.succ.succ - e 1) =
        α ((0 : Fin (m + 2)).removeNth e) := by
      rw [ContinuousAlternatingMap.curryLeft_apply_apply]
      have hsub := alternating_vecCons_add_const α (e 1) (fun i : Fin m => e i.succ.succ - e 1)
      have hsimp : (fun i : Fin m => e i.succ.succ - e 1 + e 1) = (fun i : Fin m => e i.succ.succ) := by
        funext i; abel
      rw [hsimp] at hsub
      rw [← hsub]
      congr 1
      funext b
      refine Fin.cases ?_ (fun _ => ?_) b <;> rfl
    let e' : Fin (m + 1) → E := (0 : Fin (m + 2)).removeNth e
    have hsecond := alternating_sub_head_eq_sum_removeNth m (α.curryLeft (e 0)) e'
    have he'_arg : (fun i : Fin m => e i.succ.succ - e 1) = (fun i : Fin m => e' i.succ - e' 0) :=
      rfl
    rw [hfirst, he'_arg, hsecond]
    symm
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul]
    have htail :
        (∑ q : Fin (m + 1), (-1 : ℂ) ^ (q.succ).val * α ((q.succ).removeNth e)) =
        -(∑ q : Fin (m + 1), (-1 : ℂ) ^ q.val * (α.curryLeft (e 0)) (q.removeNth e')) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hrem : Matrix.vecCons (e 0) (q.removeNth e') = (q.succ).removeNth e := by
        funext b
        refine Fin.cases ?_ (fun i => ?_) b
        · change e 0 = e ((q.succ).succAbove 0)
          rw [Fin.succ_succAbove_zero]
        · change e ((q.succAbove i).succ) = e ((q.succ).succAbove i.succ)
          rw [Fin.succ_succAbove_succ]
      rw [ContinuousAlternatingMap.curryLeft_apply_apply, hrem, Fin.val_succ, pow_succ]
      ring
    rw [htail, ← sub_eq_add_neg]

/-! ## Face Period Pullback Identities -/

private theorem stdSimplex_map_val {a b : ℕ}
    (f : Fin (a + 1) → Fin (b + 1)) (u : BarySimplex a) (r : Fin (b + 1)) :
    (_root_.stdSimplex.map f u).val r =
      ∑ x : Fin (a + 1), if f x = r then u.val x else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ f u.val) r = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

private theorem tail_map_zero_succAbove {m : ℕ} (t : BarySimplex m) :
    (fun a : Fin (m + 1) => (_root_.stdSimplex.map (0 : Fin (m + 2)).succAbove t).val a.succ) =
      face0Param (fun b : Fin m => t.val b.succ) := by
  funext a
  rw [stdSimplex_map_val]
  have heq : (∑ x : Fin (m + 1), if (0 : Fin (m + 2)).succAbove x = a.succ then t.val x else 0) =
      t.val a := by
    have hiff : ∀ x : Fin (m + 1), (0 : Fin (m + 2)).succAbove x = a.succ ↔ x = a := fun x => by
      rw [Fin.zero_succAbove, Fin.succ_inj]
    simp_rw [hiff]
    simp
  rw [heq]
  refine Fin.cases ?_ (fun _ => rfl) a
  unfold face0Param
  rw [Fin.cons_zero]
  have hsum := t.2.2
  rw [Fin.sum_univ_succ] at hsum
  linarith

private theorem tail_map_succ_succAbove {m : ℕ} (j : Fin (m + 1)) (t : BarySimplex m) :
    (fun a : Fin (m + 1) => (_root_.stdSimplex.map (j.succ).succAbove t).val a.succ) =
      insertCoord j 0 (fun b : Fin m => t.val b.succ) := by
  funext a
  rw [stdSimplex_map_val]
  refine Fin.succAboveCases j ?_ (fun c => ?_) a
  · rw [insertCoord_same]
    apply Finset.sum_eq_zero
    intro x _
    exact if_neg (Fin.succAbove_ne j.succ x)
  · rw [insertCoord_succAbove]
    have hiff : ∀ x : Fin (m + 1), (j.succ).succAbove x = (j.succAbove c).succ ↔ x = c.succ := by
      intro x
      refine Fin.cases ?_ (fun b => ?_) x
      · rw [Fin.succ_succAbove_zero]
        exact ⟨fun h => absurd h (Fin.succ_ne_zero _).symm,
          fun h => absurd h (Fin.succ_ne_zero _).symm⟩
      · rw [Fin.succ_succAbove_succ, Fin.succ_inj]
        exact ⟨fun h => congrArg Fin.succ (Fin.succAbove_right_injective h),
          fun h => congrArg j.succAbove (Fin.succ_inj.mp h)⟩
    simp_rw [hiff]
    simp

private theorem simplexPeriod_face0 {n m : ℕ} (ω : AmbientForm (HSpace n) m)
    (s : Simplex (m + 1) (HSpace n)) (G : Param (m + 1) → HSpace n)
    (hG : ∀ r : ℕ, ContDiff ℝ r G)
    (he : ∀ t : BarySimplex (m + 1), G (fun a => t.val a.succ) = s t) :
    simplexPeriod ω (simplexFace s 0) =
      ∫ v in OMA.S_wp_hodge_conjecture.stdSimplex m,
        ((ω (G (face0Param v))).compContinuousLinearMap (fderiv ℝ G (face0Param v)))
          (fun b : Fin m => stdBasis (m + 1) b.succ - stdBasis (m + 1) 0) := by
  have hcomp_smooth : ∀ r : ℕ, ContDiff ℝ r (G ∘ face0Param) :=
    fun r => (hG r).comp (contDiff_face0Param r)
  have hcomp_ext : ∀ t : BarySimplex m,
      (G ∘ face0Param) (fun b => t.val b.succ) = (simplexFace s 0) t := by
    intro t
    change G (face0Param (fun b => t.val b.succ)) =
      s (_root_.stdSimplex.map (0 : Fin (m + 2)).succAbove t)
    rw [← tail_map_zero_succAbove t, he]
  rw [simplex_compute ω (simplexFace s 0) (G ∘ face0Param) hcomp_smooth hcomp_ext]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  have hG_diff : DifferentiableAt ℝ G (face0Param v) :=
    ((hG 1).differentiable one_ne_zero) (face0Param v)
  have hΦ_fderiv : HasFDerivAt (face0Param (m := m)) (face0Linear m) v :=
    hasFDerivAt_face0Param v
  have hchain : fderiv ℝ (G ∘ face0Param) v = (fderiv ℝ G (face0Param v)).comp (face0Linear m) :=
    (hG_diff.hasFDerivAt.comp v hΦ_fderiv).fderiv
  rw [hchain]
  change ω (G (face0Param v))
      (fun b => fderiv ℝ G (face0Param v) (face0Linear m (stdBasis m b))) =
    ω (G (face0Param v))
      (fun b => fderiv ℝ G (face0Param v) (stdBasis (m + 1) b.succ - stdBasis (m + 1) 0))
  congr 1
  funext b
  rw [face0Linear_stdBasis b]

private theorem simplexPeriod_faceSucc {n m : ℕ} (ω : AmbientForm (HSpace n) m)
    (s : Simplex (m + 1) (HSpace n)) (G : Param (m + 1) → HSpace n)
    (hG : ∀ r : ℕ, ContDiff ℝ r G)
    (he : ∀ t : BarySimplex (m + 1), G (fun a => t.val a.succ) = s t)
    (j : Fin (m + 1)) :
    simplexPeriod ω (simplexFace s j.succ) =
      ∫ v in OMA.S_wp_hodge_conjecture.stdSimplex m,
        ((ω (G (insertCoord j 0 v))).compContinuousLinearMap (fderiv ℝ G (insertCoord j 0 v)))
          (j.removeNth (stdBasis (m + 1))) := by
  have hcomp_smooth : ∀ r : ℕ, ContDiff ℝ r (G ∘ faceSuccLinear j) :=
    fun r => (hG r).comp (faceSuccLinear j).contDiff
  have hcomp_ext : ∀ t : BarySimplex m,
      (G ∘ faceSuccLinear j) (fun b => t.val b.succ) = (simplexFace s j.succ) t := by
    intro t
    change G (insertCoord j 0 (fun b => t.val b.succ)) =
      s (_root_.stdSimplex.map (j.succ).succAbove t)
    rw [← tail_map_succ_succAbove j t, he]
  rw [simplex_compute ω (simplexFace s j.succ) (G ∘ faceSuccLinear j) hcomp_smooth hcomp_ext]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  have hG_diff : DifferentiableAt ℝ G (faceSuccLinear j v) :=
    ((hG 1).differentiable one_ne_zero) (faceSuccLinear j v)
  have hchain : fderiv ℝ (G ∘ faceSuccLinear j) v =
      (fderiv ℝ G (faceSuccLinear j v)).comp (faceSuccLinear j) :=
    (hG_diff.hasFDerivAt.comp v (faceSuccLinear j).hasFDerivAt).fderiv
  rw [hchain]
  change ω (G (insertCoord j 0 v))
      (fun b => fderiv ℝ G (insertCoord j 0 v) (faceSuccLinear j (stdBasis m b))) =
    ω (G (insertCoord j 0 v))
      (fun b => fderiv ℝ G (insertCoord j 0 v) ((j.removeNth (stdBasis (m + 1))) b))
  congr 1
  funext b
  rw [faceSuccLinear_stdBasis j b]

/-! ## Smooth Pullback Regularity and Simplex Stokes Vanishing -/

private theorem hasDerivAt_insertCoord {m : ℕ} (j : Fin (m + 1)) (v : Param m) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => insertCoord j τ v) (stdBasis (m + 1) j) t := by
  have heq : (fun τ : ℝ => insertCoord j τ v) =
      fun τ : ℝ => insertCoord j 0 v + τ • stdBasis (m + 1) j := by
    funext τ a
    refine Fin.succAboveCases j ?_ (fun _ => ?_) a
    · simp [stdBasis]
    · simp [stdBasis]
  rw [heq]
  have h1 : HasDerivAt (fun τ : ℝ => τ • stdBasis (m + 1) j) (stdBasis (m + 1) j) t :=
    ((hasDerivAt_id' t).smul_const (stdBasis (m + 1) j)).congr_deriv (one_smul ℝ _)
  exact h1.const_add (insertCoord j 0 v)

private theorem stokes_smooth_simplex_aux {n d q : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) (q + 1)}
    (hω_smooth : ∀ r : ℕ, ContDiff ℝ r ω)
    (hω_closed : ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)),
      HolLiftInto X U g → ∀ w ∈ U,
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f w
        ∀ v : Fin (q + 2) → HChartSpace d,
          extDeriv ω (f w) (fun a => D (v a)) = 0)
    (s : Simplex (q + 2) (HSpace n))
    (hsX : ∀ t : BarySimplex (q + 2), s t ∈ X)
    (hsSm : IsSmoothSimplex s) :
    (∑ i : Fin (q + 3), (-1 : ℂ) ^ i.val * simplexPeriod ω (simplexFace s i)) = 0 := by
  obtain ⟨G, hG, he⟩ := hsSm
  let η : Param (q + 2) → Param (q + 2) [⋀^Fin (q + 1)]→L[ℝ] ℂ :=
    fun u => (ω (G u)).compContinuousLinearMap (fderiv ℝ G u)
  have hω_diff : Differentiable ℝ ω := (hω_smooth 1).differentiable one_ne_zero
  have hG_diff : Differentiable ℝ G := (hG 1).differentiable one_ne_zero
  have hdG_cd2 : ContDiff ℝ (2 : ℕ) (fderiv ℝ G) :=
    (hG 3).fderiv_right (m := (2 : ℕ)) (by norm_num)
  have hdG_diff : Differentiable ℝ (fderiv ℝ G) :=
    (hdG_cd2.of_le (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero
  have hωG_cd2 : ContDiff ℝ (2 : ℕ) (ω ∘ G) := (hω_smooth 2).comp (hG 2)
  have hωG_diff : Differentiable ℝ (ω ∘ G) :=
    (hωG_cd2.of_le (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero
  have hdωG_diff : Differentiable ℝ (fderiv ℝ (ω ∘ G)) :=
    (hωG_cd2.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero
  have hη_diff : Differentiable ℝ η := fun u =>
    (hωG_diff u).continuousAlternatingMapCompContinuousLinearMap (hdG_diff u)
  let F : Fin (q + 2) → Param (q + 2) → ℂ :=
    fun j u => η u (j.removeNth (stdBasis (q + 2)))
  have hF_cont : ∀ j : Fin (q + 2), Continuous (F j) := fun j =>
    (hη_diff.continuous.eval_const _)
  have hF_diff : ∀ j : Fin (q + 2), Differentiable ℝ (F j) := fun j u =>
    (hη_diff u).continuousAlternatingMap_apply (fun _ => differentiableAt_const _)
  have hdF_cont : ∀ j : Fin (q + 2),
      Continuous (fun u : Param (q + 2) => fderiv ℝ (F j) u (stdBasis (q + 2) j)) := by
    intro j
    let vec : Fin (q + 1) → Param (q + 2) → HSpace n :=
      fun b u => fderiv ℝ G u ((j.removeNth (stdBasis (q + 2))) b)
    have hvec_cd2 : ∀ b : Fin (q + 1), ContDiff ℝ (2 : ℕ) (vec b) := fun b =>
      hdG_cd2.clm_apply contDiff_const
    have hvec_diff : ∀ b : Fin (q + 1), Differentiable ℝ (vec b) := fun b =>
      ((hvec_cd2 b).of_le (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero
    have hdvec_diff : ∀ b : Fin (q + 1),
        Differentiable ℝ (fun u => fderiv ℝ (vec b) u (stdBasis (q + 2) j)) := fun b =>
      (((hvec_cd2 b).fderiv_right (m := (1 : ℕ)) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero
    have hdf_eq : (fun u : Param (q + 2) => fderiv ℝ (F j) u (stdBasis (q + 2) j)) =
        fun u => fderiv ℝ (ω ∘ G) u (stdBasis (q + 2) j) (vec · u) +
          ∑ b : Fin (q + 1), (ω ∘ G) u (Function.update (vec · u) b
            (fderiv ℝ (vec b) u (stdBasis (q + 2) j))) := by
      funext u
      exact fderiv_continuousAlternatingMap_apply_apply
        (hωG_diff u) (fun b => hvec_diff b u) (stdBasis (q + 2) j)
    rw [hdf_eq]
    have hdiff_total : Differentiable ℝ (fun u : Param (q + 2) =>
        fderiv ℝ (ω ∘ G) u (stdBasis (q + 2) j) (vec · u) +
          ∑ b : Fin (q + 1), (ω ∘ G) u (Function.update (vec · u) b
            (fderiv ℝ (vec b) u (stdBasis (q + 2) j)))) := by
      refine Differentiable.add ?_ (fun u => DifferentiableAt.fun_sum fun b _ => ?_)
      · exact (hdωG_diff.clm_apply (differentiable_const _)).continuousAlternatingMap_apply hvec_diff
      · refine (hωG_diff u).continuousAlternatingMap_apply (fun c => ?_)
        by_cases hcb : c = b
        · subst hcb
          simpa only [Function.update_self] using hdvec_diff c u
        · simpa only [Function.update_of_ne hcb] using hvec_diff c u
    exact hdiff_total.continuous
  have hG_inX : ∀ u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (q + 2), G u ∈ X := by
    intro u hu
    have heq := he (paramToBary u hu)
    rw [paramToBary_tail u hu] at heq
    rw [heq]
    exact hsX (paramToBary u hu)
  have hext_zero_ae : ∀ᵐ u ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex (q + 2)),
      extDeriv η u (stdBasis (q + 2)) = 0 := by
    filter_upwards [inside_ae (q + 2)] with u₀ hu₀
    have hpull : extDeriv η u₀ =
        (extDeriv ω (G u₀)).compContinuousLinearMap (fderiv ℝ G u₀) :=
      extDeriv_pullback (hω_diff (G u₀)) (hG 2).contDiffAt (by simp)
    rw [hpull]
    have hu₀_std : u₀ ∈ OMA.S_wp_hodge_conjecture.stdSimplex (q + 2) := interior_subset hu₀
    have hy₀ : G u₀ ∈ X := hG_inX u₀ hu₀_std
    obtain ⟨U, V, g, h, hHol, hVopen, hy₀V, himg, hcont_h, hleft, hinj⟩ := hX.2.2 (G u₀) hy₀
    have hy₀XV : G u₀ ∈ X ∩ V := ⟨hy₀, hy₀V⟩
    rw [← himg] at hy₀XV
    rcases hy₀XV with ⟨w₀, hw₀, hfw₀⟩
    have htan : ∀ a : Fin (q + 2),
        ∃ p : HChartSpace d,
          fderiv ℝ (fun w => projPt (g w)) w₀ p = fderiv ℝ G u₀ (stdBasis (q + 2) a) :=
      fun a => fderiv_mem_chart_range hHol hVopen himg hcont_h hleft hw₀ (hinj w₀ hw₀)
        hG_diff hG_inX hu₀ hfw₀.symm (stdBasis (q + 2) a)
    choose p hp using htan
    have hclosed := hω_closed U g hHol w₀ hw₀ p
    change extDeriv ω (G u₀) (fun a => fderiv ℝ G u₀ (stdBasis (q + 2) a)) = 0
    rw [← hfw₀]
    have hp_fn : (fun a => fderiv ℝ G u₀ (stdBasis (q + 2) a)) =
        (fun a => fderiv ℝ (fun w => projPt (g w)) w₀ (p a)) :=
      funext fun a => (hp a).symm
    rw [hp_fn]
    exact hclosed
  have hint_zero : (∫ u in OMA.S_wp_hodge_conjecture.stdSimplex (q + 2),
      extDeriv η u (stdBasis (q + 2))) = 0 :=
    integral_eq_zero_of_ae hext_zero_ae
  have hpointwise : ∀ u : Param (q + 2),
      extDeriv η u (stdBasis (q + 2)) =
        ∑ j : Fin (q + 2), (-1 : ℂ) ^ j.val * fderiv ℝ (F j) u (stdBasis (q + 2) j) := by
    intro u
    rw [extDeriv_apply (hη_diff u) (stdBasis (q + 2))]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((-1 : ℤ) ^ j.val) • fderiv ℝ (F j) u (stdBasis (q + 2) j) = _
    rw [zsmul_eq_mul]
    push_cast
    rfl
  simp_rw [hpointwise] at hint_zero
  rw [integral_finsetSum Finset.univ (fun j _ =>
    (((hdF_cont j).const_mul ((-1 : ℂ) ^ j.val)).continuousOn.integrableOn_compact
      (isCompact_stdSimplex (q + 2))))] at hint_zero
  have hterm_ftc : ∀ j : Fin (q + 2),
      (∫ u in OMA.S_wp_hodge_conjecture.stdSimplex (q + 2),
        (-1 : ℂ) ^ j.val * fderiv ℝ (F j) u (stdBasis (q + 2) j)) =
      (-1 : ℂ) ^ j.val * ((∫ w in OMA.S_wp_hodge_conjecture.stdSimplex (q + 1), F j (face0Param w)) -
        (∫ v in OMA.S_wp_hodge_conjecture.stdSimplex (q + 1), F j (insertCoord j 0 v))) := by
    intro j
    rw [integral_const_mul]
    congr 1
    rw [setIntegral_stdSimplex_slice j (hdF_cont j)]
    have hftc_inner : ∀ v : Param (q + 1),
        (∫ t in (0 : ℝ)..(1 - ∑ b : Fin (q + 1), v b),
          fderiv ℝ (F j) (insertCoord j t v) (stdBasis (q + 2) j)) =
        F j (insertCoord j (1 - ∑ b : Fin (q + 1), v b) v) - F j (insertCoord j 0 v) := by
      intro v
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => F j (insertCoord j t v))
        (f' := fun t => fderiv ℝ (F j) (insertCoord j t v) (stdBasis (q + 2) j))
        (fun t _ => ?_) ?_
      · exact (hF_diff j (insertCoord j t v)).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_insertCoord j v t)
      · have hslice_cont : Continuous (fun t : ℝ => insertCoord j t v) :=
          (continuous_insertCoord_pair j).comp (continuous_id.prodMk continuous_const)
        exact ((hdF_cont j).comp hslice_cont).intervalIntegrable _ _
    simp_rw [hftc_inner]
    have hint_top : IntegrableOn
        (fun v : Param (q + 1) => F j (insertCoord j (1 - ∑ b : Fin (q + 1), v b) v))
        (OMA.S_wp_hodge_conjecture.stdSimplex (q + 1)) := by
      have hc : Continuous
          (fun v : Param (q + 1) => F j (insertCoord j (1 - ∑ b : Fin (q + 1), v b) v)) :=
        (hF_cont j).comp ((continuous_insertCoord_pair j).comp
          ((continuous_const.sub (continuous_finsetSum Finset.univ fun c _ => continuous_apply c)).prodMk
            continuous_id))
      exact hc.continuousOn.integrableOn_compact (isCompact_stdSimplex (q + 1))
    have hint_bot : IntegrableOn (fun v : Param (q + 1) => F j (insertCoord j 0 v))
        (OMA.S_wp_hodge_conjecture.stdSimplex (q + 1)) := by
      have hc : Continuous (fun v : Param (q + 1) => F j (insertCoord j 0 v)) :=
        (hF_cont j).comp (faceSuccLinear j).continuous
      exact hc.continuousOn.integrableOn_compact (isCompact_stdSimplex (q + 1))
    rw [integral_sub hint_top hint_bot, setIntegral_insertCoord_top_eq_face0 j (hF_cont j)]
  simp_rw [hterm_ftc, mul_sub] at hint_zero
  rw [Finset.sum_sub_distrib] at hint_zero
  have htop_sum :
      (∑ j : Fin (q + 2), (-1 : ℂ) ^ j.val *
        ∫ w in OMA.S_wp_hodge_conjecture.stdSimplex (q + 1), F j (face0Param w)) =
      simplexPeriod ω (simplexFace s 0) := by
    have hint_each : ∀ j : Fin (q + 2),
        IntegrableOn (fun w : Param (q + 1) => (-1 : ℂ) ^ j.val * F j (face0Param w))
          (OMA.S_wp_hodge_conjecture.stdSimplex (q + 1)) := fun j =>
      ((continuous_const.mul ((hF_cont j).comp (contDiff_face0Param 0).continuous)).continuousOn.integrableOn_compact
        (isCompact_stdSimplex (q + 1)))
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum Finset.univ (fun j _ => hint_each j),
      simplexPeriod_face0 ω s G hG he]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    exact (alternating_sub_head_eq_sum_removeNth (q + 1) (η (face0Param w)) (stdBasis (q + 2))).symm
  have hbot_sum :
      -(∑ j : Fin (q + 2), (-1 : ℂ) ^ j.val *
        ∫ v in OMA.S_wp_hodge_conjecture.stdSimplex (q + 1), F j (insertCoord j 0 v)) =
      ∑ j : Fin (q + 2), (-1 : ℂ) ^ (j.succ).val * simplexPeriod ω (simplexFace s j.succ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [simplexPeriod_faceSucc ω s G hG he j, Fin.val_succ, pow_succ]
    dsimp only [F, η]
    ring
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul]
  change simplexPeriod ω (simplexFace s 0) +
    ∑ j : Fin (q + 2), (-1 : ℂ) ^ (j.succ).val * simplexPeriod ω (simplexFace s j.succ) = 0
  rw [← htop_sum, ← hbot_sum, ← sub_eq_add_neg]
  exact hint_zero


theorem smooth_simplex_stokes_vanishing_closed_aux
    {n d q : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (b' : Chain (q + 2) (HSpace n)) (hb'X : ChainIn X b') (hb'Sm : IsSmoothChain b')
    (ω : AmbientForm (HSpace n) (q + 1))
    (hω_smooth : ∀ r : ℕ, ContDiff ℝ r ω)
    (hclosed : ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)),
      HolLiftInto X U g → ∀ w ∈ U,
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f w
        ∀ v : Fin (q + 2) → HChartSpace d,
          extDeriv ω (f w) (fun a => D (v a)) = 0) :
    period ω (boundary (q + 1) b') = 0 := by
  let Lper : Chain (q + 1) (HSpace n) →ₗ[ℚ] ℂ :=
    Finsupp.linearCombination ℚ (simplexPeriod ω)
  have hlin : period ω (boundary (q + 1) b') = Lper (boundary (q + 1) b') := by
    simp only [Lper, Finsupp.linearCombination_apply, period, Rat.smul_def]
  rw [hlin]
  have hrep : (∑ s ∈ b'.support, b' s • Finsupp.single s (1 : ℚ)) = b' := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using
      (Finsupp.sum_single b')
  rw [← hrep, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul, map_smul, boundary, Finsupp.linearCombination_single, one_smul, map_sum]
  have hsum_faces :
      (∑ i : Fin (q + 3),
        Lper (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))) =
      ∑ i : Fin (q + 3), (-1 : ℂ) ^ i.val * simplexPeriod ω (simplexFace s i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Lper, Finsupp.linearCombination_single, Rat.smul_def]
    push_cast
    rfl
  rw [hsum_faces,
    stokes_smooth_simplex_aux hX hω_smooth hclosed s
      (hb'X s (Finsupp.mem_support_iff.mp hs)) (hb'Sm s (Finsupp.mem_support_iff.mp hs)),
    smul_zero]

theorem smooth_simplex_stokes_vanishing_closed
    {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (hk1 : 1 ≤ k)
    (b' : Chain (2 * k + 1) (HSpace n)) (hb'X : ChainIn X b') (hb'Sm : IsSmoothChain b')
    (ω : AmbientForm (HSpace n) (2 * k))
    (hω_smooth : ∀ r : ℕ, ContDiff ℝ r ω)
    (hclosed : ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)),
      HolLiftInto X U g → ∀ w ∈ U,
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f w
        ∀ v : Fin (2 * k + 1) → HChartSpace d,
          extDeriv ω (f w) (fun a => D (v a)) = 0) :
    period ω (boundary (2 * k) b') = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
    exact smooth_simplex_stokes_vanishing_closed_aux (q := 2 * k' + 1) hX b' hb'X hb'Sm ω hω_smooth hclosed

end

end SmoothStokes


namespace FubiniStudyCore

open ContinuousAlternatingMap

noncomputable section

/-! ### Normed Continuous Linear Maps (No `LinearMap.toContinuousLinearMap`) -/

def coordVec (n : ℕ) (r : Fin (n + 1)) : (Fin (n + 1) → ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) r

@[simp]
theorem coordVec_apply {n : ℕ} (r : Fin (n + 1)) (w : Fin (n + 1) → ℂ) :
    coordVec n r w = w r := rfl

def projEntry (n : ℕ) (ij : Fin (n + 1) × Fin (n + 1)) : HSpace n →L[ℝ] ℂ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) × Fin (n + 1) => ℂ) ij

@[simp]
theorem projEntry_apply {n : ℕ} (ij : Fin (n + 1) × Fin (n + 1)) (A : HSpace n) :
    projEntry n ij A = A ij := rfl

def matMulCLM (n : ℕ) : HSpace n →L[ℝ] HSpace n →L[ℝ] HSpace n :=
  LinearMap.mkContinuous₂
    { toFun := fun A =>
        { toFun := fun B ij => ∑ s : Fin (n + 1), A (ij.1, s) * B (s, ij.2)
          map_add' := fun B₁ B₂ => by
            funext ij; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c B => by
            funext ij
            simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring }
      map_add' := fun A₁ A₂ => by
        refine LinearMap.ext fun B => funext fun ij => ?_
        change (∑ s : Fin (n + 1), (A₁ + A₂) (ij.1, s) * B (s, ij.2)) =
          (∑ s : Fin (n + 1), A₁ (ij.1, s) * B (s, ij.2)) +
          (∑ s : Fin (n + 1), A₂ (ij.1, s) * B (s, ij.2))
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        refine LinearMap.ext fun B => funext fun ij => ?_
        change (∑ s : Fin (n + 1), ((c : ℂ) * A (ij.1, s)) * B (s, ij.2)) =
          (c : ℂ) * ∑ s : Fin (n + 1), A (ij.1, s) * B (s, ij.2)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring }
    ((n + 1 : ℕ) : ℝ)
    (fun A B => by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ij => ?_
      change ‖∑ s : Fin (n + 1), A (ij.1, s) * B (s, ij.2)‖ ≤
        ((n + 1 : ℕ) : ℝ) * ‖A‖ * ‖B‖
      calc ‖∑ s : Fin (n + 1), A (ij.1, s) * B (s, ij.2)‖
          ≤ ∑ s : Fin (n + 1), ‖A (ij.1, s) * B (s, ij.2)‖ := norm_sum_le _ _
        _ ≤ ∑ _s : Fin (n + 1), ‖A‖ * ‖B‖ := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [norm_mul]
            exact mul_le_mul (norm_le_pi_norm A (ij.1, s)) (norm_le_pi_norm B (s, ij.2))
              (norm_nonneg _) (norm_nonneg _)
        _ = ((n + 1 : ℕ) : ℝ) * ‖A‖ * ‖B‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

@[simp]
theorem matMulCLM_apply {n : ℕ} (A B : HSpace n) (ij : Fin (n + 1) × Fin (n + 1)) :
    matMulCLM n A B ij = ∑ s : Fin (n + 1), A (ij.1, s) * B (s, ij.2) := rfl

theorem matMulCLM_assoc {n : ℕ} (A B C : HSpace n) :
    matMulCLM n (matMulCLM n A B) C = matMulCLM n A (matMulCLM n B C) := by
  funext ij
  simp only [matMulCLM_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

def matTraceCLM (n : ℕ) : HSpace n →L[ℝ] ℂ :=
  ∑ r : Fin (n + 1), projEntry n (r, r)

@[simp]
theorem matTraceCLM_apply {n : ℕ} (A : HSpace n) :
    matTraceCLM n A = ∑ r : Fin (n + 1), A (r, r) := by
  simp only [matTraceCLM, _root_.sum_apply, projEntry_apply]

theorem matTraceCLM_mul_comm {n : ℕ} (A B : HSpace n) :
    matTraceCLM n (matMulCLM n A B) = matTraceCLM n (matMulCLM n B A) := by
  simp only [matTraceCLM_apply, matMulCLM_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring

def ipC {n : ℕ} (u v : Fin (n + 1) → ℂ) : ℂ :=
  ∑ j : Fin (n + 1), u j * star (v j)

theorem ipC_smul_left {n : ℕ} (c : ℂ) (u v : Fin (n + 1) → ℂ) :
    ipC (c • u) v = c * ipC u v := by
  simp only [ipC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem ipC_smul_right {n : ℕ} (c : ℂ) (u v : Fin (n + 1) → ℂ) :
    ipC u (c • v) = star c * ipC u v := by
  simp only [ipC, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem ipC_conj_symm {n : ℕ} (u v : Fin (n + 1) → ℂ) :
    star (ipC u v) = ipC v u := by
  simp only [ipC, star_sum, star_mul', star_star, mul_comm]

theorem ipC_self_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) : ipC z z ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; exact hz (funext fun r => Classical.not_not.mp fun hr => h ⟨r, hr⟩)
  have hre : (ipC z z).re = ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    simp only [ipC, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0; rw [h0, Complex.zero_re] at hre; linarith

theorem projPt_idemp {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    matMulCLM n (projPt z) (projPt z) = projPt z := by
  have hs : ipC z z ≠ 0 := ipC_self_ne_zero hz
  funext ij
  simp only [matMulCLM_apply, projPt]
  change (∑ r : Fin (n + 1), (z ij.1 * star (z r) / ipC z z) * (z r * star (z ij.2) / ipC z z)) =
    z ij.1 * star (z ij.2) / ipC z z
  have hsum :
      (∑ r : Fin (n + 1), (z ij.1 * star (z r) / ipC z z) * (z r * star (z ij.2) / ipC z z)) =
      (z ij.1 * star (z ij.2) * ipC z z) / (ipC z z * ipC z z) := by
    simp only [ipC, div_mul_div_comm, ← Finset.sum_div, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ => by ring
  rw [hsum]
  field_simp [hs]

theorem projPt_smul_eq {n : ℕ} {z : Fin (n + 1) → ℂ} {c : ℂ} (hc : c ≠ 0) :
    projPt (c • z) = projPt z := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul]
  have hcc : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : (c * z ij.1) * star (c * z ij.2) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    rw [star_mul']; ring
  have hden : (∑ j : Fin (n + 1), (c * z j) * star (c * z j)) =
      (c * star c) * ∑ j : Fin (n + 1), z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [star_mul']; ring
  rw [hnum, hden, mul_div_mul_left _ _ hcc]

theorem hasFDerivAt_projPt_apply {n : ℕ} {z₀ : Fin (n + 1) → ℂ} (hz₀ : z₀ ≠ 0) :
    let s := ipC z₀ z₀
    ∀ w : Fin (n + 1) → ℂ, ∀ ij : Fin (n + 1) × Fin (n + 1),
      fderiv ℝ (projPt (n := n)) z₀ w ij =
        ((w ij.1 * star (z₀ ij.2) + z₀ ij.1 * star (w ij.2)) * s -
          z₀ ij.1 * star (z₀ ij.2) * (ipC w z₀ + ipC z₀ w)) / (s * s) := by
  intro s w ij
  have hs : s ≠ 0 := ipC_self_ne_zero hz₀
  have hcoord : ∀ r : Fin (n + 1), HasFDerivAt (fun z : Fin (n + 1) → ℂ => z r) (coordVec n r) z₀ :=
    fun r => (coordVec n r).hasFDerivAt
  have hconj : ∀ r : Fin (n + 1),
      HasFDerivAt (fun z : Fin (n + 1) → ℂ => star (z r))
        (Complex.conjCLE.toContinuousLinearMap.comp (coordVec n r)) z₀ :=
    fun r => Complex.conjCLE.hasFDerivAt.comp z₀ (hcoord r)
  have hnum : HasFDerivAt (fun z : Fin (n + 1) → ℂ => z ij.1 * star (z ij.2))
      (z₀ ij.1 • (Complex.conjCLE.toContinuousLinearMap.comp (coordVec n ij.2)) +
        star (z₀ ij.2) • coordVec n ij.1) z₀ :=
    (hcoord ij.1).mul (hconj ij.2)
  have hden : HasFDerivAt (fun z : Fin (n + 1) → ℂ => ipC z z)
      (∑ r : Fin (n + 1),
        (z₀ r • (Complex.conjCLE.toContinuousLinearMap.comp (coordVec n r)) +
          star (z₀ r) • coordVec n r)) z₀ := by
    have hsum := HasFDerivAt.sum (u := Finset.univ) (fun r _ => (hcoord r).mul (hconj r))
    have hfn : (∑ i : Fin (n + 1), (fun z : Fin (n + 1) → ℂ => z i) * fun z => star (z i)) =
        fun z => ipC z z := by
      funext z; simp [ipC, Finset.sum_apply]
    rwa [hfn] at hsum
  have hinv := (hasDerivAt_inv hs).hasFDerivAt.restrictScalars ℝ
  have hmul := hnum.mul (hinv.comp z₀ hden)
  have hfun : (fun z : Fin (n + 1) → ℂ => projPt z ij) =
      (fun z => z ij.1 * star (z ij.2)) * (fun y : ℂ => y⁻¹) ∘ (fun z => ipC z z) := by
    funext z; simp [projPt, ipC, div_eq_mul_inv]
  have hq : HasFDerivAt (fun z : Fin (n + 1) → ℂ => projPt z ij) _ z₀ := hfun ▸ hmul
  have hfd_pi : fderiv ℝ (projPt (n := n)) z₀ w ij = fderiv ℝ (fun z => projPt z ij) z₀ w := by
    have hdiff : DifferentiableAt ℝ (projPt (n := n)) z₀ :=
      differentiableAt_pi.mpr (TubularCore.differentiableAt_projPt_entry hz₀)
    have hev := (projEntry n ij).hasFDerivAt.comp z₀ hdiff.hasFDerivAt
    exact congrArg (fun L => L w) hev.fderiv.symm
  have hsum_split :
      (∑ r : Fin (n + 1), (z₀ r * star (w r) + star (z₀ r) * w r)) = ipC w z₀ + ipC z₀ w := by
    simp only [ipC, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring
  have hspan : ∀ (c z : ℂ),
      (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ z = z * c := fun _ _ => rfl
  rw [hfd_pi, hq.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    _root_.sum_apply, coordVec_apply, Complex.star_def, smul_eq_mul,
    Function.comp_apply]
  rw [hspan]
  change z₀ ij.1 * star (z₀ ij.2) *
      ((∑ x : Fin (n + 1), (z₀ x * star (w x) + star (z₀ x) * w x)) * -(s ^ 2)⁻¹) +
      s⁻¹ * (z₀ ij.1 * star (w ij.2) + star (z₀ ij.2) * w ij.1) = _
  rw [hsum_split]
  simp only [Complex.star_def]
  field_simp [hs]
  ring

theorem fderiv_projPt_orth {n : ℕ} {z₀ u : Fin (n + 1) → ℂ} (hz₀ : z₀ ≠ 0)
    (horth : ipC u z₀ = 0) (ij : Fin (n + 1) × Fin (n + 1)) :
    fderiv ℝ (projPt (n := n)) z₀ u ij =
      (u ij.1 * star (z₀ ij.2) + z₀ ij.1 * star (u ij.2)) / ipC z₀ z₀ := by
  have h := hasFDerivAt_projPt_apply hz₀ u ij
  have hstar : ipC z₀ u = 0 := by rw [← ipC_conj_symm, horth, star_zero]
  rw [h, horth, hstar, add_zero, mul_zero, sub_zero]
  have hs : ipC z₀ z₀ ≠ 0 := ipC_self_ne_zero hz₀
  field_simp [hs]

theorem fderiv_projPt_radial {n : ℕ} {z₀ : Fin (n + 1) → ℂ} (hz₀ : z₀ ≠ 0) (α : ℂ) :
    fderiv ℝ (projPt (n := n)) z₀ (α • z₀) = 0 := by
  funext ij
  rw [hasFDerivAt_projPt_apply hz₀ (α • z₀) ij, ipC_smul_left, ipC_smul_right]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul', Pi.zero_apply]
  ring

theorem trace_projPt_fderiv_orth {n : ℕ} {z₀ u₁ u₂ : Fin (n + 1) → ℂ} (hz₀ : z₀ ≠ 0)
    (h₁ : ipC u₁ z₀ = 0) (h₂ : ipC u₂ z₀ = 0) :
    matTraceCLM n (matMulCLM n (matMulCLM n (projPt z₀)
      (fderiv ℝ (projPt (n := n)) z₀ u₁))
      (fderiv ℝ (projPt (n := n)) z₀ u₂)) = ipC u₂ u₁ / ipC z₀ z₀ := by
  have hs : ipC z₀ z₀ ≠ 0 := ipC_self_ne_zero hz₀
  have h₁' : ipC z₀ u₁ = 0 := by rw [← ipC_conj_symm, h₁, star_zero]
  have hPA : ∀ ij : Fin (n + 1) × Fin (n + 1),
      matMulCLM n (projPt z₀) (fderiv ℝ (projPt (n := n)) z₀ u₁) ij =
        z₀ ij.1 * star (u₁ ij.2) / ipC z₀ z₀ := by
    intro ij
    simp only [matMulCLM_apply, projPt, fderiv_projPt_orth hz₀ h₁]
    change (∑ r : Fin (n + 1), (z₀ ij.1 * star (z₀ r) / ipC z₀ z₀) *
      ((u₁ r * star (z₀ ij.2) + z₀ r * star (u₁ ij.2)) / ipC z₀ z₀)) =
      z₀ ij.1 * star (u₁ ij.2) / ipC z₀ z₀
    have hsum :
        (∑ r : Fin (n + 1), (z₀ ij.1 * star (z₀ r) / ipC z₀ z₀) *
          ((u₁ r * star (z₀ ij.2) + z₀ r * star (u₁ ij.2)) / ipC z₀ z₀)) =
        (z₀ ij.1 * star (z₀ ij.2) * ipC u₁ z₀ + z₀ ij.1 * star (u₁ ij.2) * ipC z₀ z₀) /
          (ipC z₀ z₀ * ipC z₀ z₀) := by
      simp only [ipC, div_mul_div_comm, ← Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsum, h₁, mul_zero, zero_add]
    field_simp [hs]
  have hPAB : ∀ r : Fin (n + 1),
      matMulCLM n (matMulCLM n (projPt z₀) (fderiv ℝ (projPt (n := n)) z₀ u₁))
        (fderiv ℝ (projPt (n := n)) z₀ u₂) (r, r) =
      z₀ r * star (z₀ r) * ipC u₂ u₁ / (ipC z₀ z₀ * ipC z₀ z₀) := by
    intro r
    simp only [matMulCLM_apply, hPA, fderiv_projPt_orth hz₀ h₂]
    have hsum :
        (∑ t : Fin (n + 1), (z₀ r * star (u₁ t) / ipC z₀ z₀) *
          ((u₂ t * star (z₀ r) + z₀ t * star (u₂ r)) / ipC z₀ z₀)) =
        (z₀ r * star (z₀ r) * ipC u₂ u₁ + z₀ r * star (u₂ r) * ipC z₀ u₁) /
          (ipC z₀ z₀ * ipC z₀ z₀) := by
      simp only [ipC, div_mul_div_comm, ← Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsum, h₁', mul_zero, add_zero]
  simp only [matTraceCLM_apply, hPAB, ← Finset.sum_div, ← Finset.sum_mul]
  change ipC z₀ z₀ * ipC u₂ u₁ / (ipC z₀ z₀ * ipC z₀ z₀) = ipC u₂ u₁ / ipC z₀ z₀
  field_simp [hs]

theorem trace_projPt_fderiv_rotate {n : ℕ} {z₀ w₁ w₂ : Fin (n + 1) → ℂ} (hz₀ : z₀ ≠ 0)
    {z : ℂ} (hz : ‖z‖ = 1) :
    matTraceCLM n (matMulCLM n (matMulCLM n (projPt z₀)
      (fderiv ℝ (projPt (n := n)) z₀ (z • w₁)))
      (fderiv ℝ (projPt (n := n)) z₀ (z • w₂))) =
    matTraceCLM n (matMulCLM n (matMulCLM n (projPt z₀)
      (fderiv ℝ (projPt (n := n)) z₀ w₁))
      (fderiv ℝ (projPt (n := n)) z₀ w₂)) := by
  let α₁ : ℂ := ipC w₁ z₀ / ipC z₀ z₀
  let α₂ : ℂ := ipC w₂ z₀ / ipC z₀ z₀
  let u₁ : Fin (n + 1) → ℂ := w₁ - α₁ • z₀
  let u₂ : Fin (n + 1) → ℂ := w₂ - α₂ • z₀
  have hs : ipC z₀ z₀ ≠ 0 := ipC_self_ne_zero hz₀
  have hu₁ : ipC u₁ z₀ = 0 := by
    have hsub : ipC (w₁ - α₁ • z₀) z₀ = ipC w₁ z₀ - ipC (α₁ • z₀) z₀ := by
      simp only [ipC, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    change ipC (w₁ - α₁ • z₀) z₀ = 0
    rw [hsub, ipC_smul_left]; dsimp only [α₁]; field_simp [hs]; ring
  have hu₂ : ipC u₂ z₀ = 0 := by
    have hsub : ipC (w₂ - α₂ • z₀) z₀ = ipC w₂ z₀ - ipC (α₂ • z₀) z₀ := by
      simp only [ipC, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    change ipC (w₂ - α₂ • z₀) z₀ = 0
    rw [hsub, ipC_smul_left]; dsimp only [α₂]; field_simp [hs]; ring
  have hzu₁ : ipC (z • u₁) z₀ = 0 := by rw [ipC_smul_left, hu₁, mul_zero]
  have hzu₂ : ipC (z • u₂) z₀ = 0 := by rw [ipC_smul_left, hu₂, mul_zero]
  have hfd_w₁ : fderiv ℝ (projPt (n := n)) z₀ w₁ = fderiv ℝ (projPt (n := n)) z₀ u₁ := by
    have hdecomp : w₁ = u₁ + α₁ • z₀ := by funext j; simp [u₁]
    conv_lhs => rw [hdecomp]
    rw [map_add, fderiv_projPt_radial hz₀, add_zero]
  have hfd_w₂ : fderiv ℝ (projPt (n := n)) z₀ w₂ = fderiv ℝ (projPt (n := n)) z₀ u₂ := by
    have hdecomp : w₂ = u₂ + α₂ • z₀ := by funext j; simp [u₂]
    conv_lhs => rw [hdecomp]
    rw [map_add, fderiv_projPt_radial hz₀, add_zero]
  have hfd_zw₁ : fderiv ℝ (projPt (n := n)) z₀ (z • w₁) = fderiv ℝ (projPt (n := n)) z₀ (z • u₁) := by
    have hdecomp : z • w₁ = z • u₁ + (z * α₁) • z₀ := by funext j; simp [u₁]; ring
    conv_lhs => rw [hdecomp]
    rw [map_add, fderiv_projPt_radial hz₀, add_zero]
  have hfd_zw₂ : fderiv ℝ (projPt (n := n)) z₀ (z • w₂) = fderiv ℝ (projPt (n := n)) z₀ (z • u₂) := by
    have hdecomp : z • w₂ = z • u₂ + (z * α₂) • z₀ := by funext j; simp [u₂]; ring
    conv_lhs => rw [hdecomp]
    rw [map_add, fderiv_projPt_radial hz₀, add_zero]
  rw [hfd_zw₁, hfd_zw₂, hfd_w₁, hfd_w₂,
    trace_projPt_fderiv_orth hz₀ hzu₁ hzu₂,
    trace_projPt_fderiv_orth hz₀ hu₁ hu₂]
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  rw [ipC_smul_left, ipC_smul_right, ← mul_assoc, hzz, one_mul]

/-- Every tangent vector `X = fderiv ℝ projPt z₀ w` satisfies `P X + X P = X` and `P X P = 0`. -/
theorem projPt_tangent_triple_trace_zero {n : ℕ} {z₀ w₁ w₂ w₃ : Fin (n + 1) → ℂ} (hz₀ : z₀ ≠ 0) :
    matTraceCLM n (matMulCLM n (matMulCLM n
      (fderiv ℝ (projPt (n := n)) z₀ w₃)
      (fderiv ℝ (projPt (n := n)) z₀ w₁))
      (fderiv ℝ (projPt (n := n)) z₀ w₂)) = 0 := by
  let P := projPt z₀
  have hPP : matMulCLM n P P = P := projPt_idemp hz₀
  have hdiff_idemp : ∀ w, matMulCLM n P (fderiv ℝ (projPt (n := n)) z₀ w) +
      matMulCLM n (fderiv ℝ (projPt (n := n)) z₀ w) P = fderiv ℝ (projPt (n := n)) z₀ w := by
    intro w
    have hdiff_p : DifferentiableAt ℝ (projPt (n := n)) z₀ :=
      differentiableAt_pi.mpr (TubularCore.differentiableAt_projPt_entry hz₀)
    have hsq_eq : (fun z => matMulCLM n (projPt z) (projPt z)) =ᶠ[𝓝 z₀] (projPt (n := n)) := by
      filter_upwards [isOpen_ne.mem_nhds hz₀] with z hz
      exact projPt_idemp hz
    have hfd_sq := ((matMulCLM n).hasFDerivAt.comp z₀ hdiff_p.hasFDerivAt).clm_apply hdiff_p.hasFDerivAt
    have hEq := (hfd_sq.congr_of_eventuallyEq hsq_eq.symm).unique hdiff_p.hasFDerivAt
    have hvw := congrArg (fun L => L w) hEq
    simpa [P, add_comm] using hvw
  have hPXP : ∀ X, matMulCLM n P X + matMulCLM n X P = X →
      matMulCLM n (matMulCLM n P X) P = 0 := by
    intro X hX
    have h1 := congrArg (fun M => matMulCLM n (matMulCLM n P M) P) hX
    simp only [map_add, _root_.add_apply] at h1
    have h2 : matMulCLM n (matMulCLM n P (matMulCLM n P X)) P = matMulCLM n (matMulCLM n P X) P := by
      rw [← matMulCLM_assoc P P X, hPP]
    have h3 : matMulCLM n (matMulCLM n P (matMulCLM n X P)) P = matMulCLM n (matMulCLM n P X) P := by
      rw [← matMulCLM_assoc P X P, matMulCLM_assoc (matMulCLM n P X) P P, hPP]
    rw [h2, h3] at h1
    have h0 : matMulCLM n (matMulCLM n P X) P + matMulCLM n (matMulCLM n P X) P -
        matMulCLM n (matMulCLM n P X) P = 0 := by rw [h1, sub_self]
    simpa only [add_sub_cancel_right] using h0
  let A := fderiv ℝ (projPt (n := n)) z₀ w₁
  let B := fderiv ℝ (projPt (n := n)) z₀ w₂
  let C := fderiv ℝ (projPt (n := n)) z₀ w₃
  have hA := hdiff_idemp w₁; have hB := hdiff_idemp w₂; have hC := hdiff_idemp w₃
  have hPAP := hPXP A hA; have hPBP := hPXP B hB; have hPCP := hPXP C hC
  have htr_zero : ∀ X Y Z,
      matMulCLM n P Y + matMulCLM n Y P = Y →
      matMulCLM n (matMulCLM n P X) P = 0 →
      matMulCLM n (matMulCLM n P Z) P = 0 →
      matTraceCLM n (matMulCLM n (matMulCLM n (matMulCLM n P X) Y) Z) = 0 := by
    intro X Y Z hY hPX hPZ
    have hcyc : matTraceCLM n (matMulCLM n (matMulCLM n (matMulCLM n P X) Y) Z) =
        matTraceCLM n (matMulCLM n (matMulCLM n (matMulCLM n (matMulCLM n P X) Y) Z) P) := by
      conv_rhs => rw [matTraceCLM_mul_comm]
      congr 1
      rw [← matMulCLM_assoc P, ← matMulCLM_assoc P, ← matMulCLM_assoc P P X, hPP]
    rw [hcyc]
    have hsplit : matMulCLM n (matMulCLM n (matMulCLM n (matMulCLM n P X) Y) Z) P =
        matMulCLM n (matMulCLM n (matMulCLM n (matMulCLM n P X) (matMulCLM n P Y)) Z) P +
        matMulCLM n (matMulCLM n (matMulCLM n (matMulCLM n P X) (matMulCLM n Y P)) Z) P := by
      conv_lhs => rw [← hY]
      simp [map_add]
    have h1 : matMulCLM n (matMulCLM n P X) (matMulCLM n P Y) = 0 := by
      rw [← matMulCLM_assoc (matMulCLM n P X) P Y, hPX]; simp
    have h2 : matMulCLM n (matMulCLM n (matMulCLM n (matMulCLM n P X) (matMulCLM n Y P)) Z) P = 0 := by
      simp only [matMulCLM_assoc]
      have hPZP' : matMulCLM n P (matMulCLM n Z P) = 0 := by
        rwa [← matMulCLM_assoc P Z P]
      simp [hPZP']
    rw [hsplit, h1]; simp [h2]
  have h1 := htr_zero C A B hA hPCP hPBP
  have h2 := htr_zero A B C hB hPAP hPCP
  calc
    matTraceCLM n (matMulCLM n (matMulCLM n C A) B)
        = matTraceCLM n (matMulCLM n (matMulCLM n (matMulCLM n P C + matMulCLM n C P) A) B) := by
          rw [hC]
    _ = matTraceCLM n (matMulCLM n (matMulCLM n (matMulCLM n P C) A) B) +
          matTraceCLM n (matMulCLM n (matMulCLM n (matMulCLM n C P) A) B) := by
          simp [map_add]
    _ = 0 + matTraceCLM n (matMulCLM n (matMulCLM n (matMulCLM n P A) B) C) := by
          rw [h1]; congr 1
          rw [matMulCLM_assoc C P A, matMulCLM_assoc C (matMulCLM n P A) B,
            matTraceCLM_mul_comm C]
    _ = 0 := by rw [zero_add, h2]

/-! ### Bilinear Wedge Operator `wedgeOp` and Recursive `fsForm` (Normed CLM Construction) -/

def csmulAlt (n m : ℕ) :
    (HSpace n [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ] ℂ →L[ℝ] (HSpace n [⋀^Fin m]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous₂
    { toFun := fun η =>
        { toFun := fun c => c • η
          map_add' := fun c₁ c₂ => by
            ext v; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
              smul_eq_mul, add_mul]
          map_smul' := fun r c => by
            ext v; simp only [ContinuousAlternatingMap.smul_apply, RingHom.id_apply,
              Complex.real_smul, smul_eq_mul, mul_assoc] }
      map_add' := fun η₁ η₂ => by
        ext c v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, mul_add]
      map_smul' := fun r η => by
        ext c v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          RingHom.id_apply, ContinuousAlternatingMap.smul_apply,
          Complex.real_smul, smul_eq_mul]; ring }
    1
    (fun η c => by
      simp only [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      exact (opNorm_le_bound _ (by positivity) fun v => by
        calc ‖(c • η) v‖ = ‖c‖ * ‖η v‖ := by
                simp only [ContinuousAlternatingMap.smul_apply, norm_smul]
          _ ≤ ‖c‖ * (‖η‖ * ∏ i : Fin m, ‖v i‖) :=
                mul_le_mul_of_nonneg_left (le_opNorm η v) (norm_nonneg c)
          _ = ‖η‖ * ‖c‖ * ∏ i : Fin m, ‖v i‖ := by ring))

@[simp]
theorem csmulAlt_apply {n m : ℕ} (η : HSpace n [⋀^Fin m]→L[ℝ] ℂ) (c : ℂ) :
    csmulAlt n m η c = c • η := rfl

def wedgeOp (n m : ℕ) :
    (HSpace n →L[ℝ] HSpace n →L[ℝ] ℂ) →L[ℝ]
      (HSpace n [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ]
        (HSpace n [⋀^Fin (m + 2)]→L[ℝ] ℂ) :=
  let alt1 := alternatizeUncurryFinCLM (n := m) ℝ (HSpace n) ℂ
  let alt2 := alternatizeUncurryFinCLM (n := m + 1) ℝ (HSpace n) ℂ
  let c1 := ContinuousLinearMap.compL ℝ (HSpace n) ℂ (HSpace n [⋀^Fin m]→L[ℝ] ℂ)
  let c2 := ContinuousLinearMap.compL ℝ (HSpace n) (HSpace n →L[ℝ] ℂ)
    (HSpace n [⋀^Fin (m + 1)]→L[ℝ] ℂ)
  -- step1 : E →L[ℝ] (H →L[ℝ] ℂ) →L[ℝ] F
  let step1 := (ContinuousLinearMap.compL ℝ (HSpace n →L[ℝ] ℂ)
    (HSpace n →L[ℝ] (HSpace n [⋀^Fin m]→L[ℝ] ℂ))
    (HSpace n [⋀^Fin (m + 1)]→L[ℝ] ℂ) alt1).comp (c1.comp (csmulAlt n m))
  -- step2 : E →L[ℝ] (H →L[ℝ] H →L[ℝ] ℂ) →L[ℝ] (H →L[ℝ] F)
  let step2 := c2.comp step1
  -- step3 : E →L[ℝ] (H →L[ℝ] H →L[ℝ] ℂ) →L[ℝ] G
  let step3 := (ContinuousLinearMap.compL ℝ (HSpace n →L[ℝ] HSpace n →L[ℝ] ℂ)
    (HSpace n →L[ℝ] (HSpace n [⋀^Fin (m + 1)]→L[ℝ] ℂ))
    (HSpace n [⋀^Fin (m + 2)]→L[ℝ] ℂ) alt2).comp step2
  step3.flip

theorem wedgeOp_apply {n m : ℕ}
    (β : HSpace n →L[ℝ] HSpace n →L[ℝ] ℂ)
    (η : HSpace n [⋀^Fin m]→L[ℝ] ℂ)
    (v : Fin (m + 2) → HSpace n) :
    wedgeOp n m β η v =
      ∑ b : Fin (m + 2), (-1 : ℤ) ^ b.val •
        ∑ a : Fin (m + 1), (-1 : ℤ) ^ a.val •
          (β (v b) (b.removeNth v a) • η (a.removeNth (b.removeNth v))) := by
  simp only [wedgeOp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, csmulAlt_apply,
    alternatizeUncurryFinCLM_apply, alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.smul_apply]

def fsCoeff : ℂ := Complex.I / (2 * (Real.pi : ℂ))

/-- Continuous trilinear form `(P, B, A) ↦ (i / (2π)) Tr(P A B)` built via `compL`/`flip`. -/
def fsPairCLM (n : ℕ) : HSpace n →L[ℝ] HSpace n →L[ℝ] HSpace n →L[ℝ] ℂ :=
  let trS : HSpace n →L[ℝ] ℂ := ((ContinuousLinearMap.mul ℝ ℂ) fsCoeff).comp (matTraceCLM n)
  let cAB := ContinuousLinearMap.compL ℝ (HSpace n) (HSpace n) ℂ
  let mR : HSpace n →L[ℝ] HSpace n →L[ℝ] ℂ := cAB trS |>.comp (matMulCLM n)
  let mFlip : HSpace n →L[ℝ] (HSpace n →L[ℝ] HSpace n) →L[ℝ] (HSpace n →L[ℝ] ℂ) :=
    cAB.comp mR.flip
  mFlip.flip.comp (matMulCLM n)

@[simp]
theorem fsPairCLM_apply {n : ℕ} (P B A : HSpace n) :
    fsPairCLM n P B A = fsCoeff * matTraceCLM n (matMulCLM n (matMulCLM n P A) B) := by
  simp only [fsPairCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.mul_apply']

def fsForm (n : ℕ) : ∀ k : ℕ, AmbientForm (HSpace n) (2 * k)
  | 0 => fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0) (1 : ℂ)
  | k + 1 => fun P => wedgeOp n (2 * k) (fsPairCLM n P) (fsForm n k P)

theorem fsForm_contDiff (n : ℕ) : ∀ (k r : ℕ), ContDiff ℝ r (fsForm n k)
  | 0, _ => contDiff_const
  | k + 1, r => by
    let op : HSpace n →L[ℝ] (HSpace n [⋀^Fin (2 * k)]→L[ℝ] ℂ) →L[ℝ]
        (HSpace n [⋀^Fin (2 * k + 2)]→L[ℝ] ℂ) :=
      (wedgeOp n (2 * k)).comp (fsPairCLM n)
    change ContDiff ℝ r (fun P => op P (fsForm n k P))
    exact op.contDiff.clm_apply (fsForm_contDiff n k r)

/-! ### Double `removeNth` Alternation Identity (Explicit Involution) -/

private theorem double_removeNth_swap {k : ℕ} {α M : Type*} [AddCommGroup M]
    (w : Fin (k + 2) → α) (g : α → α → (Fin k → α) → M) :
    (∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val •
      ∑ j : Fin (k + 1), (-1 : ℤ) ^ j.val •
        g (w i) (i.removeNth w j) (j.removeNth (i.removeNth w))) =
    -(∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val •
      ∑ j : Fin (k + 1), (-1 : ℤ) ^ j.val •
        g (i.removeNth w j) (w i) (j.removeNth (i.removeNth w))) := by
  let inv : Fin (k + 2) × Fin (k + 1) → Fin (k + 2) × Fin (k + 1) := fun p =>
    if h : p.2.val < p.1.val then
      (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩)
    else
      (⟨p.2.val + 1, by omega⟩, ⟨p.1.val, by omega⟩)
  have hinv_invol : ∀ p : Fin (k + 2) × Fin (k + 1), inv (inv p) = p := by
    rintro ⟨i, j⟩
    dsimp only [inv]
    by_cases h : j.val < i.val
    · rw [dif_pos h]; dsimp only; rw [dif_neg (by omega)]
      exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
    · rw [dif_neg h]; dsimp only; rw [dif_pos (by omega)]
      exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  have hval_succAbove : ∀ {m : ℕ} (i : Fin (m + 1)) (j : Fin m),
      (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
    intro m i j
    by_cases h : j.val < i.val
    · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < i from h)]; rfl
    · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (show i ≤ j.castSucc from not_lt.mp h)]; rfl
  have hfst : ∀ p : Fin (k + 2) × Fin (k + 1), (inv p).1 = p.1.succAbove p.2 := by
    rintro ⟨i, j⟩; ext; dsimp only [inv]; rw [hval_succAbove]
    by_cases h : j.val < i.val <;> simp [h]
  have hpair_apply : ∀ p : Fin (k + 2) × Fin (k + 1),
      (inv p).1.succAbove (inv p).2 = p.1 := by
    intro p; rw [← hfst (inv p), hinv_invol p]
  have hpair_rem : ∀ p : Fin (k + 2) × Fin (k + 1),
      (inv p).2.removeNth ((inv p).1.removeNth w) = p.2.removeNth (p.1.removeNth w) := by
    rintro ⟨i, j⟩
    funext r
    simp only [Fin.removeNth]
    congr 1
    ext
    dsimp only [inv]
    by_cases h : j.val < i.val
    · rw [dif_pos h]; dsimp only
      repeat rw [hval_succAbove]
      dsimp only
      split_ifs <;> omega
    · rw [dif_neg h]; dsimp only
      repeat rw [hval_succAbove]
      dsimp only
      split_ifs <;> omega
  have hsign : ∀ p : Fin (k + 2) × Fin (k + 1),
      (-1 : ℤ) ^ (inv p).1.val * (-1 : ℤ) ^ (inv p).2.val =
        -((-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val) := by
    rintro ⟨i, j⟩
    rw [← pow_add, ← pow_add]
    dsimp only [inv]
    by_cases h : j.val < i.val
    · rw [dif_pos h]; dsimp only
      have he : j.val + (i.val - 1) + 1 = i.val + j.val := by omega
      rw [← he, pow_succ]; ring
    · rw [dif_neg h]; dsimp only
      have he : j.val + 1 + i.val = i.val + j.val + 1 := by omega
      rw [he, pow_succ]; ring
  rw [← Finset.sum_neg_distrib]
  simp_rw [Finset.smul_sum, ← Finset.sum_neg_distrib, ← Fintype.sum_prod_type']
  refine Finset.sum_nbij inv (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro p₁ _ p₂ _ h
    have := congrArg inv h; rwa [hinv_invol, hinv_invol] at this
  · intro q _; exact ⟨inv q, Finset.mem_univ _, hinv_invol q⟩
  · intro p _
    have hr := hpair_rem p
    rw [smul_smul, smul_smul, hsign p, neg_smul, neg_neg, hr]
    simp only [Fin.removeNth]
    rw [hpair_apply p, hfst p]

private theorem fsForm_extDeriv_step {n m : ℕ}
    (η : AmbientForm (HSpace n) m) (hη_sm : ∀ r : ℕ, ContDiff ℝ r η)
    {z₀ : Fin (n + 1) → ℂ} (hz₀ : z₀ ≠ 0)
    (v : Fin (m + 3) → Fin (n + 1) → ℂ)
    (hIH : ∀ u : Fin (m + 1) → Fin (n + 1) → ℂ,
      extDeriv η (projPt z₀) (fun i => fderiv ℝ (projPt (n := n)) z₀ (u i)) = 0) :
    extDeriv (fun P => wedgeOp n m (fsPairCLM n P) (η P)) (projPt z₀)
      (fun i => fderiv ℝ (projPt (n := n)) z₀ (v i)) = 0 := by
  let P := projPt z₀
  let D := fderiv ℝ (projPt (n := n)) z₀
  let w : Fin (m + 3) → HSpace n := fun i => D (v i)
  let op : HSpace n →L[ℝ] (HSpace n [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ]
      (HSpace n [⋀^Fin (m + 2)]→L[ℝ] ℂ) := (wedgeOp n m).comp (fsPairCLM n)
  have hω_diff : DifferentiableAt ℝ (fun Q => wedgeOp n m (fsPairCLM n Q) (η Q)) P := by
    change DifferentiableAt ℝ (fun Q => op Q (η Q)) P
    exact ((op.contDiff (n := (1 : ℕ))).clm_apply (hη_sm 1)).differentiable one_ne_zero P
  have h2 : DifferentiableAt ℝ η P :=
    (hη_sm 1).differentiable one_ne_zero P
  have hfd_pair : ∀ (B A : HSpace n),
      HasFDerivAt (fun Q : HSpace n => fsPairCLM n Q B A)
        (∑ r : Fin (n + 1), ∑ t : Fin (n + 1), ∑ s : Fin (n + 1),
          (fsCoeff * (A (t, s) * B (s, r))) • projEntry n (r, t)) P := by
    intro B A
    have hfun : (fun Q : HSpace n => fsPairCLM n Q B A) =
        fun Q => ∑ r : Fin (n + 1), ∑ t : Fin (n + 1), ∑ s : Fin (n + 1),
          (fsCoeff * (A (t, s) * B (s, r))) * Q (r, t) := by
      funext Q
      simp only [fsPairCLM_apply, matTraceCLM_apply, matMulCLM_apply, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hfun]
    have hterm : ∀ (r t s : Fin (n + 1)),
        HasFDerivAt (fun Q : HSpace n => (fsCoeff * (A (t, s) * B (s, r))) * Q (r, t))
          ((fsCoeff * (A (t, s) * B (s, r))) • projEntry n (r, t)) P :=
      fun r t s => ((projEntry n (r, t)).hasFDerivAt).const_mul _
    exact HasFDerivAt.fun_sum fun r _ =>
      HasFDerivAt.fun_sum fun t _ =>
        HasFDerivAt.fun_sum fun s _ => hterm r t s
  have hfd_pair_apply : ∀ (B A X : HSpace n),
      (∑ r : Fin (n + 1), ∑ t : Fin (n + 1), ∑ s : Fin (n + 1),
        (fsCoeff * (A (t, s) * B (s, r))) • projEntry n (r, t)) X = fsPairCLM n X B A := by
    intro B A X
    simp only [_root_.sum_apply, _root_.smul_apply, projEntry_apply, smul_eq_mul,
      fsPairCLM_apply, matTraceCLM_apply, matMulCLM_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
  have hfd_η_at : ∀ (u₀ : Fin m → HSpace n),
      DifferentiableAt ℝ (fun Q : HSpace n => η Q u₀) P ∧
      ∀ X : HSpace n, fderiv ℝ (fun Q : HSpace n => η Q u₀) P X = fderiv ℝ η P X u₀ := by
    intro u₀
    refine ⟨h2.continuousAlternatingMap_apply (fun _ => differentiableAt_const _), fun X => ?_⟩
    rw [fderiv_continuousAlternatingMap_apply_apply h2 (fun _ => differentiableAt_const _) X]
    have hzero : (∑ b : Fin m, (η P) (Function.update u₀ b (fderiv ℝ (fun _ : HSpace n => u₀ b) P X))) = 0 := by
      apply Finset.sum_eq_zero; intro b _
      rw [fderiv_const_apply]
      exact (η P).map_coord_zero b (Function.update_self b 0 u₀)
    rw [hzero, add_zero]
  have hfd_eval : ∀ (X : HSpace n) (u : Fin (m + 2) → HSpace n),
      fderiv ℝ (fun Q => wedgeOp n m (fsPairCLM n Q) (η Q) u) P X =
        wedgeOp n m (fsPairCLM n X) (η P) u +
        wedgeOp n m (fsPairCLM n P) (fderiv ℝ η P X) u := by
    intro X u
    have hfun : (fun Q : HSpace n => wedgeOp n m (fsPairCLM n Q) (η Q) u) =
        fun Q => ∑ b : Fin (m + 2), ∑ a : Fin (m + 1),
          (((-1 : ℤ) ^ b.val * (-1 : ℤ) ^ a.val : ℤ) : ℂ) *
            (fsPairCLM n Q (u b) (b.removeNth u a) * η Q (a.removeNth (b.removeNth u))) := by
      funext Q
      rw [wedgeOp_apply]
      simp_rw [Finset.smul_sum, smul_smul, zsmul_eq_mul, smul_eq_mul]
    rw [hfun]
    have hba : ∀ (b : Fin (m + 2)) (a : Fin (m + 1)),
        HasFDerivAt
          (fun Q : HSpace n =>
            (((-1 : ℤ) ^ b.val * (-1 : ℤ) ^ a.val : ℤ) : ℂ) *
              (fsPairCLM n Q (u b) (b.removeNth u a) * η Q (a.removeNth (b.removeNth u))))
          ((((-1 : ℤ) ^ b.val * (-1 : ℤ) ^ a.val : ℤ) : ℂ) •
            (fsPairCLM n P (u b) (b.removeNth u a) •
              fderiv ℝ (fun Q : HSpace n => η Q (a.removeNth (b.removeNth u))) P +
             η P (a.removeNth (b.removeNth u)) •
              (∑ r : Fin (n + 1), ∑ t : Fin (n + 1), ∑ s : Fin (n + 1),
                (fsCoeff * ((b.removeNth u a) (t, s) * (u b) (s, r))) • projEntry n (r, t)))) P := by
      intro b a
      exact ((hfd_pair (u b) (b.removeNth u a)).mul (hfd_η_at _).1.hasFDerivAt).const_mul _
    have htot := HasFDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => hba b a
    rw [htot.fderiv, wedgeOp_apply, wedgeOp_apply, ← Finset.sum_add_distrib, _root_.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, _root_.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [_root_.smul_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      (hfd_η_at _).2 X, hfd_pair_apply (u b) (b.removeNth u a) X]
    simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    ring
  rw [extDeriv_apply hω_diff w]
  have hsplit :
      (∑ c : Fin (m + 3), (-1 : ℤ) ^ c.val •
        fderiv ℝ (fun Q => wedgeOp n m (fsPairCLM n Q) (η Q) (c.removeNth w)) P (w c)) =
      (∑ c : Fin (m + 3), (-1 : ℤ) ^ c.val •
        wedgeOp n m (fsPairCLM n (w c)) (η P) (c.removeNth w)) +
      (∑ c : Fin (m + 3), (-1 : ℤ) ^ c.val •
        wedgeOp n m (fsPairCLM n P) (fderiv ℝ η P (w c)) (c.removeNth w)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hfd_eval (w c) (c.removeNth w), smul_add]
  rw [hsplit]
  have hterm1 : (∑ c : Fin (m + 3), (-1 : ℤ) ^ c.val •
      wedgeOp n m (fsPairCLM n (w c)) (η P) (c.removeNth w)) = 0 := by
    apply Finset.sum_eq_zero; intro c _
    rw [wedgeOp_apply]
    have hinner : ∀ b : Fin (m + 2), ∀ a : Fin (m + 1),
        fsPairCLM n (w c) (c.removeNth w b) (b.removeNth (c.removeNth w) a) = 0 := by
      intro b a
      simp only [fsPairCLM_apply, w, Fin.removeNth]
      rw [projPt_tangent_triple_trace_zero hz₀, mul_zero]
    simp [hinner]
  have hterm2 : (∑ c : Fin (m + 3), (-1 : ℤ) ^ c.val •
      wedgeOp n m (fsPairCLM n P) (fderiv ℝ η P (w c)) (c.removeNth w)) = 0 := by
    simp_rw [wedgeOp_apply]
    have step1 := double_removeNth_swap (k := m + 1) w
      (fun xc xb rest =>
        ∑ a : Fin (m + 1), (-1 : ℤ) ^ a.val •
          (fsPairCLM n P xb (rest a) • fderiv ℝ η P xc (a.removeNth rest)))
    rw [step1, neg_eq_zero]
    apply Finset.sum_eq_zero; intro B _
    simp only [smul_eq_zero]
    right
    let w1 := B.removeNth w
    have step2 := double_removeNth_swap (k := m) w1
      (fun xc xa rest =>
        fsPairCLM n P (w B) xa • fderiv ℝ η P xc rest)
    rw [step2, neg_eq_zero]
    apply Finset.sum_eq_zero; intro A _
    simp only [smul_eq_zero]
    right
    have hfac :
        (∑ C : Fin (m + 1), (-1 : ℤ) ^ C.val •
          (fsPairCLM n P (w B) (w1 A) •
            fderiv ℝ η P (A.removeNth w1 C) (C.removeNth (A.removeNth w1)))) =
        fsPairCLM n P (w B) (w1 A) •
          extDeriv η P (A.removeNth w1) := by
      rw [extDeriv_apply h2 (A.removeNth w1), Finset.smul_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [(hfd_η_at (C.removeNth (A.removeNth w1))).2 (A.removeNth w1 C), smul_comm]
    rw [hfac]
    have hrest : A.removeNth w1 = fun i => D (A.removeNth (B.removeNth v) i) := by
      funext i; rfl
    rw [hrest, hIH (A.removeNth (B.removeNth v)), smul_zero]
  rw [hterm1, hterm2, add_zero]

theorem fsForm_extDeriv_on_projPt_zero (n : ℕ) : ∀ (k : ℕ) {z₀ : Fin (n + 1) → ℂ},
    z₀ ≠ 0 → ∀ v : Fin (2 * k + 1) → Fin (n + 1) → ℂ,
      extDeriv (fsForm n k) (projPt z₀) (fun i => fderiv ℝ (projPt (n := n)) z₀ (v i)) = 0
  | 0, _, _, _ => by
    change extDeriv (fun _ : HSpace n => constOfIsEmpty ℝ (HSpace n) (Fin 0) (1 : ℂ)) _ _ = 0
    rw [extDeriv_apply]
    · simp
    · exact differentiableAt_const _
  | k + 1, z₀, hz₀, v =>
    fsForm_extDeriv_step (fsForm n k) (fsForm_contDiff n k) hz₀ v
      (fsForm_extDeriv_on_projPt_zero n k hz₀)

theorem fsForm_type_and_closed (n : ℕ) : ∀ (k : ℕ) {d : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n + 1) → ℂ)},
    HolLiftInto X U g → ∀ x ∈ U,
      let a := fun y => projPt (g y)
      let D := fderiv ℝ a x
      (∀ v, extDeriv (fsForm n k) (a x) (D ∘ v) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v,
        fsForm n k (a x) (fun i => D (z • v i)) =
          z ^ k * star z ^ k * fsForm n k (a x) (D ∘ v)
  | 0, _, _, _, _, _, _, _ => by
    refine ⟨fun _ => ?_, fun _ _ _ => by simp [fsForm]⟩
    change extDeriv (fun _ : HSpace n => constOfIsEmpty ℝ (HSpace n) (Fin 0) (1 : ℂ)) _ _ = 0
    rw [extDeriv_apply]
    · simp
    · exact differentiableAt_const _
  | k + 1, d, X, U, g, hHol, x, hx => by
    have hgx_ne : g x ≠ 0 := (hHol.2.2 x hx).1
    have hg_cd : DifferentiableAt ℂ g x := hHol.2.1.differentiableAt (hHol.1.mem_nhds hx)
    have hfd_chain : ∀ u : HChartSpace d,
        fderiv ℝ (fun y => projPt (g y)) x u =
          fderiv ℝ (projPt (n := n)) (g x) (fderiv ℂ g x u) := by
      intro u
      have hp : DifferentiableAt ℝ (projPt (n := n)) (g x) :=
        differentiableAt_pi.mpr (TubularCore.differentiableAt_projPt_entry hgx_ne)
      have hcomp := hp.hasFDerivAt.comp x (hg_cd.hasFDerivAt.restrictScalars ℝ)
      exact congrArg (fun L => L u) hcomp.fderiv
    refine ⟨?_, ?_⟩
    · intro v
      have hfn : (fderiv ℝ (fun y => projPt (g y)) x ∘ v) =
          fun i => fderiv ℝ (projPt (n := n)) (g x) (fderiv ℂ g x (v i)) := by
        funext i; exact hfd_chain (v i)
      rw [hfn]
      exact fsForm_extDeriv_on_projPt_zero n (k + 1) hgx_ne (fun i => fderiv ℂ g x (v i))
    · intro z hz v
      have hzz : z * star z = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
      have hIH := (fsForm_type_and_closed n k hHol x hx).2 z hz
      change wedgeOp n (2 * k) (fsPairCLM n (projPt (g x))) (fsForm n k (projPt (g x)))
          (fun i => fderiv ℝ (fun y => projPt (g y)) x (z • v i)) =
        z ^ (k + 1) * star z ^ (k + 1) *
          wedgeOp n (2 * k) (fsPairCLM n (projPt (g x))) (fsForm n k (projPt (g x)))
            (fderiv ℝ (fun y => projPt (g y)) x ∘ v)
      have hpow : z ^ (k + 1) * star z ^ (k + 1) = 1 := by
        rw [← mul_pow, hzz, one_pow]
      rw [hpow, one_mul, wedgeOp_apply, wedgeOp_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      have hβ : fsPairCLM n (projPt (g x))
          (fderiv ℝ (fun y => projPt (g y)) x (z • v b))
          (fderiv ℝ (fun y => projPt (g y)) x (z • (b.removeNth v a))) =
        fsPairCLM n (projPt (g x))
          (fderiv ℝ (fun y => projPt (g y)) x (v b))
          (fderiv ℝ (fun y => projPt (g y)) x (b.removeNth v a)) := by
        simp only [fsPairCLM_apply, hfd_chain, map_smul]
        rw [trace_projPt_fderiv_rotate hgx_ne hz]
      have hη : fsForm n k (projPt (g x))
          (fun i => fderiv ℝ (fun y => projPt (g y)) x (z • (a.removeNth (b.removeNth v) i))) =
        fsForm n k (projPt (g x))
          (fderiv ℝ (fun y => projPt (g y)) x ∘ a.removeNth (b.removeNth v)) := by
        have h := hIH (a.removeNth (b.removeNth v))
        rwa [show z ^ k * star z ^ k = 1 by rw [← mul_pow, hzz, one_pow], one_mul] at h
      have hrem1 : b.removeNth (fun i => fderiv ℝ (fun y => projPt (g y)) x (z • v i)) a =
          fderiv ℝ (fun y => projPt (g y)) x (z • (b.removeNth v a)) := rfl
      have hrem2 : a.removeNth (b.removeNth (fun i => fderiv ℝ (fun y => projPt (g y)) x (z • v i))) =
          fun i => fderiv ℝ (fun y => projPt (g y)) x (z • (a.removeNth (b.removeNth v) i)) := rfl
      rw [hrem1, hrem2, hβ, hη]
      rfl

/-! ### Exact Orthonormal `k`-Frame Calibration `k! / π^k` -/

theorem fsForm_orthonormal_frame (n : ℕ) : ∀ (k : ℕ)
    (z₀ : Fin (n + 1) → ℂ) (w : Fin k → Fin (n + 1) → ℂ),
    ipC z₀ z₀ = 1 →
    (∀ a, ipC (w a) z₀ = 0) →
    (∀ a b, ipC (w a) (w b) = if a = b then 1 else 0) →
    fsForm n k (projPt z₀) (fun m : Fin (2 * k) =>
      fderiv ℝ (projPt (n := n)) z₀
        ((if m.val % 2 = 0 then (1 : ℂ) else Complex.I) •
          w ⟨m.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩)) =
      ((Nat.factorial k : ℝ) / Real.pi ^ k : ℂ)
  | 0, _, _, _, _, _ => by simp [fsForm]
  | k + 1, z₀, w, hz1, horth, hON => by
    have hz₀ : z₀ ≠ 0 := fun h0 => by simp [ipC, h0] at hz1
    let uVec : Fin (2 * (k + 1)) → Fin (n + 1) → ℂ := fun m =>
      (if m.val % 2 = 0 then (1 : ℂ) else Complex.I) •
        w ⟨m.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    let vVec : Fin (2 * (k + 1)) → HSpace n := fun m =>
      fderiv ℝ (projPt (n := n)) z₀ (uVec m)
    have hu_orth : ∀ m, ipC (uVec m) z₀ = 0 := by
      intro m; dsimp only [uVec]
      rw [ipC_smul_left, horth, mul_zero]
    have hβ_val : ∀ p q : Fin (2 * (k + 1)),
        fsPairCLM n (projPt z₀) (vVec q) (vVec p) =
          fsCoeff * ipC (uVec q) (uVec p) := by
      intro p q
      simp only [fsPairCLM_apply, vVec]
      rw [trace_projPt_fderiv_orth hz₀ (hu_orth p) (hu_orth q), hz1, div_one]
    have hwedge : fsForm n (k + 1) (projPt z₀) vVec =
        ∑ i : Fin (2 * k + 1), ∑ j ∈ Finset.Ici i,
          (-1 : ℤ) ^ (i.val + j.val) •
            ((fsPairCLM n (projPt z₀) (vVec i.castSucc) (vVec j.succ) -
              fsPairCLM n (projPt z₀) (vVec j.succ) (vVec i.castSucc)) •
                fsForm n k (projPt z₀) (j.removeNth (i.castSucc.removeNth vVec))) := by
      let f : HSpace n →L[ℝ] HSpace n →L[ℝ] (HSpace n [⋀^Fin (2 * k)]→L[ℝ] ℂ) :=
        (ContinuousLinearMap.compL ℝ (HSpace n) ℂ (HSpace n [⋀^Fin (2 * k)]→L[ℝ] ℂ)
          (csmulAlt n (2 * k) (fsForm n k (projPt z₀)))).comp (fsPairCLM n (projPt z₀))
      have heq := alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply f vVec
      change alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ (HSpace n) ℂ ∘L f) vVec = _
      rw [heq]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [f, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
        csmulAlt_apply, ContinuousAlternatingMap.smul_apply, sub_smul]
    rw [hwedge]
    have hpair_vanish : ∀ (i j : Fin (2 * k + 1)), i ≤ j →
        ¬(i.val % 2 = 0 ∧ j.val = i.val) →
        fsPairCLM n (projPt z₀) (vVec i.castSucc) (vVec j.succ) -
          fsPairCLM n (projPt z₀) (vVec j.succ) (vVec i.castSucc) = 0 := by
      intro i j hij hnot
      have hne_half : i.castSucc.val / 2 ≠ j.succ.val / 2 := by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      have h01 : ipC (uVec i.castSucc) (uVec j.succ) = 0 := by
        dsimp only [uVec]
        rw [ipC_smul_left, ipC_smul_right, hON,
          if_neg (fun he => hne_half (congrArg Fin.val he)), mul_zero, mul_zero]
      have h02 : ipC (uVec j.succ) (uVec i.castSucc) = 0 := by
        rw [← ipC_conj_symm, h01, star_zero]
      rw [hβ_val, hβ_val, h01, h02, mul_zero, sub_self]
    have hsum_diag :
        (∑ i : Fin (2 * k + 1), ∑ j ∈ Finset.Ici i,
          (-1 : ℤ) ^ (i.val + j.val) •
            ((fsPairCLM n (projPt z₀) (vVec i.castSucc) (vVec j.succ) -
              fsPairCLM n (projPt z₀) (vVec j.succ) (vVec i.castSucc)) •
                fsForm n k (projPt z₀) (j.removeNth (i.castSucc.removeNth vVec)))) =
        ∑ r : Fin (k + 1),
          ((1 : ℂ) / (Real.pi : ℂ)) *
            fsForm n k (projPt z₀)
              ((⟨2 * r.val, by omega⟩ : Fin (2 * k + 1)).removeNth
                ((⟨2 * r.val, by omega⟩ : Fin (2 * k + 1)).castSucc.removeNth vVec)) := by
      calc
        _ = ∑ i : Fin (2 * k + 1),
              if i.val % 2 = 0 then
                ((1 : ℂ) / (Real.pi : ℂ)) *
                  fsForm n k (projPt z₀) (i.removeNth (i.castSucc.removeNth vVec))
              else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · by_cases hev : i.val % 2 = 0
            · rw [if_pos hev]
              have hsgn : (-1 : ℤ) ^ (i.val + i.val) = 1 := by
                rw [show i.val + i.val = 2 * i.val by omega, pow_mul]; norm_num
              rw [hsgn, one_smul]
              have hval_diff :
                  fsPairCLM n (projPt z₀) (vVec i.castSucc) (vVec i.succ) -
                    fsPairCLM n (projPt z₀) (vVec i.succ) (vVec i.castSucc) =
                  (1 : ℂ) / (Real.pi : ℂ) := by
                rw [hβ_val, hβ_val]
                have hdiv : i.succ.val / 2 = i.castSucc.val / 2 := by
                  simp only [Fin.val_succ, Fin.val_castSucc]; omega
                have hodd : i.succ.val % 2 = 1 := by
                  simp only [Fin.val_succ]; omega
                have hev' : i.castSucc.val % 2 = 0 := by
                  simp only [Fin.val_castSucc]; exact hev
                have h12 : ipC (uVec i.castSucc) (uVec i.succ) = -Complex.I := by
                  simp only [uVec, hev', hodd, ↓reduceIte, one_ne_zero, one_smul]
                  rw [ipC_smul_right, hON, if_pos (Fin.ext hdiv.symm), mul_one,
                    Complex.star_def, Complex.conj_I]
                have h21 : ipC (uVec i.succ) (uVec i.castSucc) = Complex.I := by
                  rw [← ipC_conj_symm, h12, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
                rw [h12, h21, fsCoeff]
                have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
                field_simp [hpi]
                rw [Complex.I_sq]
                ring
              rw [hval_diff, smul_eq_mul]
            · rw [if_neg hev, hpair_vanish i i (le_refl i) (fun h => hev h.1), zero_smul, smul_zero]
          · intro j hj hji
            have hij : i ≤ j := Finset.mem_Ici.mp hj
            rw [hpair_vanish i j hij (fun h => hji (Fin.ext h.2)), zero_smul, smul_zero]
          · intro hi; exact absurd (Finset.mem_Ici.mpr (le_refl i)) hi
        _ = _ := by
          rw [← Finset.sum_filter]
          symm
          refine Finset.sum_nbij (fun r : Fin (k + 1) => (⟨2 * r.val, by omega⟩ : Fin (2 * k + 1)))
            ?_ ?_ ?_ ?_
          · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
          · intro r₁ _ r₂ _ he; exact Fin.ext (by have := congrArg Fin.val he; dsimp only at this; omega)
          · intro i hi
            have hev := (Finset.mem_filter.mp hi).2
            exact ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
          · intro _ _; rfl
    rw [hsum_diag]
    have hterm_eq : ∀ r : Fin (k + 1),
        fsForm n k (projPt z₀)
          ((⟨2 * r.val, by omega⟩ : Fin (2 * k + 1)).removeNth
            ((⟨2 * r.val, by omega⟩ : Fin (2 * k + 1)).castSucc.removeNth vVec)) =
        ((Nat.factorial k : ℝ) / Real.pi ^ k : ℂ) := by
      intro r
      have harg : (⟨2 * r.val, by omega⟩ : Fin (2 * k + 1)).removeNth
            ((⟨2 * r.val, by omega⟩ : Fin (2 * k + 1)).castSucc.removeNth vVec) =
          fun m : Fin (2 * k) =>
            fderiv ℝ (projPt (n := n)) z₀
              ((if m.val % 2 = 0 then (1 : ℂ) else Complex.I) •
                (r.removeNth w) ⟨m.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩) := by
        funext m
        simp only [Fin.removeNth, vVec, uVec]
        congr 1
        have hidx : (⟨2 * r.val, by omega⟩ : Fin (2 * k + 1)).castSucc.succAbove
            ((⟨2 * r.val, by omega⟩ : Fin (2 * k + 1)).succAbove m) =
            if m.val < 2 * r.val then ⟨m.val, by omega⟩ else ⟨m.val + 2, by omega⟩ := by
          ext
          by_cases hm : m.val < 2 * r.val
          · rw [if_pos hm]
            have h1 : m.castSucc < (⟨2 * r.val, by omega⟩ : Fin (2 * k + 1)) := hm
            rw [Fin.succAbove_of_castSucc_lt _ _ h1]
            have h2 : m.castSucc.castSucc < (⟨2 * r.val, by omega⟩ : Fin (2 * k + 1)).castSucc := hm
            rw [Fin.succAbove_of_castSucc_lt _ _ h2]; rfl
          · rw [if_neg hm]
            have h1 : (⟨2 * r.val, by omega⟩ : Fin (2 * k + 1)) ≤ m.castSucc := not_lt.mp hm
            rw [Fin.succAbove_of_le_castSucc _ _ h1]
            have h2 : (⟨2 * r.val, by omega⟩ : Fin (2 * k + 1)).castSucc ≤ m.succ.castSucc := by
              simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
            rw [Fin.succAbove_of_le_castSucc _ _ h2]; rfl
        rw [hidx]
        by_cases hm : m.val < 2 * r.val
        · rw [if_pos hm]
          have hm2 : (⟨m.val / 2, by omega⟩ : Fin k).castSucc < r := by
            simp only [Fin.lt_def, Fin.val_castSucc]; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hm2]
          congr 2
        · rw [if_neg hm]
          have hm2 : r ≤ (⟨m.val / 2, by omega⟩ : Fin k).castSucc := by
            simp only [Fin.le_def, Fin.val_castSucc]; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hm2]
          have hpar : (m.val + 2) % 2 = m.val % 2 := by omega
          have hdv : (m.val + 2) / 2 = m.val / 2 + 1 := by omega
          simp only [hpar, hdv]
          congr 2
      rw [harg]
      exact fsForm_orthonormal_frame n k z₀ (r.removeNth w) hz1
        (fun a => horth (r.succAbove a))
        (fun a b => by
          rw [Fin.removeNth, Fin.removeNth, hON]
          simp [Fin.succAbove_right_injective.eq_iff])
    simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    ring

end

end FubiniStudyCore


theorem OMA.solution :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro n k hk_pos
  refine ⟨FubiniStudyCore.fsForm n k,
    FubiniStudyCore.fsForm_contDiff n k,
    fun d X U g hHol x hx => FubiniStudyCore.fsForm_type_and_closed n k hHol x hx,
    ?_,
    fun z₀ w hz1 horth hON => FubiniStudyCore.fsForm_orthonormal_frame n k z₀ w hz1 horth hON⟩
  intro d X hX _ b hbX hbdSm
  obtain ⟨b', hb'X, hb'Sm, hbdEq⟩ := SecantPrism.relative_chain_smoothing hX hk_pos b hbX hbdSm
  rw [← hbdEq]
  exact SmoothStokes.smooth_simplex_stokes_vanishing_closed hX hk_pos b' hb'X hb'Sm
    (FubiniStudyCore.fsForm n k) (FubiniStudyCore.fsForm_contDiff n k)
    (fun U g hHol w hw v => (FubiniStudyCore.fsForm_type_and_closed n k hHol w hw).1 v)
