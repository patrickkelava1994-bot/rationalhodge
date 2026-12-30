import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H3_R1_H2_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R2.H3.R3.H3.R1.H2.R1.H1

/-!
# Ambient Open Tubular Retraction onto Smooth Projective Varieties

Proves `OMA.R_wp_hodge_conjecture_R2_H3_R3_H3_R1_H2_R1.H1` unconditionally:
every connected smooth projective variety `X` in `HSpace n` admits a smooth
(hence continuous) retraction `ρ : HSpace n → HSpace n` defined on the open
tubular neighborhood `U = ⋃ x ∈ X, Metric.ball x δ_tube`, satisfying
`ρ y ∈ X` for all `y ∈ U` and `ρ x = x` for all `x ∈ X`.
-/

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

end TubularCore

theorem OMA.solution :
    OMA.R_wp_hodge_conjecture_R2_H3_R3_H3_R1_H2_R1.H1 := by
  intro n d X hX
  obtain ⟨ρ, δ_tube, hδ_pos, hρ_sm, hρ_id, hρ_X⟩ :=
    TubularCore.exists_smooth_tubular_retraction hX
  let U : Set (OMA.S_wp_hodge_conjecture.HSpace n) :=
    ⋃ x ∈ X, Metric.ball x δ_tube
  refine ⟨U, ⟨ρ, (hρ_sm 0).continuous⟩, ?_, ?_, ?_, hρ_id⟩
  · exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  · intro x hx
    exact Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hδ_pos⟩
  · intro y hy
    obtain ⟨x, hx, hd⟩ := Set.mem_iUnion₂.mp hy
    exact hρ_X y ⟨x, hx, Metric.mem_ball.mp hd⟩
