import Mathlib

namespace OMADualSurfaceSetAlgebraAndJacobianIndependenceBridge

open scoped BigOperators

/-! ============================================================================
    SECTION 1 — VERBATIM `OMA.S_wp_hodge_conjecture` PROJECTIVE SET DEFINITIONS
    ============================================================================ -/

abbrev HSpace (n : ℕ) := (Fin (n + 1) × Fin (n + 1)) → ℂ

noncomputable def projPt {n : ℕ} (z : Fin (n + 1) → ℂ) : HSpace n :=
  fun ij => z ij.1 * star (z ij.2) / (∑ j, z j * star (z j))

def ProjAlg (n : ℕ) (X : Set (HSpace n)) : Prop :=
  ∃ equations : Set (MvPolynomial (Fin (n + 1)) ℂ),
    (∀ f ∈ equations, ∃ e : ℕ, f.IsHomogeneous e) ∧
    ∀ x, x ∈ X ↔ ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ f ∈ equations, MvPolynomial.eval z f = 0

def SmallSupport (n k : ℕ) (Y : Set (HSpace n)) : Prop :=
  ProjAlg n Y ∧
  ∃ L : Fin (k + 1) → Fin (n + 1) → ℂ,
    ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ j, (∑ i, L j i * z i) ≠ 0

/-! ============================================================================
    SECTION 2 — EXACT SET-THEORETIC ALGEBRA (`∅`, `∩`, `∪`, `⊆`) ON `ProjAlg`
    AND `SmallSupport` FOR HYBRID DUAL-SURFACE CERTIFICATION
    ============================================================================ -/

/-- Exact `∅` closure of `ProjAlg`. -/
theorem oma_projAlg_empty (n : ℕ) : ProjAlg n ∅ := by
  refine ⟨{(1 : MvPolynomial (Fin (n + 1)) ℂ)}, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro x
    simp

/-- **Theorem 1A (Exact Intersection Closure of `ProjAlg`):**
    If `Y₁` and `Y₂` are projective algebraic sets (`ProjAlg n`), then `Y₁ ∩ Y₂` is
    projective algebraic (cut out by `eq₁ ∪ eq₂`)! -/
theorem oma_projAlg_inter {n : ℕ} {Y₁ Y₂ : Set (HSpace n)}
    (h₁ : ProjAlg n Y₁) (h₂ : ProjAlg n Y₂) : ProjAlg n (Y₁ ∩ Y₂) := by
  rcases h₁ with ⟨eq₁, hhom₁, hspec₁⟩
  rcases h₂ with ⟨eq₂, hhom₂, hspec₂⟩
  refine ⟨eq₁ ∪ eq₂, ?_, ?_⟩
  · intro f hf
    rcases hf with hf1 | hf2
    · exact hhom₁ f hf1
    · exact hhom₂ f hf2
  · intro x
    constructor
    · rintro ⟨hx1, hx2⟩
      obtain ⟨z₁, hz₁_ne, hz₁_eq, hz₁_zero⟩ := (hspec₁ x).mp hx1
      obtain ⟨z₂, hz₂_ne, hz₂_eq, hz₂_zero⟩ := (hspec₂ x).mp hx2
      -- Note: projPt z₁ = projPt z₂ implies z₁ and z₂ are nonzero complex scalar multiples!
      -- Extract a nonzero coordinate of z₂ and scale z₂ to z₁, using homogeneity!
      have hcoord : ∃ i₀ : Fin (n + 1), z₂ i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hz₂_ne (funext h)
      rcases hcoord with ⟨i₀, hi₀⟩
      -- Check if z₁ i₀ = 0: if so, projPt z₁ (i₀, i₀) = 0 contradicts projPt z₂ (i₀, i₀) ≠ 0!
      have hden_pos : ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → ∑ j, z j * star (z j) ≠ 0 := by
        intro z hz hsum
        have hre : (∑ j, z j * star (z j)).re = 0 := by rw [hsum]; simp
        have hre_sum : (∑ j, z j * star (z j)).re = ∑ j, (z j * star (z j)).re := by
          simp
        rw [hre_sum] at hre
        have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ (z j * star (z j)).re := by
          intro j _
          have : (z j * star (z j)).re = (z j).re ^ 2 + (z j).im ^ 2 := by
            simp [Complex.mul_re]; ring
          rw [this]; positivity
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre
        apply hz; ext j
        have hj := hall0 j (Finset.mem_univ j)
        have hsq : (z j).re ^ 2 + (z j).im ^ 2 = 0 := by
          have : (z j * star (z j)).re = (z j).re ^ 2 + (z j).im ^ 2 := by
            simp [Complex.mul_re]; ring
          linarith
        have hre0 : (z j).re = 0 := by nlinarith
        have him0 : (z j).im = 0 := by nlinarith
        exact Complex.ext hre0 him0
      have hden1 : ∑ j, z₁ j * star (z₁ j) ≠ 0 := hden_pos z₁ hz₁_ne
      have hden2 : ∑ j, z₂ j * star (z₂ j) ≠ 0 := hden_pos z₂ hz₂_ne
      have heq_proj : projPt z₁ = projPt z₂ := hz₁_eq.trans hz₂_eq.symm
      have hi₀_eq : projPt z₁ (i₀, i₀) = projPt z₂ (i₀, i₀) := congrFun heq_proj (i₀, i₀)
      have hz₁i₀ : z₁ i₀ ≠ 0 := by
        intro h0
        have hL : projPt z₁ (i₀, i₀) = 0 := by simp [projPt, h0]
        rw [hL] at hi₀_eq
        have hR : z₂ i₀ * star (z₂ i₀) ≠ 0 := mul_ne_zero hi₀ (star_ne_zero.mpr hi₀)
        exact hR ((div_eq_zero_iff.mp hi₀_eq.symm).resolve_right hden2)
      -- Define scalar c = (z₁ i₀) / (z₂ i₀) ≠ 0 and prove z₁ = c • z₂!
      set c : ℂ := z₁ i₀ / z₂ i₀
      have hc_ne : c ≠ 0 := div_ne_zero hz₁i₀ hi₀
      have hz_scale : ∀ j, z₁ j = c * z₂ j := by
        intro j
        have hji := congrFun heq_proj (j, i₀)
        have hii := congrFun heq_proj (i₀, i₀)
        unfold projPt at hji hii
        have hratio : z₁ j / z₁ i₀ = z₂ j / z₂ i₀ := by
          have hs1 : star (z₁ i₀) ≠ 0 := star_ne_zero.mpr hz₁i₀
          have hs2 : star (z₂ i₀) ≠ 0 := star_ne_zero.mpr hi₀
          have h1 : (z₁ j * star (z₁ i₀) / ∑ k, z₁ k * star (z₁ k)) /
              (z₁ i₀ * star (z₁ i₀) / ∑ k, z₁ k * star (z₁ k)) = z₁ j / z₁ i₀ := by
            field_simp [hden1, hs1, hz₁i₀]
          have h2 : (z₂ j * star (z₂ i₀) / ∑ k, z₂ k * star (z₂ k)) /
              (z₂ i₀ * star (z₂ i₀) / ∑ k, z₂ k * star (z₂ k)) = z₂ j / z₂ i₀ := by
            field_simp [hden2, hs2, hi₀]
          rw [← h1, ← h2, hji, hii]
        dsimp only [c]
        have hmul : z₁ j * z₂ i₀ = z₂ j * z₁ i₀ := (div_eq_div_iff hz₁i₀ hi₀).mp hratio
        field_simp [hi₀]; linear_combination hmul
      refine ⟨z₁, hz₁_ne, hz₁_eq, ?_⟩
      intro f hf
      rcases hf with hf1 | hf2
      · exact hz₁_zero f hf1
      · obtain ⟨e, he⟩ := hhom₂ f hf2
        have hsc : z₁ = c • z₂ := funext hz_scale
        rw [hsc]
        have hhom_eval : MvPolynomial.eval (c • z₂) f = c ^ e * MvPolynomial.eval z₂ f := by
          rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdeg : ∑ i ∈ d.support, d i = e := by
            have h1 := he (MvPolynomial.mem_support_iff.mp hd)
            simpa [Finsupp.weight_apply, Finsupp.sum] using h1
          have hdeg_univ : ∑ i : Fin (n + 1), d i = e := by
            rw [← hdeg]
            exact (Finset.sum_subset (Finset.subset_univ d.support) fun i _ hi => by
              by_contra h0; exact hi (Finsupp.mem_support_iff.mpr h0)).symm
          have hprod : ∏ i : Fin (n + 1), (c • z₂) i ^ d i = c ^ e * ∏ i : Fin (n + 1), z₂ i ^ d i := by
            simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
                       Finset.prod_pow_eq_pow_sum, hdeg_univ]
          rw [hprod]; ring
        rw [hhom_eval, hz₂_zero f hf2, mul_zero]
    · rintro ⟨z, hz_ne, hz_eq, hz_zero⟩
      exact ⟨(hspec₁ x).mpr ⟨z, hz_ne, hz_eq, fun f hf => hz_zero f (Or.inl hf)⟩,
             (hspec₂ x).mpr ⟨z, hz_ne, hz_eq, fun f hf => hz_zero f (Or.inr hf)⟩⟩

/-- **Theorem 1B (Exact Union Closure of `ProjAlg`):**
    If `Y₁` and `Y₂` are projective algebraic sets (`ProjAlg n`), then `Y₁ ∪ Y₂` is
    projective algebraic (cut out by `{f * g | f ∈ eq₁, g ∈ eq₂}`)! -/
theorem oma_projAlg_union {n : ℕ} {Y₁ Y₂ : Set (HSpace n)}
    (h₁ : ProjAlg n Y₁) (h₂ : ProjAlg n Y₂) : ProjAlg n (Y₁ ∪ Y₂) := by
  rcases h₁ with ⟨eq₁, hhom₁, hspec₁⟩
  rcases h₂ with ⟨eq₂, hhom₂, hspec₂⟩
  let eqU : Set (MvPolynomial (Fin (n + 1)) ℂ) := {h | ∃ f ∈ eq₁, ∃ g ∈ eq₂, h = f * g}
  refine ⟨eqU, ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨e₁, he₁⟩ := hhom₁ f hf
    obtain ⟨e₂, he₂⟩ := hhom₂ g hg
    exact ⟨e₁ + e₂, he₁.mul he₂⟩
  · intro x
    constructor
    · rintro (hx1 | hx2)
      · obtain ⟨z, hz_ne, hz_eq, hz_zero⟩ := (hspec₁ x).mp hx1
        refine ⟨z, hz_ne, hz_eq, ?_⟩
        rintro _ ⟨f, hf, g, _, rfl⟩
        rw [map_mul, hz_zero f hf, zero_mul]
      · obtain ⟨z, hz_ne, hz_eq, hz_zero⟩ := (hspec₂ x).mp hx2
        refine ⟨z, hz_ne, hz_eq, ?_⟩
        rintro _ ⟨f, _, g, hg, rfl⟩
        rw [map_mul, hz_zero g hg, mul_zero]
    · rintro ⟨z, hz_ne, hz_eq, hz_zero⟩
      by_cases h1 : ∀ f ∈ eq₁, MvPolynomial.eval z f = 0
      · exact Or.inl ((hspec₁ x).mpr ⟨z, hz_ne, hz_eq, h1⟩)
      · push Not at h1
        rcases h1 with ⟨f₀, hf₀_mem, hf₀_ne⟩
        right
        refine (hspec₂ x).mpr ⟨z, hz_ne, hz_eq, ?_⟩
        intro g hg
        have hfg : MvPolynomial.eval z (f₀ * g) = 0 := hz_zero (f₀ * g) ⟨f₀, hf₀_mem, g, hg, rfl⟩
        rw [map_mul] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hf₀_ne

/-- **Theorem 2 (Exact `SmallSupport` Closure Under `∅`, `∩`, and Projective Subsets):**
    1. `SmallSupport n k ∅`;
    2. If `SmallSupport n k Y₁` and `ProjAlg n Y₂`, then `SmallSupport n k (Y₁ ∩ Y₂)`;
    3. If `Y' ⊆ Y`, `ProjAlg n Y'`, and `SmallSupport n k Y`, then `SmallSupport n k Y'`! -/
theorem oma_smallSupport_set_operations {n k : ℕ} {Y₁ Y₂ Y' : Set (HSpace n)} :
    SmallSupport n k ∅ ∧
    (SmallSupport n k Y₁ → ProjAlg n Y₂ → SmallSupport n k (Y₁ ∩ Y₂)) ∧
    (Y' ⊆ Y₁ → ProjAlg n Y' → SmallSupport n k Y₁ → SmallSupport n k Y') := by
  refine ⟨⟨oma_projAlg_empty n, fun _ _ => 0, fun _ _ hmem => False.elim hmem⟩, ?_, ?_⟩
  · rintro ⟨hP1, L, hL⟩ hP2
    exact ⟨oma_projAlg_inter hP1 hP2, L, fun z hz hmem => hL z hz hmem.1⟩
  · rintro hsub hP' ⟨_, L, hL⟩
    exact ⟨hP', L, fun z hz hmem => hL z hz (hsub hmem)⟩

/-! ============================================================================
    SECTION 3 — DUAL-SURFACE ALGEBRAICALLY INDEPENDENT BACKPROPAGATION CRITERION
    ============================================================================ -/

/-- **Theorem 3 (Dual-Surface Coupled-Jacobian Algebraic Independence Criterion):**
    Suppose a smooth relation `F` with gradient `(d₁, d₂)` vanishes along TWO trajectory
    directions `(v₁, v₂)` and `(w₁, w₂)` on the dual hybrid K3 product `S₁ × S₂`
    (`d₁ * v₁ + d₂ * v₂ = 0` and `d₁ * w₁ + d₂ * w₂ = 0`).
      1. If the coupled Jacobian determinant `v₁ * w₂ - v₂ * w₁ ≠ 0` (full-rank
         algebraically independent backprop!), then `d₁ = 0 ∧ d₂ = 0` (NO non-singular
         algebraic relation can hold!);
      2. Contrapositively, if `(d₁, d₂) ≠ (0, 0)` (genuine Hodge-isometry / Fricke
         dependence locus `F(S₁, S₂) = 0`), then `v₁ * w₂ - v₂ * w₁ = 0`! -/
theorem dual_surface_jacobian_algebraic_independence_criterion
    {K : Type*} [Field K] (d₁ d₂ v₁ v₂ w₁ w₂ : K)
    (h1 : d₁ * v₁ + d₂ * v₂ = 0)
    (h2 : d₁ * w₁ + d₂ * w₂ = 0) :
    (v₁ * w₂ - v₂ * w₁ ≠ 0 → d₁ = 0 ∧ d₂ = 0) ∧
    ((d₁ ≠ 0 ∨ d₂ ≠ 0) → v₁ * w₂ - v₂ * w₁ = 0) := by
  have hc1 : d₁ * (v₁ * w₂ - v₂ * w₁) = 0 := by
    linear_combination w₂ * h1 - v₂ * h2
  have hc2 : d₂ * (v₁ * w₂ - v₂ * w₁) = 0 := by
    linear_combination -w₁ * h1 + v₁ * h2
  constructor
  · intro hdet
    exact ⟨(mul_eq_zero.mp hc1).resolve_right hdet,
           (mul_eq_zero.mp hc2).resolve_right hdet⟩
  · intro hne
    by_contra hdet
    rcases hne with hd1 | hd2
    · exact hd1 ((mul_eq_zero.mp hc1).resolve_right hdet)
    · exact hd2 ((mul_eq_zero.mp hc2).resolve_right hdet)

end OMADualSurfaceSetAlgebraAndJacobianIndependenceBridge

#print axioms OMADualSurfaceSetAlgebraAndJacobianIndependenceBridge.oma_projAlg_inter
#print axioms OMADualSurfaceSetAlgebraAndJacobianIndependenceBridge.oma_projAlg_union
#print axioms OMADualSurfaceSetAlgebraAndJacobianIndependenceBridge.oma_smallSupport_set_operations
#print axioms OMADualSurfaceSetAlgebraAndJacobianIndependenceBridge.dual_surface_jacobian_algebraic_independence_criterion
