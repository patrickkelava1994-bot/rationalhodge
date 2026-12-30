import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H1

/-!
# Unconditional Degree-Zero Betti & Period Rank Finiteness (`R3.H2.R1.H3.R2.H4.R1.H1`)

Proves `OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1.H1` unconditionally for every
`SmoothProj n d X`:
1. **Path-connectedness of `X`**: Every `x ∈ X` admits a holomorphic chart neighborhood
   whose preimage under `h` meets an open Euclidean ball `Metric.ball (h x) ε ⊆ U`; convex
   segments in `Metric.ball (h x) ε` push forward under `u ↦ projPt (g u)` to continuous paths in
   `X`. Connectedness (`hX.2.1`) then forces the path component of a basepoint `x₀ ∈ X` to equal `X`.
2. **Degree-`0` Betti rank `≤ 1`**: `BarySimplex 0` is a subsingleton, so every `0`-simplex `s` in
   `X` is constant and connected to the smooth constant `0`-simplex `s₀` at `x₀` by a `1`-simplex
   `σ` in `X` with `boundary 0 (Finsupp.single σ (-1)) = Finsupp.single s 1 - Finsupp.single s₀ 1`.
   Hence `range (B.mkQ ∘ Z.subtype)` is spanned over `ℚ` by `B.mkQ (Finsupp.single s₀ 1)`.
3. **Degree-`0` off-diagonal period finiteness**: `OffDiagonalTest X d 0 ω` requires `a + b = 0`
   and `a ≠ b` in `ℕ`, which is empty, so `range (LinearMap.pi F)` is a subsingleton.
-/

namespace WP.DegreeZeroBettiAndPeriodFinite

open OMA.S_wp_hodge_conjecture Set Module unitInterval
open scoped Classical BigOperators Topology

private def HasPathIn {E : Type*} [TopologicalSpace E] (X : Set E) (x y : E) : Prop :=
  JoinedIn X x y

private theorem hasPathIn_refl {E : Type*} [TopologicalSpace E] {X : Set E} {x : E}
    (hx : x ∈ X) : HasPathIn X x x :=
  ⟨Path.refl x, fun _ => hx⟩

private theorem hasPathIn_symm {E : Type*} [TopologicalSpace E] {X : Set E} {x y : E} :
    HasPathIn X x y → HasPathIn X y x :=
  JoinedIn.symm

private theorem hasPathIn_trans {E : Type*} [TopologicalSpace E] {X : Set E} {x y z : E} :
    HasPathIn X x y → HasPathIn X y z → HasPathIn X x z :=
  JoinedIn.trans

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

private theorem continuousOn_projPt (n : ℕ) :
    ContinuousOn (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  rw [continuousOn_pi]
  intro ij
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (continuous_apply ij.1).continuousOn.mul
      (continuous_star.comp (continuous_apply ij.2)).continuousOn
  · exact continuousOn_finsetSum Finset.univ fun j _ =>
      (continuous_apply j).continuousOn.mul
        (continuous_star.comp (continuous_apply j)).continuousOn
  · intro z hz
    exact normSum_ne_zero hz

private theorem local_hasPathIn_nhds {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {x : HSpace n} (hx : x ∈ X) :
    ∃ W : Set (HSpace n), IsOpen W ∧ x ∈ W ∧ ∀ y ∈ X ∩ W, HasPathIn X x y := by
  obtain ⟨U, V, g, h, hHol, hVopen, hxV, himg, hcont, hleft, _⟩ := hX.2.2 x hx
  have hxXV : x ∈ X ∩ V := ⟨hx, hxV⟩
  rw [← himg] at hxXV
  rcases hxXV with ⟨u_x, hu_x, hgu_x⟩
  have hhx : h x = u_x := by
    dsimp only at hgu_x
    rw [← hgu_x, hleft u_x hu_x]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hHol.1 u_x hu_x
  have hmem_ball : h x ∈ Metric.ball u_x ε := by
    rw [hhx]
    exact Metric.mem_ball_self hε
  have hnhds : h ⁻¹' Metric.ball u_x ε ∈ nhdsWithin x (X ∩ V) :=
    (hcont x ⟨hx, hxV⟩) (Metric.isOpen_ball.mem_nhds hmem_ball)
  obtain ⟨V', hV'open, hxV', hV'sub⟩ := mem_nhdsWithin.mp hnhds
  refine ⟨V ∩ V', hVopen.inter hV'open, ⟨hxV, hxV'⟩, ?_⟩
  intro y hy
  have hyXV : y ∈ X ∩ V := ⟨hy.1, hy.2.1⟩
  have hy_pre : y ∈ V' ∩ (X ∩ V) := ⟨hy.2.2, hyXV⟩
  have hhy_ball : h y ∈ Metric.ball u_x ε := hV'sub hy_pre
  rw [← himg] at hyXV
  rcases hyXV with ⟨u_y, hu_y, hgu_y⟩
  have huy_eq : h y = u_y := by
    dsimp only at hgu_y
    rw [← hgu_y, hleft u_y hu_y]
  rw [huy_eq] at hhy_ball
  let seg : I → HChartSpace d := fun t => (1 - t.val) • u_x + t.val • u_y
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hseg_in_U : ∀ t : I, seg t ∈ U := by
    intro t
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : seg t - u_x = t.val • (u_y - u_x) := by
      dsimp only [seg]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg t.2.1, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg t.2.2).trans_lt (Metric.mem_ball.mp hhy_ball)
  have hfg_cont : ContinuousOn (fun u => projPt (g u)) U :=
    (continuousOn_projPt n).comp hHol.2.1.continuousOn (fun u hu => (hHol.2.2 u hu).1)
  have hcurve_cont : Continuous (fun t : I => projPt (g (seg t))) :=
    hfg_cont.comp_continuous hseg_cont hseg_in_U
  let γ : Path x y :=
    { toFun := fun t => projPt (g (seg t))
      continuous_toFun := hcurve_cont
      source' := by
        change projPt (g ((1 - (0 : ℝ)) • u_x + (0 : ℝ) • u_y)) = x
        simpa using hgu_x
      target' := by
        change projPt (g ((1 - (1 : ℝ)) • u_x + (1 : ℝ) • u_y)) = y
        simpa using hgu_y }
  exact ⟨γ, fun t => (hHol.2.2 (seg t) (hseg_in_U t)).2⟩

private theorem smoothProj_pathConnected {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) :
    ∃ x₀ ∈ X, ∀ x ∈ X, HasPathIn X x₀ x := by
  obtain ⟨x₀, hx₀⟩ := hX.2.1.nonempty
  refine ⟨x₀, hx₀, ?_⟩
  choose W hWopen hxW hWpath using fun (x : X) => local_hasPathIn_nhds hX x.2
  let P : Set (HSpace n) := {x ∈ X | HasPathIn X x₀ x}
  let U₁ : Set (HSpace n) := ⋃ (x : X) (_ : x.1 ∈ P), W x
  let U₂ : Set (HSpace n) := ⋃ (x : X) (_ : x.1 ∉ P), W x
  have hU₁ : IsOpen U₁ := isOpen_iUnion fun x => isOpen_iUnion fun _ => hWopen x
  have hU₂ : IsOpen U₂ := isOpen_iUnion fun x => isOpen_iUnion fun _ => hWopen x
  have hcov : X ⊆ U₁ ∪ U₂ := by
    intro x hx
    by_cases hxP : x ∈ P
    · left
      simp only [U₁, Set.mem_iUnion]
      exact ⟨⟨x, hx⟩, hxP, hxW ⟨x, hx⟩⟩
    · right
      simp only [U₂, Set.mem_iUnion]
      exact ⟨⟨x, hx⟩, hxP, hxW ⟨x, hx⟩⟩
  have hne₁ : (X ∩ U₁).Nonempty := by
    refine ⟨x₀, hx₀, ?_⟩
    simp only [U₁, Set.mem_iUnion]
    exact ⟨⟨x₀, hx₀⟩, ⟨hx₀, hasPathIn_refl hx₀⟩, hxW ⟨x₀, hx₀⟩⟩
  have hdisj : ¬ (X ∩ (U₁ ∩ U₂)).Nonempty := by
    rintro ⟨y, hyX, hy₁, hy₂⟩
    simp only [U₁, Set.mem_iUnion] at hy₁
    simp only [U₂, Set.mem_iUnion] at hy₂
    obtain ⟨x₁, hx₁P, hyW₁⟩ := hy₁
    obtain ⟨x₂, hx₂nP, hyW₂⟩ := hy₂
    have h0y : HasPathIn X x₀ y :=
      hasPathIn_trans hx₁P.2 (hWpath x₁ y ⟨hyX, hyW₁⟩)
    have h0x₂ : HasPathIn X x₀ x₂.1 :=
      hasPathIn_trans h0y (hasPathIn_symm (hWpath x₂ y ⟨hyX, hyW₂⟩))
    exact hx₂nP ⟨x₂.2, h0x₂⟩
  intro x hx
  by_contra hnot
  have hne₂ : (X ∩ U₂).Nonempty := by
    refine ⟨x, hx, ?_⟩
    simp only [U₂, Set.mem_iUnion]
    exact ⟨⟨x, hx⟩, fun hxP => hnot hxP.2, hxW ⟨x, hx⟩⟩
  exact hdisj (hX.2.1.isPreconnected U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂)

private def baryZeroPt : BarySimplex 0 :=
  ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp⟩⟩

private theorem barySimplex_zero_eq (t : BarySimplex 0) : t = baryZeroPt := by
  apply Subtype.ext
  funext i
  rw [Fin.eq_zero i]
  have hsum := t.2.2
  rw [Fin.sum_univ_one] at hsum
  exact hsum

private theorem single_sub_base_mem_B {n : ℕ} {X : Set (HSpace n)} {x₀ : HSpace n}
    (hpath : ∀ x ∈ X, HasPathIn X x₀ x)
    (s : Simplex 0 (HSpace n)) (hsX : ∀ t, s t ∈ X) :
    let s₀ : Simplex 0 (HSpace n) := ContinuousMap.const (BarySimplex 0) x₀
    let B := Submodule.span ℚ {c : Chain 0 (HSpace n) | ∃ b, ChainIn X b ∧ boundary 0 b = c}
    Finsupp.single s (1 : ℚ) - Finsupp.single s₀ (1 : ℚ) ∈ B := by
  intro s₀ B
  obtain ⟨γ, hγX⟩ := hasPathIn_symm (hpath (s baryZeroPt) (hsX baryZeroPt))
  have hcoord1_cont : Continuous (fun w : BarySimplex 1 =>
      (⟨w.val 1, ⟨w.2.1 1, _root_.stdSimplex.le_one w 1⟩⟩ : I)) :=
    ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).subtype_mk _
  let coord1 : C(BarySimplex 1, I) := ContinuousMap.mk _ hcoord1_cont
  let seg1 : Simplex 1 (HSpace n) := γ.toContinuousMap.comp coord1
  have hface0 : simplexFace seg1 0 = s₀ := by
    apply ContinuousMap.ext
    intro t
    rw [barySimplex_zero_eq t]
    change γ ⟨(_root_.stdSimplex.map (0 : Fin 2).succAbove baryZeroPt).val 1, _⟩ = x₀
    have hv : (_root_.stdSimplex.map (0 : Fin 2).succAbove baryZeroPt).val 1 = 1 := by
      change (FunOnFinite.linearMap ℝ ℝ (0 : Fin 2).succAbove baryZeroPt.val) 1 = 1
      rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_one]
      simp [baryZeroPt, Fin.succAbove]
    have hI : (⟨(_root_.stdSimplex.map (0 : Fin 2).succAbove baryZeroPt).val 1,
        ⟨(_root_.stdSimplex.map (0 : Fin 2).succAbove baryZeroPt).2.1 1,
         _root_.stdSimplex.le_one _ 1⟩⟩ : I) = 1 := Subtype.ext hv
    rw [hI, γ.target]
  have hface1 : simplexFace seg1 1 = s := by
    apply ContinuousMap.ext
    intro t
    rw [barySimplex_zero_eq t]
    change γ ⟨(_root_.stdSimplex.map (1 : Fin 2).succAbove baryZeroPt).val 1, _⟩ = s baryZeroPt
    have hv : (_root_.stdSimplex.map (1 : Fin 2).succAbove baryZeroPt).val 1 = 0 := by
      change (FunOnFinite.linearMap ℝ ℝ (1 : Fin 2).succAbove baryZeroPt.val) 1 = 0
      rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_one]
      simp [Fin.succAbove]
    have hI : (⟨(_root_.stdSimplex.map (1 : Fin 2).succAbove baryZeroPt).val 1,
        ⟨(_root_.stdSimplex.map (1 : Fin 2).succAbove baryZeroPt).2.1 1,
         _root_.stdSimplex.le_one _ 1⟩⟩ : I) = 0 := Subtype.ext hv
    rw [hI, γ.source]
  apply Submodule.subset_span
  refine ⟨Finsupp.single seg1 (-1 : ℚ), ?_, ?_⟩
  · intro τ hτ w
    have hτ_eq : τ = seg1 := by
      by_contra hne
      exact hτ (Finsupp.single_eq_of_ne hne)
    rw [hτ_eq]
    exact hγX (coord1 w)
  · have hneg : Finsupp.single seg1 (-1 : ℚ) = - Finsupp.single seg1 (1 : ℚ) :=
      Finsupp.single_neg seg1 (1 : ℚ)
    rw [hneg, map_neg, boundary, Finsupp.linearCombination_single, one_smul,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, hface0, hface1,
      Finsupp.single_neg s (1 : ℚ)]
    abel

theorem degree_zero_betti_and_period_finite :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1.H1 := by
  intro n d X hX
  dsimp only
  let C := Chain (2 * 0) (HSpace n)
  let Z := Submodule.span ℚ {c : C | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let B := Submodule.span ℚ {c : C | ∃ b, ChainIn X b ∧ boundary (2 * 0) b = c}
  let F := fun ω : {ω // OffDiagonalTest X d 0 ω} =>
    (Finsupp.linearCombination ℚ (simplexPeriod ω.val)).comp Z.subtype
  obtain ⟨x₀, hx₀, hpath⟩ := smoothProj_pathConnected hX
  let s₀ : Simplex 0 (HSpace n) := ContinuousMap.const (BarySimplex 0) x₀
  have hs₀_in_Z : Finsupp.single s₀ (1 : ℚ) ∈ Z := by
    apply Submodule.subset_span
    refine ⟨?_, ?_, trivial⟩
    · intro s hs _
      have hss : s = s₀ := by
        by_contra hne
        exact hs (Finsupp.single_eq_of_ne hne)
      rw [hss]; exact hx₀
    · intro s hs
      have hss : s = s₀ := by
        by_contra hne
        exact hs (Finsupp.single_eq_of_ne hne)
      rw [hss]
      exact ⟨fun _ => x₀, fun _ => contDiff_const, fun _ => rfl⟩
  let e₀ : LinearMap.range (B.mkQ.comp Z.subtype) :=
    ⟨(B.mkQ.comp Z.subtype) ⟨Finsupp.single s₀ 1, hs₀_in_Z⟩,
      ⟨⟨Finsupp.single s₀ 1, hs₀_in_Z⟩, rfl⟩⟩
  let φ : ℚ →ₗ[ℚ] LinearMap.range (B.mkQ.comp Z.subtype) :=
    { toFun := fun q => q • e₀
      map_add' := fun a b => add_smul a b e₀
      map_smul' := fun a b => by rw [RingHom.id_apply, smul_eq_mul, mul_smul] }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨hxX, _, _⟩ :=
      OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2.cycle_span (k := 0) x.property
    let deg : ℚ := ∑ s ∈ x.val.support, x.val s
    refine ⟨deg, Subtype.ext ?_⟩
    change deg • B.mkQ (Finsupp.single s₀ 1) = B.mkQ x.val
    have hrep : (∑ s ∈ x.val.support, x.val s • Finsupp.single s (1 : ℚ)) = x.val := by
      simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using
        (Finsupp.sum_single x.val)
    conv_rhs => rw [← hrep]
    rw [map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [map_smul]
    congr 1
    symm
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero B).mpr
      (single_sub_base_mem_B hpath s (hxX s (Finsupp.mem_support_iff.mp hs)))
  have hFinBetti : Module.Finite ℚ (LinearMap.range (B.mkQ.comp Z.subtype)) :=
    Module.Finite.of_surjective φ hφ_surj
  have hEmpty : IsEmpty {ω // OffDiagonalTest X d 0 ω} := by
    refine ⟨fun ω => ?_⟩
    rcases ω.property with ⟨_, a, b, hab, hne, _⟩
    omega
  have hFinPer : Module.Finite ℚ (LinearMap.range (LinearMap.pi F)) :=
    Module.Finite.of_surjective
      (0 : ℚ →ₗ[ℚ] LinearMap.range (LinearMap.pi F))
      (fun _ => ⟨0, Subtype.ext (funext fun ω => (hEmpty.false ω).elim)⟩)
  exact ⟨hFinBetti, hFinPer⟩

end WP.DegreeZeroBettiAndPeriodFinite

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1.H1 :=
  WP.DegreeZeroBettiAndPeriodFinite.degree_zero_betti_and_period_finite
