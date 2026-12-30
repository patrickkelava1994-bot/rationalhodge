import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1_H3_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H3.R1.H3

/-!
# Unconditional Smooth-Chain Simplex Stokes Vanishing (`R3.H2.R1.H3.R2.H4.R1.H3.R1.H3`)

Proves `OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1_H3_R1.H3` unconditionally for every
`SmoothProj n d X` and `1 ≤ k`, `k + 1 ≤ d`:
1. **Interior tangent closedness**: At every interior point `u ∈ interior (stdSimplex (2 * k + 1))`
   of a smooth `(2 * k + 1)`-simplex `s` in `X` with extension `G`, difference-quotient chart
   lifting (`fderiv_mem_chart_range`) places `fderiv ℝ G u (e j)` in the range of a holomorphic
   chart differential `D`, so `OffDiagonalTest` forces `extDeriv (G^* ω) u e = 0` via
   `extDeriv_pullback`.
2. **Coordinate Fubini + 1D Fundamental Theorem of Calculus**: Expanding `extDeriv (G^* ω) u e` via
   `extDeriv_apply` and slicing `stdSimplex (m + 1)` along each coordinate `j` via
   `volume_preserving_piFinSuccAbove` + `integral_prod_symm` integrates each partial derivative to
   its upper (`1 - ∑ v`) and lower (`0`) facet integrals.
3. **Facet symmetry + alternating multilinear recombination**: Re-slicing the upper facet integrals
   via `intervalIntegral.integral_comp_sub_left` transports every `j`-th upper facet integral to
   `face0Param`, where alternating multilinear expansion (`alternating_sub_head_eq_sum_removeNth`)
   assembles `simplexPeriod ω (simplexFace s 0)`, while the lower facet integrals assemble
   `∑ j, (-1)^(j.succ.val) * simplexPeriod ω (simplexFace s j.succ)`.
-/

namespace WP.SmoothSimplexStokesVanishing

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

private theorem stokes_smooth_simplex_zero {n d k : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) (hk1 : 1 ≤ k)
    {ω : AmbientForm (HSpace n) (2 * k)} (hω : OffDiagonalTest X d k ω)
    (s : Simplex (2 * k + 1) (HSpace n))
    (hsX : ∀ t : BarySimplex (2 * k + 1), s t ∈ X)
    (hsSm : IsSmoothSimplex s) :
    (∑ i : Fin (2 * k + 2), (-1 : ℂ) ^ i.val * simplexPeriod ω (simplexFace s i)) = 0 := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 * k = q + 1 := ⟨2 * k - 1, by omega⟩
  rcases hω with ⟨hω_smooth, _, _, _, _, htest⟩
  have hclosed : ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)),
      HolLiftInto X U g → ∀ w ∈ U,
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f w
        ∀ v : Fin (2 * k + 1) → HChartSpace d,
          extDeriv ω (f w) (fun a => D (v a)) = 0 :=
    fun U g hHol w hw => (htest U g hHol w hw).1
  clear htest
  revert ω s hsX hsSm hω_smooth hclosed
  rw [hq]
  intro ω s hsX hsSm hω_smooth hclosed
  exact stokes_smooth_simplex_aux hX hω_smooth hclosed s hsX hsSm

theorem smooth_simplex_stokes_vanishing :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1_H3_R1.H3 := by
  intro n d X hX k hk1 _ b' hb'X hb'Sm _ ω hω
  let Lper : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℂ :=
    Finsupp.linearCombination ℚ (simplexPeriod ω)
  have hlin : period ω (boundary (2 * k) b') = Lper (boundary (2 * k) b') := by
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
      (∑ i : Fin (2 * k + 2),
        Lper (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))) =
      ∑ i : Fin (2 * k + 2), (-1 : ℂ) ^ i.val * simplexPeriod ω (simplexFace s i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Lper, Finsupp.linearCombination_single, Rat.smul_def]
    push_cast
    rfl
  rw [hsum_faces,
    stokes_smooth_simplex_zero hX hk1 hω s
      (hb'X s (Finsupp.mem_support_iff.mp hs))
      (hb'Sm s (Finsupp.mem_support_iff.mp hs)),
    smul_zero]

end

end WP.SmoothSimplexStokesVanishing

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H4_R1_H3_R1.H3 :=
  WP.SmoothSimplexStokesVanishing.smooth_simplex_stokes_vanishing
