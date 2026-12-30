import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H2_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R3.H2.R1.H2.R1.H1

/-!
# Unconditional Boundary-Degree (`k = 0` & `k = d`) Off-Diagonal Period Vanishing
(`R3.H2.R1.H2.R1.H1`)

Proves `OMA.R_wp_hodge_conjecture_R3_H2_R1_H2_R1.H1` unconditionally for every `SmoothProj n d X`:
1. **`k = 0`**: `OffDiagonalTest X d 0 ω` requires `a + b = 0` and `a ≠ b` in `ℕ`, which is empty.
2. **`k = d` (`1 ≤ d`)**:
   * **Top-degree alternating off-diagonal vanishing (`top_alternating_offDiagonal_zero`)**:
     On `HChartSpace d = Fin d → ℂ` (of real dimension `2 * d`), any `ℝ`-alternating `(2 * d)`-form
     `α : HChartSpace d [⋀^Fin (2 * d)]→ₗ[ℝ] ℂ` pulled back along `M_z : w ↦ z • w` satisfies
     `α (M_z ∘ e) = ((LinearMap.det M_z : ℝ) : ℂ) * α e` on an `ℝ`-basis `e`. Testing at
     `z = exp((π / (2 (a - b))) i)` (`‖z‖ = 1`, `z^a * (star z)^b = i`) yields
     `(((LinearMap.det M_z : ℝ) : ℂ) - i) * α e = 0`; since the factor has imaginary part `-1 ≠ 0`,
     `α e = 0`, forcing `α = 0` identically on `(HChartSpace d)^(2d)`.
   * **Difference-quotient chart tangent containment (`fderiv_mem_chart_range`)**:
     At every interior point `x₀ ∈ interior (stdSimplex (2 * d))` of a smooth `(2 * d)`-simplex
     mapping into `X`, lifting difference quotients `g_s (x₀ + τ_m • v)` along the continuous chart
     inverse `h` and applying a left-inverse `L` of the injective chart differential
     `D = fderiv ℝ (projPt ∘ g) u₀` proves `fderiv ℝ g_s x₀ v ∈ range D`.
   * Integrating over the open simplex interior (`inside_ae` + `simplex_compute`) yields
     `simplexPeriod ω s = 0` for every smooth `(2 * d)`-simplex in `X`, hence `period ω c = 0`.
-/

namespace WP.BoundaryDegreeOffDiagonalVanishing

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter
open scoped Classical BigOperators Topology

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

private theorem top_alternating_offDiagonal_zero {d a b : ℕ} (hne : a ≠ b)
    (α : HChartSpace d [⋀^Fin (2 * d)]→ₗ[ℝ] ℂ)
    (hrot : ∀ (z : ℂ), ‖z‖ = 1 → ∀ w : Fin (2 * d) → HChartSpace d,
      α (fun j => z • w j) = (z ^ a * (star z) ^ b) * α w) :
    ∀ w : Fin (2 * d) → HChartSpace d, α w = 0 := by
  have hfr : Module.finrank ℝ (HChartSpace d) = 2 * d := by
    rw [finrank_real_of_complex, Module.finrank_fin_fun]
  let e : Module.Basis (Fin (2 * d)) ℝ (HChartSpace d) :=
    (Module.finBasis ℝ (HChartSpace d)).reindex (finCongr hfr)
  let θ : ℝ := Real.pi / (2 * ((a : ℝ) - (b : ℝ)))
  let z : ℂ := Complex.exp (↑θ * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  let Mz : HChartSpace d →ₗ[ℝ] HChartSpace d :=
    { toFun := fun u => z • u
      map_add' := fun u v => smul_add z u v
      map_smul' := fun r u => by
        rw [RingHom.id_apply]
        exact (smul_comm r z u).symm }
  have hdet_real : ∀ ℓ : ℂ →ₗ[ℝ] ℝ,
      ℓ (α (fun j => Mz (e j))) = LinearMap.det Mz * ℓ (α e) := by
    intro ℓ
    let β : HChartSpace d [⋀^Fin (2 * d)]→ₗ[ℝ] ℝ := ℓ.compAlternatingMap α
    have hβ_eq : β = (β e) • e.det := AlternatingMap.eq_smul_basis_det e β
    change β (Mz ∘ e) = LinearMap.det Mz * β e
    conv_lhs => rw [hβ_eq]
    rw [AlternatingMap.smul_apply, smul_eq_mul, e.det_comp Mz e, e.det_self, mul_one, mul_comm]
  have hdet_complex : α (fun j => z • e j) = ((LinearMap.det Mz : ℝ) : ℂ) * α e := by
    apply Complex.ext
    · simpa [Mz, Complex.mul_re] using hdet_real Complex.reLm
    · simpa [Mz, Complex.mul_im] using hdet_real Complex.imLm
  have hchar : z ^ a * (star z) ^ b = Complex.I := by
    have hsub_ne' : (a : ℝ) - (b : ℝ) ≠ 0 := by
      intro h0
      exact hne (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp h0))
    have hstar : star z = Complex.exp (-(↑θ * Complex.I)) := by
      dsimp only [z]
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg]
    rw [hstar, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp_arg : ↑a * (↑θ * Complex.I) + ↑b * -(↑θ * Complex.I) =
        ↑(Real.pi / 2) * Complex.I := by
      have hreal : ((a : ℝ) - (b : ℝ)) * θ = Real.pi / 2 := by
        dsimp only [θ]
        field_simp [hsub_ne']
      have hcast : ((a : ℂ) - (b : ℂ)) * (θ : ℂ) = ↑(Real.pi / 2) := by
        exact_mod_cast hreal
      calc
        ↑a * (↑θ * Complex.I) + ↑b * -(↑θ * Complex.I)
            = (((a : ℂ) - (b : ℂ)) * (θ : ℂ)) * Complex.I := by ring
        _ = ↑(Real.pi / 2) * Complex.I := by rw [hcast]
    rw [hexp_arg, Complex.exp_mul_I]
    have hcos : Complex.cos ↑(Real.pi / 2) = 0 := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
    have hsin : Complex.sin ↑(Real.pi / 2) = 1 := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
    rw [hcos, hsin, zero_add, one_mul]
  have heq := (hdet_complex.symm.trans (hrot z hz_norm e)).trans (by rw [hchar])
  have hzero_prod : (((LinearMap.det Mz : ℝ) : ℂ) - Complex.I) * α e = 0 := by
    rw [sub_mul, heq, sub_self]
  have hfactor_ne : ((LinearMap.det Mz : ℝ) : ℂ) - Complex.I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  have hαe : α e = 0 := (mul_eq_zero.mp hzero_prod).resolve_left hfactor_ne
  have hre0 : Complex.reLm.compAlternatingMap α = 0 :=
    (AlternatingMap.map_basis_eq_zero_iff e (Complex.reLm.compAlternatingMap α)).mp
      (by simp [hαe])
  have him0 : Complex.imLm.compAlternatingMap α = 0 :=
    (AlternatingMap.map_basis_eq_zero_iff e (Complex.imLm.compAlternatingMap α)).mp
      (by simp [hαe])
  intro w
  apply Complex.ext
  · exact AlternatingMap.congr_fun hre0 w
  · exact AlternatingMap.congr_fun him0 w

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

theorem top_degree_offDiagonal_period_zero {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {c : Chain (2 * d) (HSpace n)}
    (hcX : ChainIn X c) (hcSm : IsSmoothChain c)
    {ω : AmbientForm (HSpace n) (2 * d)} (hω : OffDiagonalTest X d d ω) :
    period ω c = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | _
  · rcases hω with ⟨_, a, b, hab, hne, _⟩
    omega
  · unfold period Finsupp.sum
    apply Finset.sum_eq_zero
    intro s hs
    dsimp only
    have hs_ne : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
    obtain ⟨gs, hgs, he⟩ := hcSm s hs_ne
    have hsp : simplexPeriod ω s = 0 := by
      rw [simplex_compute ω s gs hgs he]
      apply integral_eq_zero_of_ae
      filter_upwards [inside_ae (2 * d)] with x₀ hx₀
      change ω (gs x₀) (fun i => fderiv ℝ gs x₀ (Pi.single i (1 : ℝ))) = 0
      have hx₀_std : x₀ ∈ OMA.S_wp_hodge_conjecture.stdSimplex (2 * d) := interior_subset hx₀
      have hgs_inX : ∀ x ∈ OMA.S_wp_hodge_conjecture.stdSimplex (2 * d), gs x ∈ X := by
        intro x hx
        have heq := he (paramToBary x hx)
        rw [paramToBary_tail x hx] at heq
        rw [heq]
        exact hcX s hs_ne (paramToBary x hx)
      have hy₀ : gs x₀ ∈ X := hgs_inX x₀ hx₀_std
      obtain ⟨U, V, g, h, hHol, hVopen, hy₀V, himg, hcont_h, hleft, hinj⟩ := hX.2.2 (gs x₀) hy₀
      have hy₀XV : gs x₀ ∈ X ∩ V := ⟨hy₀, hy₀V⟩
      rw [← himg] at hy₀XV
      rcases hy₀XV with ⟨u₀, hu₀, hfu₀⟩
      have htan : ∀ i : Fin (2 * d),
          ∃ w : HChartSpace d,
            fderiv ℝ (fun u => projPt (g u)) u₀ w = fderiv ℝ gs x₀ (Pi.single i (1 : ℝ)) :=
        fun i => fderiv_mem_chart_range hHol hVopen himg hcont_h hleft hu₀ (hinj u₀ hu₀)
          ((hgs 1).differentiable (by simp)) hgs_inX hx₀ hfu₀.symm (Pi.single i (1 : ℝ))
      choose w hw using htan
      rcases hω with ⟨_, a, b, hab, hne, htest⟩
      let D : HChartSpace d →L[ℝ] HSpace n := fderiv ℝ (fun u => projPt (g u)) u₀
      let α : HChartSpace d [⋀^Fin (2 * d)]→ₗ[ℝ] ℂ :=
        ((ω (projPt (g u₀))).compContinuousLinearMap D).toAlternatingMap
      have hrot : ∀ (z : ℂ), ‖z‖ = 1 → ∀ v : Fin (2 * d) → HChartSpace d,
          α (fun j => z • v j) = (z ^ a * (star z) ^ b) * α v :=
        fun z hz v => (htest U g hHol u₀ hu₀).2 z hz v
      have hα0 : α w = 0 := top_alternating_offDiagonal_zero hne α hrot w
      have hgoal : ω (gs x₀) (fun i => fderiv ℝ gs x₀ (Pi.single i (1 : ℝ))) = α w := by
        rw [← hfu₀]
        have hw_fn : (fun i => fderiv ℝ gs x₀ (Pi.single i (1 : ℝ))) = (fun i => D (w i)) :=
          funext fun i => (hw i).symm
        rw [hw_fn]
        rfl
      rw [hgoal, hα0]
    rw [hsp, mul_zero]

theorem boundary_degree_offDiagonal_vanishing :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H2_R1.H1 := by
  intro n d X hX k _ hbdry c hcX hcSm ω hω
  rcases hbdry with rfl | rfl
  · rcases hω with ⟨_, a, b, hab, hne, _⟩
    omega
  · exact top_degree_offDiagonal_period_zero hX hcX hcSm hω

end WP.BoundaryDegreeOffDiagonalVanishing

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H2_R1.H1 :=
  WP.BoundaryDegreeOffDiagonalVanishing.boundary_degree_offDiagonal_vanishing
