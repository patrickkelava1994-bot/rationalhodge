import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H1.R1 of step
-- wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H1

/-!
# Segre-power smoothness, zero-dimension elimination, and single-variety direction transport

Proves unconditionally inline:
1. **`smoothProj_segre`**: Every `m`-fold Segre power `Y m` (`m > 0`) of a smooth
   projective variety `X ⊆ HSpace n` of dimension `d` is `SmoothProj ((n+1)^m-1) (m*d) (Y m)`,
   using Segre `2 × 2` minors, Kronecker product connectedness, and partial-trace charts.
2. **`pos_dim_of_pos_defect`**: Positive algebraic defect `0 < δ` forces `0 < d`
   (when `d = 0`, `X` is a singleton and `SmallSupport n 0 X` holds via the dual hyperplane).
3. **`transport_directions`**: For `m = 1`, `Y 1` is the image of `X` under a continuous
   `ℝ`-linear coordinate permutation `Φ`, and chain pushforward + differential-form pullback
   (with `ae` open-simplex derivative agreement) transports `(e, t, u, f)` from `X` to `Y 1`.
4. **Orthogonalization**: Subtracting `(u t₀) • e` from a defect witness `t₀ ∈ W \ S`
   automatically yields `t ∈ W \ S` with `u t = 0`.

This eliminates all Segre-power geometry from `R3.H2.R1.H3.R2.H2.R1.H1`, reducing it to
three single-variety Hodge-theoretic statements on `X` (`0 < d`, `k ≤ d ≤ 2k`):
* `H1`: Existence of a polarized algebraic `(k, k)`-pair `(e ∈ W ⊓ S, u ∈ T, u e = 1)`;
* `H2`: Separation of any `t ∈ W \ S` by a closed `(k, k)`-form `f ∈ T` vanishing on `S`;
* `H3`: Complementary-degree Hard Lefschetz + Poincaré duality test bound on `X`.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H1_R1

open OMA.S_wp_hodge_conjecture Set Module Submodule MeasureTheory
open scoped Classical BigOperators

noncomputable section PrivateDefs

private def segreY (n : ℕ) (X : Set (HSpace n)) (m : ℕ) : Set (HSpace ((n + 1) ^ m - 1)) :=
  let N := (n + 1) ^ m - 1
  let a : Fin (N + 1) ≃ (Fin m → Fin (n + 1)) := Fintype.equivOfCardEq
    (by simp [N, Nat.sub_add_cancel (Nat.one_le_pow m (n + 1) (by omega))])
  {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i, j) = ∏ t, x t (a i t, a j t)}

private def hodgeW (n d k : ℕ) (X : Set (HSpace n)) : Submodule ℚ (Chain (2 * k) (HSpace n)) :=
  span ℚ {x : Chain (2 * k) (HSpace n) | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
    ∀ η, OffDiagonalTest X d k η → period η x = 0}

private def hodgeB (n k : ℕ) (X : Set (HSpace n)) : Submodule ℚ (Chain (2 * k) (HSpace n)) :=
  span ℚ {x : Chain (2 * k) (HSpace n) | ∃ b, ChainIn X b ∧ boundary (2 * k) b = x}

private def hodgeS (n k : ℕ) (X : Set (HSpace n)) : Submodule ℚ (Chain (2 * k) (HSpace n)) :=
  hodgeB n k X ⊔ span ℚ {x : Chain (2 * k) (HSpace n) |
    ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}

private def hodgeT (n d k : ℕ) (X : Set (HSpace n)) (f : Dual ℚ (Chain (2 * k) (HSpace n))) : Prop :=
  hodgeB n k X ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2 * k),
    (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
      let a := fun y => projPt (g y)
      let D := fderiv ℝ a x
      (∀ v, extDeriv η (a x) (D ∘ v) = 0) ∧ ∀ z : ℂ, ‖z‖ = 1 → ∀ v,
      η (a x) (fun i => D (z • v i)) = z ^ k * star z ^ k * η (a x) (D ∘ v)) ∧
    ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x : ℂ) = period η x

private def hodgeP (n d k : ℕ) (X : Set (HSpace n)) :=
  (finrank ℚ ((hodgeW n d k X).map (hodgeB n k X).mkQ),
   finrank ℚ ((hodgeW n d k X).map (hodgeS n k X).mkQ),
   ∃ e ∈ hodgeW n d k X ⊓ hodgeS n k X, ∃ t ∈ hodgeW n d k X, ∃ u f,
     hodgeT n d k X u ∧ hodgeT n d k X f ∧ u e = 1 ∧ u t = 0 ∧ f t = 1 ∧ hodgeS n k X ≤ f.ker,
   fun r => ∃ L : Dual ℚ (Chain (2 * k) (HSpace n)) →ₗ[ℚ] (Fin r → ℚ),
     ∀ f, hodgeT n d k X f → hodgeS n k X ≤ f.ker → L f = 0 →
       ∀ x, ChainIn X x → IsCycle x → f x = 0)

end PrivateDefs

section BasicProjPt

private theorem normSum_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; exact hz (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := hex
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

private theorem projPt_smul {n : ℕ} {z : Fin (n + 1) → ℂ} {c : ℂ} (hc : c ≠ 0) :
    projPt (c • z) = projPt z := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul]
  have hnum : (c * z ij.1) * star (c * z ij.2) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    rw [star_mul']; ring
  have hden : (∑ j : Fin (n + 1), (c * z j) * star (c * z j)) =
      (c * star c) * ∑ j : Fin (n + 1), z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul']; ring
  have hcc : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  rw [hnum, hden, mul_div_mul_left _ _ hcc]

private theorem projPt_trace {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ r : Fin (n + 1), projPt z (r, r)) = 1 := by
  simp only [projPt]
  rw [← Finset.sum_div, div_self (normSum_ne_zero hz)]

private theorem trace_of_projAlg {n : ℕ} {X : Set (HSpace n)}
    (hX : ProjAlg n X) {x : HSpace n} (hx : x ∈ X) :
    (∑ r : Fin (n + 1), x (r, r)) = 1 := by
  obtain ⟨_, _, hiff⟩ := hX
  obtain ⟨z, hz, rfl, _⟩ := (hiff x).mp hx
  exact projPt_trace hz

private noncomputable def coordCLM_R {n : ℕ} (r : Fin (n + 1)) :
    (Fin (n + 1) → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def coordCLM_C {n : ℕ} (r : Fin (n + 1)) :
    (Fin (n + 1) → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem differentiableAt_projPt {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (projPt (n := n)) z := by
  rw [differentiableAt_pi]
  intro ij
  have hcoord : ∀ r : Fin (n + 1), DifferentiableAt ℝ (fun w : Fin (n + 1) → ℂ => w r) z :=
    fun r => (coordCLM_R r).differentiableAt
  have hconj : ∀ r : Fin (n + 1), DifferentiableAt ℝ (fun w : Fin (n + 1) → ℂ => star (w r)) z :=
    fun r => (Complex.conjCLE.toContinuousLinearMap.comp (coordCLM_R r)).differentiableAt
  have hnum : DifferentiableAt ℝ (fun w : Fin (n + 1) → ℂ => w ij.1 * star (w ij.2)) z :=
    (hcoord ij.1).mul (hconj ij.2)
  have hden : DifferentiableAt ℝ
      (fun w : Fin (n + 1) → ℂ => ∑ r : Fin (n + 1), w r * star (w r)) z := by
    suffices ∀ s : Finset (Fin (n + 1)),
        DifferentiableAt ℝ (fun w : Fin (n + 1) → ℂ => ∑ r ∈ s, w r * star (w r)) z from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact differentiableAt_const (0 : ℂ)
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((hcoord a).mul (hconj a)).add ih
  have hdiv : (fun w : Fin (n + 1) → ℂ => projPt w ij) =
      fun w => (w ij.1 * star (w ij.2)) * (∑ r : Fin (n + 1), w r * star (w r))⁻¹ := by
    funext w; simp [projPt, div_eq_mul_inv]
  rw [hdiv]
  have hinv_C : DifferentiableAt ℂ (fun c : ℂ => c⁻¹) (∑ r : Fin (n + 1), z r * star (z r)) :=
    differentiableAt_inv (normSum_ne_zero hz)
  exact hnum.mul ((hinv_C.restrictScalars ℝ).comp z hden)

private theorem continuous_finset_prod' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem differentiableOn_finset_prod' {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ s, f i x) U := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableOn_const (1 : ℂ)
  | @insert a s ha ih =>
    intro x hx
    have h1 : DifferentiableWithinAt ℂ (f a) U x := hf a (Finset.mem_insert_self a s) x hx
    have h2 : DifferentiableWithinAt ℂ (fun y => ∏ i ∈ s, f i y) U x :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) x hx
    have h12 : DifferentiableWithinAt ℂ (fun y => f a y * ∏ i ∈ s, f i y) U x := h1.mul h2
    simpa only [Finset.prod_insert ha] using h12

private theorem isHomogeneous_rename' {σ τ : Type*} {e : ℕ}
    {f : MvPolynomial σ ℂ} (hf : f.IsHomogeneous e) (φ : σ → τ) :
    (MvPolynomial.rename φ f).IsHomogeneous e := by
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hdeg : (Finsupp.weight 1) d = e := hf (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.rename_monomial]
  intro m hm
  rw [MvPolynomial.coeff_monomial] at hm
  split_ifs at hm with hmd
  · subst hmd
    rw [Finsupp.weight_apply] at hdeg ⊢
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp)]
    exact hdeg
  · exact absurd rfl hm

end BasicProjPt

section SegrePowerSmoothness

private def segreSet {n m N : ℕ} (a : Fin (N + 1) ≃ (Fin m → Fin (n + 1)))
    (X : Set (HSpace n)) : Set (HSpace N) :=
  {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ t, x t ∈ X) ∧
    ∀ i j, y (i, j) = ∏ t, x t (a i t, a j t)}

private def segreMap {n m N : ℕ} (a : Fin (N + 1) ≃ (Fin m → Fin (n + 1))) :
    (Fin m → HSpace n) → HSpace N :=
  fun x ij => ∏ t, x t (a ij.1 t, a ij.2 t)

private def segreVec {n m N : ℕ} (a : Fin (N + 1) ≃ (Fin m → Fin (n + 1)))
    (z : Fin m → (Fin (n + 1) → ℂ)) : Fin (N + 1) → ℂ :=
  fun i => ∏ t, z t (a i t)

private theorem segreVec_ne_zero {n m N : ℕ} (a : Fin (N + 1) ≃ (Fin m → Fin (n + 1)))
    {z : Fin m → (Fin (n + 1) → ℂ)} (hz : ∀ t, z t ≠ 0) :
    segreVec a z ≠ 0 := by
  have hex : ∀ t : Fin m, ∃ r : Fin (n + 1), z t r ≠ 0 := by
    intro t; by_contra h; exact hz t (funext fun r => Classical.not_not.mp fun hr => h ⟨r, hr⟩)
  choose r hr using hex
  intro h0
  have hval := congrFun h0 (a.symm r)
  simp only [segreVec, Equiv.apply_symm_apply, Pi.zero_apply] at hval
  exact Finset.prod_ne_zero_iff.mpr (fun t _ => hr t) hval

private theorem projPt_segreVec {n m N : ℕ} (a : Fin (N + 1) ≃ (Fin m → Fin (n + 1)))
    (z : Fin m → (Fin (n + 1) → ℂ)) :
    projPt (segreVec a z) = segreMap a (fun t => projPt (z t)) := by
  funext ij
  simp only [projPt, segreMap, segreVec]
  have hnum : (∏ t : Fin m, z t (a ij.1 t)) * star (∏ t : Fin m, z t (a ij.2 t)) =
      ∏ t : Fin m, (z t (a ij.1 t) * star (z t (a ij.2 t))) := by
    rw [star_prod, Finset.prod_mul_distrib]
  have hden : (∑ r : Fin (N + 1), (∏ t : Fin m, z t (a r t)) * star (∏ t : Fin m, z t (a r t))) =
      ∏ t : Fin m, ∑ s : Fin (n + 1), z t s * star (z t s) := by
    calc
      (∑ r : Fin (N + 1), (∏ t : Fin m, z t (a r t)) * star (∏ t : Fin m, z t (a r t)))
          = ∑ f : (Fin m → Fin (n + 1)),
              (∏ t : Fin m, z t (f t)) * star (∏ t : Fin m, z t (f t)) :=
            Equiv.sum_comp a (fun f => (∏ t, z t (f t)) * star (∏ t, z t (f t)))
      _ = ∑ f : (Fin m → Fin (n + 1)), ∏ t : Fin m, (z t (f t) * star (z t (f t))) := by
            refine Fintype.sum_congr _ _ fun f => ?_
            rw [star_prod, Finset.prod_mul_distrib]
      _ = ∏ t : Fin m, ∑ s : Fin (n + 1), z t s * star (z t s) :=
            (Fintype.prod_sum (fun t s => z t s * star (z t s))).symm
  rw [hnum, hden, Finset.prod_div_distrib]

private theorem eval_smul_of_isHomogeneous {n e : ℕ}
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
  rw [hprod]
  ring

private theorem segre_factorization {n m N : ℕ} (hm : 0 < m)
    (a : Fin (N + 1) ≃ (Fin m → Fin (n + 1)))
    (Z : Fin (N + 1) → ℂ)
    (hseg : ∀ (t : Fin m) (I J : Fin m → Fin (n + 1)),
      Z (a.symm I) * Z (a.symm J) =
        Z (a.symm (Function.update I t (J t))) * Z (a.symm (Function.update J t (I t))))
    (I₀ : Fin m → Fin (n + 1)) (hc : Z (a.symm I₀) ≠ 0) :
    let c := Z (a.symm I₀)
    let z : Fin m → (Fin (n + 1) → ℂ) := fun t r => Z (a.symm (Function.update I₀ t r))
    ∀ J : Fin m → Fin (n + 1), c ^ (m - 1) * Z (a.symm J) = ∏ t : Fin m, z t (J t) := by
  intro c z J
  let Jk : ℕ → (Fin m → Fin (n + 1)) := fun k s => if s.1 < k then J s else I₀ s
  have hind : ∀ k ≤ m,
      c ^ k * Z (a.symm (Jk k)) =
        c * ∏ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < k), z s (J s) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hJ0 : Jk 0 = I₀ := by funext s; simp [Jk]
      have hfilt : (Finset.univ.filter (fun s : Fin m => s.1 < 0)) = ∅ := by ext s; simp
      rw [hJ0, hfilt, pow_zero, one_mul, Finset.prod_empty, mul_one]
    | succ k ih =>
      intro hk
      let t : Fin m := ⟨k, by omega⟩
      have hstep_eq := hseg t I₀ (Jk (k + 1))
      have hupd1 : Function.update I₀ t (Jk (k + 1) t) = Function.update I₀ t (J t) := by
        have ht : Jk (k + 1) t = J t := by simp [Jk, t]
        rw [ht]
      have hupd2 : Function.update (Jk (k + 1)) t (I₀ t) = Jk k := by
        funext s
        by_cases hst : s = t
        · subst hst; simp [Jk, t]
        · rw [Function.update_of_ne hst]
          have hne : s.1 ≠ k := fun h => hst (Fin.ext h)
          have hiff : s.1 < k + 1 ↔ s.1 < k := by omega
          simp [Jk, hiff]
      rw [hupd1, hupd2] at hstep_eq
      have hfilt :
          Finset.univ.filter (fun s : Fin m => s.1 < k + 1) =
            insert t (Finset.univ.filter (fun s : Fin m => s.1 < k)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, t]
        omega
      have ht_not : t ∉ Finset.univ.filter (fun s : Fin m => s.1 < k) := by simp [t]
      calc
        c ^ (k + 1) * Z (a.symm (Jk (k + 1)))
            = c ^ k * (c * Z (a.symm (Jk (k + 1)))) := by rw [pow_succ]; ring
        _ = c ^ k * (z t (J t) * Z (a.symm (Jk k))) := by rw [hstep_eq]
        _ = z t (J t) * (c ^ k * Z (a.symm (Jk k))) := by ring
        _ = z t (J t) * (c * ∏ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < k), z s (J s)) := by
              rw [ih (by omega)]
        _ = c * (z t (J t) * ∏ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < k), z s (J s)) := by
              ring
        _ = c * ∏ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < k + 1), z s (J s) := by
              rw [hfilt, Finset.prod_insert ht_not]
  have hm_eq := hind m (le_refl m)
  have hJm : Jk m = J := by funext s; simp [Jk]
  have hfiltm : Finset.univ.filter (fun s : Fin m => s.1 < m) = Finset.univ := by ext s; simp
  rw [hJm, hfiltm] at hm_eq
  have hpow : c ^ m = c * c ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow, mul_assoc] at hm_eq
  exact mul_left_cancel₀ hc hm_eq

private theorem projAlg_segre {n m N : ℕ} (hm : 0 < m)
    (a : Fin (N + 1) ≃ (Fin m → Fin (n + 1)))
    {X : Set (HSpace n)} (hX : ProjAlg n X) :
    ProjAlg N (segreSet a X) := by
  obtain ⟨E, hEhom, hEiff⟩ := hX
  let segreEqs : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    {P | ∃ (t : Fin m) (I J : Fin m → Fin (n + 1)),
      P = MvPolynomial.X (a.symm I) * MvPolynomial.X (a.symm J) -
          MvPolynomial.X (a.symm (Function.update I t (J t))) *
            MvPolynomial.X (a.symm (Function.update J t (I t)))}
  let factorEqs : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    {P | ∃ (t : Fin m) (I : Fin m → Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) ℂ),
      f ∈ E ∧ P = MvPolynomial.rename (fun r => a.symm (Function.update I t r)) f}
  refine ⟨segreEqs ∪ factorEqs, ?_, ?_⟩
  · intro P hP
    rcases hP with ⟨t, I, J, rfl⟩ | ⟨t, I, f, hf, rfl⟩
    · refine ⟨2, ?_⟩
      exact ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
        ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _))
    · obtain ⟨e, he⟩ := hEhom f hf
      exact ⟨e, isHomogeneous_rename' he _⟩
  · intro y
    constructor
    · rintro ⟨x, hx, hy⟩
      have hlift : ∀ t : Fin m, ∃ z : Fin (n + 1) → ℂ,
          z ≠ 0 ∧ projPt z = x t ∧ ∀ f ∈ E, MvPolynomial.eval z f = 0 :=
        fun t => (hEiff (x t)).mp (hx t)
      choose z hz_ne hz_pt hz_eq using hlift
      refine ⟨segreVec a z, segreVec_ne_zero a hz_ne, ?_, ?_⟩
      · rw [projPt_segreVec]
        funext ij; simp only [segreMap, hz_pt]; exact (hy ij.1 ij.2).symm
      · intro P hP
        rcases hP with ⟨t, I, J, rfl⟩ | ⟨t, I, f, hf, rfl⟩
        · simp only [map_sub, map_mul, MvPolynomial.eval_X, segreVec, Equiv.apply_symm_apply]
          have heq : (∏ s : Fin m, z s (I s)) * (∏ s : Fin m, z s (J s)) =
              (∏ s : Fin m, z s (Function.update I t (J t) s)) *
                (∏ s : Fin m, z s (Function.update J t (I t) s)) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun s _ => ?_
            by_cases hst : s = t
            · subst hst; simp [mul_comm]
            · simp [Function.update_of_ne hst]
          rw [heq, sub_self]
        · obtain ⟨e, he⟩ := hEhom f hf
          rw [MvPolynomial.eval_rename]
          let μ : ℂ := ∏ s ∈ Finset.univ.erase t, z s (I s)
          have hcomp : (segreVec a z ∘ fun r => a.symm (Function.update I t r)) = μ • z t := by
            funext r
            simp only [Function.comp_apply, segreVec, Equiv.apply_symm_apply, Pi.smul_apply,
              smul_eq_mul, μ]
            rw [← Finset.mul_prod_erase Finset.univ (fun s => z s (Function.update I t r s))
              (Finset.mem_univ t), Function.update_self, mul_comm]
            congr 1
            refine Finset.prod_congr rfl fun s hs => ?_
            rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
          rw [hcomp, eval_smul_of_isHomogeneous he, hz_eq t f hf, mul_zero]
    · rintro ⟨Z, hZ_ne, rfl, hZ_eq⟩
      have hex : ∃ i₀ : Fin (N + 1), Z i₀ ≠ 0 := by
        by_contra h; exact hZ_ne (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
      obtain ⟨i₀, hi₀⟩ := hex
      let I₀ : Fin m → Fin (n + 1) := a i₀
      have hc : Z (a.symm I₀) ≠ 0 := by simpa [I₀] using hi₀
      have hseg : ∀ (t : Fin m) (I J : Fin m → Fin (n + 1)),
          Z (a.symm I) * Z (a.symm J) =
            Z (a.symm (Function.update I t (J t))) * Z (a.symm (Function.update J t (I t))) := by
        intro t I J
        have h0 := hZ_eq _ (Or.inl ⟨t, I, J, rfl⟩)
        simp only [map_sub, map_mul, MvPolynomial.eval_X] at h0
        exact sub_eq_zero.mp h0
      let c := Z (a.symm I₀)
      let z : Fin m → (Fin (n + 1) → ℂ) := fun t r => Z (a.symm (Function.update I₀ t r))
      have hfac := segre_factorization hm a Z hseg I₀ hc
      have hz_ne : ∀ t : Fin m, z t ≠ 0 := by
        intro t ht0
        have h0 := congrFun ht0 (I₀ t)
        simp only [z, Function.update_eq_self, Pi.zero_apply] at h0
        exact hc h0
      have hz_mem : ∀ t : Fin m, projPt (z t) ∈ X := by
        intro t
        refine (hEiff (projPt (z t))).mpr ⟨z t, hz_ne t, rfl, ?_⟩
        intro f hf
        have h0 := hZ_eq _ (Or.inr ⟨t, I₀, f, hf, rfl⟩)
        rw [MvPolynomial.eval_rename] at h0
        exact h0
      refine ⟨fun t => projPt (z t), hz_mem, ?_⟩
      have hsmul : c ^ (m - 1) • Z = segreVec a z := by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, segreVec]; simpa using hfac (a i)
      have hpt : projPt Z = segreMap a (fun t => projPt (z t)) := by
        rw [← projPt_smul (pow_ne_zero (m - 1) hc), hsmul, projPt_segreVec]
      intro i j
      exact congrFun hpt (i, j)

private theorem isConnected_segre {n m N : ℕ}
    (a : Fin (N + 1) ≃ (Fin m → Fin (n + 1)))
    {X : Set (HSpace n)} (hconn : IsConnected X) :
    IsConnected (segreSet a X) := by
  have himg : segreSet a X = segreMap a '' Set.univ.pi (fun _ : Fin m => X) := by
    ext y
    constructor
    · rintro ⟨x, hx, hy⟩
      refine ⟨x, fun t _ => hx t, ?_⟩
      funext ij; exact (hy ij.1 ij.2).symm
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, fun t => hx t (Set.mem_univ t), fun _ _ => rfl⟩
  rw [himg]
  have hpi : IsConnected (Set.univ.pi (fun _ : Fin m => X)) := by
    obtain ⟨x₀, hx₀⟩ := hconn.nonempty
    exact ⟨⟨fun _ => x₀, fun _ _ => hx₀⟩,
      isPreconnected_univ_pi (fun _ => hconn.isPreconnected)⟩
  have hcont : Continuous (segreMap a) := by
    rw [continuous_pi_iff]
    intro ij
    refine continuous_finset_prod' Finset.univ
      (fun t (x : Fin m → HSpace n) => x t (a ij.1 t, a ij.2 t)) fun t _ => ?_
    exact (continuous_apply (a ij.1 t, a ij.2 t)).comp (continuous_apply t)
  exact hpi.image (segreMap a) hcont.continuousOn

private def extendIdx {n m : ℕ} (t : Fin m)
    (f : {s : Fin m // s ≠ t} → Fin (n + 1)) (r : Fin (n + 1)) : Fin m → Fin (n + 1) :=
  fun s => if h : s = t then r else f ⟨s, h⟩

private theorem prod_split_at {m : ℕ} (t : Fin m) (F : Fin m → ℂ) :
    (∏ s : Fin m, F s) = F t * ∏ s : {s : Fin m // s ≠ t}, F s.1 := by
  rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ t)]
  congr 1
  symm
  refine Finset.prod_nbij (fun s : {s : Fin m // s ≠ t} => s.1) ?_ ?_ ?_ ?_
  · intro s _; exact Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩
  · intro s₁ _ s₂ _ h; exact Subtype.ext h
  · intro s hs; exact ⟨⟨s, (Finset.mem_erase.mp hs).1⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private def ptrLM {n m N : ℕ} (a : Fin (N + 1) ≃ (Fin m → Fin (n + 1))) (t : Fin m) :
    HSpace N →ₗ[ℝ] HSpace n where
  toFun y pq := ∑ f : ({s : Fin m // s ≠ t} → Fin (n + 1)),
    y (a.symm (extendIdx t f pq.1), a.symm (extendIdx t f pq.2))
  map_add' _ _ := by funext pq; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by funext pq; simp [Finset.mul_sum]

private noncomputable def ptrCLM {n m N : ℕ} (a : Fin (N + 1) ≃ (Fin m → Fin (n + 1))) (t : Fin m) :
    HSpace N →L[ℝ] HSpace n :=
  LinearMap.toContinuousLinearMap (ptrLM a t)

private theorem ptrCLM_segreMap {n m N : ℕ} (a : Fin (N + 1) ≃ (Fin m → Fin (n + 1)))
    (t : Fin m) {x : Fin m → HSpace n}
    (htr : ∀ s : Fin m, (∑ r : Fin (n + 1), x s (r, r)) = 1) :
    ptrCLM a t (segreMap a x) = x t := by
  funext pq
  change (∑ f : ({s : Fin m // s ≠ t} → Fin (n + 1)),
    ∏ s : Fin m, x s (a (a.symm (extendIdx t f pq.1)) s, a (a.symm (extendIdx t f pq.2)) s)) =
      x t pq
  simp only [Equiv.apply_symm_apply]
  have hterm : ∀ f : ({s : Fin m // s ≠ t} → Fin (n + 1)),
      (∏ s : Fin m, x s (extendIdx t f pq.1 s, extendIdx t f pq.2 s)) =
        x t pq * ∏ s : {s : Fin m // s ≠ t}, x s.1 (f s, f s) := by
    intro f
    rw [prod_split_at t]
    simp only [extendIdx, ↓reduceDIte]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    simp [s.2]
  simp_rw [hterm]
  rw [← Finset.mul_sum,
      ← Fintype.prod_sum (fun (s : {s : Fin m // s ≠ t}) (r : Fin (n + 1)) => x s.1 (r, r))]
  have hones : (∏ s : {s : Fin m // s ≠ t}, ∑ r : Fin (n + 1), x s.1 (r, r)) = 1 :=
    Finset.prod_eq_one fun s _ => htr s.1
  rw [hones, mul_one]

private def splitChart {m d : ℕ} (u : HChartSpace (m * d)) (t : Fin m) : HChartSpace d :=
  fun r => u (finProdFinEquiv (t, r))

private def joinChart {m d : ℕ} (v : Fin m → HChartSpace d) : HChartSpace (m * d) :=
  fun s => v (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2

private theorem splitChart_joinChart {m d : ℕ} (v : Fin m → HChartSpace d) (t : Fin m) :
    splitChart (joinChart v) t = v t := by
  funext r; simp [splitChart, joinChart]

private theorem joinChart_splitChart {m d : ℕ} (u : HChartSpace (m * d)) :
    joinChart (splitChart u) = u := by
  funext s; unfold joinChart splitChart; rw [Prod.mk.eta, Equiv.apply_symm_apply]

private def splitChartLM_C {m d : ℕ} (t : Fin m) :
    HChartSpace (m * d) →ₗ[ℂ] HChartSpace d where
  toFun u := splitChart u t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def splitChartCLM_C {m d : ℕ} (t : Fin m) :
    HChartSpace (m * d) →L[ℂ] HChartSpace d :=
  LinearMap.toContinuousLinearMap (splitChartLM_C t)

private def splitChartLM_R {m d : ℕ} (t : Fin m) :
    HChartSpace (m * d) →ₗ[ℝ] HChartSpace d where
  toFun u := splitChart u t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def splitChartCLM_R {m d : ℕ} (t : Fin m) :
    HChartSpace (m * d) →L[ℝ] HChartSpace d :=
  LinearMap.toContinuousLinearMap (splitChartLM_R t)

private theorem smoothProj_segre {n d m N : ℕ} (hm : 0 < m)
    (a : Fin (N + 1) ≃ (Fin m → Fin (n + 1)))
    {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmoothProj N (m * d) (segreSet a X) := by
  refine ⟨projAlg_segre hm a hX.1, isConnected_segre a hX.2.1, ?_⟩
  intro y hy
  obtain ⟨x, hxX, hyx⟩ := hy
  have hchart : ∀ t : Fin m,
      ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
        (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d),
        HolLiftInto X U g ∧ IsOpen V ∧ x t ∈ V ∧
        (fun u => projPt (g u)) '' U = X ∩ V ∧
        ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
        ∀ u ∈ U, Function.Injective (fderiv ℝ (fun s => projPt (g s)) u) :=
    fun t => hX.2.2 (x t) (hxX t)
  choose Uf Vf gf hf hHol hVopen hxV himg hcont hleft hinj using hchart
  let U : Set (HChartSpace (m * d)) := ⋂ t : Fin m, (splitChartCLM_R t) ⁻¹' (Uf t)
  let V : Set (HSpace N) := ⋂ t : Fin m, (ptrCLM a t) ⁻¹' (Vf t)
  let g : HChartSpace (m * d) → (Fin (N + 1) → ℂ) :=
    fun u => segreVec a (fun t => gf t (splitChart u t))
  let h : HSpace N → HChartSpace (m * d) :=
    fun y' => joinChart (fun t => hf t (ptrCLM a t y'))
  have hUopen : IsOpen U :=
    isOpen_iInter_of_finite fun t => (hHol t).1.preimage (splitChartCLM_R t).continuous
  have hVopen' : IsOpen V :=
    isOpen_iInter_of_finite fun t => (hVopen t).preimage (ptrCLM a t).continuous
  have hy_eq : y = segreMap a x := by funext ij; exact hyx ij.1 ij.2
  have hptr_mem : ∀ y' ∈ segreSet a X, ∀ t : Fin m, ptrCLM a t y' ∈ X := by
    rintro y' ⟨x', hx', hy'⟩ t
    have hy'eq : y' = segreMap a x' := by funext ij; exact hy' ij.1 ij.2
    rw [hy'eq, ptrCLM_segreMap a t (fun s => trace_of_projAlg hX.1 (hx' s))]
    exact hx' t
  have hyV : y ∈ V := by
    rw [Set.mem_iInter]; intro t
    rw [Set.mem_preimage, hy_eq, ptrCLM_segreMap a t (fun s => trace_of_projAlg hX.1 (hxX s))]
    exact hxV t
  have hmemU : ∀ u, u ∈ U ↔ ∀ t : Fin m, splitChart u t ∈ Uf t := fun _ => Set.mem_iInter
  have hmemV : ∀ y', y' ∈ V ↔ ∀ t : Fin m, ptrCLM a t y' ∈ Vf t := fun _ => Set.mem_iInter
  have hHol' : HolLiftInto (segreSet a X) U g := by
    refine ⟨hUopen, ?_, ?_⟩
    · rw [differentiableOn_pi]
      intro i
      refine differentiableOn_finset_prod' Finset.univ
        (fun t u => gf t (splitChart u t) (a i t)) fun t _ => ?_
      have hg_diff : DifferentiableOn ℂ (fun u : HChartSpace (m * d) => gf t (splitChart u t)) U :=
        (hHol t).2.1.comp (splitChartCLM_C t).differentiable.differentiableOn
          (fun u hu => (hmemU u).mp hu t)
      exact (coordCLM_C (a i t)).differentiable.differentiableOn.comp
        hg_diff (Set.mapsTo_univ _ _)
    · intro u hu
      have hu' := (hmemU u).mp hu
      refine ⟨segreVec_ne_zero a (fun t => ((hHol t).2.2 _ (hu' t)).1), ?_⟩
      rw [show g u = segreVec a (fun t => gf t (splitChart u t)) from rfl, projPt_segreVec]
      exact ⟨fun t => projPt (gf t (splitChart u t)),
        fun t => ((hHol t).2.2 _ (hu' t)).2, fun _ _ => rfl⟩
  have hptr_g : ∀ u ∈ U, ∀ t : Fin m,
      ptrCLM a t (projPt (g u)) = projPt (gf t (splitChart u t)) := by
    intro u hu t
    rw [show g u = segreVec a (fun s => gf s (splitChart u s)) from rfl, projPt_segreVec]
    exact ptrCLM_segreMap a t (fun s => projPt_trace ((hHol s).2.2 _ ((hmemU u).mp hu s)).1)
  refine ⟨U, V, g, h, hHol', hVopen', hyV, ?_, ?_, ?_, ?_⟩
  · ext y'
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(hHol'.2.2 u hu).2, (hmemV _).mpr fun t => ?_⟩
      rw [hptr_g u hu t]
      have hmem_img : projPt (gf t (splitChart u t)) ∈ (fun w => projPt (gf t w)) '' Uf t :=
        ⟨splitChart u t, (hmemU u).mp hu t, rfl⟩
      rw [himg t] at hmem_img
      exact hmem_img.2
    · rintro ⟨hy'Y, hy'V⟩
      obtain ⟨x', hx', hy'x'⟩ := hy'Y
      have hy'eq : y' = segreMap a x' := by funext ij; exact hy'x' ij.1 ij.2
      have hxt_mem : ∀ t : Fin m, x' t ∈ (fun w => projPt (gf t w)) '' Uf t := by
        intro t; rw [himg t]; refine ⟨hx' t, ?_⟩
        have hVt := (hmemV y').mp hy'V t
        rwa [hy'eq, ptrCLM_segreMap a t (fun s => trace_of_projAlg hX.1 (hx' s))] at hVt
      choose ut hut hpt_ut using hxt_mem
      refine ⟨joinChart ut, (hmemU _).mpr (fun t => by rw [splitChart_joinChart]; exact hut t), ?_⟩
      dsimp only
      rw [show g (joinChart ut) = segreVec a (fun t => gf t (ut t)) by
            simp [g, splitChart_joinChart],
          projPt_segreVec, hy'eq]
      congr 1; funext t; exact hpt_ut t
  · rw [continuousOn_pi]
    intro s
    let t := (finProdFinEquiv.symm s).1
    let r := (finProdFinEquiv.symm s).2
    have hmaps : Set.MapsTo (ptrCLM a t) (segreSet a X ∩ V) (X ∩ Vf t) := by
      rintro y' ⟨hy'Y, hy'V⟩
      exact ⟨hptr_mem y' hy'Y t, (hmemV y').mp hy'V t⟩
    have hcomp : ContinuousOn (fun y' => hf t (ptrCLM a t y')) (segreSet a X ∩ V) :=
      (hcont t).comp (ptrCLM a t).continuous.continuousOn hmaps
    exact (continuous_apply r).continuousOn.comp hcomp (Set.mapsTo_univ _ _)
  · intro u hu
    have hinner : (fun t => hf t (ptrCLM a t (projPt (g u)))) = splitChart u := by
      funext t; rw [hptr_g u hu t, hleft t _ ((hmemU u).mp hu t)]
    change joinChart (fun t => hf t (ptrCLM a t (projPt (g u)))) = u
    rw [hinner, joinChart_splitChart]
  · intro u hu v₁ v₂ hv
    have hg_diff_C : DifferentiableAt ℂ g u := hHol'.2.1.differentiableAt (hUopen.mem_nhds hu)
    have hg_diff_R : DifferentiableAt ℝ g u := hg_diff_C.restrictScalars ℝ
    have hpg_diff : DifferentiableAt ℝ (fun w => projPt (g w)) u :=
      (differentiableAt_projPt (hHol'.2.2 u hu).1).comp u hg_diff_R
    have hsplit_eq : ∀ t : Fin m, splitChart v₁ t = splitChart v₂ t := by
      intro t
      have hgt_diff_C : DifferentiableAt ℂ (gf t) (splitChart u t) :=
        (hHol t).2.1.differentiableAt ((hHol t).1.mem_nhds ((hmemU u).mp hu t))
      have hgt_diff_R : DifferentiableAt ℝ (gf t) (splitChart u t) :=
        hgt_diff_C.restrictScalars ℝ
      have hpgt_diff : DifferentiableAt ℝ (fun w => projPt (gf t w)) (splitChart u t) :=
        (differentiableAt_projPt ((hHol t).2.2 _ ((hmemU u).mp hu t)).1).comp
          (splitChart u t) hgt_diff_R
      have hLHS : HasFDerivAt (fun w => ptrCLM a t (projPt (g w)))
          ((ptrCLM a t).comp (fderiv ℝ (fun w => projPt (g w)) u)) u :=
        (ptrCLM a t).hasFDerivAt.comp u hpg_diff.hasFDerivAt
      have hRHS : HasFDerivAt ((fun w => projPt (gf t w)) ∘ (splitChartCLM_R t))
          ((fderiv ℝ (fun w => projPt (gf t w)) (splitChart u t)).comp (splitChartCLM_R t)) u :=
        hpgt_diff.hasFDerivAt.comp u (splitChartCLM_R t).hasFDerivAt
      have hev : (fun w => ptrCLM a t (projPt (g w))) =ᶠ[nhds u]
          (fun w => projPt (gf t (splitChartCLM_R t w))) :=
        Filter.eventually_of_mem (hUopen.mem_nhds hu) fun w hw => hptr_g w hw t
      have hderiv_eq :
          (ptrCLM a t).comp (fderiv ℝ (fun w => projPt (g w)) u) =
            (fderiv ℝ (fun w => projPt (gf t w)) (splitChart u t)).comp (splitChartCLM_R t) :=
        (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
      have hv_apply :
          fderiv ℝ (fun w => projPt (gf t w)) (splitChart u t) (splitChart v₁ t) =
            fderiv ℝ (fun w => projPt (gf t w)) (splitChart u t) (splitChart v₂ t) := by
        calc
          fderiv ℝ (fun w => projPt (gf t w)) (splitChart u t) (splitChart v₁ t)
              = ((fderiv ℝ (fun w => projPt (gf t w)) (splitChart u t)).comp
                  (splitChartCLM_R t)) v₁ := rfl
          _ = ((ptrCLM a t).comp (fderiv ℝ (fun w => projPt (g w)) u)) v₁ := by rw [← hderiv_eq]
          _ = ptrCLM a t (fderiv ℝ (fun w => projPt (g w)) u v₁) := rfl
          _ = ptrCLM a t (fderiv ℝ (fun w => projPt (g w)) u v₂) := by rw [hv]
          _ = ((ptrCLM a t).comp (fderiv ℝ (fun w => projPt (g w)) u)) v₂ := rfl
          _ = ((fderiv ℝ (fun w => projPt (gf t w)) (splitChart u t)).comp
                (splitChartCLM_R t)) v₂ := by rw [hderiv_eq]
          _ = fderiv ℝ (fun w => projPt (gf t w)) (splitChart u t) (splitChart v₂ t) := rfl
      exact hinj t (splitChart u t) ((hmemU u).mp hu t) hv_apply
    rw [← joinChart_splitChart v₁, ← joinChart_splitChart v₂]
    congr 1; funext t; exact hsplit_eq t

end SegrePowerSmoothness

section ZeroDimPositivity

private theorem exists_smul_of_projPt_eq {n : ℕ} {z z₀ : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hz₀ : z₀ ≠ 0) (heq : projPt z = projPt z₀) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • z₀ := by
  have hex : ∃ i₀ : Fin (n + 1), z₀ i₀ ≠ 0 := by
    by_contra h; exact hz₀ (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
  obtain ⟨i₀, hi₀⟩ := hex
  have hns : (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := normSum_ne_zero hz
  have hns₀ : (∑ j : Fin (n + 1), z₀ j * star (z₀ j)) ≠ 0 := normSum_ne_zero hz₀
  have hdiag := congrFun heq (i₀, i₀)
  simp only [projPt] at hdiag
  have hzi₀ : z i₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_div] at hdiag
    have hrhs : z₀ i₀ * star (z₀ i₀) / (∑ j : Fin (n + 1), z₀ j * star (z₀ j)) ≠ 0 :=
      div_ne_zero (mul_ne_zero hi₀ (star_ne_zero.mpr hi₀)) hns₀
    exact hrhs hdiag.symm
  refine ⟨z i₀ / z₀ i₀, div_ne_zero hzi₀ hi₀, ?_⟩
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  have hij := congrFun heq (i, i₀)
  simp only [projPt] at hij
  have hszi₀ : star (z i₀) ≠ 0 := star_ne_zero.mpr hzi₀
  have hszi₀' : star (z₀ i₀) ≠ 0 := star_ne_zero.mpr hi₀
  have hratio : z i / z i₀ = z₀ i / z₀ i₀ := by
    have hdiv :
        (z i * star (z i₀) / (∑ j, z j * star (z j))) /
          (z i₀ * star (z i₀) / (∑ j, z j * star (z j))) =
        (z₀ i * star (z₀ i₀) / (∑ j, z₀ j * star (z₀ j))) /
          (z₀ i₀ * star (z₀ i₀) / (∑ j, z₀ j * star (z₀ j))) := by
      rw [hij, hdiag]
    have hl :
        (z i * star (z i₀) / (∑ j, z j * star (z j))) /
          (z i₀ * star (z i₀) / (∑ j, z j * star (z j))) = z i / z i₀ := by
      field_simp [hns, hzi₀, hszi₀]
    have hr :
        (z₀ i * star (z₀ i₀) / (∑ j, z₀ j * star (z₀ j))) /
          (z₀ i₀ * star (z₀ i₀) / (∑ j, z₀ j * star (z₀ j))) = z₀ i / z₀ i₀ := by
      field_simp [hns₀, hi₀, hszi₀']
    rw [← hl, ← hr, hdiv]
  calc
    z i = (z i / z i₀) * z i₀ := by rw [div_mul_cancel₀ _ hzi₀]
    _ = (z₀ i / z₀ i₀) * z i₀ := by rw [hratio]
    _ = (z i₀ / z₀ i₀) * z₀ i := by ring

private theorem smoothProj_dim_zero_eq_singleton {n : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n 0 X) : ∃ x₀ : HSpace n, X = {x₀} := by
  obtain ⟨x₀, hx₀⟩ := hX.2.1.nonempty
  obtain ⟨U, V, g, _, _, hVopen, hx₀V, himg, _, _, _⟩ := hX.2.2 x₀ hx₀
  have hXV : X ∩ V = {x₀} := by
    ext y
    constructor
    · intro hy
      have hy_img : y ∈ (fun u => projPt (g u)) '' U := by rwa [himg]
      have hx_img : x₀ ∈ (fun u => projPt (g u)) '' U := by
        rw [himg]; exact ⟨hx₀, hx₀V⟩
      rcases hy_img with ⟨u₁, _, rfl⟩
      rcases hx_img with ⟨u₀, _, hx₀eq⟩
      have hu : u₁ = u₀ := funext fun i => Fin.elim0 i
      rw [hu, hx₀eq]; rfl
    · rintro rfl; exact ⟨hx₀, hx₀V⟩
  refine ⟨x₀, ?_⟩
  ext y
  constructor
  · intro hy
    by_contra hne
    have hsub : X ⊆ V ∪ ({x₀} : Set (HSpace n))ᶜ := by
      intro w _
      by_cases hwx : w = x₀
      · left; rwa [hwx]
      · right; exact hwx
    obtain ⟨w, hwX, hwV, hwne⟩ := hX.2.1.isPreconnected V ({x₀} : Set (HSpace n))ᶜ
      hVopen isOpen_compl_singleton hsub ⟨x₀, hx₀, hx₀V⟩ ⟨y, hy, hne⟩
    have hw_eq : w = x₀ := by
      have : w ∈ X ∩ V := ⟨hwX, hwV⟩
      rw [hXV] at this; exact this
    exact hwne hw_eq
  · rintro rfl; exact hx₀

private theorem smoothProj_dim_zero_smallSupport {n : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n 0 X) : SmallSupport n 0 X := by
  obtain ⟨x₀, hx₀eq⟩ := smoothProj_dim_zero_eq_singleton hX
  refine ⟨hX.1, ?_⟩
  obtain ⟨_, _, hiff⟩ := hX.1
  have hx₀X : x₀ ∈ X := by rw [hx₀eq]; rfl
  obtain ⟨z₀, hz₀_ne, hz₀_pt, _⟩ := (hiff x₀).mp hx₀X
  refine ⟨fun _ i => star (z₀ i), ?_⟩
  intro z hz_ne hzX
  refine ⟨0, ?_⟩
  have hpt : projPt z = projPt z₀ := by
    rw [hx₀eq] at hzX
    rw [Set.mem_singleton_iff.mp hzX, hz₀_pt]
  obtain ⟨c, hc_ne, rfl⟩ := exists_smul_of_projPt_eq hz_ne hz₀_ne hpt
  have hsum : (∑ i : Fin (n + 1), star (z₀ i) * (c • z₀) i) =
      c * ∑ i : Fin (n + 1), z₀ i * star (z₀ i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum]
  exact mul_ne_zero hc_ne (normSum_ne_zero hz₀_ne)

private theorem pos_dim_of_pos_defect {n d k : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) (hk : k ≤ d)
    (hδ : 0 < (hodgeP n d k X).2.1) : 0 < d := by
  by_contra hd0
  have hd : d = 0 := by omega
  have hk0 : k = 0 := by omega
  subst hd; subst hk0
  have hSmall : SmallSupport n 0 X := smoothProj_dim_zero_smallSupport hX
  have hWS : hodgeW n 0 0 X ≤ hodgeS n 0 X := by
    apply Submodule.span_le.mpr
    rintro x ⟨hIn, _, hCyc, _⟩
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨X, Subset.rfl, hSmall, hIn, hCyc⟩)
  have hmap : (hodgeW n 0 0 X).map (hodgeS n 0 X).mkQ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (hodgeS n 0 X)).mpr (hWS hx)
  change 0 < finrank ℚ ↥((hodgeW n 0 0 X).map (hodgeS n 0 X).mkQ) at hδ
  rw [hmap, finrank_bot] at hδ
  omega

end ZeroDimPositivity

section SegreOneTransport

private def permLM {n N : ℕ} (σ : Fin (N + 1) ≃ Fin (n + 1)) :
    HSpace n ≃ₗ[ℝ] HSpace N where
  toFun x ij := x (σ ij.1, σ ij.2)
  invFun y pq := y (σ.symm pq.1, σ.symm pq.2)
  left_inv x := by funext pq; simp
  right_inv y := by funext ij; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def permCLE {n N : ℕ} (σ : Fin (N + 1) ≃ Fin (n + 1)) :
    HSpace n ≃L[ℝ] HSpace N :=
  LinearEquiv.toContinuousLinearEquiv (permLM σ)

private def cleToCMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E ≃L[ℝ] F) : C(E, F) :=
  ⟨Φ, Φ.continuous⟩

private theorem permCLE_projPt {n N : ℕ} (σ : Fin (N + 1) ≃ Fin (n + 1))
    (z : Fin (n + 1) → ℂ) :
    permCLE σ (projPt z) = projPt (z ∘ σ) := by
  funext ij
  simp only [permCLE, permLM, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, projPt, Function.comp_apply]
  congr 1
  exact (Equiv.sum_comp σ (fun s => z s * star (z s))).symm

private theorem permCLE_symm_projPt {n N : ℕ} (σ : Fin (N + 1) ≃ Fin (n + 1))
    (z : Fin (N + 1) → ℂ) :
    (permCLE σ).symm (projPt z) = projPt (z ∘ σ.symm) := by
  funext pq
  simp only [permCLE, permLM, LinearEquiv.coe_toContinuousLinearEquiv_symm', LinearEquiv.coe_symm_mk,
    projPt, Function.comp_apply]
  congr 1
  exact (Equiv.sum_comp σ.symm (fun s => z s * star (z s))).symm

private theorem segreY1_eq_image {n : ℕ} (X : Set (HSpace n)) :
    let N := (n + 1) ^ 1 - 1
    let a : Fin (N + 1) ≃ (Fin 1 → Fin (n + 1)) := Fintype.equivOfCardEq (by simp [N])
    let σ : Fin (N + 1) ≃ Fin (n + 1) := a.trans (Equiv.funUnique (Fin 1) (Fin (n + 1)))
    segreY n X 1 = permCLE σ '' X := by
  intro N a σ
  ext y
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨x 0, hx 0, ?_⟩
    funext ij
    have h := hy ij.1 ij.2
    simp only [Fin.prod_univ_one] at h
    exact h.symm
  · rintro ⟨x₀, hx₀, rfl⟩
    refine ⟨fun _ => x₀, fun _ => hx₀, ?_⟩
    intro i j; simp only [Fin.prod_univ_one]; rfl

private theorem smallSupport_image {n N k : ℕ} (σ : Fin (N + 1) ≃ Fin (n + 1))
    {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    SmallSupport N k (permCLE σ '' Y) := by
  obtain ⟨⟨E, hEhom, hEiff⟩, L, hL⟩ := hY
  refine ⟨⟨MvPolynomial.rename σ.symm '' E, ?_, ?_⟩, fun j i => L j (σ i), ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨e, he⟩ := hEhom f hf
    exact ⟨e, isHomogeneous_rename' he σ.symm⟩
  · intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz_ne, rfl, hz_eq⟩ := (hEiff x).mp hx
      refine ⟨z ∘ σ, ?_, (permCLE_projPt σ z).symm, ?_⟩
      · intro h0; apply hz_ne; funext r; simpa using congrFun h0 (σ.symm r)
      · rintro _ ⟨f, hf, rfl⟩
        rw [MvPolynomial.eval_rename]
        have hcomp : (z ∘ σ) ∘ σ.symm = z := by funext r; simp
        rw [hcomp]; exact hz_eq f hf
    · rintro ⟨z, hz_ne, rfl, hz_eq⟩
      refine ⟨projPt (z ∘ σ.symm), (hEiff _).mpr ⟨z ∘ σ.symm, ?_, rfl, ?_⟩, ?_⟩
      · intro h0; apply hz_ne; funext i; simpa using congrFun h0 (σ i)
      · intro f hf
        have h0 := hz_eq _ ⟨f, hf, rfl⟩
        rwa [MvPolynomial.eval_rename] at h0
      · rw [permCLE_projPt]; congr 1; funext i; simp
  · intro z hz_ne hzY
    rcases hzY with ⟨x, hxY, hx_eq⟩
    have hx_pt : projPt (z ∘ σ.symm) ∈ Y := by
      have h1 : (permCLE σ).symm (projPt z) = x := by
        rw [← hx_eq, ContinuousLinearEquiv.symm_apply_apply]
      rw [← permCLE_symm_projPt, h1]; exact hxY
    have hz'_ne : z ∘ σ.symm ≠ 0 := by
      intro h0; apply hz_ne; funext i; simpa using congrFun h0 (σ i)
    obtain ⟨j, hj⟩ := hL (z ∘ σ.symm) hz'_ne hx_pt
    refine ⟨j, ?_⟩
    have hsum : (∑ i : Fin (N + 1), L j (σ i) * z i) =
        ∑ r : Fin (n + 1), L j r * (z ∘ σ.symm) r := by
      calc
        (∑ i : Fin (N + 1), L j (σ i) * z i)
            = ∑ i : Fin (N + 1), L j (σ i) * (z ∘ σ.symm) (σ i) :=
              Fintype.sum_congr _ _ fun i => by simp
        _ = ∑ r : Fin (n + 1), L j r * (z ∘ σ.symm) r :=
              Equiv.sum_comp σ (fun r => L j r * (z ∘ σ.symm) r)
    rwa [hsum]

private def mapSimplex {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) (s : Simplex k E) : Simplex k F :=
  φ.comp s

private noncomputable def mapChain {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) : Chain k E →ₗ[ℚ] Chain k F where
  toFun := Finsupp.mapDomain (mapSimplex φ)
  map_add' _ _ := Finsupp.mapDomain_add
  map_smul' _ _ := Finsupp.mapDomain_smul _ _

private theorem mapChain_single {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) (s : Simplex k E) (q : ℚ) :
    mapChain φ (Finsupp.single s q) = Finsupp.single (mapSimplex φ s) q :=
  Finsupp.mapDomain_single

private theorem mapChain_comp {k : ℕ} {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    (ψ : C(F, G)) (φ : C(E, F)) (c : Chain k E) :
    mapChain ψ (mapChain φ c) = mapChain (ψ.comp φ) c := by
  change Finsupp.mapDomain (mapSimplex ψ) (Finsupp.mapDomain (mapSimplex φ) c) =
    Finsupp.mapDomain (mapSimplex (ψ.comp φ)) c
  rw [← Finsupp.mapDomain_comp]; rfl

private theorem mapChain_id {k : ℕ} {E : Type*} [TopologicalSpace E] (c : Chain k E) :
    mapChain (ContinuousMap.id E) c = c := by
  change Finsupp.mapDomain (mapSimplex (ContinuousMap.id E)) c = c
  have hid : mapSimplex (k := k) (ContinuousMap.id E) = id := by funext s; ext t; rfl
  rw [hid, Finsupp.mapDomain_id]

private theorem mapChain_boundary {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) (b : Chain (k + 1) E) :
    mapChain φ (boundary k b) = boundary k (mapChain φ b) := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [boundary, mapChain_single, Finsupp.linearCombination_single, map_smul, map_sum]
    rfl

private theorem mapChain_isCycle {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) {c : Chain k E} (hc : IsCycle c) :
    IsCycle (mapChain φ c) := by
  cases k with
  | zero => trivial
  | succ j => change boundary j (mapChain φ c) = 0; rw [← mapChain_boundary, hc, map_zero]

private theorem mapChain_chainIn {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) {X : Set E} {c : Chain k E} (hc : ChainIn X c) :
    ChainIn (φ '' X) (mapChain φ c) := by
  intro s hs t
  have hmem : s ∈ (Finsupp.mapDomain (mapSimplex φ) c).support := Finsupp.mem_support_iff.mpr hs
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hmem) with ⟨s₀, hs₀, rfl⟩
  exact ⟨s₀ t, hc s₀ (Finsupp.mem_support_iff.mp hs₀) t, rfl⟩

private theorem mapChain_isSmoothChain {k : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E ≃L[ℝ] F) {c : Chain k E} (hc : IsSmoothChain c) :
    IsSmoothChain (mapChain (cleToCMap Φ) c) := by
  intro s hs
  have hmem : s ∈ (Finsupp.mapDomain (mapSimplex (cleToCMap Φ)) c).support :=
    Finsupp.mem_support_iff.mpr hs
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hmem) with ⟨s₀, hs₀, rfl⟩
  obtain ⟨g, hg_sm, hg_eq⟩ := hc s₀ (Finsupp.mem_support_iff.mp hs₀)
  refine ⟨Φ ∘ g, fun r => Φ.contDiff.comp (hg_sm r), fun t => ?_⟩
  simp [mapSimplex, cleToCMap, hg_eq t]

private noncomputable def pullForm {E F : Type*} {m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (ω : AmbientForm F m) : AmbientForm E m :=
  fun y => (ω (L y)).compContinuousLinearMap L

private theorem pullForm_contDiff {E F : Type*} {m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {ω : AmbientForm F m} (hω : ∀ r : ℕ, ContDiff ℝ r ω) :
    ∀ r : ℕ, ContDiff ℝ r (pullForm L ω) := by
  intro r
  let compCLM : (F [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (E := E) (E' := F) (F := ℂ) L
  have hEq : pullForm L ω = compCLM ∘ ω ∘ L := rfl
  rw [hEq]
  exact compCLM.contDiff.comp ((hω r).comp L.contDiff)

private theorem pullForm_extDeriv {E F : Type*} {m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {ω : AmbientForm F m} (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (y : E) (v : Fin (m + 1) → E) :
    extDeriv (pullForm L ω) y v = extDeriv ω (L y) (L ∘ v) := by
  let compCLM : (F [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (E := E) (E' := F) (F := ℂ) L
  have hω_diff : DifferentiableAt ℝ ω (L y) :=
    (hω 1).differentiable (by decide) (L y)
  have hfderiv : fderiv ℝ (pullForm L ω) y =
      compCLM.comp ((fderiv ℝ ω (L y)).comp L) := by
    have h1 : HasFDerivAt (fun x => ω (L x)) ((fderiv ℝ ω (L y)).comp L) y :=
      hω_diff.hasFDerivAt.comp y L.hasFDerivAt
    have h2 : HasFDerivAt (fun x => compCLM (ω (L x)))
        (compCLM.comp ((fderiv ℝ ω (L y)).comp L)) y :=
      compCLM.hasFDerivAt.comp y h1
    exact h2.fderiv
  simp only [extDeriv, hfderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply]
  rfl

private def openSimplex (j : ℕ) : Set (Param j) :=
  {u | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}

private theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem isOpen_openSimplex (j : ℕ) : IsOpen (openSimplex j) := by
  have h1 : IsOpen {u : Param j | ∀ i, 0 < u i} := by
    have : {u : Param j | ∀ i, 0 < u i} = ⋂ i : Fin j, {u : Param j | 0 < u i} := by ext u; simp
    rw [this]; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have h2 : IsOpen {u : Param j | ∑ i, u i < 1} :=
    isOpen_lt (continuous_finset_sum' Finset.univ (fun i (u : Param j) => u i)
      fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

private theorem openSimplex_subset (j : ℕ) : openSimplex j ⊆ stdSimplex j := by
  rintro u ⟨hpos, hsum⟩
  exact ⟨fun i => le_of_lt (hpos i), le_of_lt hsum⟩

private theorem measure_stdSimplex_diff_openSimplex (j : ℕ) :
    volume (stdSimplex j \ openSimplex j) = 0 := by
  have hsub : stdSimplex j \ openSimplex j ⊆
      (⋃ i : Fin j, {u : Param j | u i = 0}) ∪ {u : Param j | ∑ i, u i = 1} := by
    rintro u ⟨⟨hge, hle⟩, hnot⟩
    by_contra h
    have h1 : ∀ i : Fin j, u i ≠ 0 := fun i hi =>
      h (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, hi⟩))
    have h2 : ∑ i, u i ≠ 1 := fun hs => h (Set.mem_union_right _ hs)
    apply hnot
    exact ⟨fun i => lt_of_le_of_ne (hge i) (Ne.symm (h1 i)), lt_of_le_of_ne hle h2⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · refine measure_iUnion_null fun i => ?_
    let S : Submodule ℝ (Param j) := LinearMap.ker (LinearMap.proj i)
    have hS_ne : S ≠ ⊤ := by
      intro htop
      have hmem : (Pi.single i (1 : ℝ) : Param j) ∈ S := by rw [htop]; trivial
      simp [S] at hmem
    have hset : {u : Param j | u i = 0} = (S : Set (Param j)) := by ext u; simp [S]
    rw [hset]; exact Measure.addHaar_submodule volume S hS_ne
  · by_cases hj : j = 0
    · subst hj
      have hemp : {u : Param 0 | ∑ i : Fin 0, u i = 1} = ∅ := by ext u; simp
      rw [hemp, measure_empty]
    · let f : Param j →ₗ[ℝ] ℝ :=
        { toFun := fun u => ∑ i, u i
          map_add' := fun _ _ => Finset.sum_add_distrib
          map_smul' := fun _ _ => by simp [Finset.mul_sum] }
      let i₀ : Fin j := ⟨0, Nat.pos_of_ne_zero hj⟩
      let p₀ : Param j := Pi.single i₀ (1 : ℝ)
      let S : Submodule ℝ (Param j) := LinearMap.ker f
      have hS_ne : S ≠ ⊤ := by
        intro htop
        have hmem : p₀ ∈ S := by rw [htop]; trivial
        simp [S, f, p₀] at hmem
      have hsingle : ∑ x : Fin j, (Pi.single i₀ (1 : ℝ) : Param j) x = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro b _ hb; exact Pi.single_eq_of_ne hb _
        · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
      have hpre : {u : Param j | ∑ i, u i = 1} = (fun u => u + (-p₀)) ⁻¹' (S : Set (Param j)) := by
        ext u
        change (∑ i, u i = 1) ↔ ∑ i, (u i + -((Pi.single i₀ (1 : ℝ) : Param j) i)) = 0
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hsingle]
        constructor <;> intro h <;> linarith
      rw [hpre, MeasureTheory.measure_preimage_add_right]
      exact Measure.addHaar_submodule volume S hS_ne

private theorem measurableSet_stdSimplex (j : ℕ) : MeasurableSet (stdSimplex j) := by
  have h1 : MeasurableSet {u : Param j | ∀ i, 0 ≤ u i} := by
    have : {u : Param j | ∀ i, 0 ≤ u i} = ⋂ i : Fin j, {u : Param j | 0 ≤ u i} := by ext u; simp
    rw [this]; exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have h2 : MeasurableSet {u : Param j | ∑ i, u i ≤ 1} :=
    measurableSet_le (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
      measurable_const
  exact h1.inter h2

private theorem simplexPeriod_pullForm {n N j : ℕ}
    (σ : Fin (N + 1) ≃ Fin (n + 1))
    (ω : AmbientForm (HSpace n) j)
    {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s) :
    simplexPeriod (pullForm (permCLE σ).symm.toContinuousLinearMap ω)
      (mapSimplex (cleToCMap (permCLE σ)) s) = simplexPeriod ω s := by
  let Φ := permCLE σ
  let s' : Simplex j (HSpace N) := mapSimplex (cleToCMap Φ) s
  have hs' : IsSmoothSimplex s' := by
    obtain ⟨g, hg_sm, hg_eq⟩ := hs
    exact ⟨Φ ∘ g, fun r => Φ.contDiff.comp (hg_sm r),
      fun t => by simp [s', mapSimplex, cleToCMap, hg_eq t]⟩
  let g₁ := simplexExtension s'
  let g₀ := simplexExtension s
  have hg₀_def : g₀ = Classical.choose hs := dif_pos hs
  have hg₁_def : g₁ = Classical.choose hs' := dif_pos hs'
  have hg₀_sm : ∀ r : ℕ, ContDiff ℝ r g₀ := by
    rw [hg₀_def]; exact (Classical.choose_spec hs).1
  have hg₀_eq : ∀ t : BarySimplex j, g₀ (fun i => t.val i.succ) = s t := by
    rw [hg₀_def]; exact (Classical.choose_spec hs).2
  have hg₁_eq : ∀ t : BarySimplex j, g₁ (fun i => t.val i.succ) = s' t := by
    rw [hg₁_def]; exact (Classical.choose_spec hs').2
  have heq_on : ∀ u ∈ stdSimplex j, g₁ u = Φ (g₀ u) := by
    intro u hu
    let w : Fin (j + 1) → ℝ := Fin.cons (1 - ∑ i, u i) u
    have hw : w ∈ _root_.stdSimplex ℝ (Fin (j + 1)) := by
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.cases ?_ ?_ i
        · simp [w]; linarith [hu.2]
        · intro k; simp [w, hu.1 k]
      · simp [w, Fin.sum_univ_succ]
    let b : BarySimplex j := ⟨w, hw⟩
    have hb : (fun i : Fin j => b.val i.succ) = u := by funext i; simp [b, w]
    have h1 := hg₁_eq b
    have h0 := hg₀_eq b
    rw [hb] at h1 h0
    rw [h1, h0]; rfl
  have hae : ∀ᵐ u ∂(volume.restrict (stdSimplex j)),
      pullForm Φ.symm.toContinuousLinearMap ω (g₁ u) (fun i => fderiv ℝ g₁ u (Pi.single i (1 : ℝ))) =
        ω (g₀ u) (fun i => fderiv ℝ g₀ u (Pi.single i (1 : ℝ))) := by
    have hopen_ae : ∀ᵐ u ∂(volume.restrict (stdSimplex j)), u ∈ openSimplex j := by
      rw [ae_restrict_iff' (measurableSet_stdSimplex j), ae_iff]
      have hset : {u | ¬(u ∈ stdSimplex j → u ∈ openSimplex j)} = stdSimplex j \ openSimplex j := by
        ext u; simp
      rw [hset]; exact measure_stdSimplex_diff_openSimplex j
    filter_upwards [hopen_ae] with u hu
    have hev : g₁ =ᶠ[nhds u] (fun v => Φ (g₀ v)) :=
      Filter.eventually_of_mem ((isOpen_openSimplex j).mem_nhds hu) fun v hv =>
        heq_on v (openSimplex_subset j hv)
    have hval : g₁ u = Φ (g₀ u) := heq_on u (openSimplex_subset j hu)
    have hfd : fderiv ℝ g₁ u = Φ.toContinuousLinearMap.comp (fderiv ℝ g₀ u) := by
      rw [hev.fderiv_eq]
      exact (Φ.hasFDerivAt.comp u ((hg₀_sm 1).differentiable (by decide) u).hasFDerivAt).fderiv
    simp only [pullForm, hval, hfd, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    congr 1; funext i; exact Φ.symm_apply_apply _
  exact setIntegral_congr_ae (measurableSet_stdSimplex j)
    (by rwa [ae_restrict_iff' (measurableSet_stdSimplex j)] at hae)

private theorem period_pullForm {n N j : ℕ}
    (σ : Fin (N + 1) ≃ Fin (n + 1))
    (ω : AmbientForm (HSpace n) j)
    {c : Chain j (HSpace n)} (hc : IsSmoothChain c) :
    period (pullForm (permCLE σ).symm.toContinuousLinearMap ω)
      (mapChain (cleToCMap (permCLE σ)) c) = period ω c := by
  let Φ := permCLE σ
  have hinj : Function.Injective (mapSimplex (k := j) (cleToCMap Φ)) := by
    intro s₁ s₂ h; exact ContinuousMap.ext fun t => Φ.injective (DFunLike.congr_fun h t)
  unfold period mapChain
  change (Finsupp.mapDomain (mapSimplex (cleToCMap Φ)) c).sum _ = _
  rw [Finsupp.sum_mapDomain_index_inj hinj]
  refine Finsupp.sum_congr fun s hs => ?_
  rw [simplexPeriod_pullForm σ ω (hc s (Finsupp.mem_support_iff.mp hs))]

private theorem offDiagonalTest_pullForm {n N d k : ℕ}
    (σ : Fin (N + 1) ≃ Fin (n + 1))
    {X : Set (HSpace n)} {ω : AmbientForm (HSpace N) (2 * k)}
    (hω : OffDiagonalTest (permCLE σ '' X) d k ω) :
    OffDiagonalTest X d k (pullForm (permCLE σ).toContinuousLinearMap ω) := by
  obtain ⟨hsm, a, b, hab, hne, hcond⟩ := hω
  refine ⟨pullForm_contDiff _ hsm, a, b, hab, hne, ?_⟩
  intro U g hg u hu
  let g' : HChartSpace d → (Fin (N + 1) → ℂ) := fun t i => g t (σ i)
  have hg' : HolLiftInto (permCLE σ '' X) U g' := by
    refine ⟨hg.1, ?_, ?_⟩
    · rw [differentiableOn_pi]; intro i; exact (differentiableOn_pi.mp hg.2.1) (σ i)
    · intro t ht
      obtain ⟨hne0, hmemX⟩ := hg.2.2 t ht
      refine ⟨?_, ⟨projPt (g t), hmemX, permCLE_projPt σ (g t)⟩⟩
      intro h0; apply hne0; funext r; simpa [g'] using congrFun h0 (σ.symm r)
  have hcomp_eq : (fun t => projPt (g' t)) = fun t => permCLE σ (projPt (g t)) := by
    funext t; exact (permCLE_projPt σ (g t)).symm
  have hpg_diff : DifferentiableAt ℝ (fun t => projPt (g t)) u :=
    (differentiableAt_projPt (hg.2.2 u hu).1).comp u
      ((hg.2.1.differentiableAt (hg.1.mem_nhds hu)).restrictScalars ℝ)
  have hfd : fderiv ℝ (fun t => projPt (g' t)) u =
      (permCLE σ).toContinuousLinearMap.comp (fderiv ℝ (fun t => projPt (g t)) u) := by
    rw [hcomp_eq]; exact ((permCLE σ).hasFDerivAt.comp u hpg_diff.hasFDerivAt).fderiv
  obtain ⟨hclosed, htype⟩ := hcond U g' hg' u hu
  refine ⟨?_, ?_⟩
  · intro v
    rw [pullForm_extDeriv _ hsm]
    have h1 := hclosed v
    rw [hfd, hcomp_eq] at h1
    simpa [Function.comp_def] using h1
  · intro z hz v
    have h2 := htype z hz v
    rw [hfd, hcomp_eq] at h2
    simpa [pullForm, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] using h2

private theorem transport_directions {n N d k : ℕ}
    (σ : Fin (N + 1) ≃ Fin (n + 1)) (X : Set (HSpace n))
    (hdir : (hodgeP n d k X).2.2.1) :
    (hodgeP N d k (permCLE σ '' X)).2.2.1 := by
  let Φ := permCLE σ
  let push : Chain (2 * k) (HSpace n) →ₗ[ℚ] Chain (2 * k) (HSpace N) := mapChain (cleToCMap Φ)
  let pull : Chain (2 * k) (HSpace N) →ₗ[ℚ] Chain (2 * k) (HSpace n) := mapChain (cleToCMap Φ.symm)
  have hpull_push : ∀ c, pull (push c) = c := by
    intro c; rw [mapChain_comp]
    have hcomp : (cleToCMap Φ.symm).comp (cleToCMap Φ) = ContinuousMap.id _ :=
      ContinuousMap.ext fun x => Φ.symm_apply_apply x
    rw [hcomp, mapChain_id]
  have hpush_pull : ∀ c, push (pull c) = c := by
    intro c; rw [mapChain_comp]
    have hcomp : (cleToCMap Φ).comp (cleToCMap Φ.symm) = ContinuousMap.id _ :=
      ContinuousMap.ext fun y => Φ.apply_symm_apply y
    rw [hcomp, mapChain_id]
  have hpushW : ∀ c ∈ hodgeW n d k X, push c ∈ hodgeW N d k (Φ '' X) := by
    intro c hc
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun a _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ a hx) hc
    rintro x ⟨hIn, hSm, hCyc, hPer⟩
    refine Submodule.subset_span ⟨mapChain_chainIn (cleToCMap Φ) hIn, mapChain_isSmoothChain Φ hSm,
      mapChain_isCycle _ hCyc, ?_⟩
    intro ω hω
    have hω' := offDiagonalTest_pullForm σ hω
    have hEq : period (pullForm Φ.toContinuousLinearMap ω) x = period ω (push x) := by
      have h1 := period_pullForm σ.symm ω (mapChain_isSmoothChain Φ hSm)
      have hsymm : (permCLE σ.symm).symm = Φ := rfl
      have hpull_eq : mapChain (cleToCMap (permCLE σ.symm)) (push x) = x := hpull_push x
      rw [hsymm, hpull_eq] at h1; exact h1
    rw [← hEq]; exact hPer _ hω'
  have hpushB : ∀ c ∈ hodgeB n k X, push c ∈ hodgeB N k (Φ '' X) := by
    intro c hc
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun a _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ a hx) hc
    rintro x ⟨b, hbIn, rfl⟩
    exact Submodule.subset_span ⟨mapChain (cleToCMap Φ) b, mapChain_chainIn (cleToCMap Φ) hbIn,
      (mapChain_boundary _ b).symm⟩
  have hpushS : ∀ c ∈ hodgeS n k X, push c ∈ hodgeS N k (Φ '' X) := by
    intro c hc
    rcases Submodule.mem_sup.mp hc with ⟨b, hb, s, hs, rfl⟩
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (hpushB b hb)) ?_
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun a _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ a hx) hs
    rintro x ⟨Y, hYX, hSmall, hInY, hCyc⟩
    exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨Φ '' Y, Set.image_mono hYX, smallSupport_image σ hSmall,
        mapChain_chainIn (cleToCMap Φ) hInY, mapChain_isCycle _ hCyc⟩)
  have hpullB : ∀ c ∈ hodgeB N k (Φ '' X), pull c ∈ hodgeB n k X := by
    intro c hc
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun a _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ a hx) hc
    rintro x ⟨b, hbIn, rfl⟩
    have hbIn' : ChainIn X (mapChain (cleToCMap Φ.symm) b) := by
      have h1 := mapChain_chainIn (cleToCMap Φ.symm) hbIn
      have himg : cleToCMap Φ.symm '' (Φ '' X) = X := by ext p; simp [cleToCMap, Φ]
      rwa [himg] at h1
    exact Submodule.subset_span ⟨mapChain (cleToCMap Φ.symm) b, hbIn',
      (mapChain_boundary _ b).symm⟩
  have hpullS : ∀ c ∈ hodgeS N k (Φ '' X), pull c ∈ hodgeS n k X := by
    intro c hc
    rcases Submodule.mem_sup.mp hc with ⟨b, hb, s, hs, rfl⟩
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (hpullB b hb)) ?_
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun a _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ a hx) hs
    rintro x ⟨Y, hYX, hSmall, hInY, hCyc⟩
    have hsub : Φ.symm '' Y ⊆ X := by
      rintro p ⟨y, hy, rfl⟩; rcases hYX hy with ⟨q, hq, rfl⟩; simpa [Φ] using hq
    exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨Φ.symm '' Y, hsub, smallSupport_image σ.symm hSmall,
        mapChain_chainIn (cleToCMap Φ.symm) hInY, mapChain_isCycle _ hCyc⟩)
  have hpullT : ∀ (f : Dual ℚ (Chain (2 * k) (HSpace n))),
      hodgeT n d k X f → hodgeT N d k (Φ '' X) (f.comp pull) := by
    intro f ⟨hBker, η, hη_sm, hη_type, hη_per⟩
    refine ⟨fun c hc => hBker (hpullB c hc),
      pullForm Φ.symm.toContinuousLinearMap η, pullForm_contDiff _ hη_sm, ?_, ?_⟩
    · intro U g hg u hu
      let g₀ : HChartSpace d → (Fin (n + 1) → ℂ) := fun t r => g t (σ.symm r)
      have hg₀ : HolLiftInto X U g₀ := by
        refine ⟨hg.1, ?_, ?_⟩
        · rw [differentiableOn_pi]; intro r; exact (differentiableOn_pi.mp hg.2.1) (σ.symm r)
        · intro t ht
          obtain ⟨hne0, hmemY⟩ := hg.2.2 t ht
          refine ⟨?_, ?_⟩
          · intro h0; apply hne0; funext i; simpa [g₀] using congrFun h0 (σ i)
          · rcases hmemY with ⟨x, hx, hx_eq⟩
            have h1 : Φ.symm (projPt (g t)) = x := by rw [← hx_eq, Φ.symm_apply_apply]
            change projPt (g t ∘ σ.symm) ∈ X
            rw [← permCLE_symm_projPt, h1]; exact hx
      have hcomp_eq : (fun t => projPt (g₀ t)) = fun t => Φ.symm (projPt (g t)) := by
        funext t; exact (permCLE_symm_projPt σ (g t)).symm
      have hpg_diff : DifferentiableAt ℝ (fun t => projPt (g t)) u :=
        (differentiableAt_projPt (hg.2.2 u hu).1).comp u
          ((hg.2.1.differentiableAt (hg.1.mem_nhds hu)).restrictScalars ℝ)
      have hfd : fderiv ℝ (fun t => projPt (g₀ t)) u =
          Φ.symm.toContinuousLinearMap.comp (fderiv ℝ (fun t => projPt (g t)) u) := by
        rw [hcomp_eq]; exact (Φ.symm.hasFDerivAt.comp u hpg_diff.hasFDerivAt).fderiv
      obtain ⟨hclosed, htype⟩ := hη_type U g₀ hg₀ u hu
      refine ⟨?_, ?_⟩
      · intro v
        rw [pullForm_extDeriv _ hη_sm]
        have h1 := hclosed v
        rw [hfd, hcomp_eq] at h1
        simpa [Function.comp_def] using h1
      · intro z hz v
        have h2 := htype z hz v
        rw [hfd, hcomp_eq] at h2
        simpa [pullForm, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] using h2
    · intro x ⟨hIn, hSm, hCyc⟩
      have hIn' : ChainIn X (pull x) := by
        have h1 := mapChain_chainIn (cleToCMap Φ.symm) hIn
        have himg : cleToCMap Φ.symm '' (Φ '' X) = X := by ext p; simp [cleToCMap, Φ]
        rwa [himg] at h1
      have hSm' : IsSmoothChain (pull x) := mapChain_isSmoothChain Φ.symm hSm
      have hCyc' : IsCycle (pull x) := mapChain_isCycle _ hCyc
      rw [LinearMap.comp_apply, hη_per (pull x) ⟨hIn', hSm', hCyc'⟩]
      have hp := period_pullForm σ η hSm'
      rw [show mapChain (cleToCMap Φ) (pull x) = x from hpush_pull x] at hp
      exact hp.symm
  obtain ⟨e, heWS, t, htW, u, f, huT, hfT, hue, hut, hft, hfS⟩ := hdir
  refine ⟨push e, ⟨hpushW e heWS.1, hpushS e heWS.2⟩, push t, hpushW t htW,
    u.comp pull, f.comp pull, hpullT u huT, hpullT f hfT, ?_, ?_, ?_, ?_⟩
  · simp [LinearMap.comp_apply, hpull_push, hue]
  · simp [LinearMap.comp_apply, hpull_push, hut]
  · simp [LinearMap.comp_apply, hpull_push, hft]
  · intro c hc; exact hfS (hpullS c hc)

end SegreOneTransport

def H1 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d, d ≤ 2 * k → 0 < d →
  let C := Chain (2 * k) (HSpace n)
  let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
    ∀ η, OffDiagonalTest X d k η → period η x = 0}
  let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2 * k) b = x}
  let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
  let T := fun f : Dual ℚ C => B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2 * k),
    (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
      let a := fun y => projPt (g y)
      let D := fderiv ℝ a x
      (∀ v, extDeriv η (a x) (D ∘ v) = 0) ∧ ∀ z : ℂ, ‖z‖ = 1 → ∀ v,
      η (a x) (fun i => D (z • v i)) = z ^ k * star z ^ k * η (a x) (D ∘ v)) ∧
    ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x : ℂ) = period η x
  ∃ e ∈ W ⊓ S, ∃ u, T u ∧ u e = 1

def H2 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d, d ≤ 2 * k → 0 < d →
  let C := Chain (2 * k) (HSpace n)
  let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
    ∀ η, OffDiagonalTest X d k η → period η x = 0}
  let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2 * k) b = x}
  let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
  let T := fun f : Dual ℚ C => B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2 * k),
    (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
      let a := fun y => projPt (g y)
      let D := fderiv ℝ a x
      (∀ v, extDeriv η (a x) (D ∘ v) = 0) ∧ ∀ z : ℂ, ‖z‖ = 1 → ∀ v,
      η (a x) (fun i => D (z • v i)) = z ^ k * star z ^ k * η (a x) (D ∘ v)) ∧
    ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x : ℂ) = period η x
  ∀ t ∈ W, t ∉ S → ∃ f, T f ∧ f t = 1 ∧ S ≤ f.ker

def H3 : Prop :=
  let p := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2 * k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest X d k η → period η x = 0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2 * k) b = x}
    let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
    let T := fun f : Dual ℚ C => B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2 * k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v) = 0) ∧ ∀ z : ℂ, ‖z‖ = 1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z ^ k * star z ^ k * η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x : ℂ) = period η x
    (finrank ℚ (W.map S.mkQ),
      fun r => ∃ L : Dual ℚ C →ₗ[ℚ] (Fin r → ℚ),
        ∀ f, T f → S ≤ f.ker → L f = 0 → ∀ x, ChainIn X x → IsCycle x → f x = 0)
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d, d ≤ 2 * k →
  0 < d → (p n d (d - k) X).2 (p n d k X).1

section MainProof

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1.H1 := by
  intro hPol hSep hTests n d X hX k hk hupper
  refine ⟨?_, ?_, ?_⟩
  · intro hδ
    have hd : 0 < d := pos_dim_of_pos_defect hX hk hδ
    refine ⟨hd, ?_⟩
    have hne_bot : (hodgeW n d k X).map (hodgeS n k X).mkQ ≠ ⊥ := by
      intro hbot
      change 0 < finrank ℚ ↥((hodgeW n d k X).map (hodgeS n k X).mkQ) at hδ
      rw [hbot, finrank_bot] at hδ
      omega
    have hex : ∃ v ∈ (hodgeW n d k X).map (hodgeS n k X).mkQ, v ≠ 0 := by
      by_contra h
      exact hne_bot ((Submodule.eq_bot_iff _).mpr fun v hv =>
        Classical.not_not.mp fun hne => h ⟨v, hv, hne⟩)
    obtain ⟨_, ⟨t₀, ht₀W, rfl⟩, ht₀_ne⟩ := hex
    have ht₀_notS : t₀ ∉ hodgeS n k X := fun ht₀S =>
      ht₀_ne ((Submodule.Quotient.mk_eq_zero (hodgeS n k X)).mpr ht₀S)
    obtain ⟨e, heWS, u, huT, hue⟩ := hPol n d X hX k hk hupper hd
    let t := t₀ - (u t₀) • e
    have htW : t ∈ hodgeW n d k X :=
      Submodule.sub_mem _ ht₀W (Submodule.smul_mem _ _ heWS.1)
    have ht_notS : t ∉ hodgeS n k X := by
      intro htS
      have ht₀S : t₀ ∈ hodgeS n k X := by
        have hadd := Submodule.add_mem _ htS (Submodule.smul_mem _ (u t₀) heWS.2)
        simpa [t] using hadd
      exact ht₀_notS ht₀S
    have hut : u t = 0 := by simp [t, map_sub, map_smul, hue]
    obtain ⟨f, hfT, hft, hfS⟩ := hSep n d X hX k hk hupper hd t htW ht_notS
    have hdirX : (hodgeP n d k X).2.2.1 :=
      ⟨e, heWS, t, htW, u, f, huT, hfT, hue, hut, hft, hfS⟩
    change (hodgeP ((n + 1) ^ 1 - 1) (1 * d) (1 * k) (segreY n X 1)).2.2.1
    rw [one_mul, one_mul, segreY1_eq_image]
    exact transport_directions _ X hdirX
  · intro hd
    exact hTests n d X hX k hk hupper hd
  · intro m hm
    exact smoothProj_segre hm _ hX

end MainProof

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1_H1_R1
