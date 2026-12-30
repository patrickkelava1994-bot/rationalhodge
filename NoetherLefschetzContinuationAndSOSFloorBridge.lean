import SpiralGlobalMinCalibrationBridge
import Mathlib

/-!
# Noether–Lefschetz Continuation Tube, Bloch Semiregularity, Sphere-SOS
# Positivstellensatz & Dual-Nullspace Lower Bounds
(`NoetherLefschetzContinuationAndSOSFloorBridge.lean`)

Toolchain: `leanprover/lean4:v4.33.1`.
Discipline: Zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings
(`[propext, Classical.choice, Quot.sound]` only).

Formalizes:
1. `discrete_homotopy_pl_tube_tracking`: predictor-corrector continuation stays
   strictly inside a Polyak–Łojasiewicz contraction tube `dist ≤ q * ρ < ρ`
   across arbitrarily many steps `K` whenever `Δ_step < (1 - q) * ρ`.
2. `bloch_semiregularity_unobstructed_nl_deformation`: Bloch's semiregularity
   map `π_Bloch : H1_N →ₗ[R] H13` forces `ker ob = ker (π_Bloch.comp ob)` when
   injective, and localizes every obstructed NL tangent direction inside `ker π_Bloch`.
3. `spherical_sos_gram_positivstellensatz_global_floor` and
   `nonconvex_quartic_sphere_sos_witness`: exact Sum-of-Squares global floor
   certification on compact spheres, including an explicit non-convex quartic on
   `S¹` separating the deceptive axis stationary value `9 / 20` from the certified
   global minimum `1 / 5`.
4. `dual_nullspace_certifies_varpro_lower_bound`: any unit vector `w ∈ ker (Macᵀ)`
   produces a rigorous lower bound `1/2 * (w · G)² ≤ 1/2 * ‖G - Mac A‖²` uniformly
   over all cofactor vectors `A`.
-/

namespace NoetherLefschetzContinuationAndSOSFloorBridge

open Real
open scoped BigOperators

section HomotopyTubeTracking

/-- Discrete continuation iterates applying local corrector `corr k` sequentially along a path. -/
def xIter {X : Type*} (corr : ℕ → X → X) (x₀ : X) : ℕ → X
  | 0 => corr 0 x₀
  | k + 1 => corr (k + 1) (xIter corr x₀ k)

/-- **Theorem 1 — Discrete Homotopy PL Tube Tracking:**
If each step moves the true solution by at most `Δ_step` and `corr k` contracts
any point within radius `ρ` by factor `q` with `q * ρ + Δ_step < ρ`, then
starting inside the initial `ρ`-basin keeps **every** iterate `k ≤ K` strictly
inside the contraction tube `dist (xIter k) (M_true k) ≤ q * ρ < ρ`. -/
theorem discrete_homotopy_pl_tube_tracking
    {X : Type*} [PseudoMetricSpace X]
    (K : ℕ) (M_true : ℕ → X) (corr : ℕ → X → X) (x₀ : X)
    (ρ Δ_step q : ℝ)
    (hΔ_nn : 0 ≤ Δ_step) (hq_nn : 0 ≤ q) (htube : q * ρ + Δ_step < ρ)
    (hstep : ∀ k : ℕ, k < K → dist (M_true k) (M_true (k + 1)) ≤ Δ_step)
    (hcorr : ∀ (k : ℕ) (x : X), dist x (M_true k) < ρ →
      dist (corr k x) (M_true k) ≤ q * dist x (M_true k))
    (hinit : dist x₀ (M_true 0) < ρ) :
    q * ρ < ρ ∧
    ∀ k : ℕ, k ≤ K →
      dist (xIter corr x₀ k) (M_true k) ≤ q * ρ ∧
      dist (xIter corr x₀ k) (M_true k) < ρ := by
  have hqρ_lt : q * ρ < ρ := by linarith
  refine ⟨hqρ_lt, ?_⟩
  intro k hk
  induction k with
  | zero =>
    have hle : dist (xIter corr x₀ 0) (M_true 0) ≤ q * ρ := by
      calc dist (corr 0 x₀) (M_true 0)
          ≤ q * dist x₀ (M_true 0) := hcorr 0 x₀ hinit
        _ ≤ q * ρ := mul_le_mul_of_nonneg_left hinit.le hq_nn
    exact ⟨hle, lt_of_le_of_lt hle hqρ_lt⟩
  | succ k ih =>
    have hk_le : k ≤ K := Nat.le_of_succ_le hk
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    have hprev := (ih hk_le).1
    have hnext_lt : dist (xIter corr x₀ k) (M_true (k + 1)) < ρ := by
      have htri := dist_triangle (xIter corr x₀ k) (M_true k) (M_true (k + 1))
      have hs := hstep k hk_lt
      linarith
    have hle : dist (xIter corr x₀ (k + 1)) (M_true (k + 1)) ≤ q * ρ := by
      calc dist (corr (k + 1) (xIter corr x₀ k)) (M_true (k + 1))
          ≤ q * dist (xIter corr x₀ k) (M_true (k + 1)) := hcorr (k + 1) _ hnext_lt
        _ ≤ q * ρ := mul_le_mul_of_nonneg_left hnext_lt.le hq_nn
    exact ⟨hle, lt_of_le_of_lt hle hqρ_lt⟩

end HomotopyTubeTracking

section BlochSemiregularity

/-- **Theorem 2 — Bloch Semiregularity & Obstruction Localization:**
If `ob : T_mod →ₗ[R] H1_N` is the surface deformation obstruction and
`π_Bloch : H1_N →ₗ[R] H13` is Bloch's semiregularity map, then:
1. Every geometric deformation tangent lies in the Noether–Lefschetz tangent space;
2. When `π_Bloch` is injective (semiregular), `ker ob = ker (π_Bloch.comp ob)`;
3. Any obstructed NL tangent direction maps to a nonzero element of `ker π_Bloch`. -/
theorem bloch_semiregularity_unobstructed_nl_deformation
    {R T_mod H1_N H13 : Type*} [CommRing R]
    [AddCommGroup T_mod] [Module R T_mod]
    [AddCommGroup H1_N] [Module R H1_N]
    [AddCommGroup H13] [Module R H13]
    (ob : T_mod →ₗ[R] H1_N) (π_Bloch : H1_N →ₗ[R] H13) :
    let Geom_tan := LinearMap.ker ob
    let NL_tan := LinearMap.ker (π_Bloch.comp ob)
    Geom_tan ≤ NL_tan ∧
    (Function.Injective π_Bloch → Geom_tan = NL_tan) ∧
    (∀ v : T_mod, v ∈ NL_tan → v ∉ Geom_tan →
      ob v ≠ 0 ∧ ob v ∈ LinearMap.ker π_Bloch) := by
  intro Geom_tan NL_tan
  have hsub : Geom_tan ≤ NL_tan := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    simp [hv]
  refine ⟨hsub, ?_, ?_⟩
  · intro hinj
    refine le_antisymm hsub ?_
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    apply hinj
    simpa [map_zero] using hv
  · intro v hvNL hvNotG
    refine ⟨?_, ?_⟩
    · intro hob0
      exact hvNotG (LinearMap.mem_ker.mpr hob0)
    · rw [LinearMap.mem_ker] at hvNL ⊢
      exact hvNL

end BlochSemiregularity

section SphereSOS

/-- **Theorem 3a — Spherical SOS Gram Positivstellensatz Lower Bound:**
On the unit sphere `∑ (x j)² = 1`, an approximate SOS decomposition up to remainder
`|rem| ≤ η < δ` certifies the strictly positive global lower bound `0 < δ - η ≤ E_val`. -/
theorem spherical_sos_gram_positivstellensatz_global_floor
    {N L : ℕ} (x : Fin N → ℝ) (s : Fin L → ℝ) (d : ℕ)
    (E_val δ η rem : ℝ)
    (hsph : ∑ j : Fin N, (x j) ^ 2 = 1)
    (hη_lt : η < δ) (hrem : |rem| ≤ η)
    (hsos : E_val - δ * (∑ j : Fin N, (x j) ^ 2) ^ d = (∑ l : Fin L, (s l) ^ 2) + rem) :
    0 < δ - η ∧ δ - η ≤ E_val := by
  have hsum_nn : 0 ≤ ∑ l : Fin L, (s l) ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  have hrem_lb : -η ≤ rem := (abs_le.mp hrem).1
  rw [hsph, one_pow, mul_one] at hsos
  exact ⟨by linarith, by linarith⟩

/-- Explicit non-convex quartic polynomial on `ℝ²` with global minimum `1 / 5` on `S¹`
and deceptive axis stationary value `9 / 20`. -/
noncomputable def E_asym (x y : ℝ) : ℝ :=
  (x ^ 2 - y ^ 2 + (1 / 2 : ℝ) * (x ^ 2 + y ^ 2)) ^ 2 + (1 / 5 : ℝ) * (x ^ 2 + y ^ 2) ^ 2

/-- **Theorem 3b — Explicit Non-Convex Sphere-SOS Global Floor Witness on `S¹`:**
Certifies `1 / 5 ≤ E_asym x y` everywhere on `S¹`, achieved at `(1/2, √3/2) ∈ S¹`,
strictly below the deceptive axis value `E_asym 0 1 = 9 / 20`. -/
theorem nonconvex_quartic_sphere_sos_witness :
    (∀ x y : ℝ, E_asym x y - (1 / 5 : ℝ) * (x ^ 2 + y ^ 2) ^ 2 =
      (x ^ 2 - y ^ 2 + (1 / 2 : ℝ) * (x ^ 2 + y ^ 2)) ^ 2) ∧
    (∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → (1 / 5 : ℝ) ≤ E_asym x y) ∧
    ((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 ∧ E_asym 0 1 = (9 / 20 : ℝ)) ∧
    ((1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 ∧
      E_asym (1 / 2) (Real.sqrt 3 / 2) = (1 / 5 : ℝ) ∧
      E_asym (1 / 2) (Real.sqrt 3 / 2) < E_asym 0 1) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨fun x y => by unfold E_asym; ring, ?_, ?_, ?_⟩
  · intro x y hsph
    unfold E_asym
    rw [hsph]
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2 + (1 / 2 : ℝ) * 1)]
  · refine ⟨by norm_num, ?_⟩
    unfold E_asym
    norm_num
  · have hunit : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
      have : (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
      rw [this, hsq3]; norm_num
    have hval : E_asym (1 / 2) (Real.sqrt 3 / 2) = (1 / 5 : ℝ) := by
      unfold E_asym
      have : (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
      rw [this, hsq3]; norm_num
    refine ⟨hunit, hval, ?_⟩
    have hax : E_asym 0 1 = (9 / 20 : ℝ) := by unfold E_asym; norm_num
    linarith

end SphereSOS

section DualNullspaceBound

/-- **Theorem 4 — Dual-Nullspace Lower Bound for Variable-Projection Macaulay Residual:**
Any unit vector `w ∈ ker(Macᵀ)` yields a uniform lower bound on `1/2 ‖G - Mac A‖²`
independent of the cofactor vector `A`. -/
theorem dual_nullspace_certifies_varpro_lower_bound
    {m p : ℕ} (G w : Fin m → ℝ) (Mac : Fin m → Fin p → ℝ)
    (hw_unit : ∑ i : Fin m, (w i) ^ 2 = 1)
    (hker : ∀ k : Fin p, ∑ i : Fin m, w i * Mac i k = 0)
    (A : Fin p → ℝ) :
    (1 / 2 : ℝ) * (∑ i : Fin m, w i * G i) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin m, (G i - ∑ k : Fin p, Mac i k * A k) ^ 2 := by
  let r : Fin m → ℝ := fun i => G i - ∑ k : Fin p, Mac i k * A k
  let c : ℝ := ∑ i : Fin m, w i * G i
  have hwr : ∑ i : Fin m, w i * r i = c := by
    have hcross : ∑ i : Fin m, w i * (∑ k : Fin p, Mac i k * A k) = 0 := by
      calc ∑ i : Fin m, w i * (∑ k : Fin p, Mac i k * A k)
          = ∑ i : Fin m, ∑ k : Fin p, (w i * Mac i k) * A k := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin p, ∑ i : Fin m, (w i * Mac i k) * A k := Finset.sum_comm
        _ = ∑ k : Fin p, (∑ i : Fin m, w i * Mac i k) * A k := by
            refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
        _ = 0 := by
            refine Finset.sum_eq_zero fun k _ => by rw [hker k, zero_mul]
    calc ∑ i : Fin m, w i * r i
        = ∑ i : Fin m, (w i * G i - w i * (∑ k : Fin p, Mac i k * A k)) := by
          refine Finset.sum_congr rfl fun i _ => by dsimp only [r]; ring
      _ = (∑ i : Fin m, w i * G i) - ∑ i : Fin m, w i * (∑ k : Fin p, Mac i k * A k) :=
          Finset.sum_sub_distrib _ _
      _ = c := by rw [hcross, sub_zero]
  have hpyth : ∑ i : Fin m, (r i - c * w i) ^ 2 = (∑ i : Fin m, (r i) ^ 2) - c ^ 2 := by
    calc ∑ i : Fin m, (r i - c * w i) ^ 2
        = ∑ i : Fin m, ((r i) ^ 2 - 2 * c * (w i * r i) + c ^ 2 * (w i) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : Fin m, (r i) ^ 2) - 2 * c * (∑ i : Fin m, w i * r i) +
            c ^ 2 * (∑ i : Fin m, (w i) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ i : Fin m, (r i) ^ 2) - c ^ 2 := by
          rw [hwr, hw_unit]; ring
  have hnn : 0 ≤ ∑ i : Fin m, (r i - c * w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  change (1 / 2 : ℝ) * c ^ 2 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, (r i) ^ 2
  linarith

end DualNullspaceBound

end NoetherLefschetzContinuationAndSOSFloorBridge
