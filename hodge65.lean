/-
  hodge65.lean (SigmoidAsymmetricContinuationAndHysteresis)

  Self-contained Lean 4 + Mathlib4 formalization of the **2-Parameter Asymmetric Complex
  Sigmoid** across the `z`-plane ↔ `w`-plane (`w = e^(-z)`) analytic continuation, pushing
  past `hodge54.lean` (`γ_c = 1/4`) and `hodge55.lean` (`γ = 1/2`) into **Bistable 3-Root
  Hysteresis** and the **Topological Twig-Snap**:

    f_{β,γ}(z) = 1 + 4 / (1 + β w + γ w²),   w = e^(-z).

    SECTION 1 — UNIVERSAL 2-PARAMETER COMPLEX ANALYTIC CONTINUATION & `z ↔ w` BRIDGE:
      1. `generalized2_darboux_bridge`: over ANY field `K` with `D_{β,γ}(w) ≠ 0`, proves exact
         root equivalence `P = f_{β,γ}(w) ↔ g_{β,γ}(P, w) = 0` and exact Darboux decomposition
         `dg = D · (dP - df) - (w D' / D) · g`.
      2. `sigmoid2_inversion_defect_exact`: exact `w ↔ w⁻¹` (`z ↔ -z`) inversion symmetry
         defect across the unit circle `|w| = 1`:
           `f_{β,γ}(w) + f_{β,γ}(w⁻¹) - 6 = -4 w ((β² + γ² - 1) w + β γ (w² + 1)) / ((γ + β w + w²)(γ w² + β w + 1))`.
      3. `complex_z_plane_periodicity` & `complex_pole_shift_exact`: proves exact `2πi`-strip
         periodicity `f_{β,γ}(z + 2πi k) = f_{β,γ}(z)` for all `k : ℤ` and exact complex pole-shift
         factorization `D_{β,γ}(e^(-z)) = w_* (e^u - 1) (β + γ w_* (e^u + 1))` around ANY vortex
         pole `p_*` (`e^(-p_*) = w_*`, `D_{β,γ}(w_*) = 0`, `u = -(z - p_*)`).

    SECTION 2 — CERTIFIED 3-ROOT BISTABLE HYSTERESIS AT `(β, γ) = (1, 350)`:
      * Elementary cubic lower bound `1 - y + y²/2 - y³/6 ≤ e^(-y)` (`y ≥ 0`), giving 8-fold
        lower bounds `(1 - x/8 + ...)^8 ≤ e^(-x)` paired with `Real.sum_le_exp_of_nonneg`
        upper bounds `e^(-x) < 1 / B`.
      * `T_HYST_gamma350_three_roots_verified`: certifies **THREE DISTINCT, UNIQUE-IN-BOX,
        TRANSVERSE REAL FIXED POINTS** `x₁* < x₂* < x₃*` of `x = f_{1,350}(x)`:
          - Lower stable root   `x₁* ∈ (17/16, 9/8)`  with `3/4 < 1 - f'_{350}(x₁*)`  (`g' > 3/4`);
          - Middle UNSTABLE root `x₂* ∈ (23/8, 3)`    with `1/4 < f'_{350}(x₂*) - 1`  (`g' < -1/4`);
          - Upper stable root   `x₃* ∈ (39/8, 5)`     with `4/5 < 1 - f'_{350}(x₃*)`  (`g' > 4/5`).
      * `T_HYST_gamma350_breaks_global_uniqueness`: proves `¬ (∃! x : ℝ, x = f350Real x)`,
        certifying that bistable hysteresis breaks `hodge54.lean`'s global uniqueness theorem!

    SECTION 3 — CERTIFIED TOPOLOGICAL TWIG-SNAP AT `(β, γ) = (-1, 1/5)`:
      * `T_SNAP_real_poles_verified`: proves the complex vortex poles collide and split onto the
        real axis at exact roots `w_± = (5 ± √5)/2 > 0` (`z_± = -ln(w_±) ∈ ℝ`, `z_+ < -ln 2 < z_- < 0`),
        snapping the real sigmoid into three disconnected branches with exact evaluations
        `f(-ln 4) = 21`, `f(-ln 2) = -19 < 0`, and `f(0) = 21 > 5`!

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

open scoped BigOperators

namespace SigmoidAsymmetricContinuationAndHysteresis

/-! ============================================================================
    SECTION 1 — UNIVERSAL 2-PARAMETER DARBOUX BRIDGE & COMPLEX ANALYTIC CONTINUATION
    ============================================================================ -/

section AlgebraicAndComplexBridge

variable {K : Type*} [Field K]

/-- 2-parameter quadratic exponential denominator `D_{β,γ}(w) = 1 + β w + γ w²`. -/
def denomBG (β γ w : K) : K := 1 + β * w + γ * w ^ 2

/-- Derivative `D'_{β,γ}(w) = β + 2 γ w`. -/
def dDenomBG (β γ w : K) : K := β + 2 * γ * w

/-- 2-parameter asymmetric sigmoid `f_{β,γ}(w) = 1 + 4 / (1 + β w + γ w²)`. -/
def sigBG (β γ w : K) : K := 1 + 4 / denomBG β γ w

/-- Exact `z`-derivative `-w · d/dw f_{β,γ}(w) = 4 w (β + 2 γ w) / (1 + β w + γ w²)²`. -/
def dSigBG (β γ w : K) : K := 4 * w * dDenomBG β γ w / denomBG β γ w ^ 2

/-- Cleared-denominator entire intersection function `g_{β,γ}(P, w) = (P - 1)(β w + γ w²) + (P - 5)`. -/
def interEntireBG (β γ P w : K) : K := (P - 1) * (β * w + γ * w ^ 2) + (P - 5)

/-- Exact `z`-derivative `dg_{β,γ} = D_{β,γ} · dP - (P - 1) · w · D'_{β,γ}`. -/
def dInterEntireBG (β γ P dP w : K) : K :=
  denomBG β γ w * dP - (P - 1) * (w * dDenomBG β γ w)

/-- **Theorem 1A (Universal 2-Parameter Generalized Darboux Bridge over ANY Field `K`):**
    Whenever `D_{β,γ}(w) ≠ 0`:
      1. `P = sigBG β γ w ↔ interEntireBG β γ P w = 0`;
      2. Exact off-root Darboux decomposition;
      3. At any root (`interEntireBG β γ P w = 0`), `dg = D · (dP - df)`. -/
theorem generalized2_darboux_bridge (β γ P dP w : K) (hD : denomBG β γ w ≠ 0) :
    (P = sigBG β γ w ↔ interEntireBG β γ P w = 0) ∧
    dInterEntireBG β γ P dP w =
      denomBG β γ w * (dP - dSigBG β γ w) -
        (w * dDenomBG β γ w / denomBG β γ w) * interEntireBG β γ P w ∧
    (interEntireBG β γ P w = 0 → dInterEntireBG β γ P dP w = denomBG β γ w * (dP - dSigBG β γ w)) := by
  have h1 : P = sigBG β γ w ↔ interEntireBG β γ P w = 0 := by
    set D : K := denomBG β γ w
    have hsub : β * w + γ * w ^ 2 = D - 1 := by dsimp only [D, denomBG]; ring
    unfold sigBG interEntireBG
    change P = 1 + 4 / D ↔ (P - 1) * (β * w + γ * w ^ 2) + (P - 5) = 0
    rw [hsub]
    constructor
    · intro hP
      rw [hP]
      have hmul : (1 + 4 / D - 1) * (D - 1) + (1 + 4 / D - 5) = (4 / D) * D - 4 := by ring
      rw [hmul, div_mul_cancel₀ 4 hD, sub_self]
    · intro hg
      have hmul : (P - 1) * D = 4 := by linear_combination hg
      have hdiv : P - 1 = 4 / D := (eq_div_iff hD).mpr hmul
      linear_combination hdiv
  have h2 : dInterEntireBG β γ P dP w =
      denomBG β γ w * (dP - dSigBG β γ w) -
        (w * dDenomBG β γ w / denomBG β γ w) * interEntireBG β γ P w := by
    set D : K := denomBG β γ w
    set D' : K := dDenomBG β γ w
    have hsub : β * w + γ * w ^ 2 = D - 1 := by dsimp only [D, denomBG]; ring
    unfold dInterEntireBG dSigBG interEntireBG
    change D * dP - (P - 1) * (w * D') =
      D * (dP - 4 * w * D' / D ^ 2) - (w * D' / D) * ((P - 1) * (β * w + γ * w ^ 2) + (P - 5))
    rw [hsub]
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
    have hc1 : D * (4 * w * D' / D ^ 2) * D = 4 * w * D' := by
      have : D * (4 * w * D' / D ^ 2) * D = (4 * w * D' / D ^ 2) * D ^ 2 := by ring
      rw [this, div_mul_cancel₀ _ hD2]
    have hc2 : (w * D' / D) * ((P - 1) * (D - 1) + (P - 5)) * D =
        (w * D') * ((P - 1) * (D - 1) + (P - 5)) := by
      have : (w * D' / D) * ((P - 1) * (D - 1) + (P - 5)) * D =
          ((w * D') / D * D) * ((P - 1) * (D - 1) + (P - 5)) := by ring
      rw [this, div_mul_cancel₀ _ hD]
    apply mul_right_cancel₀ hD
    have hrhs : (D * (dP - 4 * w * D' / D ^ 2) - (w * D' / D) * ((P - 1) * (D - 1) + (P - 5))) * D =
        D * dP * D - D * (4 * w * D' / D ^ 2) * D - (w * D' / D) * ((P - 1) * (D - 1) + (P - 5)) * D := by ring
    rw [hrhs, hc1, hc2]
    ring
  refine ⟨h1, h2, fun hg => ?_⟩
  rw [h2, hg, mul_zero, sub_zero]

/-- **Theorem 1B (Exact `w ↔ w⁻¹` Inversion Symmetry Defect over ANY Field `K`):**
    Measures the exact failure of unit-circle inversion symmetry `f_{β,γ}(w) + f_{β,γ}(w⁻¹) = 6`. -/
theorem sigmoid2_inversion_defect_exact (β γ w : K)
    (hw : w ≠ 0) (hD1 : denomBG β γ w ≠ 0) (hD2 : denomBG β γ w⁻¹ ≠ 0) :
    sigBG β γ w + sigBG β γ w⁻¹ - 6 =
      -(4 * w * ((β ^ 2 + γ ^ 2 - 1) * w + β * γ * (w ^ 2 + 1))) /
        ((γ + β * w + w ^ 2) * (γ * w ^ 2 + β * w + 1)) := by
  set D1 : K := 1 + β * w + γ * w ^ 2
  set D2 : K := γ + β * w + w ^ 2
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hD2_eq : denomBG β γ w⁻¹ = D2 / w ^ 2 := by
    apply mul_right_cancel₀ hw2
    rw [div_mul_cancel₀ _ hw2]
    unfold denomBG
    have h1 : (1 + β * w⁻¹ + γ * w⁻¹ ^ 2) * w ^ 2 =
        w ^ 2 + β * (w⁻¹ * w) * w + γ * (w⁻¹ * w) ^ 2 := by ring
    rw [h1, inv_mul_cancel₀ hw]
    dsimp only [D2]; ring
  have hD2' : D2 ≠ 0 := by
    intro h0; apply hD2; rw [hD2_eq, h0, zero_div]
  have hD1' : D1 ≠ 0 := hD1
  unfold sigBG
  rw [hD2_eq, div_div_eq_mul_div]
  change (1 + 4 / D1) + (1 + 4 * w ^ 2 / D2) - 6 =
    -(4 * w * ((β ^ 2 + γ ^ 2 - 1) * w + β * γ * (w ^ 2 + 1))) /
      (D2 * (γ * w ^ 2 + β * w + 1))
  have hD1_comm : γ * w ^ 2 + β * w + 1 = D1 := by dsimp only [D1]; ring
  rw [hD1_comm]
  have hprod : D2 * D1 ≠ 0 := mul_ne_zero hD2' hD1'
  apply mul_right_cancel₀ hprod
  rw [div_mul_cancel₀ _ hprod]
  have hc1 : (4 / D1) * (D2 * D1) = 4 * D2 := by
    have : (4 / D1) * (D2 * D1) = (4 / D1 * D1) * D2 := by ring
    rw [this, div_mul_cancel₀ _ hD1']
  have hc2 : (4 * w ^ 2 / D2) * (D2 * D1) = 4 * w ^ 2 * D1 := by
    have : (4 * w ^ 2 / D2) * (D2 * D1) = (4 * w ^ 2 / D2 * D2) * D1 := by ring
    rw [this, div_mul_cancel₀ _ hD2']
  have hexp : ((1 + 4 / D1) + (1 + 4 * w ^ 2 / D2) - 6) * (D2 * D1) =
      (4 / D1) * (D2 * D1) + (4 * w ^ 2 / D2) * (D2 * D1) - 4 * (D2 * D1) := by ring
  rw [hexp, hc1, hc2]
  dsimp only [D1, D2]
  ring

private lemma exp_int_two_pi_I (k : ℤ) :
    Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
      push_cast at ih ⊢
      rw [add_mul, one_mul, Complex.exp_add, ih, Complex.exp_two_pi_mul_I, mul_one]
  | pred n ih =>
      push_cast at ih ⊢
      rw [sub_mul, one_mul, sub_eq_add_neg, Complex.exp_add, ih, Complex.exp_neg,
          Complex.exp_two_pi_mul_I, inv_one, mul_one]

/-- **Theorem 1C (Exact `2πi`-Strip Periodicity in the Complex `z`-Plane):**
    Under the analytic continuation `w = e^(-z)`, `f_{β,γ}(z)` is strictly
    `2πi`-periodic along the imaginary axis of the `z`-plane. -/
theorem complex_z_plane_periodicity (β γ z : ℂ) (k : ℤ) :
    sigBG β γ (Complex.exp (-(z + (k : ℂ) * (2 * Real.pi * Complex.I)))) =
      sigBG β γ (Complex.exp (-z)) := by
  have hexp : Complex.exp (-(z + (k : ℂ) * (2 * Real.pi * Complex.I))) = Complex.exp (-z) := by
    have harg : -(z + (k : ℂ) * (2 * Real.pi * Complex.I)) =
        -z + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_add, exp_int_two_pi_I (-k), mul_one]
  rw [hexp]

/-- **Theorem 1D (Universal Complex Vortex Pole-Shift Factorization in the `z`-Plane):**
    Around ANY complex pole `p_* ∈ ℂ` with `w_* = e^(-p_*)` and `D_{β,γ}(w_*) = 0`,
    setting `u = -(z - p_*)` gives `e^(-z) = w_* e^u` and exact local factorization
    `D_{β,γ}(e^(-z)) = w_* (e^u - 1) (β + γ w_* (e^u + 1))`. -/
theorem complex_pole_shift_exact (β γ z p_star : ℂ)
    (hpole : denomBG β γ (Complex.exp (-p_star)) = 0) :
    let w_star := Complex.exp (-p_star)
    let u := -(z - p_star)
    Complex.exp (-z) = w_star * Complex.exp u ∧
    denomBG β γ (Complex.exp (-z)) =
      w_star * (Complex.exp u - 1) * (β + γ * w_star * (Complex.exp u + 1)) := by
  intro w_star u
  have h1 : Complex.exp (-z) = w_star * Complex.exp u := by
    dsimp only [w_star, u]
    rw [← Complex.exp_add]
    congr 1; ring
  refine ⟨h1, ?_⟩
  unfold denomBG at hpole ⊢
  rw [h1]
  have hid :
      1 + β * (w_star * Complex.exp u) + γ * (w_star * Complex.exp u) ^ 2 -
        w_star * (Complex.exp u - 1) * (β + γ * w_star * (Complex.exp u + 1)) =
      1 + β * w_star + γ * w_star ^ 2 := by ring
  linear_combination hid + hpole

end AlgebraicAndComplexBridge

/-! ============================================================================
    SECTION 2 — CERTIFIED 3-ROOT BISTABLE HYSTERESIS AT `(β, γ) = (1, 350)`
                (PROVES GLOBAL UNIQUENESS BREAKS INSIDE `hodge54`'S FAMILY!)
    ============================================================================ -/

section BistableHysteresisGamma350

/-- Real sigmoid `f_{1,350}(x) = 1 + 4 / (1 + e^(-x) + 350 e^(-2x))`. -/
noncomputable def f350Real (x : ℝ) : ℝ := sigBG 1 350 (Real.exp (-x))

/-- Exact real derivative `f'_{1,350}(x)`. -/
noncomputable def df350Real (x : ℝ) : ℝ := dSigBG 1 350 (Real.exp (-x))

/-- Cleared entire fixed-point function `g_{1,350}(x) = (x - 1)(e^(-x) + 350 e^(-2x)) + (x - 5)`. -/
noncomputable def g350Real (x : ℝ) : ℝ := interEntireBG 1 350 x (Real.exp (-x))

/-- Exact real derivative `dg_{1,350}(x)`. -/
noncomputable def dg350Real (x : ℝ) : ℝ := dInterEntireBG 1 350 x 1 (Real.exp (-x))

private lemma hasDerivAt_f350Real (x : ℝ) : HasDerivAt f350Real (df350Real x) x := by
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id' x).neg
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
    (Real.hasDerivAt_exp (-x)).comp x hneg
  have hexp2 : HasDerivAt (fun t : ℝ => Real.exp (-t) ^ 2)
      ((2 : ℕ) * Real.exp (-x) ^ (2 - 1) * (Real.exp (-x) * -1)) x := hexp.pow 2
  have hD : HasDerivAt (fun t : ℝ => 1 + 1 * Real.exp (-t) + 350 * Real.exp (-t) ^ 2)
      (1 * (Real.exp (-x) * -1) + 350 * ((2 : ℕ) * Real.exp (-x) ^ (2 - 1) * (Real.exp (-x) * -1))) x :=
    ((hexp.const_mul 1).const_add 1).add (hexp2.const_mul 350)
  have hDpos : 0 < 1 + 1 * Real.exp (-x) + 350 * Real.exp (-x) ^ 2 := by positivity
  have hdiv := ((hasDerivAt_const x (4 : ℝ)).div hD (ne_of_gt hDpos)).const_add 1
  have hfn : f350Real = fun t : ℝ => 1 + 4 / (1 + 1 * Real.exp (-t) + 350 * Real.exp (-t) ^ 2) := by
    funext t; unfold f350Real sigBG denomBG; ring
  rw [hfn]
  refine hdiv.congr_deriv ?_
  unfold df350Real dSigBG denomBG dDenomBG
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

private lemma hasDerivAt_g350Real (x : ℝ) : HasDerivAt g350Real (dg350Real x) x := by
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id' x).neg
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
    (Real.hasDerivAt_exp (-x)).comp x hneg
  have hexp2 : HasDerivAt (fun t : ℝ => Real.exp (-t) ^ 2)
      ((2 : ℕ) * Real.exp (-x) ^ (2 - 1) * (Real.exp (-x) * -1)) x := hexp.pow 2
  have hpoly : HasDerivAt (fun t : ℝ => 1 * Real.exp (-t) + 350 * Real.exp (-t) ^ 2)
      (1 * (Real.exp (-x) * -1) + 350 * ((2 : ℕ) * Real.exp (-x) ^ (2 - 1) * (Real.exp (-x) * -1))) x :=
    (hexp.const_mul 1).add (hexp2.const_mul 350)
  have hmul := ((hasDerivAt_id' x).sub_const 1).mul hpoly
  have hadd := hmul.add ((hasDerivAt_id' x).sub_const 5)
  have hfn : g350Real = fun t : ℝ => (t - 1) * (1 * Real.exp (-t) + 350 * Real.exp (-t) ^ 2) + (t - 5) := by
    funext t; unfold g350Real interEntireBG; ring
  rw [hfn]
  refine hadd.congr_deriv ?_
  unfold dg350Real dInterEntireBG denomBG dDenomBG
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Strict quadratic upper bound `e^(-t) < 1 - t + t²/2` for `t > 0`. -/
private lemma exp_neg_lt_quad_pos {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) < 1 - t + t ^ 2 / 2 := by
  let F : ℝ → ℝ := fun s => (1 - s + s ^ 2 / 2) - Real.exp (-s)
  have hderiv : ∀ s : ℝ, HasDerivAt F (Real.exp (-s) - (1 - s)) s := fun s => by
    have ha := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
    have hb := ((hasDerivAt_id' s).pow 2).div_const 2
    have hc := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id' s).neg
    refine ((ha.add hb).sub hc).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt
  have hmono : StrictMonoOn F (Set.Ici (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hcont.continuousOn ?_
    intro s hs
    rw [interior_Ici, Set.mem_Ioi] at hs
    rw [(hderiv s).deriv]
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hs))]
  have h0 : F 0 < F t := hmono (le_refl (0 : ℝ)) ht.le ht
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0] at h0; dsimp only [F] at h0; linarith

/-- Elementary cubic lower bound `1 - y + y²/2 - y³/6 ≤ e^(-y)` for `y ≥ 0`. -/
private lemma exp_neg_ge_cubic {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp
  let G : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hderiv : ∀ t : ℝ, HasDerivAt G ((1 - t + t ^ 2 / 2) - Real.exp (-t)) t := fun t => by
    have h1 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
    have ha := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
    have hb := ((hasDerivAt_id' t).pow 2).div_const 2
    have hc := ((hasDerivAt_id' t).pow 3).div_const 6
    refine (h1.sub ((ha.add hb).sub hc)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hcont : Continuous G := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hmono : StrictMonoOn G (Set.Ici (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hcont.continuousOn ?_
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hderiv t).deriv]
    linarith [exp_neg_lt_quad_pos ht]
  have h0 : G 0 < G y := hmono (le_refl (0 : ℝ)) hy hypos
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0] at h0; dsimp only [G] at h0; linarith

/-- 8-fold cubic lower bound: `(1 - x/8 + (x/8)²/2 - (x/8)³/6)^8 ≤ e^(-x)`. -/
private lemma exp_neg_ge_cubic8 {x : ℝ} (hx : 0 ≤ x)
    (hpos : 0 ≤ 1 - x / 8 + (x / 8) ^ 2 / 2 - (x / 8) ^ 3 / 6) :
    (1 - x / 8 + (x / 8) ^ 2 / 2 - (x / 8) ^ 3 / 6) ^ 8 ≤ Real.exp (-x) := by
  have h1 := exp_neg_ge_cubic (show 0 ≤ x / 8 by linarith)
  have hpow : (1 - x / 8 + (x / 8) ^ 2 / 2 - (x / 8) ^ 3 / 6) ^ 8 ≤ Real.exp (-(x / 8)) ^ 8 :=
    pow_le_pow_left₀ hpos h1 8
  have h8 : Real.exp (-(x / 8)) ^ 8 = Real.exp (-x) := by
    have hsq : ∀ a : ℝ, Real.exp a ^ 2 = Real.exp (2 * a) := fun a => by
      rw [pow_two, ← Real.exp_add, two_mul]
    calc Real.exp (-(x / 8)) ^ 8
        = ((Real.exp (-(x / 8)) ^ 2) ^ 2) ^ 2 := by ring
      _ = Real.exp (2 * (2 * (2 * -(x / 8)))) := by rw [hsq, hsq, hsq]
      _ = Real.exp (-x) := by congr 1; ring
  rwa [h8] at hpow

/-- Taylor upper bound: `B < ∑_{i < n} x^i / i!` implies `e^(-x) < 1 / B`. -/
private lemma exp_neg_lt_inv_of_taylor {x B : ℝ} (hx : 0 ≤ x) (hB : 0 < B) (n : ℕ)
    (hval : B < ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) :
    Real.exp (-x) < 1 / B := by
  have hexp : B < Real.exp x := lt_of_lt_of_le hval (Real.sum_le_exp_of_nonneg hx n)
  have hmul : B * Real.exp (-x) < Real.exp x * Real.exp (-x) :=
    mul_lt_mul_of_pos_right hexp (Real.exp_pos (-x))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  rw [lt_div_iff₀ hB]
  linarith

-- Certified rational brackets at our 6 hysteresis interval endpoints
private lemma exp_neg_17_16_lt : Real.exp (-(17 / 16 : ℝ)) < (7 / 20 : ℝ) := by
  have h := exp_neg_lt_inv_of_taylor (x := (17 / 16 : ℝ)) (B := (20 / 7 : ℝ)) (by norm_num) (by norm_num) 6 (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
  linarith [show (1 : ℝ) / (20 / 7 : ℝ) = 7 / 20 by norm_num]

private lemma exp_neg_9_8_gt : (8 / 25 : ℝ) < Real.exp (-(9 / 8 : ℝ)) := by
  have h := exp_neg_ge_cubic8 (x := (9 / 8 : ℝ)) (by norm_num) (by norm_num)
  linarith [show (8 / 25 : ℝ) < (1 - (9 / 8 : ℝ) / 8 + ((9 / 8 : ℝ) / 8) ^ 2 / 2 - ((9 / 8 : ℝ) / 8) ^ 3 / 6) ^ 8 by norm_num]

private lemma exp_neg_23_8_gt : (111 / 2000 : ℝ) < Real.exp (-(23 / 8 : ℝ)) := by
  have h := exp_neg_ge_cubic8 (x := (23 / 8 : ℝ)) (by norm_num) (by norm_num)
  linarith [show (111 / 2000 : ℝ) < (1 - (23 / 8 : ℝ) / 8 + ((23 / 8 : ℝ) / 8) ^ 2 / 2 - ((23 / 8 : ℝ) / 8) ^ 3 / 6) ^ 8 by norm_num]

private lemma exp_neg_23_8_lt : Real.exp (-(23 / 8 : ℝ)) < (57 / 1000 : ℝ) := by
  have h := exp_neg_lt_inv_of_taylor (x := (23 / 8 : ℝ)) (B := (1000 / 57 : ℝ)) (by norm_num) (by norm_num) 10 (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
  linarith [show (1 : ℝ) / (1000 / 57 : ℝ) = 57 / 1000 by norm_num]

private lemma exp_neg_3_gt : (49 / 1000 : ℝ) < Real.exp (-(3 : ℝ)) := by
  have h := exp_neg_ge_cubic8 (x := (3 : ℝ)) (by norm_num) (by norm_num)
  linarith [show (49 / 1000 : ℝ) < (1 - (3 : ℝ) / 8 + ((3 : ℝ) / 8) ^ 2 / 2 - ((3 : ℝ) / 8) ^ 3 / 6) ^ 8 by norm_num]

private lemma exp_neg_3_lt : Real.exp (-(3 : ℝ)) < (1 / 20 : ℝ) := by
  have h := exp_neg_lt_inv_of_taylor (x := (3 : ℝ)) (B := (20 : ℝ)) (by norm_num) (by norm_num) 10 (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
  linarith

private lemma exp_neg_39_8_lt : Real.exp (-(39 / 8 : ℝ)) < (77 / 10000 : ℝ) := by
  have h := exp_neg_lt_inv_of_taylor (x := (39 / 8 : ℝ)) (B := (10000 / 77 : ℝ)) (by norm_num) (by norm_num) 12 (by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
  linarith [show (1 : ℝ) / (10000 / 77 : ℝ) = 77 / 10000 by norm_num]

private lemma exp_neg_5_gt : (1 / 200 : ℝ) < Real.exp (-(5 : ℝ)) := by
  have h := exp_neg_ge_cubic8 (x := (5 : ℝ)) (by norm_num) (by norm_num)
  linarith [show (1 / 200 : ℝ) < (1 - (5 : ℝ) / 8 + ((5 : ℝ) / 8) ^ 2 / 2 - ((5 : ℝ) / 8) ^ 3 / 6) ^ 8 by norm_num]

/-- Uniform derivative bound on `[17/16, 9/8]`: `f'_{350}(x) < 1/4` (strictly stable!). -/
private lemma df350_lt_quarter_on_box1 {x : ℝ} (hx : x ∈ Set.Icc (17 / 16 : ℝ) (9 / 8 : ℝ)) :
    df350Real x < (1 / 4 : ℝ) := by
  unfold df350Real dSigBG denomBG dDenomBG
  have hw_hi : Real.exp (-x) < (7 / 20 : ℝ) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg hx.1)) exp_neg_17_16_lt
  have hw_lo : (8 / 25 : ℝ) < Real.exp (-x) :=
    lt_of_lt_of_le exp_neg_9_8_gt (Real.exp_le_exp.mpr (neg_le_neg hx.2))
  have hw_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hnum : 4 * Real.exp (-x) * (1 + 2 * 350 * Real.exp (-x)) <
      4 * (7 / 20 : ℝ) * (1 + 2 * 350 * (7 / 20 : ℝ)) := by nlinarith
  have hD_lt : 1 + 1 * (8 / 25 : ℝ) + 350 * (8 / 25 : ℝ) ^ 2 <
      1 + 1 * Real.exp (-x) + 350 * Real.exp (-x) ^ 2 := by nlinarith
  have hden : (1 + 1 * (8 / 25 : ℝ) + 350 * (8 / 25 : ℝ) ^ 2) ^ 2 <
      (1 + 1 * Real.exp (-x) + 350 * Real.exp (-x) ^ 2) ^ 2 := by nlinarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- Uniform derivative bound on `[23/8, 3]`: `5/4 < f'_{350}(x)` (strictly UNSTABLE middle branch!). -/
private lemma df350_gt_five_quarters_on_box2 {x : ℝ} (hx : x ∈ Set.Icc (23 / 8 : ℝ) (3 : ℝ)) :
    (5 / 4 : ℝ) < df350Real x := by
  unfold df350Real dSigBG denomBG dDenomBG
  have hw_hi : Real.exp (-x) < (57 / 1000 : ℝ) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg hx.1)) exp_neg_23_8_lt
  have hw_lo : (49 / 1000 : ℝ) < Real.exp (-x) :=
    lt_of_lt_of_le exp_neg_3_gt (Real.exp_le_exp.mpr (neg_le_neg hx.2))
  have hw_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hnum : 4 * (49 / 1000 : ℝ) * (1 + 2 * 350 * (49 / 1000 : ℝ)) <
      4 * Real.exp (-x) * (1 + 2 * 350 * Real.exp (-x)) := by nlinarith
  have hD_lt : 1 + 1 * Real.exp (-x) + 350 * Real.exp (-x) ^ 2 <
      1 + 1 * (57 / 1000 : ℝ) + 350 * (57 / 1000 : ℝ) ^ 2 := by nlinarith
  have hden : (1 + 1 * Real.exp (-x) + 350 * Real.exp (-x) ^ 2) ^ 2 <
      (1 + 1 * (57 / 1000 : ℝ) + 350 * (57 / 1000 : ℝ) ^ 2) ^ 2 := by nlinarith
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- Uniform derivative bound on `[39/8, 5]`: `f'_{350}(x) < 1/5` (strictly stable!). -/
private lemma df350_lt_fifth_on_box3 {x : ℝ} (hx : x ∈ Set.Icc (39 / 8 : ℝ) (5 : ℝ)) :
    df350Real x < (1 / 5 : ℝ) := by
  unfold df350Real dSigBG denomBG dDenomBG
  have hw_hi : Real.exp (-x) < (77 / 10000 : ℝ) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg hx.1)) exp_neg_39_8_lt
  have hw_lo : (1 / 200 : ℝ) < Real.exp (-x) :=
    lt_of_lt_of_le exp_neg_5_gt (Real.exp_le_exp.mpr (neg_le_neg hx.2))
  have hw_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hnum : 4 * Real.exp (-x) * (1 + 2 * 350 * Real.exp (-x)) <
      4 * (77 / 10000 : ℝ) * (1 + 2 * 350 * (77 / 10000 : ℝ)) := by nlinarith
  have hD_lt : 1 + 1 * (1 / 200 : ℝ) + 350 * (1 / 200 : ℝ) ^ 2 <
      1 + 1 * Real.exp (-x) + 350 * Real.exp (-x) ^ 2 := by nlinarith
  have hden : (1 + 1 * (1 / 200 : ℝ) + 350 * (1 / 200 : ℝ) ^ 2) ^ 2 <
      (1 + 1 * Real.exp (-x) + 350 * Real.exp (-x) ^ 2) ^ 2 := by nlinarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- **Theorem 2A (MAIN HYSTERESIS CERTIFICATE — 3 Transverse Real Fixed Points at `γ = 350`):**
    Inside `hodge54`'s 1-parameter family `f_γ(x) = 1 + 4 / (1 + e^(-x) + γ e^(-2x))` at `γ = 350`,
    certifies THREE strictly ordered, unique-in-box, transverse fixed points `x₁* < x₂* < x₃*`:
      1. Stable lower branch:    `x₁* ∈ (17/16, 9/8)`, `3/4 < 1 - f'_{350}(x₁*)`,  `3/4 < dg(x₁*)`;
      2. UNSTABLE middle branch: `x₂* ∈ (23/8, 3)`,    `1/4 < f'_{350}(x₂*) - 1`, `dg(x₂*) < -1/4`;
      3. Stable upper branch:    `x₃* ∈ (39/8, 5)`,    `4/5 < 1 - f'_{350}(x₃*)`,  `4/5 < dg(x₃*)`. -/
theorem T_HYST_gamma350_three_roots_verified :
    (∃! x₁ : ℝ, x₁ ∈ Set.Icc (17 / 16 : ℝ) (9 / 8 : ℝ) ∧ x₁ = f350Real x₁ ∧
      (17 / 16 : ℝ) < x₁ ∧ x₁ < (9 / 8 : ℝ) ∧ g350Real x₁ = 0 ∧
      dg350Real x₁ = denomBG 1 350 (Real.exp (-x₁)) * (1 - df350Real x₁) ∧
      (3 / 4 : ℝ) < 1 - df350Real x₁ ∧ (3 / 4 : ℝ) < dg350Real x₁) ∧
    (∃! x₂ : ℝ, x₂ ∈ Set.Icc (23 / 8 : ℝ) (3 : ℝ) ∧ x₂ = f350Real x₂ ∧
      (23 / 8 : ℝ) < x₂ ∧ x₂ < (3 : ℝ) ∧ g350Real x₂ = 0 ∧
      dg350Real x₂ = denomBG 1 350 (Real.exp (-x₂)) * (1 - df350Real x₂) ∧
      (1 / 4 : ℝ) < df350Real x₂ - 1 ∧ dg350Real x₂ < -(1 / 4 : ℝ)) ∧
    (∃! x₃ : ℝ, x₃ ∈ Set.Icc (39 / 8 : ℝ) (5 : ℝ) ∧ x₃ = f350Real x₃ ∧
      (39 / 8 : ℝ) < x₃ ∧ x₃ < (5 : ℝ) ∧ g350Real x₃ = 0 ∧
      dg350Real x₃ = denomBG 1 350 (Real.exp (-x₃)) * (1 - df350Real x₃) ∧
      (4 / 5 : ℝ) < 1 - df350Real x₃ ∧ (4 / 5 : ℝ) < dg350Real x₃) := by
  have hg_cont : Continuous g350Real :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_g350Real x).continuousAt
  have hsub_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t - f350Real t) (1 - df350Real x) x :=
    fun x => (hasDerivAt_id x).sub (hasDerivAt_f350Real x)
  have hsub_cont : Continuous (fun t : ℝ => t - f350Real t) :=
    continuous_iff_continuousAt.mpr fun x => (hsub_deriv x).continuousAt
  have hrev_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => f350Real t - t) (df350Real x - 1) x :=
    fun x => (hasDerivAt_f350Real x).sub (hasDerivAt_id x)
  have hrev_cont : Continuous (fun t : ℝ => f350Real t - t) :=
    continuous_iff_continuousAt.mpr fun x => (hrev_deriv x).continuousAt
  refine ⟨?_, ?_, ?_⟩
  · -- Root 1 in [17/16, 9/8]
    have ha : g350Real (17 / 16 : ℝ) < 0 := by
      unfold g350Real interEntireBG
      have hw := exp_neg_17_16_lt
      have hpos := Real.exp_pos (-(17 / 16 : ℝ))
      nlinarith
    have hb : 0 < g350Real (9 / 8 : ℝ) := by
      unfold g350Real interEntireBG
      have hw := exp_neg_9_8_gt
      have hpos := Real.exp_pos (-(9 / 8 : ℝ))
      nlinarith
    obtain ⟨x1, hx1_icc, hgx1⟩ :=
      intermediate_value_Icc (by norm_num : (17 / 16 : ℝ) ≤ 9 / 8) hg_cont.continuousOn ⟨ha.le, hb.le⟩
    have hxa : (17 / 16 : ℝ) < x1 := lt_of_le_of_ne hx1_icc.1 fun h => by rw [← h] at hgx1; linarith
    have hxb : x1 < (9 / 8 : ℝ) := lt_of_le_of_ne hx1_icc.2 fun h => by rw [h] at hgx1; linarith
    have hD_pos : 0 < denomBG 1 350 (Real.exp (-x1)) := by unfold denomBG; positivity
    have hD_gt1 : 1 < denomBG 1 350 (Real.exp (-x1)) := by
      unfold denomBG; have := Real.exp_pos (-x1); nlinarith
    have hbr := generalized2_darboux_bridge 1 350 x1 1 (Real.exp (-x1)) (ne_of_gt hD_pos)
    have hfx1 : x1 = f350Real x1 := hbr.1.mpr hgx1
    have hdg1 : dg350Real x1 = denomBG 1 350 (Real.exp (-x1)) * (1 - df350Real x1) := hbr.2.2 hgx1
    have hgap1 : (3 / 4 : ℝ) < 1 - df350Real x1 := by linarith [df350_lt_quarter_on_box1 hx1_icc]
    have hdg_gap1 : (3 / 4 : ℝ) < dg350Real x1 := by rw [hdg1]; nlinarith
    have hmono1 : StrictMonoOn (fun t : ℝ => t - f350Real t) (Set.Icc (17 / 16 : ℝ) (9 / 8 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hsub_cont.continuousOn ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hsub_deriv t).deriv]
      linarith [df350_lt_quarter_on_box1 ⟨ht.1.le, ht.2.le⟩]
    refine ⟨x1, ⟨hx1_icc, hfx1, hxa, hxb, hgx1, hdg1, hgap1, hdg_gap1⟩, ?_⟩
    rintro y ⟨hy_icc, hfy, -, -, -, -, -, -⟩
    exact hmono1.injOn hy_icc hx1_icc (by linarith)
  · -- Root 2 in [23/8, 3] (UNSTABLE middle branch!)
    have ha : 0 < g350Real (23 / 8 : ℝ) := by
      unfold g350Real interEntireBG
      have hw := exp_neg_23_8_gt
      have hpos := Real.exp_pos (-(23 / 8 : ℝ))
      nlinarith
    have hb : g350Real (3 : ℝ) < 0 := by
      unfold g350Real interEntireBG
      have hw := exp_neg_3_lt
      have hpos := Real.exp_pos (-(3 : ℝ))
      nlinarith
    obtain ⟨x2, hx2_icc, hgx2⟩ :=
      intermediate_value_Icc' (by norm_num : (23 / 8 : ℝ) ≤ 3) hg_cont.continuousOn ⟨hb.le, ha.le⟩
    have hxa : (23 / 8 : ℝ) < x2 := lt_of_le_of_ne hx2_icc.1 fun h => by rw [← h] at hgx2; linarith
    have hxb : x2 < (3 : ℝ) := lt_of_le_of_ne hx2_icc.2 fun h => by rw [h] at hgx2; linarith
    have hD_pos : 0 < denomBG 1 350 (Real.exp (-x2)) := by unfold denomBG; positivity
    have hD_gt1 : 1 < denomBG 1 350 (Real.exp (-x2)) := by
      unfold denomBG; have := Real.exp_pos (-x2); nlinarith
    have hbr := generalized2_darboux_bridge 1 350 x2 1 (Real.exp (-x2)) (ne_of_gt hD_pos)
    have hfx2 : x2 = f350Real x2 := hbr.1.mpr hgx2
    have hdg2 : dg350Real x2 = denomBG 1 350 (Real.exp (-x2)) * (1 - df350Real x2) := hbr.2.2 hgx2
    have hgap2 : (1 / 4 : ℝ) < df350Real x2 - 1 := by linarith [df350_gt_five_quarters_on_box2 hx2_icc]
    have hdg_gap2 : dg350Real x2 < -(1 / 4 : ℝ) := by rw [hdg2]; nlinarith
    have hmono2 : StrictMonoOn (fun t : ℝ => f350Real t - t) (Set.Icc (23 / 8 : ℝ) (3 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hrev_cont.continuousOn ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hrev_deriv t).deriv]
      linarith [df350_gt_five_quarters_on_box2 ⟨ht.1.le, ht.2.le⟩]
    refine ⟨x2, ⟨hx2_icc, hfx2, hxa, hxb, hgx2, hdg2, hgap2, hdg_gap2⟩, ?_⟩
    rintro y ⟨hy_icc, hfy, -, -, -, -, -, -⟩
    exact hmono2.injOn hy_icc hx2_icc (by linarith)
  · -- Root 3 in [39/8, 5]
    have ha : g350Real (39 / 8 : ℝ) < 0 := by
      unfold g350Real interEntireBG
      have hw := exp_neg_39_8_lt
      have hpos := Real.exp_pos (-(39 / 8 : ℝ))
      nlinarith
    have hb : 0 < g350Real (5 : ℝ) := by
      unfold g350Real interEntireBG
      have hpos := Real.exp_pos (-(5 : ℝ))
      nlinarith
    obtain ⟨x3, hx3_icc, hgx3⟩ :=
      intermediate_value_Icc (by norm_num : (39 / 8 : ℝ) ≤ 5) hg_cont.continuousOn ⟨ha.le, hb.le⟩
    have hxa : (39 / 8 : ℝ) < x3 := lt_of_le_of_ne hx3_icc.1 fun h => by rw [← h] at hgx3; linarith
    have hxb : x3 < (5 : ℝ) := lt_of_le_of_ne hx3_icc.2 fun h => by rw [h] at hgx3; linarith
    have hD_pos : 0 < denomBG 1 350 (Real.exp (-x3)) := by unfold denomBG; positivity
    have hD_gt1 : 1 < denomBG 1 350 (Real.exp (-x3)) := by
      unfold denomBG; have := Real.exp_pos (-x3); nlinarith
    have hbr := generalized2_darboux_bridge 1 350 x3 1 (Real.exp (-x3)) (ne_of_gt hD_pos)
    have hfx3 : x3 = f350Real x3 := hbr.1.mpr hgx3
    have hdg3 : dg350Real x3 = denomBG 1 350 (Real.exp (-x3)) * (1 - df350Real x3) := hbr.2.2 hgx3
    have hgap3 : (4 / 5 : ℝ) < 1 - df350Real x3 := by linarith [df350_lt_fifth_on_box3 hx3_icc]
    have hdg_gap3 : (4 / 5 : ℝ) < dg350Real x3 := by rw [hdg3]; nlinarith
    have hmono3 : StrictMonoOn (fun t : ℝ => t - f350Real t) (Set.Icc (39 / 8 : ℝ) (5 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hsub_cont.continuousOn ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hsub_deriv t).deriv]
      linarith [df350_lt_fifth_on_box3 ⟨ht.1.le, ht.2.le⟩]
    refine ⟨x3, ⟨hx3_icc, hfx3, hxa, hxb, hgx3, hdg3, hgap3, hdg_gap3⟩, ?_⟩
    rintro y ⟨hy_icc, hfy, -, -, -, -, -, -⟩
    exact hmono3.injOn hy_icc hx3_icc (by linarith)

/-- **Theorem 2B (Global Uniqueness Breaking Corollary):**
    At `γ = 350`, `x = f_{1,350}(x)` does NOT have a unique real fixed point! -/
theorem T_HYST_gamma350_breaks_global_uniqueness :
    ¬ (∃! x : ℝ, x = f350Real x) := by
  rintro ⟨x0, -, huniq⟩
  obtain ⟨⟨x1, ⟨-, hfx1, -, hx1_hi, -, -, -, -⟩, -⟩,
          ⟨x2, ⟨-, hfx2, hx2_lo, -, -, -, -, -⟩, -⟩, -⟩ :=
    T_HYST_gamma350_three_roots_verified
  have h1 : x1 = x0 := huniq x1 hfx1
  have h2 : x2 = x0 := huniq x2 hfx2
  linarith

end BistableHysteresisGamma350

/-! ============================================================================
    SECTION 3 — CERTIFIED TOPOLOGICAL TWIG-SNAP AT `(β, γ) = (-1, 1/5)`
                (REAL-AXIS POLE COLLISION & 3-BRANCH SIGN REVERSAL)
    ============================================================================ -/

section TopologicalTwigSnap

/-- **Theorem 3 (Topological Twig-Snap Certificate at `(β, γ) = (-1, 1/5)`):**
    In the overshot-asymmetric regime `β = -1, γ = 1/5 < β²/4 = 1/4`, the complex conjugate
    vortex poles slam onto the positive real axis of the `w`-plane at `w_± = (5 ± √5)/2 > 0`,
    giving two genuine real vertical asymptotes `z_± = -ln(w_±)` with `z_+ < -ln 2 < z_- < 0`,
    and snapping `f_{-1, 1/5}(x)` into three disconnected branches (`f(-ln 4) = 21`,
    `f(-ln 2) = -19 < 0`, `f(0) = 21 > 5`)! -/
theorem T_SNAP_real_poles_verified :
    let wPlus  : ℝ := (5 + Real.sqrt 5) / 2
    let wMinus : ℝ := (5 - Real.sqrt 5) / 2
    let zPlus  : ℝ := -Real.log wPlus
    let zMinus : ℝ := -Real.log wMinus
    0 < wMinus ∧ wMinus < 2 ∧ 2 < wPlus ∧ wPlus < 4 ∧
    zPlus < -Real.log 2 ∧ -Real.log 2 < zMinus ∧ zMinus < 0 ∧
    denomBG (-1 : ℝ) (1 / 5 : ℝ) (Real.exp (-zPlus)) = 0 ∧
    denomBG (-1 : ℝ) (1 / 5 : ℝ) (Real.exp (-zMinus)) = 0 ∧
    sigBG (-1 : ℝ) (1 / 5 : ℝ) (Real.exp (-(-Real.log 4))) = 21 ∧
    sigBG (-1 : ℝ) (1 / 5 : ℝ) (Real.exp (-(-Real.log 2))) = -19 ∧
    sigBG (-1 : ℝ) (1 / 5 : ℝ) (Real.exp (-(0 : ℝ))) = 21 := by
  intro wPlus wMinus zPlus zMinus
  have hs5_gt1 : (1 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_lt3 : Real.sqrt 5 < (3 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hwm_gt1 : (1 : ℝ) < wMinus := by dsimp only [wMinus]; linarith
  have hwm_pos : 0 < wMinus := by linarith
  have hwm_lt2 : wMinus < 2 := by dsimp only [wMinus]; linarith
  have hwp_gt2 : 2 < wPlus := by dsimp only [wPlus]; linarith
  have hwp_lt4 : wPlus < 4 := by dsimp only [wPlus]; linarith
  have hwp_pos : 0 < wPlus := by linarith
  have hz1 : zPlus < -Real.log 2 := by
    dsimp only [zPlus]
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) hwp_gt2]
  have hz2 : -Real.log 2 < zMinus := by
    dsimp only [zMinus]
    linarith [Real.log_lt_log hwm_pos hwm_lt2]
  have hz3 : zMinus < 0 := by
    dsimp only [zMinus]
    linarith [Real.log_pos hwm_gt1]
  have hexp_p : Real.exp (-zPlus) = wPlus := by
    dsimp only [zPlus]; rw [neg_neg, Real.exp_log hwp_pos]
  have hexp_m : Real.exp (-zMinus) = wMinus := by
    dsimp only [zMinus]; rw [neg_neg, Real.exp_log hwm_pos]
  have hdp : denomBG (-1 : ℝ) (1 / 5 : ℝ) (Real.exp (-zPlus)) = 0 := by
    rw [hexp_p]; unfold denomBG; dsimp only [wPlus]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hdm : denomBG (-1 : ℝ) (1 / 5 : ℝ) (Real.exp (-zMinus)) = 0 := by
    rw [hexp_m]; unfold denomBG; dsimp only [wMinus]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hf4 : sigBG (-1 : ℝ) (1 / 5 : ℝ) (Real.exp (-(-Real.log 4))) = 21 := by
    rw [neg_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    unfold sigBG denomBG; norm_num
  have hf2 : sigBG (-1 : ℝ) (1 / 5 : ℝ) (Real.exp (-(-Real.log 2))) = -19 := by
    rw [neg_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    unfold sigBG denomBG; norm_num
  have hf0 : sigBG (-1 : ℝ) (1 / 5 : ℝ) (Real.exp (-(0 : ℝ))) = 21 := by
    rw [neg_zero, Real.exp_zero]
    unfold sigBG denomBG; norm_num
  exact ⟨hwm_pos, hwm_lt2, hwp_gt2, hwp_lt4, hz1, hz2, hz3, hdp, hdm, hf4, hf2, hf0⟩

end TopologicalTwigSnap

end SigmoidAsymmetricContinuationAndHysteresis

#print axioms SigmoidAsymmetricContinuationAndHysteresis.generalized2_darboux_bridge
#print axioms SigmoidAsymmetricContinuationAndHysteresis.sigmoid2_inversion_defect_exact
#print axioms SigmoidAsymmetricContinuationAndHysteresis.complex_z_plane_periodicity
#print axioms SigmoidAsymmetricContinuationAndHysteresis.complex_pole_shift_exact
#print axioms SigmoidAsymmetricContinuationAndHysteresis.T_HYST_gamma350_three_roots_verified
#print axioms SigmoidAsymmetricContinuationAndHysteresis.T_HYST_gamma350_breaks_global_uniqueness
#print axioms SigmoidAsymmetricContinuationAndHysteresis.T_SNAP_real_poles_verified
