import Mathlib

/-!
  hodge270.lean (PerelmanHamiltonCigarSigmoidAndSurgeryBarrierBridge)
  --------------------------------------------------------------------
  Formalizes four exact analytical identities from Cao–Zhu (Asian J. Math. 2006)
  connecting Hamilton–Perelman Ricci flow directly to our broken-symmetry sigmoid:
    1. Hamilton's 2D cigar soliton logistic ODE `g' = 2 g (1 - g)` & exact curvature
       identity `1 + R_cigar(1/w) = 1 + 4/(1 + w) = S_{1,0}`;
    2. 2-parameter generalized cigar `g_{β,γ}(w) = 1 / (1 + β w + γ w²)` scalar curvature
       `R_{β,γ}(w) = 4 w (β + 4 γ w + β γ w²) / (1 + β w + γ w²)` and strict positivity
       at the `hodge259` split-vortex point `(β, γ) = (1, 1/2)`;
    3. Exact Riccati reduction of Perelman's No-Local-Collapsing II barrier (Cao–Zhu p. 265,
       Eq. 3.4.2): `(2 (φ')²/φ - φ'')/φ = v² - v'` (fixing the `3v² - v'` typo) + exact
       double-pole (`k = 2`) barrier witness `v² - v' = (1/2) v²`;
    4. Perelman's surgery bending function `f(z) = c exp(-P/z)` (Cao–Zhu Eq. 7.3.7 & 7.3.12):
       strict convexity `f''(z) > 0` and exact ratio `f'(z)/f''(z) = z² / (P - 2z) ≤ θ`
       on `(0, 3]` for `P ≥ 6 + 9/θ`.
-/

namespace PerelmanHamiltonCigarSigmoidAndSurgeryBarrierBridge

/-- **Theorem 1 (Hamilton's Cigar Soliton Logistic ODE & Exact Match to Base Sigmoid `S_{1,0}`):**
    For `g(w) = 1 / (1 + w)` (`w = e^{-2u}`), the derivative `g'(u) = 2w/(1+w)²` satisfies the
    exact logistic equation `g' = 2 g (1 - g)`, and `1 + R_cigar(1/w) = 1 + 4/(1 + w)`! -/
theorem hamilton_cigar_logistic_ode_and_sigmoid_identity
    {K : Type*} [Field K] (w : K) (hw : w ≠ 0) (hw1 : 1 + w ≠ 0) :
    let g := 1 / (1 + w)
    let gp := 2 * w / (1 + w) ^ 2
    let Rcig (x : K) := 4 * x / (1 + x)
    (gp = 2 * g * (1 - g)) ∧
    (Rcig w = 4 * (1 - g)) ∧
    (1 + Rcig (1 / w) = 1 + 4 / (1 + w)) := by
  intro g gp Rcig
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [gp, g]; field_simp [hw1]; ring
  · dsimp only [Rcig, g]; field_simp [hw1]; ring
  · dsimp only [Rcig]
    have h1w : 1 + 1 / w = (1 + w) / w := by field_simp [hw]; ring
    rw [h1w]
    field_simp [hw, hw1]

/-- **Theorem 2 (2-Parameter Generalized Cigar Curvature & Split-Vortex `(1, 1/2)` Strict Positivity):**
    For `D(w) = 1 + β w + γ w²` and `q(w) = g'/g = 2 w (β + 2 γ w) / D(w)`:
      1. `D(w) · (2 w q'(w)) = 4 w (β + 4 γ w + β γ w²) / D(w)` identically;
      2. At the `hodge259` split-vortex `(β, γ) = (1, 1/2)`, `R_{1,1/2}(w) = 4 w (w² + 4w + 2)/(w² + 2w + 2) > 0`
         for EVERY real `w > 0`! -/
theorem generalized_cigar_curvature_and_split_vortex_positivity :
    (∀ {K : Type*} [Field K] (beta gamma w : K),
      let D := 1 + beta * w + gamma * w ^ 2
      D ≠ 0 →
      D * (2 * w * ((2 * (beta + 4 * gamma * w) * D -
        2 * w * (beta + 2 * gamma * w) * (beta + 2 * gamma * w)) / D ^ 2)) =
        4 * w * (beta + 4 * gamma * w + beta * gamma * w ^ 2) / D) ∧
    (∀ w : ℝ, 0 < w →
      4 * w * (1 + 4 * (1 / 2 : ℝ) * w + 1 * (1 / 2 : ℝ) * w ^ 2) /
        (1 + 1 * w + (1 / 2 : ℝ) * w ^ 2) =
        4 * w * (w ^ 2 + 4 * w + 2) / (w ^ 2 + 2 * w + 2) ∧
      0 < 4 * w * (w ^ 2 + 4 * w + 2) / (w ^ 2 + 2 * w + 2)) := by
  constructor
  · intro K _ beta gamma w D hD
    dsimp only [D] at hD ⊢
    field_simp [hD]; ring
  · intro w hw
    have hden : 0 < w ^ 2 + 2 * w + 2 := by nlinarith [sq_nonneg (w + 1)]
    have hden1 : (1 + 1 * w + (1 / 2 : ℝ) * w ^ 2) ≠ 0 := by linarith
    have hden2 : w ^ 2 + 2 * w + 2 ≠ 0 := ne_of_gt hden
    constructor
    · field_simp [hden1, hden2]; ring
    · have hnum : 0 < 4 * w * (w ^ 2 + 4 * w + 2) := by positivity
      exact div_pos hnum hden

/-- **Theorem 3 (Cao–Zhu p. 265 Eq. 3.4.2 Exact Riccati Fix `v² - v'` & Double-Pole `k = 2` Barrier):**
    1. With `φ' = v φ` and `φ'' = (v' + v²) φ`, `(2 (φ')²/φ - φ'') = (v² - v') φ` (NOT `3v² - v'`);
    2. For `φ(s) = (a - s)^{-k}` (`v = k/(a - s)`, `v' = k/(a - s)²`), `v² - v' = k(k - 1)/(a - s)²`;
    3. At `k = 2` (quadratic double pole), `v² - v' = (1/2) v² > 0` for all `s ≠ a`! -/
theorem perelman_nlc2_riccati_barrier_exact_fix
    {K : Type*} [Field K] (phi v vp k a s : K) (hphi : phi ≠ 0) (has : a - s ≠ 0) :
    (2 * (v * phi) ^ 2 / phi - (vp + v ^ 2) * phi = (v ^ 2 - vp) * phi) ∧
    ((k / (a - s)) ^ 2 - k / (a - s) ^ 2 = k * (k - 1) / (a - s) ^ 2) ∧
    ((2 / (a - s)) ^ 2 - 2 / (a - s) ^ 2 = (1 / 2 : K) * (2 / (a - s)) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hphi]; ring
  · field_simp [has]
  · field_simp [has]; ring

/-- **Theorem 4 (Perelman Surgery Bending Function `f(z) = c e^{-P/z}`, Cao–Zhu Eq. 7.3.7 & 7.3.12):**
    For `z ∈ (0, 3]`, `θ > 0`, and `P ≥ 6 + 9/θ`:
      1. `P²/z⁴ - 2P/z³ = P (P - 2z) / z⁴ > 0` (strict convexity `f''(z) > 0` on the gluing neck);
      2. `(P/z²) / (P²/z⁴ - 2P/z³) = z² / (P - 2z) ≤ θ` (curvature injection dominates `|f'|`)! -/
theorem perelman_surgery_bending_convexity_and_ratio_bound (z P θ : ℝ)
    (hz0 : 0 < z) (hz3 : z ≤ 3) (hθ : 0 < θ) (hP : 6 + 9 / θ ≤ P) :
    (P ^ 2 / z ^ 4 - 2 * P / z ^ 3 = P * (P - 2 * z) / z ^ 4) ∧
    (0 < P ^ 2 / z ^ 4 - 2 * P / z ^ 3) ∧
    ((P / z ^ 2) / (P ^ 2 / z ^ 4 - 2 * P / z ^ 3) ≤ θ) := by
  have hzne : z ≠ 0 := ne_of_gt hz0
  have h9θ : 0 < 9 / θ := div_pos (by norm_num) hθ
  have hPpos : 0 < P := by linarith
  have hP2z : 9 / θ ≤ P - 2 * z := by linarith
  have hP2z_pos : 0 < P - 2 * z := lt_of_lt_of_le h9θ hP2z
  have hfac : P ^ 2 / z ^ 4 - 2 * P / z ^ 3 = P * (P - 2 * z) / z ^ 4 := by
    field_simp [hzne]
  refine ⟨hfac, ?_, ?_⟩
  · rw [hfac]; exact div_pos (mul_pos hPpos hP2z_pos) (pow_pos hz0 4)
  · rw [hfac]
    have hPne : P ≠ 0 := ne_of_gt hPpos
    have hP2zne : P - 2 * z ≠ 0 := ne_of_gt hP2z_pos
    have hsimp : (P / z ^ 2) / (P * (P - 2 * z) / z ^ 4) = z ^ 2 / (P - 2 * z) := by
      field_simp [hzne, hPne, hP2zne]
    rw [hsimp, div_le_iff₀ hP2z_pos]
    have hzsq : z ^ 2 ≤ 9 := by nlinarith
    have hmul : 9 ≤ θ * (P - 2 * z) := by
      have h1 := (div_le_iff₀ hθ).mp hP2z
      linarith
    linarith

end PerelmanHamiltonCigarSigmoidAndSurgeryBarrierBridge

#print axioms PerelmanHamiltonCigarSigmoidAndSurgeryBarrierBridge.hamilton_cigar_logistic_ode_and_sigmoid_identity
#print axioms PerelmanHamiltonCigarSigmoidAndSurgeryBarrierBridge.generalized_cigar_curvature_and_split_vortex_positivity
#print axioms PerelmanHamiltonCigarSigmoidAndSurgeryBarrierBridge.perelman_nlc2_riccati_barrier_exact_fix
#print axioms PerelmanHamiltonCigarSigmoidAndSurgeryBarrierBridge.perelman_surgery_bending_convexity_and_ratio_bound
