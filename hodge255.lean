import Mathlib

namespace HyperbolicRiccatiAndCompactifiedPolynomialBridge

private lemma tanh_eq_exp_ratio (y : ℝ) :
    Real.tanh y = (Real.exp y - Real.exp (-y)) / (Real.exp y + Real.exp (-y)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp

/-- **Theorem 1 (Exact Real Zero-Locus Preservation & Strict Infinity Compactification):**
    Wrapping ANY function/polynomial `P(x)` inside `Real.tanh`:
      1. Preserves the exact real zero locus: `tanh(P(x)) = 0 ↔ P(x) = 0`;
      2. Strictly compactifies infinity into `(-1, 1)`: `|tanh(P(x))| < 1` for all `x`! -/
theorem tanh_preserves_zero_locus_and_compactifies (y : ℝ) :
    (Real.tanh y = 0 ↔ y = 0) ∧ |Real.tanh y| < 1 := by
  have hden_pos : 0 < Real.exp y + Real.exp (-y) := by
    linarith [Real.exp_pos y, Real.exp_pos (-y)]
  rw [tanh_eq_exp_ratio]
  constructor
  · rw [div_eq_zero_iff]
    constructor
    · intro h
      rcases h with hnum | hden
      · have heq : Real.exp y = Real.exp (-y) := sub_eq_zero.mp hnum
        have hy : y = -y := Real.exp_injective heq
        linarith
      · linarith
    · intro hy; left; rw [hy]; simp
  · rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos, abs_lt]
    constructor <;> linarith [Real.exp_pos y, Real.exp_pos (-y)]

/-- **Theorem 2 (Exact Algebraic Doubling Dependence Between `tanh(P)` and `tanh(2P)`):**
    Although `tanh(P)` is algebraically independent of `P`, the pair `(H₁, H₂) = (tanh(P), tanh(2P))`
    satisfies the exact global degree-(1,2) algebraic equation `H₂ * (1 + H₁²) = 2 * H₁`! -/
theorem tanh_algebraic_doubling_law (y : ℝ) :
    Real.tanh (2 * y) * (1 + Real.tanh y ^ 2) = 2 * Real.tanh y := by
  rw [tanh_eq_exp_ratio (2 * y), tanh_eq_exp_ratio y]
  have h2p : Real.exp (2 * y) = Real.exp y ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h2m : Real.exp (-(2 * y)) = Real.exp (-y) ^ 2 := by
    rw [show -(2 * y) = -y + -y by ring, Real.exp_add, sq]
  rw [h2p, h2m]
  have hd1 : Real.exp y + Real.exp (-y) ≠ 0 := by
    linarith [Real.exp_pos y, Real.exp_pos (-y)]
  have hd2 : Real.exp y ^ 2 + Real.exp (-y) ^ 2 ≠ 0 := by
    have h1 : 0 < Real.exp y ^ 2 := sq_pos_of_pos (Real.exp_pos y)
    have h2 : 0 < Real.exp (-y) ^ 2 := sq_pos_of_pos (Real.exp_pos (-y))
    linarith
  field_simp [hd1, hd2]
  ring

/-- **Theorem 3 (Exact Riccati Differential-Algebraic Bridge `d/dx tanh(P(x)) = P'(x) (1 - tanh²(P(x)))`):**
    For ANY differentiable polynomial `P : ℝ → ℝ` with derivative `P'` at `x`,
    `H(x) = tanh(P(x))` obeys the exact polynomial Riccati law `H'(x) = P'(x) * (1 - H(x)²)`,
    allowing exact algebraic inversion `P'(x) = H'(x) / (1 - H(x)²)` from local Taylor jets! -/
theorem tanh_of_poly_riccati_bridge {P : ℝ → ℝ} {x P' : ℝ} (hP : HasDerivAt P P' x) :
    HasDerivAt (fun t => Real.tanh (P t)) (P' * (1 - Real.tanh (P x) ^ 2)) x := by
  have htanh : ∀ y : ℝ, HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y := fun y => by
    have hfn : Real.tanh = fun t => (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) :=
      funext tanh_eq_exp_ratio
    rw [hfn]
    have hneg : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-y)) y := by
      have h1 := (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
      simpa [mul_neg, mul_one] using h1
    have hnum : HasDerivAt (fun t => Real.exp t - Real.exp (-t)) (Real.exp y + Real.exp (-y)) y := by
      simpa [sub_neg_eq_add] using (Real.hasDerivAt_exp y).sub hneg
    have hden : HasDerivAt (fun t => Real.exp t + Real.exp (-t)) (Real.exp y - Real.exp (-y)) y := by
      simpa [sub_eq_add_neg] using (Real.hasDerivAt_exp y).add hneg
    have hden_ne : Real.exp y + Real.exp (-y) ≠ 0 := by
      linarith [Real.exp_pos y, Real.exp_pos (-y)]
    have hdiv := hnum.div hden hden_ne
    convert hdiv using 1
    field_simp [hden_ne]
    ring
  have hcomp := (htanh (P x)).comp x hP
  simpa [mul_comm] using hcomp

end HyperbolicRiccatiAndCompactifiedPolynomialBridge

#print axioms HyperbolicRiccatiAndCompactifiedPolynomialBridge.tanh_preserves_zero_locus_and_compactifies
#print axioms HyperbolicRiccatiAndCompactifiedPolynomialBridge.tanh_algebraic_doubling_law
#print axioms HyperbolicRiccatiAndCompactifiedPolynomialBridge.tanh_of_poly_riccati_bridge
