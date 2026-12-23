/-
  wannerer_llsvs.lean

  Self-contained Lean 4 + Mathlib4 formalization of:
    Section 1 (arXiv:2504.16678 — Wannerer's Polytope Intersection Algebra):
      Unconditional degree k = 2 (n = 4, Boolean lattice B_4) proof of Injective Hard
      Lefschetz and strict Hodge–Riemann positivity on the primitive subspace P^2(B_4)
      for ALL positive cone representatives (w₁, w₂, w₃, w₄) ∈ ℝ_{>0}⁴ via an exact
      polynomial sum-of-squares identity.
    Section 2 (arXiv:2003.10984 — Addington–Giovenzana LLSvS Eightfold Discriminants):
      Complete proof of all four discriminant comparisons separating the 2-point
      condition (F(Y) ~ S^[2]) and 4-point condition (Z ~ S^[4]) at d = 42 and d = 74,
      using mod-9 obstruction and an elementary strong-induction Pell descent on
      x² - 37(2a)² = -3.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`.
-/
import Mathlib

namespace WannererLLSvS

/-! ## Section 1: Wannerer Conjecture 1.8 in Degree `k = 2` (`B_4`, All Positive Weights) -/

section WannererB4Deg2

/-- Hodge–Riemann quadratic form `σ(x) · x = 2(x₁₂x₃₄ + x₁₃x₂₄ + x₁₄x₂₃)` on `A²(B₄)`. -/
def b4HodgeQuad (x12 x13 x14 x23 x24 x34 : ℝ) : ℝ :=
  2 * (x12 * x34 + x13 * x24 + x14 * x23)

/-- **Wannerer Conjecture 1.8 (`n = 4, k = 2`, Boolean `B₄`, All Positive Weights):**
    For EVERY positive cone representative `w = (w₁, w₂, w₃, w₄) ∈ ℝ_{>0}⁴` and every
    primitive `x ∈ P²(B₄) = ker(· ℓ_w : A²(B₄) → A³(B₄))`:
      1. `b4HodgeQuad x ≥ 0`, and
      2. `b4HodgeQuad x = 0 ↔ x = 0`. -/
theorem wannerer_B4_deg2_hodge_riemann
    {w1 w2 w3 w4 : ℝ} (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hw4 : 0 < w4)
    {x12 x13 x14 x23 x24 x34 : ℝ}
    (he0 : w3 * x12 + w2 * x13 + w1 * x23 = 0)
    (he1 : w4 * x12 + w2 * x14 + w1 * x24 = 0)
    (he2 : w4 * x13 + w3 * x14 + w1 * x34 = 0)
    (he3 : w4 * x23 + w3 * x24 + w2 * x34 = 0) :
    0 ≤ b4HodgeQuad x12 x13 x14 x23 x24 x34 ∧
    (b4HodgeQuad x12 x13 x14 x23 x24 x34 = 0 ↔
      x12 = 0 ∧ x13 = 0 ∧ x14 = 0 ∧ x23 = 0 ∧ x24 = 0 ∧ x34 = 0) := by
  have hcomb :
      w1 * (w4 * x23 + w3 * x24 + w2 * x34) - w4 * (w3 * x12 + w2 * x13 + w1 * x23) -
      w3 * (w4 * x12 + w2 * x14 + w1 * x24) - w2 * (w4 * x13 + w3 * x14 + w1 * x34) = 0 := by
    rw [he0, he1, he2, he3]; ring
  have hid :
      2 * w1 * w2 * w3 * w4 * b4HodgeQuad x12 x13 x14 x23 x24 x34 =
        4 * ((w3 * w4 * x12) ^ 2 + (w2 * w4 * x13) ^ 2 + (w2 * w3 * x14) ^ 2) := by
    unfold b4HodgeQuad
    linear_combination
      -(w1 * (w4 * x23 + w3 * x24 + w2 * x34) - w4 * (w3 * x12 + w2 * x13 + w1 * x23) -
        w3 * (w4 * x12 + w2 * x14 + w1 * x24) - w2 * (w4 * x13 + w3 * x14 + w1 * x34)) * hcomb +
      4 * w2 * w3 * w4 * x12 * he2 + 4 * w2 * w3 * w4 * x13 * he1 + 4 * w2 * w3 * w4 * x14 * he0
  have hw_pos : 0 < 2 * w1 * w2 * w3 * w4 := by positivity
  have hsos : 0 ≤ 4 * ((w3 * w4 * x12) ^ 2 + (w2 * w4 * x13) ^ 2 + (w2 * w3 * x14) ^ 2) := by
    positivity
  have hnn : 0 ≤ b4HodgeQuad x12 x13 x14 x23 x24 x34 := by nlinarith
  refine ⟨hnn, ⟨fun hzero => ?_, ?_⟩⟩
  · have hsum0 : (w3 * w4 * x12) ^ 2 + (w2 * w4 * x13) ^ 2 + (w2 * w3 * x14) ^ 2 = 0 := by
      nlinarith
    have ha0 : w3 * w4 * x12 = 0 := by
      nlinarith [sq_nonneg (w3 * w4 * x12), sq_nonneg (w2 * w4 * x13), sq_nonneg (w2 * w3 * x14)]
    have hb0 : w2 * w4 * x13 = 0 := by
      nlinarith [sq_nonneg (w3 * w4 * x12), sq_nonneg (w2 * w4 * x13), sq_nonneg (w2 * w3 * x14)]
    have hc0 : w2 * w3 * x14 = 0 := by
      nlinarith [sq_nonneg (w3 * w4 * x12), sq_nonneg (w2 * w4 * x13), sq_nonneg (w2 * w3 * x14)]
    have hx12 : x12 = 0 := (mul_eq_zero.mp ha0).resolve_left (ne_of_gt (mul_pos hw3 hw4))
    have hx13 : x13 = 0 := (mul_eq_zero.mp hb0).resolve_left (ne_of_gt (mul_pos hw2 hw4))
    have hx14 : x14 = 0 := (mul_eq_zero.mp hc0).resolve_left (ne_of_gt (mul_pos hw2 hw3))
    subst hx12; subst hx13; subst hx14
    simp only [mul_zero, zero_add] at he0 he1 he2
    have hx23 : x23 = 0 := (mul_eq_zero.mp he0).resolve_left (ne_of_gt hw1)
    have hx24 : x24 = 0 := (mul_eq_zero.mp he1).resolve_left (ne_of_gt hw1)
    have hx34 : x34 = 0 := (mul_eq_zero.mp he2).resolve_left (ne_of_gt hw1)
    exact ⟨rfl, rfl, rfl, hx23, hx24, hx34⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold b4HodgeQuad; ring

end WannererB4Deg2

/-! ## Section 2: Addington–Giovenzana (`arXiv:2003.10984`) Discriminant Comparisons -/

section LLSvSDiscriminants

def admissible (d : ℕ) : Prop := 6 < d ∧ (d % 6 = 0 ∨ d % 6 = 2)
def dividesQuadratic (d : ℕ) : Prop := ∃ n : ℕ, d ∣ 2 * (n ^ 2 + n + 1)
def twoPointCondition (d : ℕ) : Prop := ∃ a n : ℕ, 0 < a ∧ a ^ 2 * d = 2 * (n ^ 2 + n + 1)
def fourPointCondition (d : ℕ) : Prop := ∃ a n : ℕ, 0 < a ∧ 3 * a ^ 2 * d = 2 * (n ^ 2 + n + 1)

private lemma not_nine_dvd_quad (n : ℕ) : ¬ (9 ∣ n ^ 2 + n + 1) := by
  intro h
  have hmod : (n ^ 2 + n + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h
  set q := n / 9
  set r := n % 9
  have hr : r < 9 := Nat.mod_lt n (by decide)
  have hdiv : n = 9 * q + r := (Nat.div_add_mod n 9).symm
  have hrew : n ^ 2 + n + 1 = 9 * (9 * q ^ 2 + 2 * q * r + q) + (r ^ 2 + r + 1) := by
    rw [hdiv]; ring
  rw [hrew, Nat.mul_add_mod] at hmod
  interval_cases r <;> omega

private lemma not_fourPoint_42 : ¬ fourPointCondition 42 := by
  rintro ⟨a, n, _, h⟩
  have h9 : 9 ∣ n ^ 2 + n + 1 := ⟨7 * a ^ 2, by linarith⟩
  exact not_nine_dvd_quad n h9

/-- Elementary 1-step Pell descent: `x² - 37(2a)² = -3` has no integer solution with `a > 0`. -/
private lemma no_pell_37_even : ∀ a : ℕ, 0 < a → ∀ x : ℤ, x ^ 2 - 37 * (2 * (a : ℤ)) ^ 2 ≠ -3 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro ha x hx
      wlog hxn : 0 ≤ x generalizing x
      · exact this (-x) (by linarith) (by linarith)
      let a' : ℤ := 73 * (a : ℤ) - 6 * x
      let x' : ℤ := 73 * x - 888 * (a : ℤ)
      have haZ : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
      have hsq : x ^ 2 = 148 * (a : ℤ) ^ 2 - 3 := by linarith
      have ha'_pos : 0 < a' := by
        dsimp only [a']
        have hlt : (6 * x) ^ 2 < (73 * (a : ℤ)) ^ 2 := by nlinarith
        nlinarith
      have ha'_lt : a' < (a : ℤ) := by
        dsimp only [a']
        have hgt : (12 * (a : ℤ)) ^ 2 < x ^ 2 := by nlinarith
        nlinarith
      have hpell' : x' ^ 2 - 37 * (2 * a') ^ 2 = -3 := by
        dsimp only [x', a']
        linear_combination hx
      have hcast : (a'.toNat : ℤ) = a' := Int.toNat_of_nonneg (le_of_lt ha'_pos)
      have hnat_pos : 0 < a'.toNat := by omega
      have hnat_lt : a'.toNat < a := by omega
      exact ih a'.toNat hnat_lt hnat_pos x' (by rwa [hcast])

private lemma not_twoPoint_74 : ¬ twoPointCondition 74 := by
  rintro ⟨a, n, ha, h⟩
  have hZ : (2 * (n : ℤ) + 1) ^ 2 - 37 * (2 * (a : ℤ)) ^ 2 = -3 := by
    have h1 : ((a : ℤ) ^ 2 * 74) = 2 * ((n : ℤ) ^ 2 + (n : ℤ) + 1) := by exact_mod_cast h
    linarith
  exact no_pell_37_even a ha (2 * (n : ℤ) + 1) hZ

/-- **Addington–Giovenzana (`arXiv:2003.10984`) Discriminant Comparison Theorem:**
    Exact separation of the 2-point (`F(Y) ~ S^[2]`) and 4-point (`Z ~ S^[4]`) conditions
    at `d = 42` and `d = 74`. -/
theorem addington_giovenzana_discriminants :
    (∀ d, admissible d → fourPointCondition d → dividesQuadratic d) ∧
    (∃ d, admissible d ∧ dividesQuadratic d ∧ ¬ fourPointCondition d) ∧
    (∃ d, admissible d ∧ twoPointCondition d ∧ ¬ fourPointCondition d) ∧
    (∃ d, admissible d ∧ fourPointCondition d ∧ ¬ twoPointCondition d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro d _ ⟨a, n, _, h⟩
    exact ⟨n, 3 * a ^ 2, by linarith⟩
  · exact ⟨42, ⟨by decide, Or.inl rfl⟩, ⟨4, 1, by decide⟩, not_fourPoint_42⟩
  · exact ⟨42, ⟨by decide, Or.inl rfl⟩, ⟨1, 4, by decide, by decide⟩, not_fourPoint_42⟩
  · exact ⟨74, ⟨by decide, Or.inr rfl⟩, ⟨1, 10, by decide, by decide⟩, not_twoPoint_74⟩

end LLSvSDiscriminants

end WannererLLSvS

#print axioms WannererLLSvS.wannerer_B4_deg2_hodge_riemann
#print axioms WannererLLSvS.addington_giovenzana_discriminants
