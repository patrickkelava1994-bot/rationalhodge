import Mathlib

set_option autoImplicit false

namespace ThreeQPythagoreanProbe

open scoped BigOperators

/-!
This file formalizes exact statements about symbolic real inputs. It does not turn finite decimal
approximations into transcendence certificates and contains no Hodge class or algebraic-cycle data.
-/

/-! ## 1. Relative Algebraic Closure Arithmetic & Polynomial Root Lifting -/

private theorem alg_one {F : Type*} [Field F] [Algebra F ℝ] :
    IsAlgebraic F (1 : ℝ) :=
  mem_algebraicClosure_iff.mp (algebraicClosure F ℝ).one_mem

private theorem alg_nat {F : Type*} [Field F] [Algebra F ℝ] (n : ℕ) :
    IsAlgebraic F (n : ℝ) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure F ℝ).natCast_mem n)

private theorem alg_two {F : Type*} [Field F] [Algebra F ℝ] :
    IsAlgebraic F (2 : ℝ) := by
  simpa using (alg_nat 2 : IsAlgebraic F ((2 : ℕ) : ℝ))

private theorem alg_three {F : Type*} [Field F] [Algebra F ℝ] :
    IsAlgebraic F (3 : ℝ) := by
  simpa using (alg_nat 3 : IsAlgebraic F ((3 : ℕ) : ℝ))

private theorem alg_four {F : Type*} [Field F] [Algebra F ℝ] :
    IsAlgebraic F (4 : ℝ) := by
  simpa using (alg_nat 4 : IsAlgebraic F ((4 : ℕ) : ℝ))

private theorem alg_rat (q : ℚ) : IsAlgebraic ℚ (q : ℝ) := by
  have hmap : (algebraMap ℚ ℝ) q = (q : ℝ) := by
    simpa using map_ratCast (algebraMap ℚ ℝ) q
  rw [← mem_algebraicClosure_iff, ← hmap]
  exact (algebraicClosure ℚ ℝ).algebraMap_mem q

private theorem alg_add {F : Type*} [Field F] [Algebra F ℝ] {x y : ℝ}
    (hx : IsAlgebraic F x) (hy : IsAlgebraic F y) :
    IsAlgebraic F (x + y) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure F ℝ).add_mem (mem_algebraicClosure_iff.mpr hx)
      (mem_algebraicClosure_iff.mpr hy))

private theorem alg_sub {F : Type*} [Field F] [Algebra F ℝ] {x y : ℝ}
    (hx : IsAlgebraic F x) (hy : IsAlgebraic F y) :
    IsAlgebraic F (x - y) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure F ℝ).sub_mem (mem_algebraicClosure_iff.mpr hx)
      (mem_algebraicClosure_iff.mpr hy))

private theorem alg_neg {F : Type*} [Field F] [Algebra F ℝ] {x : ℝ}
    (hx : IsAlgebraic F x) :
    IsAlgebraic F (-x) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure F ℝ).neg_mem (mem_algebraicClosure_iff.mpr hx))

private theorem alg_mul {F : Type*} [Field F] [Algebra F ℝ] {x y : ℝ}
    (hx : IsAlgebraic F x) (hy : IsAlgebraic F y) :
    IsAlgebraic F (x * y) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure F ℝ).mul_mem (mem_algebraicClosure_iff.mpr hx)
      (mem_algebraicClosure_iff.mpr hy))

private theorem alg_div {F : Type*} [Field F] [Algebra F ℝ] {x y : ℝ}
    (hx : IsAlgebraic F x) (hy : IsAlgebraic F y) :
    IsAlgebraic F (x / y) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure F ℝ).div_mem (mem_algebraicClosure_iff.mpr hx)
      (mem_algebraicClosure_iff.mpr hy))

private theorem alg_pow {F : Type*} [Field F] [Algebra F ℝ] {x : ℝ}
    (hx : IsAlgebraic F x) (n : ℕ) :
    IsAlgebraic F (x ^ n) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure F ℝ).pow_mem (mem_algebraicClosure_iff.mpr hx) n)

private theorem alg_of_sq_alg {F : Type*} [Field F] [Algebra F ℝ] {x : ℝ}
    (hx2 : IsAlgebraic F (x ^ 2)) :
    IsAlgebraic F x := by
  let d : ↥(algebraicClosure F ℝ) := ⟨x ^ 2, mem_algebraicClosure_iff.mpr hx2⟩
  let p : Polynomial ↥(algebraicClosure F ℝ) := Polynomial.X ^ 2 - Polynomial.C d
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hc : p.coeff 2 = 0 := by rw [hp0, Polynomial.coeff_zero]
    have hc1 : p.coeff 2 = 1 := by
      simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    exact one_ne_zero (hc1.symm.trans hc)
  have haeval : (Polynomial.aeval x) p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      IntermediateField.algebraMap_apply]
    exact sub_self (x ^ 2)
  have hxK : IsAlgebraic (↥(algebraicClosure F ℝ)) x := ⟨p, hp_ne, haeval⟩
  by_contra htr
  have htr' : Transcendental F x := htr
  exact (Transcendental.algebraicClosure htr') hxK

private theorem alg_of_quad_const_ne_zero {F : Type*} [Field F] [Algebra F ℝ]
    {a₂ a₁ a₀ x : ℝ}
    (ha₂ : IsAlgebraic F a₂) (ha₁ : IsAlgebraic F a₁) (ha₀ : IsAlgebraic F a₀)
    (ha₀_ne : a₀ ≠ 0) (hpoly : a₂ * x ^ 2 + a₁ * x + a₀ = 0) :
    IsAlgebraic F x := by
  let c₂ : ↥(algebraicClosure F ℝ) := ⟨a₂, mem_algebraicClosure_iff.mpr ha₂⟩
  let c₁ : ↥(algebraicClosure F ℝ) := ⟨a₁, mem_algebraicClosure_iff.mpr ha₁⟩
  let c₀ : ↥(algebraicClosure F ℝ) := ⟨a₀, mem_algebraicClosure_iff.mpr ha₀⟩
  let p : Polynomial ↥(algebraicClosure F ℝ) :=
    Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
  have hev0 : Polynomial.eval (0 : ↥(algebraicClosure F ℝ)) p = c₀ := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hp_ne : p ≠ 0 := by
    intro hp0
    rw [hp0, Polynomial.eval_zero] at hev0
    exact ha₀_ne (congrArg Subtype.val hev0.symm)
  have haeval : (Polynomial.aeval x) p = 0 := by
    simp only [p, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      IntermediateField.algebraMap_apply]
    exact hpoly
  have hxK : IsAlgebraic (↥(algebraicClosure F ℝ)) x := ⟨p, hp_ne, haeval⟩
  by_contra htr
  have htr' : Transcendental F x := htr
  exact (Transcendental.algebraicClosure htr') hxK

private theorem alg_of_cubic_lead_ne_zero {F : Type*} [Field F] [Algebra F ℝ]
    {a₃ a₂ a₁ a₀ x : ℝ}
    (ha₃ : IsAlgebraic F a₃) (ha₂ : IsAlgebraic F a₂)
    (ha₁ : IsAlgebraic F a₁) (ha₀ : IsAlgebraic F a₀)
    (ha₃_ne : a₃ ≠ 0)
    (hpoly : a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ = 0) :
    IsAlgebraic F x := by
  let c₃ : ↥(algebraicClosure F ℝ) := ⟨a₃, mem_algebraicClosure_iff.mpr ha₃⟩
  let c₂ : ↥(algebraicClosure F ℝ) := ⟨a₂, mem_algebraicClosure_iff.mpr ha₂⟩
  let c₁ : ↥(algebraicClosure F ℝ) := ⟨a₁, mem_algebraicClosure_iff.mpr ha₁⟩
  let c₀ : ↥(algebraicClosure F ℝ) := ⟨a₀, mem_algebraicClosure_iff.mpr ha₀⟩
  let p : Polynomial ↥(algebraicClosure F ℝ) :=
    Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X ^ 1 + Polynomial.C c₀
  have hc3 : p.coeff 3 = c₃ := by
    simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  have hp_ne : p ≠ 0 := by
    intro hp0
    rw [hp0, Polynomial.coeff_zero] at hc3
    exact ha₃_ne (congrArg Subtype.val hc3.symm)
  have haeval : (Polynomial.aeval x) p = 0 := by
    simp only [p, map_add, map_mul, map_pow, pow_one, Polynomial.aeval_C,
      Polynomial.aeval_X, IntermediateField.algebraMap_apply]
    exact hpoly
  have hxK : IsAlgebraic (↥(algebraicClosure F ℝ)) x := ⟨p, hp_ne, haeval⟩
  by_contra htr
  have htr' : Transcendental F x := htr
  exact (Transcendental.algebraicClosure htr') hxK

private theorem alg_lift_intermediate (L : IntermediateField ℚ ℝ) {x : ℝ}
    (hx : IsAlgebraic ℚ x) : IsAlgebraic (↥L) x := by
  by_contra htr
  have htr' : Transcendental (↥L) x := htr
  exact (Transcendental.of_tower_top ℚ htr') hx

/-- Clears rational denominators of a nonzero polynomial over `ℚ` to `ℤ` so `IsAlgebraic ℚ x`
    pairs directly with `Real.transcendental_pi : Transcendental ℤ Real.pi`. -/
private theorem isAlgebraic_int_of_rat {x : ℝ} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℤ x := by
  rcases hx with ⟨p, hp_ne, hp_eval⟩
  let S : Finset ℕ := p.support
  let D : ℕ := ∏ j ∈ S, (p.coeff j).den
  have hD_ne : D ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact (p.coeff j).den_nz
  let m : ℕ → ℤ := fun i =>
    (p.coeff i).num * ∏ j ∈ S.erase i, ((p.coeff j).den : ℤ)
  have hm_eq : ∀ i ∈ S, ((m i : ℤ) : ℚ) = (D : ℚ) * p.coeff i := by
    intro i hi
    have hD_split : (D : ℚ) =
        ((p.coeff i).den : ℚ) * ∏ j ∈ S.erase i, ((p.coeff j).den : ℚ) := by
      dsimp only [D]
      push_cast
      exact (Finset.mul_prod_erase S (fun j => ((p.coeff j).den : ℚ)) hi).symm
    have hden_ne : ((p.coeff i).den : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (p.coeff i).den_nz
    have hrat : p.coeff i = ((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ) :=
      (Rat.num_div_den (p.coeff i)).symm
    dsimp only [m]
    push_cast
    rw [hD_split, hrat]
    have hcancel : ((p.coeff i).den : ℚ) *
        (((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ)) = ((p.coeff i).num : ℚ) :=
      mul_div_cancel₀ _ hden_ne
    calc
      ((p.coeff i).num : ℚ) * ∏ j ∈ S.erase i, ((p.coeff j).den : ℚ)
        = (((p.coeff i).den : ℚ) * (((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ))) *
            ∏ j ∈ S.erase i, ((p.coeff j).den : ℚ) := by rw [hcancel]
      _ = (((p.coeff i).den : ℚ) * ∏ j ∈ S.erase i, ((p.coeff j).den : ℚ)) *
            (((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ)) := by ring
  let pZ : Polynomial ℤ := ∑ i ∈ S, Polynomial.C (m i) * Polynomial.X ^ i
  have hmap_eq : pZ.map (algebraMap ℤ ℚ) = Polynomial.C (D : ℚ) * p := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    have hpZ_coeff : pZ.coeff n = if n ∈ S then m n else 0 := by
      dsimp only [pZ]
      rw [Polynomial.finset_sum_coeff]
      by_cases hn : n ∈ S
      · simp only [hn, ↓reduceIte]
        rw [Finset.sum_eq_single n]
        · simp [Polynomial.coeff_X_pow]
        · intro i _ hin
          have hni : n ≠ i := hin.symm
          simp [Polynomial.coeff_X_pow, hin, hni]
        · intro hn_abs; exact absurd hn hn_abs
      · simp only [hn, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro i hi
        have hin : i ≠ n := fun h => hn (h ▸ hi)
        have hni : n ≠ i := hin.symm
        simp [Polynomial.coeff_X_pow, hin, hni]
    rw [hpZ_coeff]
    by_cases hn : n ∈ S
    · simp only [hn, ↓reduceIte, eq_intCast]
      exact hm_eq n hn
    · simp only [hn, ↓reduceIte, map_zero]
      have hp0 : p.coeff n = 0 := by
        by_contra hne
        exact hn (Polynomial.mem_support_iff.mpr hne)
      rw [hp0, mul_zero]
  have hpZ_ne : pZ ≠ 0 := by
    intro hpZ0
    rw [hpZ0, Polynomial.map_zero] at hmap_eq
    have hD_rat_ne : Polynomial.C (D : ℚ) ≠ 0 := by
      intro hC
      have hc0 := congrArg (fun q : Polynomial ℚ => q.coeff 0) hC
      simp [Nat.cast_ne_zero.mpr hD_ne] at hc0
    rcases mul_eq_zero.mp hmap_eq.symm with hC0 | hp0
    · exact hD_rat_ne hC0
    · exact hp_ne hp0
  have hpZ_eval : (Polynomial.aeval x) pZ = 0 := by
    have h1 : (Polynomial.aeval x) (pZ.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hmap_eq, map_mul, Polynomial.aeval_C, hp_eval, mul_zero]
    have h2 : (Polynomial.aeval x) (pZ.map (algebraMap ℤ ℚ)) = (Polynomial.aeval x) pZ := by
      dsimp only [pZ]
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, map_sum, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, map_intCast]
    rw [← h2, h1]
  exact ⟨pZ, hpZ_ne, hpZ_eval⟩

/-! ## 2. Coupled 3-Triangle Pythagorean Windmill & Quadratic Elimination -/

/-- The coupled 3-triangle Pythagorean windmill system shifting legs `A`, `B`, and hypotenuse `C`. -/
def CoupledThreeTriangle (A B C Q₁ Q₂ Q₃ : ℝ) : Prop :=
  ((A + Q₁) ^ 2 + B ^ 2 = C ^ 2) ∧
  (A ^ 2 + (B + Q₂) ^ 2 = C ^ 2) ∧
  (A ^ 2 + B ^ 2 = (C - Q₃) ^ 2)

/-- Open cone condition `0 < A, B, C` and `A² + B² < C²` guaranteeing positive real probes. -/
def InPythagoreanCone (A B C : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧ A ^ 2 + B ^ 2 < C ^ 2

noncomputable def forwardQ₁ (A B C : ℝ) : ℝ := Real.sqrt (C ^ 2 - B ^ 2) - A
noncomputable def forwardQ₂ (A B C : ℝ) : ℝ := Real.sqrt (C ^ 2 - A ^ 2) - B
noncomputable def forwardQ₃ (A B C : ℝ) : ℝ := C - Real.sqrt (A ^ 2 + B ^ 2)

theorem forwardThreeQ_pos_and_coupled {A B C : ℝ} (hcone : InPythagoreanCone A B C) :
    0 < forwardQ₁ A B C ∧ 0 < forwardQ₂ A B C ∧ 0 < forwardQ₃ A B C ∧
    CoupledThreeTriangle A B C (forwardQ₁ A B C) (forwardQ₂ A B C) (forwardQ₃ A B C) := by
  rcases hcone with ⟨hA, hB, hC, hsum⟩
  have hCB_gt : A ^ 2 < C ^ 2 - B ^ 2 := by linarith
  have hCA_gt : B ^ 2 < C ^ 2 - A ^ 2 := by linarith
  have hCB_nn : 0 ≤ C ^ 2 - B ^ 2 := le_trans (sq_nonneg A) (le_of_lt hCB_gt)
  have hCA_nn : 0 ≤ C ^ 2 - A ^ 2 := le_trans (sq_nonneg B) (le_of_lt hCA_gt)
  have hAB_nn : 0 ≤ A ^ 2 + B ^ 2 := add_nonneg (sq_nonneg A) (sq_nonneg B)
  have hq1_pos : 0 < forwardQ₁ A B C := by
    unfold forwardQ₁
    have hlt : Real.sqrt (A ^ 2) < Real.sqrt (C ^ 2 - B ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg A) hCB_gt
    rw [Real.sqrt_sq (le_of_lt hA)] at hlt
    linarith
  have hq2_pos : 0 < forwardQ₂ A B C := by
    unfold forwardQ₂
    have hlt : Real.sqrt (B ^ 2) < Real.sqrt (C ^ 2 - A ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg B) hCA_gt
    rw [Real.sqrt_sq (le_of_lt hB)] at hlt
    linarith
  have hq3_pos : 0 < forwardQ₃ A B C := by
    unfold forwardQ₃
    have hlt : Real.sqrt (A ^ 2 + B ^ 2) < Real.sqrt (C ^ 2) :=
      Real.sqrt_lt_sqrt hAB_nn hsum
    rw [Real.sqrt_sq (le_of_lt hC)] at hlt
    linarith
  refine ⟨hq1_pos, hq2_pos, hq3_pos, ?_, ?_, ?_⟩
  · unfold forwardQ₁
    have hring : A + (Real.sqrt (C ^ 2 - B ^ 2) - A) = Real.sqrt (C ^ 2 - B ^ 2) := by ring
    rw [hring, Real.sq_sqrt hCB_nn]
    ring
  · unfold forwardQ₂
    have hring : B + (Real.sqrt (C ^ 2 - A ^ 2) - B) = Real.sqrt (C ^ 2 - A ^ 2) := by ring
    rw [hring, Real.sq_sqrt hCA_nn]
    ring
  · unfold forwardQ₃
    have hring : C - (C - Real.sqrt (A ^ 2 + B ^ 2)) = Real.sqrt (A ^ 2 + B ^ 2) := by ring
    rw [hring, Real.sq_sqrt hAB_nn]

/-- Quadratic elimination coefficients `P(W) = a₂ W² + a₁ W + a₀` for hypotenuse `C`. -/
def elimCoeff2 (Q₁ Q₂ Q₃ : ℝ) : ℝ :=
  4 * (Q₂ ^ 2 * Q₃ ^ 2 + Q₁ ^ 2 * Q₃ ^ 2 - Q₁ ^ 2 * Q₂ ^ 2)

def elimCoeff1 (Q₁ Q₂ Q₃ : ℝ) : ℝ :=
  -4 * Q₃ ^ 3 * (Q₁ ^ 2 + Q₂ ^ 2)

def elimConst0 (Q₁ Q₂ Q₃ : ℝ) : ℝ :=
  Q₂ ^ 2 * (Q₁ ^ 2 - Q₃ ^ 2) ^ 2 + Q₁ ^ 2 * (Q₂ ^ 2 + Q₃ ^ 2) ^ 2

/-- Non-degeneracy of the elimination polynomial: `P(0) > 0` for all real `Q₁, Q₂ ≠ 0`. -/
theorem elimConst0_pos {Q₁ Q₂ Q₃ : ℝ} (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) :
    0 < elimConst0 Q₁ Q₂ Q₃ := by
  unfold elimConst0
  have h1 : 0 < Q₁ ^ 2 := by
    rcases lt_trichotomy Q₁ 0 with hlt | rfl | hgt
    · nlinarith
    · exact absurd rfl hQ₁
    · nlinarith
  have h2 : 0 < Q₂ ^ 2 := by
    rcases lt_trichotomy Q₂ 0 with hlt | rfl | hgt
    · nlinarith
    · exact absurd rfl hQ₂
    · nlinarith
  have h3 : 0 ≤ Q₃ ^ 2 := sq_nonneg Q₃
  have hsum : 0 < Q₂ ^ 2 + Q₃ ^ 2 := by linarith
  have hsq_pos : 0 < (Q₂ ^ 2 + Q₃ ^ 2) ^ 2 := by nlinarith
  have hprod_pos : 0 < Q₁ ^ 2 * (Q₂ ^ 2 + Q₃ ^ 2) ^ 2 := mul_pos h1 hsq_pos
  have hfirst_nn : 0 ≤ Q₂ ^ 2 * (Q₁ ^ 2 - Q₃ ^ 2) ^ 2 :=
    mul_nonneg (le_of_lt h2) (sq_nonneg _)
  linarith

/-- Subtracting Triangle 3 from Triangles 1 and 2 expresses `A` and `B` linearly in `C`. -/
theorem coupledThreeTriangle_linear_legs {A B C Q₁ Q₂ Q₃ : ℝ}
    (h : CoupledThreeTriangle A B C Q₁ Q₂ Q₃) :
    2 * Q₁ * A = 2 * Q₃ * C - (Q₁ ^ 2 + Q₃ ^ 2) ∧
    2 * Q₂ * B = 2 * Q₃ * C - (Q₂ ^ 2 + Q₃ ^ 2) := by
  rcases h with ⟨h₁, h₂, h₃⟩
  constructor
  · have hdiff : ((A + Q₁) ^ 2 + B ^ 2 - C ^ 2) - (A ^ 2 + B ^ 2 - (C - Q₃) ^ 2) = 0 := by
      rw [sub_eq_zero.mpr h₁, sub_eq_zero.mpr h₃, sub_self]
    have hring : ((A + Q₁) ^ 2 + B ^ 2 - C ^ 2) - (A ^ 2 + B ^ 2 - (C - Q₃) ^ 2) =
        2 * Q₁ * A - (2 * Q₃ * C - (Q₁ ^ 2 + Q₃ ^ 2)) := by ring
    rw [hring] at hdiff
    exact sub_eq_zero.mp hdiff
  · have hdiff : (A ^ 2 + (B + Q₂) ^ 2 - C ^ 2) - (A ^ 2 + B ^ 2 - (C - Q₃) ^ 2) = 0 := by
      rw [sub_eq_zero.mpr h₂, sub_eq_zero.mpr h₃, sub_self]
    have hring : (A ^ 2 + (B + Q₂) ^ 2 - C ^ 2) - (A ^ 2 + B ^ 2 - (C - Q₃) ^ 2) =
        2 * Q₂ * B - (2 * Q₃ * C - (Q₂ ^ 2 + Q₃ ^ 2)) := by ring
    rw [hring] at hdiff
    exact sub_eq_zero.mp hdiff

/-- Substituting the linear leg formulas back into Triangle 3 yields `P(C) = 0`. -/
theorem coupledThreeTriangle_elim_C {A B C Q₁ Q₂ Q₃ : ℝ}
    (h : CoupledThreeTriangle A B C Q₁ Q₂ Q₃) :
    elimCoeff2 Q₁ Q₂ Q₃ * C ^ 2 + elimCoeff1 Q₁ Q₂ Q₃ * C + elimConst0 Q₁ Q₂ Q₃ = 0 := by
  obtain ⟨hA_lin, hB_lin⟩ := coupledThreeTriangle_linear_legs h
  have h₃ := h.2.2
  unfold elimCoeff2 elimCoeff1 elimConst0
  calc
    4 * (Q₂ ^ 2 * Q₃ ^ 2 + Q₁ ^ 2 * Q₃ ^ 2 - Q₁ ^ 2 * Q₂ ^ 2) * C ^ 2 +
        (-4 * Q₃ ^ 3 * (Q₁ ^ 2 + Q₂ ^ 2)) * C +
        (Q₂ ^ 2 * (Q₁ ^ 2 - Q₃ ^ 2) ^ 2 + Q₁ ^ 2 * (Q₂ ^ 2 + Q₃ ^ 2) ^ 2)
      = Q₂ ^ 2 * (2 * Q₃ * C - (Q₁ ^ 2 + Q₃ ^ 2)) ^ 2 +
          Q₁ ^ 2 * (2 * Q₃ * C - (Q₂ ^ 2 + Q₃ ^ 2)) ^ 2 -
          4 * Q₁ ^ 2 * Q₂ ^ 2 * (C - Q₃) ^ 2 := by ring
    _ = Q₂ ^ 2 * (2 * Q₁ * A) ^ 2 +
          Q₁ ^ 2 * (2 * Q₂ * B) ^ 2 -
          4 * Q₁ ^ 2 * Q₂ ^ 2 * (C - Q₃) ^ 2 := by rw [← hA_lin, ← hB_lin]
    _ = 4 * Q₁ ^ 2 * Q₂ ^ 2 * ((A ^ 2 + B ^ 2) - (C - Q₃) ^ 2) := by ring
    _ = 0 := by rw [h₃, sub_self, mul_zero]

/-! ## 3. Main 3-Triangle Algebraicity Equivalence & Rational-Frame 3-Variable Probe -/

/-- **3-Triangle Elimination Theorem:**
    For any coupled 3-triangle system with `Q₁ ≠ 0` and `Q₂ ≠ 0`, `(A, B, C)` are all
    algebraic over `ℚ` if and only if `(Q₁, Q₂, Q₃)` are all algebraic over `ℚ`. -/
theorem coupledThreeTriangle_isAlgebraic_iff {A B C Q₁ Q₂ Q₃ : ℝ}
    (h : CoupledThreeTriangle A B C Q₁ Q₂ Q₃)
    (hQ₁_ne : Q₁ ≠ 0) (hQ₂_ne : Q₂ ≠ 0) :
    (IsAlgebraic ℚ A ∧ IsAlgebraic ℚ B ∧ IsAlgebraic ℚ C) ↔
      (IsAlgebraic ℚ Q₁ ∧ IsAlgebraic ℚ Q₂ ∧ IsAlgebraic ℚ Q₃) := by
  constructor
  · rintro ⟨hA, hB, hC⟩
    have hAQ₁_sq : (A + Q₁) ^ 2 = C ^ 2 - B ^ 2 := eq_sub_of_add_eq h.1
    have hAQ₁ : IsAlgebraic ℚ (A + Q₁) := by
      apply alg_of_sq_alg
      rw [hAQ₁_sq]
      exact alg_sub (alg_pow hC 2) (alg_pow hB 2)
    have hQ₁ : IsAlgebraic ℚ Q₁ := by
      have heq : Q₁ = (A + Q₁) - A := by ring
      rw [heq]
      exact alg_sub hAQ₁ hA
    have hBQ₂_sq : (B + Q₂) ^ 2 = C ^ 2 - A ^ 2 := eq_sub_of_add_eq' h.2.1
    have hBQ₂ : IsAlgebraic ℚ (B + Q₂) := by
      apply alg_of_sq_alg
      rw [hBQ₂_sq]
      exact alg_sub (alg_pow hC 2) (alg_pow hA 2)
    have hQ₂ : IsAlgebraic ℚ Q₂ := by
      have heq : Q₂ = (B + Q₂) - B := by ring
      rw [heq]
      exact alg_sub hBQ₂ hB
    have hCQ₃ : IsAlgebraic ℚ (C - Q₃) := by
      apply alg_of_sq_alg
      rw [← h.2.2]
      exact alg_add (alg_pow hA 2) (alg_pow hB 2)
    have hQ₃ : IsAlgebraic ℚ Q₃ := by
      have heq : Q₃ = C - (C - Q₃) := by ring
      rw [heq]
      exact alg_sub hC hCQ₃
    exact ⟨hQ₁, hQ₂, hQ₃⟩
  · rintro ⟨hQ₁, hQ₂, hQ₃⟩
    have hQ₁_2 := alg_pow hQ₁ 2
    have hQ₂_2 := alg_pow hQ₂ 2
    have hQ₃_2 := alg_pow hQ₃ 2
    have ha₂ : IsAlgebraic ℚ (elimCoeff2 Q₁ Q₂ Q₃) := by
      unfold elimCoeff2
      exact alg_mul alg_four
        (alg_sub (alg_add (alg_mul hQ₂_2 hQ₃_2) (alg_mul hQ₁_2 hQ₃_2)) (alg_mul hQ₁_2 hQ₂_2))
    have ha₁ : IsAlgebraic ℚ (elimCoeff1 Q₁ Q₂ Q₃) := by
      have hrew : elimCoeff1 Q₁ Q₂ Q₃ = -(4 * Q₃ ^ 3 * (Q₁ ^ 2 + Q₂ ^ 2)) := by
        unfold elimCoeff1; ring
      rw [hrew]
      exact alg_neg (alg_mul (alg_mul alg_four (alg_pow hQ₃ 3)) (alg_add hQ₁_2 hQ₂_2))
    have ha₀ : IsAlgebraic ℚ (elimConst0 Q₁ Q₂ Q₃) := by
      unfold elimConst0
      exact alg_add
        (alg_mul hQ₂_2 (alg_pow (alg_sub hQ₁_2 hQ₃_2) 2))
        (alg_mul hQ₁_2 (alg_pow (alg_add hQ₂_2 hQ₃_2) 2))
    have ha₀_ne : elimConst0 Q₁ Q₂ Q₃ ≠ 0 := ne_of_gt (elimConst0_pos hQ₁_ne hQ₂_ne)
    have hC : IsAlgebraic ℚ C :=
      alg_of_quad_const_ne_zero ha₂ ha₁ ha₀ ha₀_ne (coupledThreeTriangle_elim_C h)
    obtain ⟨hA_lin, hB_lin⟩ := coupledThreeTriangle_linear_legs h
    have h2Q₁_ne : (2 : ℝ) * Q₁ ≠ 0 := mul_ne_zero two_ne_zero hQ₁_ne
    have h2Q₂_ne : (2 : ℝ) * Q₂ ≠ 0 := mul_ne_zero two_ne_zero hQ₂_ne
    have hA_eq : A = (2 * Q₃ * C - (Q₁ ^ 2 + Q₃ ^ 2)) / (2 * Q₁) :=
      (eq_div_iff h2Q₁_ne).mpr (by linarith [hA_lin])
    have hB_eq : B = (2 * Q₃ * C - (Q₂ ^ 2 + Q₃ ^ 2)) / (2 * Q₂) :=
      (eq_div_iff h2Q₂_ne).mpr (by linarith [hB_lin])
    have hA : IsAlgebraic ℚ A := by
      rw [hA_eq]
      exact alg_div
        (alg_sub (alg_mul (alg_mul alg_two hQ₃) hC) (alg_add hQ₁_2 hQ₃_2))
        (alg_mul alg_two hQ₁)
    have hB : IsAlgebraic ℚ B := by
      rw [hB_eq]
      exact alg_div
        (alg_sub (alg_mul (alg_mul alg_two hQ₃) hC) (alg_add hQ₂_2 hQ₃_2))
        (alg_mul alg_two hQ₂)
    exact ⟨hA, hB, hC⟩

/-- Cone specialization for the explicit positive square-root forward map `(forwardQ₁, forwardQ₂, forwardQ₃)`. -/
theorem forwardThreeQ_isAlgebraic_iff {A B C : ℝ} (hcone : InPythagoreanCone A B C) :
    (IsAlgebraic ℚ A ∧ IsAlgebraic ℚ B ∧ IsAlgebraic ℚ C) ↔
      (IsAlgebraic ℚ (forwardQ₁ A B C) ∧
       IsAlgebraic ℚ (forwardQ₂ A B C) ∧
       IsAlgebraic ℚ (forwardQ₃ A B C)) := by
  obtain ⟨hq1, hq2, _, hcoup⟩ := forwardThreeQ_pos_and_coupled hcone
  exact coupledThreeTriangle_isAlgebraic_iff hcoup (ne_of_gt hq1) (ne_of_gt hq2)

private theorem shift_rat_isAlgebraic_iff (q : ℚ) (X : ℝ) :
    IsAlgebraic ℚ ((q : ℝ) + X) ↔ IsAlgebraic ℚ X := by
  constructor
  · intro hsum
    have heq : X = ((q : ℝ) + X) - (q : ℝ) := by ring
    rw [heq]
    exact alg_sub hsum (alg_rat q)
  · intro hX
    exact alg_add (alg_rat q) hX

/-- **Rational-Frame 3-Variable Probe Invariance:**
    Shifting any rational base triple `(u₀, t₀, v₀) ∈ ℚ³` (e.g., `(30, 40, 130)`) by `(X₁, X₂, X₃)`
    inside the cone preserves exact joint algebraicity over `ℚ`. -/
theorem rationalFrame_threeProbe_isAlgebraic_iff (u₀ t₀ v₀ : ℚ) (X₁ X₂ X₃ : ℝ)
    (hcone : InPythagoreanCone ((u₀ : ℝ) + X₁) ((t₀ : ℝ) + X₂) ((v₀ : ℝ) + X₃)) :
    (IsAlgebraic ℚ X₁ ∧ IsAlgebraic ℚ X₂ ∧ IsAlgebraic ℚ X₃) ↔
      (IsAlgebraic ℚ (forwardQ₁ ((u₀ : ℝ) + X₁) ((t₀ : ℝ) + X₂) ((v₀ : ℝ) + X₃)) ∧
       IsAlgebraic ℚ (forwardQ₂ ((u₀ : ℝ) + X₁) ((t₀ : ℝ) + X₂) ((v₀ : ℝ) + X₃)) ∧
       IsAlgebraic ℚ (forwardQ₃ ((u₀ : ℝ) + X₁) ((t₀ : ℝ) + X₂) ((v₀ : ℝ) + X₃))) := by
  rw [← shift_rat_isAlgebraic_iff u₀ X₁,
      ← shift_rat_isAlgebraic_iff t₀ X₂,
      ← shift_rat_isAlgebraic_iff v₀ X₃]
  exact forwardThreeQ_isAlgebraic_iff hcone

/-- Contrapositive transcendence detector: at least one input `Xᵢ` is transcendental over `ℚ`
    if and only if at least one fitted probe `Qᵢ` is transcendental over `ℚ`. -/
theorem rationalFrame_threeProbe_transcendental_iff (u₀ t₀ v₀ : ℚ) (X₁ X₂ X₃ : ℝ)
    (hcone : InPythagoreanCone ((u₀ : ℝ) + X₁) ((t₀ : ℝ) + X₂) ((v₀ : ℝ) + X₃)) :
    (Transcendental ℚ X₁ ∨ Transcendental ℚ X₂ ∨ Transcendental ℚ X₃) ↔
      (Transcendental ℚ (forwardQ₁ ((u₀ : ℝ) + X₁) ((t₀ : ℝ) + X₂) ((v₀ : ℝ) + X₃)) ∨
       Transcendental ℚ (forwardQ₂ ((u₀ : ℝ) + X₁) ((t₀ : ℝ) + X₂) ((v₀ : ℝ) + X₃)) ∨
       Transcendental ℚ (forwardQ₃ ((u₀ : ℝ) + X₁) ((t₀ : ℝ) + X₂) ((v₀ : ℝ) + X₃))) := by
  have hiff := rationalFrame_threeProbe_isAlgebraic_iff u₀ t₀ v₀ X₁ X₂ X₃ hcone
  unfold Transcendental
  tauto

/-! ## 4. Board-36 Single-Probe & Unconditional 3-Probe Transcendence Theorems -/

noncomputable def board36U (u g : ℝ) : ℝ :=
  1 / (u + g)

noncomputable def board36T (y u g : ℝ) : ℝ :=
  1 / (y + (y + u) * ((u - g) / u))

noncomputable def board36V0 (y u g : ℝ) : ℝ :=
  1 / (g + (y + u) / g)

/-- **Board-36 Single-Probe Nesterenko Reduction:**
    Whenever `V₀` is transcendental over an intermediate field `L ⊇ ℚ(U, T)` (which holds on
    Board 36 if the proposed algebraic-independence input is formally established), any offset `Q`
    closing either `U² + (V₀ - Q)² = T²` or `U² + (V₀ + Q)² = T²` is transcendental over `ℚ`.
    This file does not establish that premise for a concrete Board-36 anchor triple. -/
theorem board36_singleProbe_transcendental (L : IntermediateField ℚ ℝ)
    {U T V₀ Q : ℝ} (hU : U ∈ L) (hT : T ∈ L) (hV_tr : Transcendental (↥L) V₀)
    (h_pyth : U ^ 2 + (V₀ - Q) ^ 2 = T ^ 2 ∨ U ^ 2 + (V₀ + Q) ^ 2 = T ^ 2) :
    Transcendental ℚ Q := by
  intro hQ_alg
  have hQ_L : IsAlgebraic (↥L) Q := alg_lift_intermediate L hQ_alg
  have hU_L : IsAlgebraic (↥L) U :=
    mem_algebraicClosure_iff.mp ((algebraicClosure (↥L) ℝ).algebraMap_mem ⟨U, hU⟩)
  have hT_L : IsAlgebraic (↥L) T :=
    mem_algebraicClosure_iff.mp ((algebraicClosure (↥L) ℝ).algebraMap_mem ⟨T, hT⟩)
  have hdiff_L : IsAlgebraic (↥L) (T ^ 2 - U ^ 2) :=
    alg_sub (alg_pow hT_L 2) (alg_pow hU_L 2)
  rcases h_pyth with hminus | hplus
  · have hsq : (V₀ - Q) ^ 2 = T ^ 2 - U ^ 2 := eq_sub_of_add_eq' hminus
    have hVQ : IsAlgebraic (↥L) (V₀ - Q) := alg_of_sq_alg (hsq.symm ▸ hdiff_L)
    have hV_eq : V₀ = (V₀ - Q) + Q := by ring
    exact hV_tr (hV_eq ▸ alg_add hVQ hQ_L)
  · have hsq : (V₀ + Q) ^ 2 = T ^ 2 - U ^ 2 := eq_sub_of_add_eq' hplus
    have hVQ : IsAlgebraic (↥L) (V₀ + Q) := alg_of_sq_alg (hsq.symm ▸ hdiff_L)
    have hV_eq : V₀ = (V₀ + Q) - Q := by ring
    exact hV_tr (hV_eq ▸ alg_sub hVQ hQ_L)

/-- **Unconditional symbolic 3-Probe Transcendence Theorem:**
    Using only `Real.transcendental_pi`, for `y = π` and any nonzero `u, g` placing the
    Board-36 triple `(U₀, T₀, V₀)` in `InPythagoreanCone`, at least one of the three fitted
    windmill probes `(Q₁*, Q₂*, Q₃*)` is transcendental over `ℚ`. The result is a disjunction; it
    does not identify which probe is transcendental and does not establish a Hodge-cycle statement. -/
theorem board36_threeQ_exists_transcendental_of_pi {u g : ℝ}
    (hu : u ≠ 0) (hg : g ≠ 0)
    (hcone : InPythagoreanCone (board36U u g) (board36T Real.pi u g) (board36V0 Real.pi u g)) :
    let U₀ := board36U u g
    let T₀ := board36T Real.pi u g
    let V₀ := board36V0 Real.pi u g
    Transcendental ℚ (forwardQ₁ U₀ T₀ V₀) ∨
    Transcendental ℚ (forwardQ₂ U₀ T₀ V₀) ∨
    Transcendental ℚ (forwardQ₃ U₀ T₀ V₀) := by
  dsimp only
  set U₀ := board36U u g
  set T₀ := board36T Real.pi u g
  set V₀ := board36V0 Real.pi u g
  by_contra hnot
  unfold Transcendental at hnot
  push_neg at hnot
  rcases (forwardThreeQ_isAlgebraic_iff hcone).mpr hnot with ⟨hU_alg, hT_alg, hV_alg⟩
  let A : ℝ := 1 / U₀
  let B : ℝ := 1 / T₀
  let C : ℝ := 1 / V₀
  have hA_alg : IsAlgebraic ℚ A := alg_div alg_one hU_alg
  have hB_alg : IsAlgebraic ℚ B := alg_div alg_one hT_alg
  have hC_alg : IsAlgebraic ℚ C := alg_div alg_one hV_alg
  have hA_val : A = u + g := by
    dsimp only [A, U₀, board36U]; rw [one_div_one_div]
  have hu_eq : u = A - g := by linarith [hA_val]
  have hyu : Real.pi + u = g * (C - g) := by
    have hCg : C * g = g * g + (Real.pi + u) := by
      dsimp only [C, V₀, board36V0]
      rw [one_div_one_div, add_mul, div_mul_cancel₀ _ hg]
    linarith
  have hBu : B * u = Real.pi * u + (Real.pi + u) * (u - g) := by
    have hB_val : B = Real.pi + (Real.pi + u) * ((u - g) / u) := by
      dsimp only [B, T₀, board36T]; rw [one_div_one_div]
    have hdiv : ((u - g) / u) * u = u - g := div_mul_cancel₀ (u - g) hu
    calc
      B * u = (Real.pi + (Real.pi + u) * ((u - g) / u)) * u := by rw [hB_val]
      _ = Real.pi * u + (Real.pi + u) * (((u - g) / u) * u) := by ring
      _ = Real.pi * u + (Real.pi + u) * (u - g) := by rw [hdiv]
  have hcubic : 3 * g ^ 3 + (-(2 * A + 3 * C + 1)) * g ^ 2 +
      (2 * A * C + 2 * A + B) * g + (-A * (A + B)) = 0 := by
    calc
      3 * g ^ 3 + (-(2 * A + 3 * C + 1)) * g ^ 2 +
          (2 * A * C + 2 * A + B) * g + (-A * (A + B))
        = ((g * (C - g)) - (A - g)) * (A - g) +
            (g * (C - g)) * ((A - g) - g) - B * (A - g) := by ring
      _ = ((Real.pi + u) - u) * u + (Real.pi + u) * (u - g) - B * u := by
            rw [← hyu, ← hu_eq]
      _ = Real.pi * u + (Real.pi + u) * (u - g) - B * u := by ring
      _ = 0 := by linarith [hBu]
  have hg_alg : IsAlgebraic ℚ g :=
    alg_of_cubic_lead_ne_zero
      alg_three
      (alg_neg (alg_add (alg_add (alg_mul alg_two hA_alg) (alg_mul alg_three hC_alg)) alg_one))
      (alg_add (alg_add (alg_mul (alg_mul alg_two hA_alg) hC_alg) (alg_mul alg_two hA_alg)) hB_alg)
      (alg_neg (alg_mul hA_alg (alg_add hA_alg hB_alg)))
      (by norm_num)
      hcubic
  have hu_alg : IsAlgebraic ℚ u := hu_eq ▸ alg_sub hA_alg hg_alg
  have hpi_eq : Real.pi = g * (C - g) - u := by linarith [hyu]
  have hpi_alg : IsAlgebraic ℚ Real.pi :=
    hpi_eq ▸ alg_sub (alg_mul hg_alg (alg_sub hC_alg hg_alg)) hu_alg
  exact Real.transcendental_pi (isAlgebraic_int_of_rat hpi_alg)

end ThreeQPythagoreanProbe