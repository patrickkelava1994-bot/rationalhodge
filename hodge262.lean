import Mathlib

namespace HeisenbergNonKummerK3AbelWronskianAndMonodromy

/-- **Theorem 1 (Exact Abel Wronskian Partial-Fraction Decomposition for the Rank-4 Heisenberg Non-Kummer K3):**
    `W'(u)/W(u) = -p₃(u)/p₄(u)` splits identically into the MUM pole `-5/u`, the apparent pole
    `+24/(24u + 1)`, and three conifold poles of residue `-5/2` at `u = 1/4, -1/12, 1/36`. -/
theorem heisenberg_k3_abel_wronskian_partial_fractions
    {K : Type*} [Field K] (u : K)
    (hu : u ≠ 0) (h4 : 4 * u - 1 ≠ 0) (h12 : 12 * u + 1 ≠ 0)
    (h24 : 24 * u + 1 ≠ 0) (h36 : 36 * u - 1 ≠ 0) :
    -(-u ^ 3 * (476928 * u ^ 4 - 50976 * u ^ 3 - 7728 * u ^ 2 - 114 * u + 5)) /
        (-u ^ 4 * (4 * u - 1) * (12 * u + 1) * (24 * u + 1) * (36 * u - 1)) =
      -5 / u + 24 / (24 * u + 1) - 10 / (4 * u - 1) - 30 / (12 * u + 1) - 90 / (36 * u - 1) := by
  let D : K := u * (4 * u - 1) * (12 * u + 1) * (24 * u + 1) * (36 * u - 1)
  have hD : D ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu h4) h12) h24) h36
  have hP4 : -u ^ 4 * (4 * u - 1) * (12 * u + 1) * (24 * u + 1) * (36 * u - 1) ≠ 0 := by
    have hEq : -u ^ 4 * (4 * u - 1) * (12 * u + 1) * (24 * u + 1) * (36 * u - 1) = -u ^ 3 * D := by
      dsimp only [D]; ring
    rw [hEq]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hu)) hD
  apply mul_right_cancel₀ hD
  have hL : -(-u ^ 3 * (476928 * u ^ 4 - 50976 * u ^ 3 - 7728 * u ^ 2 - 114 * u + 5)) /
      (-u ^ 4 * (4 * u - 1) * (12 * u + 1) * (24 * u + 1) * (36 * u - 1)) * D =
      -(476928 * u ^ 4 - 50976 * u ^ 3 - 7728 * u ^ 2 - 114 * u + 5) := by
    apply mul_right_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 3 hu))
    have hassoc :
        -(-u ^ 3 * (476928 * u ^ 4 - 50976 * u ^ 3 - 7728 * u ^ 2 - 114 * u + 5)) /
          (-u ^ 4 * (4 * u - 1) * (12 * u + 1) * (24 * u + 1) * (36 * u - 1)) * D * (-u ^ 3) =
        -(-u ^ 3 * (476928 * u ^ 4 - 50976 * u ^ 3 - 7728 * u ^ 2 - 114 * u + 5)) /
          (-u ^ 4 * (4 * u - 1) * (12 * u + 1) * (24 * u + 1) * (36 * u - 1)) *
          (-u ^ 4 * (4 * u - 1) * (12 * u + 1) * (24 * u + 1) * (36 * u - 1)) := by
      dsimp only [D]; ring
    rw [hassoc, div_mul_cancel₀ _ hP4]; ring
  have h1 : (-5 / u) * D = -5 * ((4 * u - 1) * (12 * u + 1) * (24 * u + 1) * (36 * u - 1)) := by
    have : (-5 / u) * D = (-5 / u * u) * ((4 * u - 1) * (12 * u + 1) * (24 * u + 1) * (36 * u - 1)) := by
      dsimp only [D]; ring
    rw [this, div_mul_cancel₀ _ hu]
  have h2 : (24 / (24 * u + 1)) * D = 24 * (u * (4 * u - 1) * (12 * u + 1) * (36 * u - 1)) := by
    have : (24 / (24 * u + 1)) * D = (24 / (24 * u + 1) * (24 * u + 1)) * (u * (4 * u - 1) * (12 * u + 1) * (36 * u - 1)) := by
      dsimp only [D]; ring
    rw [this, div_mul_cancel₀ _ h24]
  have h3 : (10 / (4 * u - 1)) * D = 10 * (u * (12 * u + 1) * (24 * u + 1) * (36 * u - 1)) := by
    have : (10 / (4 * u - 1)) * D = (10 / (4 * u - 1) * (4 * u - 1)) * (u * (12 * u + 1) * (24 * u + 1) * (36 * u - 1)) := by
      dsimp only [D]; ring
    rw [this, div_mul_cancel₀ _ h4]
  have h4' : (30 / (12 * u + 1)) * D = 30 * (u * (4 * u - 1) * (24 * u + 1) * (36 * u - 1)) := by
    have : (30 / (12 * u + 1)) * D = (30 / (12 * u + 1) * (12 * u + 1)) * (u * (4 * u - 1) * (24 * u + 1) * (36 * u - 1)) := by
      dsimp only [D]; ring
    rw [this, div_mul_cancel₀ _ h12]
  have h5' : (90 / (36 * u - 1)) * D = 90 * (u * (4 * u - 1) * (12 * u + 1) * (24 * u + 1)) := by
    have : (90 / (36 * u - 1)) * D = (90 / (36 * u - 1) * (36 * u - 1)) * (u * (4 * u - 1) * (12 * u + 1) * (24 * u + 1)) := by
      dsimp only [D]; ring
    rw [this, div_mul_cancel₀ _ h36]
  rw [hL]
  linear_combination -(h1 + h2 - h3 - h4' - h5')

/-- **Theorem 2 (Physical 3-Conifold Cubic Discriminant `Δ_phys(u)` Log-Derivative Bridge):**
    Stripping the MUM `-5/u` and apparent `+24/(24u+1)` poles from `W'/W` and scaling by `-2/5`
    recovers `Δ_phys'(u) / Δ_phys(u)` for `Δ_phys(u) = (4u - 1)(12u + 1)(36u - 1) = 1728 u³ - 336 u² - 28 u + 1`. -/
theorem heisenberg_k3_physical_cubic_discriminant_log_deriv
    {K : Type*} [Field K] (h5 : (5 : K) ≠ 0) (u : K)
    (hu : u ≠ 0) (h4 : 4 * u - 1 ≠ 0) (h12 : 12 * u + 1 ≠ 0)
    (h24 : 24 * u + 1 ≠ 0) (h36 : 36 * u - 1 ≠ 0) :
    let Dphys := (4 * u - 1) * (12 * u + 1) * (36 * u - 1)
    let Dphys' := 5184 * u ^ 2 - 672 * u - 28
    let wlog := -5 / u + 24 / (24 * u + 1) - 10 / (4 * u - 1) - 30 / (12 * u + 1) - 90 / (36 * u - 1)
    (Dphys = 1728 * u ^ 3 - 336 * u ^ 2 - 28 * u + 1) ∧
    (Dphys' / Dphys = (-2 / 5 : K) * (5 / u + wlog - 24 / (24 * u + 1))) := by
  intro Dphys Dphys' wlog
  have _ := hu; have _ := h24
  constructor
  · dsimp only [Dphys]; ring
  · have hDphys : Dphys ≠ 0 := mul_ne_zero (mul_ne_zero h4 h12) h36
    have hw_strip : 5 / u + wlog - 24 / (24 * u + 1) =
        -10 / (4 * u - 1) - 30 / (12 * u + 1) - 90 / (36 * u - 1) := by
      dsimp only [wlog]; ring
    rw [hw_strip]
    apply mul_right_cancel₀ hDphys
    rw [div_mul_cancel₀ _ hDphys]
    apply mul_right_cancel₀ h5
    have h1 : (-10 / (4 * u - 1)) * Dphys = -10 * ((12 * u + 1) * (36 * u - 1)) := by
      have : (-10 / (4 * u - 1)) * Dphys = (-10 / (4 * u - 1) * (4 * u - 1)) * ((12 * u + 1) * (36 * u - 1)) := by
        dsimp only [Dphys]; ring
      rw [this, div_mul_cancel₀ _ h4]
    have h2 : (30 / (12 * u + 1)) * Dphys = 30 * ((4 * u - 1) * (36 * u - 1)) := by
      have : (30 / (12 * u + 1)) * Dphys = (30 / (12 * u + 1) * (12 * u + 1)) * ((4 * u - 1) * (36 * u - 1)) := by
        dsimp only [Dphys]; ring
      rw [this, div_mul_cancel₀ _ h12]
    have h3 : (90 / (36 * u - 1)) * Dphys = 90 * ((4 * u - 1) * (12 * u + 1)) := by
      have : (90 / (36 * u - 1)) * Dphys = (90 / (36 * u - 1) * (36 * u - 1)) * ((4 * u - 1) * (12 * u + 1)) := by
        dsimp only [Dphys]; ring
      rw [this, div_mul_cancel₀ _ h36]
    have h25 : ((-2 : K) / 5) * 5 = -2 := div_mul_cancel₀ (-2 : K) h5
    have hR : ((-2 / 5 : K) * (-10 / (4 * u - 1) - 30 / (12 * u + 1) - 90 / (36 * u - 1))) * Dphys * 5 =
        ((-2 : K) / 5 * 5) * ((-10 / (4 * u - 1)) * Dphys - (30 / (12 * u + 1)) * Dphys - (90 / (36 * u - 1)) * Dphys) := by
      ring
    rw [hR, h25, h1, h2, h3]
    dsimp only [Dphys']; ring

/-- **Theorem 3 (4×4 Picard–Lefschetz Conifold Reflection `R² = I` & Rank-4 K3 MUM Jordan `3+1` Nilpotency):** -/
theorem picard_lefschetz_rank4_reflection_and_mum_jordan31 {K : Type*} [CommRing K] :
    let R : Matrix (Fin 4) (Fin 4) K :=
      !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
    let N : Matrix (Fin 4) (Fin 4) K :=
      !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    (R * R = 1) ∧
    ((R - 1) * (R - 1) = (-2 : K) • (R - 1)) ∧
    ((N * N) 0 2 = 1) ∧
    (N * N * N = 0) := by
  intro R N
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> (simp [R, Matrix.mul_apply, Fin.sum_univ_four]; try ring)
  · simp [N, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Theorem 4 (Irreducible Non-Product Obstruction for MUM Exponents `{0, 0, 0, 1}`):**
    Any tensor product `L₂⁽¹⁾ ⊗ L₂⁽²⁾` of two 2nd-order elliptic ODEs has local indicial roots
    `(a+c, a+d, b+c, b+d)` satisfying `(a+c) + (b+d) = (a+d) + (b+c)`. No rational tuple
    `(a, b, c, d)` can realize the `{0, 0, 0, 1}` MUM spectrum of the Rank-4 Heisenberg Non-Kummer K3! -/
theorem mum_0001_irreducible_non_product_obstruction (a b c d : ℚ)
    (hx1 : a + c = 0 ∨ a + c = 1)
    (hx4 : b + d = 0 ∨ b + d = 1)
    (hsum : (a + c) + (a + d) + (b + c) + (b + d) = 1) : False := by
  have h2 : 2 * ((a + c) + (b + d)) = 1 := by linarith
  rcases hx1 with h1 | h1 <;> rcases hx4 with h4 | h4 <;> linarith

end HeisenbergNonKummerK3AbelWronskianAndMonodromy

#print axioms HeisenbergNonKummerK3AbelWronskianAndMonodromy.heisenberg_k3_abel_wronskian_partial_fractions
#print axioms HeisenbergNonKummerK3AbelWronskianAndMonodromy.heisenberg_k3_physical_cubic_discriminant_log_deriv
#print axioms HeisenbergNonKummerK3AbelWronskianAndMonodromy.picard_lefschetz_rank4_reflection_and_mum_jordan31
#print axioms HeisenbergNonKummerK3AbelWronskianAndMonodromy.mum_0001_irreducible_non_product_obstruction
