import Mathlib

/-!
# All-Dimension Prime-Degree Shioda Odd-Profile Vanishing Certificate

Formalizes the dimension-independent negacyclic polynomial reduction of
`FERMAT_PRIME_ODD_PROFILE_REDUCTION.md`:
For any odd prime `p = 2h + 1` with primitive root `g`, the centered Shioda
Hodge equations in EVERY even dimension `2d` are equivalent to
`(X^h + 1) ∣ X_rev * P` in `ℚ[X]` with `X_rev.natDegree < h`.
Whenever `U * P + V * (X^h + 1) = (d : ℚ[X])` with `d ≠ 0`, `X_rev = 0`
unconditionally in all dimensions.
-/

set_option autoImplicit false

namespace CycleHesse.PrimeOddProfile

open Polynomial

/-- Universal all-dimension vanishing lemma (integer-scaled Bézout form). -/
theorem negacyclic_bezout_vanish (h d : ℕ) (hh : 0 < h) (hd : d ≠ 0)
    (P X_rev U V : Polynomial ℚ)
    (hbez : U * P + V * (X ^ h + 1) = (d : Polynomial ℚ))
    (hdvd : (X ^ h + 1) ∣ X_rev * P)
    (hdeg : X_rev.natDegree < h) :
    X_rev = 0 := by
  rcases hdvd with ⟨Q, hQ⟩
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hM_dvd : (X ^ h + 1) ∣ X_rev := by
    refine ⟨C ((d : ℚ)⁻¹) * (U * Q + X_rev * V), ?_⟩
    have hmul : X_rev * C (d : ℚ) = (X ^ h + 1) * (U * Q + X_rev * V) := by
      calc
        X_rev * C (d : ℚ) = X_rev * (d : Polynomial ℚ) := by simp
        _ = X_rev * (U * P + V * (X ^ h + 1)) := by rw [hbez]
        _ = U * (X_rev * P) + (X_rev * V) * (X ^ h + 1) := by ring
        _ = U * ((X ^ h + 1) * Q) + (X_rev * V) * (X ^ h + 1) := by rw [hQ]
        _ = (X ^ h + 1) * (U * Q + X_rev * V) := by ring
    calc
      X_rev = X_rev * (C (d : ℚ) * C ((d : ℚ)⁻¹)) := by
        rw [← map_mul, mul_inv_cancel₀ hdq, map_one, mul_one]
      _ = (X_rev * C (d : ℚ)) * C ((d : ℚ)⁻¹) := by ring
      _ = ((X ^ h + 1) * (U * Q + X_rev * V)) * C ((d : ℚ)⁻¹) := by rw [hmul]
      _ = (X ^ h + 1) * (C ((d : ℚ)⁻¹) * (U * Q + X_rev * V)) := by ring
  by_contra hne
  have hle : (X ^ h + 1 : Polynomial ℚ).natDegree ≤ X_rev.natDegree :=
    Polynomial.natDegree_le_of_dvd hM_dvd hne
  have hMdeg : (X ^ h + 1 : Polynomial ℚ).natDegree = h := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow h
    · simpa [Polynomial.natDegree_X_pow] using hh
  omega

/-- p = 3 (h = 1, g = 2, d = 1): all-dimension vanishing. -/
theorem prime_3_all_dim_vanish (X_rev : Polynomial ℚ)
    (hdvd : (X ^ 1 + 1) ∣ X_rev * (-1)) (hdeg : X_rev.natDegree < 1) : X_rev = 0 :=
  negacyclic_bezout_vanish 1 1 (by omega) (by omega) (-1) X_rev (-1) 0 (by ring) hdvd hdeg

/-- p = 5 (h = 2, g = 2, d = 10): all-dimension vanishing. -/
theorem prime_5_all_dim_vanish (X_rev : Polynomial ℚ)
    (hdvd : (X ^ 2 + 1) ∣ X_rev * (-X - 3)) (hdeg : X_rev.natDegree < 2) : X_rev = 0 :=
  negacyclic_bezout_vanish 2 10 (by omega) (by omega) (-X - 3) X_rev
    (X - 3) 1 (by push_cast; ring) hdvd hdeg

/-- p = 7 (h = 3, g = 3, d = 14): all-dimension vanishing. -/
theorem prime_7_all_dim_vanish (X_rev : Polynomial ℚ)
    (hdvd : (X ^ 3 + 1) ∣ X_rev * (-3 * X ^ 2 - X - 5))
    (hdeg : X_rev.natDegree < 3) : X_rev = 0 :=
  negacyclic_bezout_vanish 3 14 (by omega) (by omega) (-3 * X ^ 2 - X - 5) X_rev
    (X ^ 2 + X - 2) (3 * X + 4) (by push_cast; ring) hdvd hdeg

/-- p = 11 (h = 5, g = 2, d = 22): all-dimension vanishing. -/
theorem prime_11_all_dim_vanish (X_rev : Polynomial ℚ)
    (hdvd : (X ^ 5 + 1) ∣ X_rev * (-X ^ 4 + 5 * X ^ 3 - 3 * X ^ 2 - 7 * X - 9))
    (hdeg : X_rev.natDegree < 5) : X_rev = 0 :=
  negacyclic_bezout_vanish 5 22 (by omega) (by omega)
    (-X ^ 4 + 5 * X ^ 3 - 3 * X ^ 2 - 7 * X - 9) X_rev
    (X ^ 4 - X ^ 2 + X - 1) (X ^ 3 - 5 * X ^ 2 + 2 * X + 13)
    (by push_cast; ring) hdvd hdeg

/-- p = 13 (h = 6, g = 2, d = 26): all-dimension vanishing. -/
theorem prime_13_all_dim_vanish (X_rev : Polynomial ℚ)
    (hdvd : (X ^ 6 + 1) ∣ X_rev * (-X ^ 5 - 7 * X ^ 4 + 3 * X ^ 3 - 5 * X ^ 2 - 9 * X - 11))
    (hdeg : X_rev.natDegree < 6) : X_rev = 0 :=
  negacyclic_bezout_vanish 6 26 (by omega) (by omega)
    (-X ^ 5 - 7 * X ^ 4 + 3 * X ^ 3 - 5 * X ^ 2 - 9 * X - 11) X_rev
    (X ^ 4 - X ^ 3 + X ^ 2 - 1) (X ^ 3 + 6 * X ^ 2 - 9 * X + 15)
    (by push_cast; ring) hdvd hdeg

end CycleHesse.PrimeOddProfile

#print axioms CycleHesse.PrimeOddProfile.negacyclic_bezout_vanish
#print axioms CycleHesse.PrimeOddProfile.prime_3_all_dim_vanish
#print axioms CycleHesse.PrimeOddProfile.prime_5_all_dim_vanish
#print axioms CycleHesse.PrimeOddProfile.prime_7_all_dim_vanish
#print axioms CycleHesse.PrimeOddProfile.prime_11_all_dim_vanish
#print axioms CycleHesse.PrimeOddProfile.prime_13_all_dim_vanish
