import Mathlib

namespace GloveAutoBatch_72306_c766d4e7

def checkHodgeQuad (m a b c d : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then
      (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m == 2 * m
    else true

lemma checkHodgeQuad_sound {m a b c d : ℕ} (h : checkHodgeQuad m a b c d = true) :
    ∀ t, t < m → Nat.Coprime t m →
      (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m = 2 * m := by
  intro t ht hcop
  unfold checkHodgeQuad at h
  rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht)
  have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'
  exact ht'

theorem cert_sporadic_m24_1_12_16_19 :
    ∀ t, t < 24 → Nat.Coprime t 24 →
      (t * 1) % 24 + (t * 12) % 24 + (t * 16) % 24 + (t * 19) % 24 = 48 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m24_1_12_17_18 :
    ∀ t, t < 24 → Nat.Coprime t 24 →
      (t * 1) % 24 + (t * 12) % 24 + (t * 17) % 24 + (t * 18) % 24 = 48 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m24_1_13_14_20 :
    ∀ t, t < 24 → Nat.Coprime t 24 →
      (t * 1) % 24 + (t * 13) % 24 + (t * 14) % 24 + (t * 20) % 24 = 48 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m24_1_13_16_18 :
    ∀ t, t < 24 → Nat.Coprime t 24 →
      (t * 1) % 24 + (t * 13) % 24 + (t * 16) % 24 + (t * 18) % 24 = 48 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m26_1_7_20_24 :
    ∀ t, t < 26 → Nat.Coprime t 26 →
      (t * 1) % 26 + (t * 7) % 26 + (t * 20) % 26 + (t * 24) % 26 = 52 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m28_1_9_21_25 :
    ∀ t, t < 28 → Nat.Coprime t 28 →
      (t * 1) % 28 + (t * 9) % 28 + (t * 21) % 28 + (t * 25) % 28 = 56 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m28_1_15_16_24 :
    ∀ t, t < 28 → Nat.Coprime t 28 →
      (t * 1) % 28 + (t * 15) % 28 + (t * 16) % 28 + (t * 24) % 28 = 56 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m28_1_15_18_22 :
    ∀ t, t < 28 → Nat.Coprime t 28 →
      (t * 1) % 28 + (t * 15) % 28 + (t * 18) % 28 + (t * 22) % 28 = 56 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m28_2_8_22_24 :
    ∀ t, t < 28 → Nat.Coprime t 28 →
      (t * 2) % 28 + (t * 8) % 28 + (t * 22) % 28 + (t * 24) % 28 = 56 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m28_2_14_18_22 :
    ∀ t, t < 28 → Nat.Coprime t 28 →
      (t * 2) % 28 + (t * 14) % 28 + (t * 18) % 28 + (t * 22) % 28 = 56 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m30_1_4_27_28 :
    ∀ t, t < 30 → Nat.Coprime t 30 →
      (t * 1) % 30 + (t * 4) % 30 + (t * 27) % 30 + (t * 28) % 30 = 60 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m30_1_7_25_27 :
    ∀ t, t < 30 → Nat.Coprime t 30 →
      (t * 1) % 30 + (t * 7) % 30 + (t * 25) % 30 + (t * 27) % 30 = 60 :=
  checkHodgeQuad_sound (by decide)

theorem cert_vortex_poly_0_5753ca :
    ((0 : ℚ) < (1 / 1024)) ∧ (((123185211086247 / 13421772800000000) : ℚ) < 1 / 2) ∧ (((3 / 20000) : ℚ) ≤ (1 - ((123185211086247 / 13421772800000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_37be2a :
    ((0 : ℚ) < (1 / 1024)) ∧ (((2920850546867 / 858993459200000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((2920850546867 / 858993459200000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_2_de0f41 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((28264229419533 / 6710886400000000) : ℚ) < 1 / 2) ∧ (((3 / 50000) : ℚ) ≤ (1 - ((28264229419533 / 6710886400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_3_d6740b :
    ((0 : ℚ) < (1 / 1024)) ∧ (((308925198068899 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((3 / 100000) : ℚ) ≤ (1 - ((308925198068899 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_72306_c766d4e7
#print axioms GloveAutoBatch_72306_c766d4e7.cert_sporadic_m24_1_12_16_19
#print axioms GloveAutoBatch_72306_c766d4e7.cert_sporadic_m24_1_12_17_18
#print axioms GloveAutoBatch_72306_c766d4e7.cert_sporadic_m24_1_13_14_20
#print axioms GloveAutoBatch_72306_c766d4e7.cert_sporadic_m24_1_13_16_18
