import Mathlib

namespace GloveAutoBatch_72317_d8888e34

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

theorem cert_sporadic_m36_2_10_28_32 :
    ∀ t, t < 36 → Nat.Coprime t 36 →
      (t * 2) % 36 + (t * 10) % 36 + (t * 28) % 36 + (t * 32) % 36 = 72 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m36_2_12_28_30 :
    ∀ t, t < 36 → Nat.Coprime t 36 →
      (t * 2) % 36 + (t * 12) % 36 + (t * 28) % 36 + (t * 30) % 36 = 72 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m36_2_14_24_32 :
    ∀ t, t < 36 → Nat.Coprime t 36 →
      (t * 2) % 36 + (t * 14) % 36 + (t * 24) % 36 + (t * 32) % 36 = 72 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m36_2_18_24_28 :
    ∀ t, t < 36 → Nat.Coprime t 36 →
      (t * 2) % 36 + (t * 18) % 36 + (t * 24) % 36 + (t * 28) % 36 = 72 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m36_3_12_27_30 :
    ∀ t, t < 36 → Nat.Coprime t 36 →
      (t * 3) % 36 + (t * 12) % 36 + (t * 27) % 36 + (t * 30) % 36 = 72 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m24_2_8_18_20 :
    ∀ t, t < 24 → Nat.Coprime t 24 →
      (t * 2) % 24 + (t * 8) % 24 + (t * 18) % 24 + (t * 20) % 24 = 48 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m30_1_15_17_27 :
    ∀ t, t < 30 → Nat.Coprime t 30 →
      (t * 1) % 30 + (t * 15) % 30 + (t * 17) % 30 + (t * 27) % 30 = 60 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m36_3_18_24_27 :
    ∀ t, t < 36 → Nat.Coprime t 36 →
      (t * 3) % 36 + (t * 18) % 36 + (t * 24) % 36 + (t * 27) % 36 = 72 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m42_1_6_37_40 :
    ∀ t, t < 42 → Nat.Coprime t 42 →
      (t * 1) % 42 + (t * 6) % 42 + (t * 37) % 42 + (t * 40) % 42 = 84 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m42_1_6_38_39 :
    ∀ t, t < 42 → Nat.Coprime t 42 →
      (t * 1) % 42 + (t * 6) % 42 + (t * 38) % 42 + (t * 39) % 42 = 84 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m42_1_8_37_38 :
    ∀ t, t < 42 → Nat.Coprime t 42 →
      (t * 1) % 42 + (t * 8) % 42 + (t * 37) % 42 + (t * 38) % 42 = 84 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m42_1_12_33_38 :
    ∀ t, t < 42 → Nat.Coprime t 42 →
      (t * 1) % 42 + (t * 12) % 42 + (t * 33) % 42 + (t * 38) % 42 = 84 :=
  checkHodgeQuad_sound (by decide)

theorem cert_vortex_poly_0_eefee0 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((1161879101393601 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 25000) : ℚ) ≤ (1 - ((1161879101393601 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_ad16fb :
    ((0 : ℚ) < (1 / 1024)) ∧ (((6306768917297 / 1073741824000000) : ℚ) < 1 / 2) ∧ (((9 / 100000) : ℚ) ≤ (1 - ((6306768917297 / 1073741824000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_2_3ec545 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((3562109648199 / 838860800000000) : ℚ) < 1 / 2) ∧ (((3 / 20000) : ℚ) ≤ (1 - ((3562109648199 / 838860800000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_3_dbabf8 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((1267727590187461 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((9 / 100000) : ℚ) ≤ (1 - ((1267727590187461 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_72317_d8888e34
#print axioms GloveAutoBatch_72317_d8888e34.cert_sporadic_m36_2_10_28_32
#print axioms GloveAutoBatch_72317_d8888e34.cert_sporadic_m36_2_12_28_30
#print axioms GloveAutoBatch_72317_d8888e34.cert_sporadic_m36_2_14_24_32
#print axioms GloveAutoBatch_72317_d8888e34.cert_sporadic_m36_2_18_24_28
