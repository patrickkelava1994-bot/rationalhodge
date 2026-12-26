import Mathlib

namespace GloveAutoBatch_72322_49427cdb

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

theorem cert_sporadic_m42_1_13_32_38 :
    ∀ t, t < 42 → Nat.Coprime t 42 →
      (t * 1) % 42 + (t * 13) % 42 + (t * 32) % 42 + (t * 38) % 42 = 84 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m42_1_15_31_37 :
    ∀ t, t < 42 → Nat.Coprime t 42 →
      (t * 1) % 42 + (t * 15) % 42 + (t * 31) % 42 + (t * 37) % 42 = 84 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m42_1_15_32_36 :
    ∀ t, t < 42 → Nat.Coprime t 42 →
      (t * 1) % 42 + (t * 15) % 42 + (t * 32) % 42 + (t * 36) % 42 = 84 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m42_1_16_30_37 :
    ∀ t, t < 42 → Nat.Coprime t 42 →
      (t * 1) % 42 + (t * 16) % 42 + (t * 30) % 42 + (t * 37) % 42 = 84 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m60_1_12_49_58 :
    ∀ t, t < 60 → Nat.Coprime t 60 →
      (t * 1) % 60 + (t * 12) % 60 + (t * 49) % 60 + (t * 58) % 60 = 120 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m60_1_15_49_55 :
    ∀ t, t < 60 → Nat.Coprime t 60 →
      (t * 1) % 60 + (t * 15) % 60 + (t * 49) % 60 + (t * 55) % 60 = 120 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m60_1_17_49_53 :
    ∀ t, t < 60 → Nat.Coprime t 60 →
      (t * 1) % 60 + (t * 17) % 60 + (t * 49) % 60 + (t * 53) % 60 = 120 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m60_1_20_41_58 :
    ∀ t, t < 60 → Nat.Coprime t 60 →
      (t * 1) % 60 + (t * 20) % 60 + (t * 41) % 60 + (t * 58) % 60 = 120 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m60_1_20_49_50 :
    ∀ t, t < 60 → Nat.Coprime t 60 →
      (t * 1) % 60 + (t * 20) % 60 + (t * 49) % 60 + (t * 50) % 60 = 120 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m60_1_23_47_49 :
    ∀ t, t < 60 → Nat.Coprime t 60 →
      (t * 1) % 60 + (t * 23) % 60 + (t * 47) % 60 + (t * 49) % 60 = 120 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m60_1_24_41_54 :
    ∀ t, t < 60 → Nat.Coprime t 60 →
      (t * 1) % 60 + (t * 24) % 60 + (t * 41) % 60 + (t * 54) % 60 = 120 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m60_1_24_46_49 :
    ∀ t, t < 60 → Nat.Coprime t 60 →
      (t * 1) % 60 + (t * 24) % 60 + (t * 46) % 60 + (t * 49) % 60 = 120 :=
  checkHodgeQuad_sound (by decide)

theorem cert_vortex_poly_0_bf2e4e :
    ((0 : ℚ) < (1 / 1024)) ∧ (((1161879101393601 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 25000) : ℚ) ≤ (1 - ((1161879101393601 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_6c13b7 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((22928776767149 / 21474836480000000) : ℚ) < 1 / 2) ∧ (((7 / 50000) : ℚ) ≤ (1 - ((22928776767149 / 21474836480000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_2_db761a :
    ((0 : ℚ) < (1 / 1024)) ∧ (((452192171660701 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((7 / 50000) : ℚ) ≤ (1 - ((452192171660701 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_3_a2bd60 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((662067314160643 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 20000) : ℚ) ≤ (1 - ((662067314160643 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_72322_49427cdb
#print axioms GloveAutoBatch_72322_49427cdb.cert_sporadic_m42_1_13_32_38
#print axioms GloveAutoBatch_72322_49427cdb.cert_sporadic_m42_1_15_31_37
#print axioms GloveAutoBatch_72322_49427cdb.cert_sporadic_m42_1_15_32_36
#print axioms GloveAutoBatch_72322_49427cdb.cert_sporadic_m42_1_16_30_37
