import Mathlib

namespace GloveAutoBatch_72240_ce432f56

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

theorem cert_sporadic_m10_1_3_8_8 :
    ∀ t, t < 10 → Nat.Coprime t 10 →
      (t * 1) % 10 + (t * 3) % 10 + (t * 8) % 10 + (t * 8) % 10 = 20 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m12_1_4_9_10 :
    ∀ t, t < 12 → Nat.Coprime t 12 →
      (t * 1) % 12 + (t * 4) % 12 + (t * 9) % 12 + (t * 10) % 12 = 24 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m12_1_6_8_9 :
    ∀ t, t < 12 → Nat.Coprime t 12 →
      (t * 1) % 12 + (t * 6) % 12 + (t * 8) % 12 + (t * 9) % 12 = 24 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m12_1_7_8_8 :
    ∀ t, t < 12 → Nat.Coprime t 12 →
      (t * 1) % 12 + (t * 7) % 12 + (t * 8) % 12 + (t * 8) % 12 = 24 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m14_1_4_11_12 :
    ∀ t, t < 14 → Nat.Coprime t 14 →
      (t * 1) % 14 + (t * 4) % 14 + (t * 11) % 14 + (t * 12) % 14 = 28 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m14_1_7_9_11 :
    ∀ t, t < 14 → Nat.Coprime t 14 →
      (t * 1) % 14 + (t * 7) % 14 + (t * 9) % 14 + (t * 11) % 14 = 28 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m15_1_6_10_13 :
    ∀ t, t < 15 → Nat.Coprime t 15 →
      (t * 1) % 15 + (t * 6) % 15 + (t * 10) % 15 + (t * 13) % 15 = 30 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m16_1_9_10_12 :
    ∀ t, t < 16 → Nat.Coprime t 16 →
      (t * 1) % 16 + (t * 9) % 16 + (t * 10) % 16 + (t * 12) % 16 = 32 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m18_1_5_14_16 :
    ∀ t, t < 18 → Nat.Coprime t 18 →
      (t * 1) % 18 + (t * 5) % 18 + (t * 14) % 18 + (t * 16) % 18 = 36 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m18_1_6_14_15 :
    ∀ t, t < 18 → Nat.Coprime t 18 →
      (t * 1) % 18 + (t * 6) % 18 + (t * 14) % 18 + (t * 15) % 18 = 36 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m18_1_7_12_16 :
    ∀ t, t < 18 → Nat.Coprime t 18 →
      (t * 1) % 18 + (t * 7) % 18 + (t * 12) % 18 + (t * 16) % 18 = 36 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m18_1_9_12_14 :
    ∀ t, t < 18 → Nat.Coprime t 18 →
      (t * 1) % 18 + (t * 9) % 18 + (t * 12) % 18 + (t * 14) % 18 = 36 :=
  checkHodgeQuad_sound (by decide)

theorem cert_vortex_poly_0_c49391 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((1693692937409 / 214748364800000) : ℚ) < 1 / 2) ∧ (((3 / 50000) : ℚ) ≤ (1 - ((1693692937409 / 214748364800000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_093a61 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((127636584279039 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((1 / 50000) : ℚ) ≤ (1 - ((127636584279039 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_2_5a6111 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((130299607918371 / 26843545600000000) : ℚ) < 1 / 2) ∧ (((3 / 20000) : ℚ) ≤ (1 - ((130299607918371 / 26843545600000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_3_698cb9 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((121594030429037 / 21474836480000000) : ℚ) < 1 / 2) ∧ (((3 / 50000) : ℚ) ≤ (1 - ((121594030429037 / 21474836480000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_72240_ce432f56
#print axioms GloveAutoBatch_72240_ce432f56.cert_sporadic_m10_1_3_8_8
#print axioms GloveAutoBatch_72240_ce432f56.cert_sporadic_m12_1_4_9_10
#print axioms GloveAutoBatch_72240_ce432f56.cert_sporadic_m12_1_6_8_9
#print axioms GloveAutoBatch_72240_ce432f56.cert_sporadic_m12_1_7_8_8
