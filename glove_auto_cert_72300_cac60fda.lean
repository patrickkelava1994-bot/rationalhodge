import Mathlib

namespace GloveAutoBatch_72300_cac60fda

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

theorem cert_sporadic_m20_1_4_17_18 :
    ∀ t, t < 20 → Nat.Coprime t 20 →
      (t * 1) % 20 + (t * 4) % 20 + (t * 17) % 20 + (t * 18) % 20 = 40 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m20_1_6_16_17 :
    ∀ t, t < 20 → Nat.Coprime t 20 →
      (t * 1) % 20 + (t * 6) % 20 + (t * 16) % 20 + (t * 17) % 20 = 40 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m20_1_9_13_17 :
    ∀ t, t < 20 → Nat.Coprime t 20 →
      (t * 1) % 20 + (t * 9) % 20 + (t * 13) % 20 + (t * 17) % 20 = 40 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m20_1_10_12_17 :
    ∀ t, t < 20 → Nat.Coprime t 20 →
      (t * 1) % 20 + (t * 10) % 20 + (t * 12) % 20 + (t * 17) % 20 = 40 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m20_1_11_12_16 :
    ∀ t, t < 20 → Nat.Coprime t 20 →
      (t * 1) % 20 + (t * 11) % 20 + (t * 12) % 20 + (t * 16) % 20 = 40 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m20_2_6_16_16 :
    ∀ t, t < 20 → Nat.Coprime t 20 →
      (t * 2) % 20 + (t * 6) % 20 + (t * 16) % 20 + (t * 16) % 20 = 40 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m21_1_4_18_19 :
    ∀ t, t < 21 → Nat.Coprime t 21 →
      (t * 1) % 21 + (t * 4) % 21 + (t * 18) % 21 + (t * 19) % 21 = 42 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m22_1_6_17_20 :
    ∀ t, t < 22 → Nat.Coprime t 22 →
      (t * 1) % 22 + (t * 6) % 22 + (t * 17) % 22 + (t * 20) % 22 = 44 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m24_1_6_19_22 :
    ∀ t, t < 24 → Nat.Coprime t 24 →
      (t * 1) % 24 + (t * 6) % 24 + (t * 19) % 24 + (t * 22) % 24 = 48 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m24_1_8_17_22 :
    ∀ t, t < 24 → Nat.Coprime t 24 →
      (t * 1) % 24 + (t * 8) % 24 + (t * 17) % 24 + (t * 22) % 24 = 48 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m24_1_8_19_20 :
    ∀ t, t < 24 → Nat.Coprime t 24 →
      (t * 1) % 24 + (t * 8) % 24 + (t * 19) % 24 + (t * 20) % 24 = 48 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m24_1_11_17_19 :
    ∀ t, t < 24 → Nat.Coprime t 24 →
      (t * 1) % 24 + (t * 11) % 24 + (t * 17) % 24 + (t * 19) % 24 = 48 :=
  checkHodgeQuad_sound (by decide)

theorem cert_vortex_poly_0_646d3a :
    ((0 : ℚ) < (1 / 1024)) ∧ (((1359917451836001 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((7 / 50000) : ℚ) ≤ (1 - ((1359917451836001 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_1850dd :
    ((0 : ℚ) < (1 / 1024)) ∧ (((477471870587147 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 20000) : ℚ) ≤ (1 - ((477471870587147 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_2_e9ea39 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((133421018996929 / 21474836480000000) : ℚ) < 1 / 2) ∧ (((7 / 100000) : ℚ) ≤ (1 - ((133421018996929 / 21474836480000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_3_dafbe5 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((211073745830509 / 26843545600000000) : ℚ) < 1 / 2) ∧ (((13 / 100000) : ℚ) ≤ (1 - ((211073745830509 / 26843545600000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_72300_cac60fda
#print axioms GloveAutoBatch_72300_cac60fda.cert_sporadic_m20_1_4_17_18
#print axioms GloveAutoBatch_72300_cac60fda.cert_sporadic_m20_1_6_16_17
#print axioms GloveAutoBatch_72300_cac60fda.cert_sporadic_m20_1_9_13_17
#print axioms GloveAutoBatch_72300_cac60fda.cert_sporadic_m20_1_10_12_17
