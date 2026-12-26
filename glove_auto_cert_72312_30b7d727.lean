import Mathlib

namespace GloveAutoBatch_72312_30b7d727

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

theorem cert_sporadic_m30_1_8_23_28 :
    ∀ t, t < 30 → Nat.Coprime t 30 →
      (t * 1) % 30 + (t * 8) % 30 + (t * 23) % 30 + (t * 28) % 30 = 60 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m30_1_8_25_26 :
    ∀ t, t < 30 → Nat.Coprime t 30 →
      (t * 1) % 30 + (t * 8) % 30 + (t * 25) % 30 + (t * 26) % 30 = 60 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m30_1_10_24_25 :
    ∀ t, t < 30 → Nat.Coprime t 30 →
      (t * 1) % 30 + (t * 10) % 30 + (t * 24) % 30 + (t * 25) % 30 = 60 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m30_1_11_24_24 :
    ∀ t, t < 30 → Nat.Coprime t 30 →
      (t * 1) % 30 + (t * 11) % 30 + (t * 24) % 30 + (t * 24) % 30 = 60 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m30_1_12_20_27 :
    ∀ t, t < 30 → Nat.Coprime t 30 →
      (t * 1) % 30 + (t * 12) % 30 + (t * 20) % 30 + (t * 27) % 30 = 60 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m30_1_12_23_24 :
    ∀ t, t < 30 → Nat.Coprime t 30 →
      (t * 1) % 30 + (t * 12) % 30 + (t * 23) % 30 + (t * 24) % 30 = 60 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m32_1_17_18_28 :
    ∀ t, t < 32 → Nat.Coprime t 32 →
      (t * 1) % 32 + (t * 17) % 32 + (t * 18) % 32 + (t * 28) % 32 = 64 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m32_2_18_20_24 :
    ∀ t, t < 32 → Nat.Coprime t 32 →
      (t * 2) % 32 + (t * 18) % 32 + (t * 20) % 32 + (t * 24) % 32 = 64 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m34_1_9_26_32 :
    ∀ t, t < 34 → Nat.Coprime t 34 →
      (t * 1) % 34 + (t * 9) % 34 + (t * 26) % 34 + (t * 32) % 34 = 68 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m36_1_19_20_32 :
    ∀ t, t < 36 → Nat.Coprime t 36 →
      (t * 1) % 36 + (t * 19) % 36 + (t * 20) % 36 + (t * 32) % 36 = 72 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m36_1_19_24_28 :
    ∀ t, t < 36 → Nat.Coprime t 36 →
      (t * 1) % 36 + (t * 19) % 36 + (t * 24) % 36 + (t * 28) % 36 = 72 :=
  checkHodgeQuad_sound (by decide)

theorem cert_sporadic_m36_2_9_28_33 :
    ∀ t, t < 36 → Nat.Coprime t 36 →
      (t * 2) % 36 + (t * 9) % 36 + (t * 28) % 36 + (t * 33) % 36 = 72 :=
  checkHodgeQuad_sound (by decide)

theorem cert_vortex_poly_0_a04957 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((128113086698313 / 21474836480000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((128113086698313 / 21474836480000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_797775 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((66065340257623 / 5368709120000000) : ℚ) < 1 / 2) ∧ (((1 / 50000) : ℚ) ≤ (1 - ((66065340257623 / 5368709120000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_2_390349 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((37000556715919 / 6710886400000000) : ℚ) < 1 / 2) ∧ (((9 / 50000) : ℚ) ≤ (1 - ((37000556715919 / 6710886400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_3_2aff24 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((472793815023137 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((472793815023137 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_72312_30b7d727
#print axioms GloveAutoBatch_72312_30b7d727.cert_sporadic_m30_1_8_23_28
#print axioms GloveAutoBatch_72312_30b7d727.cert_sporadic_m30_1_8_25_26
#print axioms GloveAutoBatch_72312_30b7d727.cert_sporadic_m30_1_10_24_25
#print axioms GloveAutoBatch_72312_30b7d727.cert_sporadic_m30_1_11_24_24
