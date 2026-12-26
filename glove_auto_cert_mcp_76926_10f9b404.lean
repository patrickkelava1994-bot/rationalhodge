import Mathlib

namespace GloveAutoBatch_mcp_76926_10f9b404

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m8_1_1_5_5_6_6 : ∀ t, t < 8 → Nat.Coprime t 8 → (t * 1) % 8 + (t * 1) % 8 + (t * 5) % 8 + (t * 5) % 8 + (t * 6) % 8 + (t * 6) % 8 = 24 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m10_1_1_6_6_8_8 : ∀ t, t < 10 → Nat.Coprime t 10 → (t * 1) % 10 + (t * 1) % 10 + (t * 6) % 10 + (t * 6) % 10 + (t * 8) % 10 + (t * 8) % 10 = 30 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m12_1_1_7_7_10_10 : ∀ t, t < 12 → Nat.Coprime t 12 → (t * 1) % 12 + (t * 1) % 12 + (t * 7) % 12 + (t * 7) % 12 + (t * 10) % 12 + (t * 10) % 12 = 36 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m12_1_1_8_8_9_9 : ∀ t, t < 12 → Nat.Coprime t 12 → (t * 1) % 12 + (t * 1) % 12 + (t * 8) % 12 + (t * 8) % 12 + (t * 9) % 12 + (t * 9) % 12 = 36 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_ef73b6 : ((0 : ℚ) < (1 / 1024)) ∧ (((160810951047843 / 21474836480000000) : ℚ) < 1 / 2) ∧ (((3 / 100000) : ℚ) ≤ (1 - ((160810951047843 / 21474836480000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_7ad7fc : ((0 : ℚ) < (1 / 1024)) ∧ (((43498145459913 / 2684354560000000) : ℚ) < 1 / 2) ∧ (((1 / 20000) : ℚ) ≤ (1 - ((43498145459913 / 2684354560000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_76926_10f9b404
#print axioms GloveAutoBatch_mcp_76926_10f9b404.cert_fourfold_B4_m8_1_1_5_5_6_6
#print axioms GloveAutoBatch_mcp_76926_10f9b404.cert_fourfold_B4_m10_1_1_6_6_8_8
#print axioms GloveAutoBatch_mcp_76926_10f9b404.cert_fourfold_B4_m12_1_1_7_7_10_10
#print axioms GloveAutoBatch_mcp_76926_10f9b404.cert_fourfold_B4_m12_1_1_8_8_9_9
#print axioms GloveAutoBatch_mcp_76926_10f9b404.cert_vortex_poly_0_ef73b6
#print axioms GloveAutoBatch_mcp_76926_10f9b404.cert_vortex_poly_1_7ad7fc
