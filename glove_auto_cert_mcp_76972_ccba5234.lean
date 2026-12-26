import Mathlib

namespace GloveAutoBatch_mcp_76972_ccba5234

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m30_2_2_21_21_22_22 : ∀ t, t < 30 → Nat.Coprime t 30 → (t * 2) % 30 + (t * 2) % 30 + (t * 21) % 30 + (t * 21) % 30 + (t * 22) % 30 + (t * 22) % 30 = 90 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m30_3_3_18_18_24_24 : ∀ t, t < 30 → Nat.Coprime t 30 → (t * 3) % 30 + (t * 3) % 30 + (t * 18) % 30 + (t * 18) % 30 + (t * 24) % 30 + (t * 24) % 30 = 90 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m32_1_1_17_17_30_30 : ∀ t, t < 32 → Nat.Coprime t 32 → (t * 1) % 32 + (t * 1) % 32 + (t * 17) % 32 + (t * 17) % 32 + (t * 30) % 32 + (t * 30) % 32 = 96 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m32_2_2_18_18_28_28 : ∀ t, t < 32 → Nat.Coprime t 32 → (t * 2) % 32 + (t * 2) % 32 + (t * 18) % 32 + (t * 18) % 32 + (t * 28) % 32 + (t * 28) % 32 = 96 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_e20961 : ((0 : ℚ) < (1 / 1024)) ∧ (((2450748343449261 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((7 / 50000) : ℚ) ≤ (1 - ((2450748343449261 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_fedbc7 : ((0 : ℚ) < (1 / 1024)) ∧ (((1312195921395951 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 6250) : ℚ) ≤ (1 - ((1312195921395951 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_76972_ccba5234
#print axioms GloveAutoBatch_mcp_76972_ccba5234.cert_fourfold_B4_m30_2_2_21_21_22_22
#print axioms GloveAutoBatch_mcp_76972_ccba5234.cert_fourfold_B4_m30_3_3_18_18_24_24
#print axioms GloveAutoBatch_mcp_76972_ccba5234.cert_fourfold_B4_m32_1_1_17_17_30_30
#print axioms GloveAutoBatch_mcp_76972_ccba5234.cert_fourfold_B4_m32_2_2_18_18_28_28
#print axioms GloveAutoBatch_mcp_76972_ccba5234.cert_vortex_poly_0_e20961
#print axioms GloveAutoBatch_mcp_76972_ccba5234.cert_vortex_poly_1_fedbc7
