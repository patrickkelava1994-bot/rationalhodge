import Mathlib

namespace GloveAutoBatch_mcp_76958_c6e21ae1

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m26_1_1_14_14_24_24 : ∀ t, t < 26 → Nat.Coprime t 26 → (t * 1) % 26 + (t * 1) % 26 + (t * 14) % 26 + (t * 14) % 26 + (t * 24) % 26 + (t * 24) % 26 = 78 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m28_1_1_15_15_26_26 : ∀ t, t < 28 → Nat.Coprime t 28 → (t * 1) % 28 + (t * 1) % 28 + (t * 15) % 28 + (t * 15) % 28 + (t * 26) % 28 + (t * 26) % 28 = 84 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m28_2_2_16_16_24_24 : ∀ t, t < 28 → Nat.Coprime t 28 → (t * 2) % 28 + (t * 2) % 28 + (t * 16) % 28 + (t * 16) % 28 + (t * 24) % 28 + (t * 24) % 28 = 84 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m28_2_2_18_18_22_22 : ∀ t, t < 28 → Nat.Coprime t 28 → (t * 2) % 28 + (t * 2) % 28 + (t * 18) % 28 + (t * 18) % 28 + (t * 22) % 28 + (t * 22) % 28 = 84 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_de2cda : ((0 : ℚ) < (1 / 1024)) ∧ (((44090974447989 / 5368709120000000) : ℚ) < 1 / 2) ∧ (((1 / 12500) : ℚ) ≤ (1 - ((44090974447989 / 5368709120000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_aa3a5e : ((0 : ℚ) < (1 / 1024)) ∧ (((1049001420440381 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 50000) : ℚ) ≤ (1 - ((1049001420440381 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_76958_c6e21ae1
#print axioms GloveAutoBatch_mcp_76958_c6e21ae1.cert_fourfold_B4_m26_1_1_14_14_24_24
#print axioms GloveAutoBatch_mcp_76958_c6e21ae1.cert_fourfold_B4_m28_1_1_15_15_26_26
#print axioms GloveAutoBatch_mcp_76958_c6e21ae1.cert_fourfold_B4_m28_2_2_16_16_24_24
#print axioms GloveAutoBatch_mcp_76958_c6e21ae1.cert_fourfold_B4_m28_2_2_18_18_22_22
#print axioms GloveAutoBatch_mcp_76958_c6e21ae1.cert_vortex_poly_0_de2cda
#print axioms GloveAutoBatch_mcp_76958_c6e21ae1.cert_vortex_poly_1_aa3a5e
