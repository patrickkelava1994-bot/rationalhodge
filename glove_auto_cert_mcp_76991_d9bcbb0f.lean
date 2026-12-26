import Mathlib

namespace GloveAutoBatch_mcp_76991_d9bcbb0f

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m40_1_1_21_21_38_38 : ∀ t, t < 40 → Nat.Coprime t 40 → (t * 1) % 40 + (t * 1) % 40 + (t * 21) % 40 + (t * 21) % 40 + (t * 38) % 40 + (t * 38) % 40 = 120 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m40_2_2_22_22_36_36 : ∀ t, t < 40 → Nat.Coprime t 40 → (t * 2) % 40 + (t * 2) % 40 + (t * 22) % 40 + (t * 22) % 40 + (t * 36) % 40 + (t * 36) % 40 = 120 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m40_2_2_24_24_34_34 : ∀ t, t < 40 → Nat.Coprime t 40 → (t * 2) % 40 + (t * 2) % 40 + (t * 24) % 40 + (t * 24) % 40 + (t * 34) % 40 + (t * 34) % 40 = 120 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m40_4_4_24_24_32_32 : ∀ t, t < 40 → Nat.Coprime t 40 → (t * 4) % 40 + (t * 4) % 40 + (t * 24) % 40 + (t * 24) % 40 + (t * 32) % 40 + (t * 32) % 40 = 120 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_213f39 : ((0 : ℚ) < (1 / 1024)) ∧ (((9404220522689 / 429496729600000) : ℚ) < 1 / 2) ∧ (((1 / 25000) : ℚ) ≤ (1 - ((9404220522689 / 429496729600000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_c18a50 : ((0 : ℚ) < (1 / 1024)) ∧ (((1535746018368163 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((1 / 25000) : ℚ) ≤ (1 - ((1535746018368163 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_76991_d9bcbb0f
#print axioms GloveAutoBatch_mcp_76991_d9bcbb0f.cert_fourfold_B4_m40_1_1_21_21_38_38
#print axioms GloveAutoBatch_mcp_76991_d9bcbb0f.cert_fourfold_B4_m40_2_2_22_22_36_36
#print axioms GloveAutoBatch_mcp_76991_d9bcbb0f.cert_fourfold_B4_m40_2_2_24_24_34_34
#print axioms GloveAutoBatch_mcp_76991_d9bcbb0f.cert_fourfold_B4_m40_4_4_24_24_32_32
#print axioms GloveAutoBatch_mcp_76991_d9bcbb0f.cert_vortex_poly_0_213f39
#print axioms GloveAutoBatch_mcp_76991_d9bcbb0f.cert_vortex_poly_1_c18a50
