import Mathlib

namespace GloveAutoBatch_mcp_76952_ac08a9d7

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m24_1_1_17_17_18_18 : ∀ t, t < 24 → Nat.Coprime t 24 → (t * 1) % 24 + (t * 1) % 24 + (t * 17) % 24 + (t * 17) % 24 + (t * 18) % 24 + (t * 18) % 24 = 72 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m24_2_2_14_14_20_20 : ∀ t, t < 24 → Nat.Coprime t 24 → (t * 2) % 24 + (t * 2) % 24 + (t * 14) % 24 + (t * 14) % 24 + (t * 20) % 24 + (t * 20) % 24 = 72 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m24_2_2_16_16_18_18 : ∀ t, t < 24 → Nat.Coprime t 24 → (t * 2) % 24 + (t * 2) % 24 + (t * 16) % 24 + (t * 16) % 24 + (t * 18) % 24 + (t * 18) % 24 = 72 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m24_3_3_15_15_18_18 : ∀ t, t < 24 → Nat.Coprime t 24 → (t * 3) % 24 + (t * 3) % 24 + (t * 15) % 24 + (t * 15) % 24 + (t * 18) % 24 + (t * 18) % 24 = 72 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_97486b : ((0 : ℚ) < (1 / 1024)) ∧ (((467174112563307 / 21474836480000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((467174112563307 / 21474836480000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_da7d7a : ((0 : ℚ) < (1 / 1024)) ∧ (((667557457695427 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((7 / 100000) : ℚ) ≤ (1 - ((667557457695427 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_76952_ac08a9d7
#print axioms GloveAutoBatch_mcp_76952_ac08a9d7.cert_fourfold_B4_m24_1_1_17_17_18_18
#print axioms GloveAutoBatch_mcp_76952_ac08a9d7.cert_fourfold_B4_m24_2_2_14_14_20_20
#print axioms GloveAutoBatch_mcp_76952_ac08a9d7.cert_fourfold_B4_m24_2_2_16_16_18_18
#print axioms GloveAutoBatch_mcp_76952_ac08a9d7.cert_fourfold_B4_m24_3_3_15_15_18_18
#print axioms GloveAutoBatch_mcp_76952_ac08a9d7.cert_vortex_poly_0_97486b
#print axioms GloveAutoBatch_mcp_76952_ac08a9d7.cert_vortex_poly_1_da7d7a
