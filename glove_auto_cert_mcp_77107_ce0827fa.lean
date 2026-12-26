import Mathlib

namespace GloveAutoBatch_mcp_77107_ce0827fa

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m74_1_1_38_38_72_72 : ∀ t, t < 74 → Nat.Coprime t 74 → (t * 1) % 74 + (t * 1) % 74 + (t * 38) % 74 + (t * 38) % 74 + (t * 72) % 74 + (t * 72) % 74 = 222 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m76_1_1_39_39_74_74 : ∀ t, t < 76 → Nat.Coprime t 76 → (t * 1) % 76 + (t * 1) % 76 + (t * 39) % 76 + (t * 39) % 76 + (t * 74) % 76 + (t * 74) % 76 = 228 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m76_2_2_40_40_72_72 : ∀ t, t < 76 → Nat.Coprime t 76 → (t * 2) % 76 + (t * 2) % 76 + (t * 40) % 76 + (t * 40) % 76 + (t * 72) % 76 + (t * 72) % 76 = 228 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m78_1_1_40_40_76_76 : ∀ t, t < 78 → Nat.Coprime t 78 → (t * 1) % 78 + (t * 1) % 78 + (t * 40) % 78 + (t * 40) % 78 + (t * 76) % 78 + (t * 76) % 78 = 234 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_4314b5 : ((0 : ℚ) < (1 / 1024)) ∧ (((1619407165861667 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((1619407165861667 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_9455ad : ((0 : ℚ) < (1 / 1024)) ∧ (((3086369159803399 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 10000) : ℚ) ≤ (1 - ((3086369159803399 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77107_ce0827fa
#print axioms GloveAutoBatch_mcp_77107_ce0827fa.cert_fourfold_B4_m74_1_1_38_38_72_72
#print axioms GloveAutoBatch_mcp_77107_ce0827fa.cert_fourfold_B4_m76_1_1_39_39_74_74
#print axioms GloveAutoBatch_mcp_77107_ce0827fa.cert_fourfold_B4_m76_2_2_40_40_72_72
#print axioms GloveAutoBatch_mcp_77107_ce0827fa.cert_fourfold_B4_m78_1_1_40_40_76_76
#print axioms GloveAutoBatch_mcp_77107_ce0827fa.cert_vortex_poly_0_4314b5
#print axioms GloveAutoBatch_mcp_77107_ce0827fa.cert_vortex_poly_1_9455ad
