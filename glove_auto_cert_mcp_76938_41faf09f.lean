import Mathlib

namespace GloveAutoBatch_mcp_76938_41faf09f

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m18_1_1_10_10_16_16 : ∀ t, t < 18 → Nat.Coprime t 18 → (t * 1) % 18 + (t * 1) % 18 + (t * 10) % 18 + (t * 10) % 18 + (t * 16) % 18 + (t * 16) % 18 = 54 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m18_1_1_12_12_14_14 : ∀ t, t < 18 → Nat.Coprime t 18 → (t * 1) % 18 + (t * 1) % 18 + (t * 12) % 18 + (t * 12) % 18 + (t * 14) % 18 + (t * 14) % 18 = 54 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m20_1_1_11_11_18_18 : ∀ t, t < 20 → Nat.Coprime t 20 → (t * 1) % 20 + (t * 1) % 20 + (t * 11) % 20 + (t * 11) % 20 + (t * 18) % 20 + (t * 18) % 20 = 60 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m20_1_1_12_12_17_17 : ∀ t, t < 20 → Nat.Coprime t 20 → (t * 1) % 20 + (t * 1) % 20 + (t * 12) % 20 + (t * 12) % 20 + (t * 17) % 20 + (t * 17) % 20 = 60 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_25001c : ((0 : ℚ) < (1 / 1024)) ∧ (((48976006193393 / 5368709120000000) : ℚ) < 1 / 2) ∧ (((1 / 20000) : ℚ) ≤ (1 - ((48976006193393 / 5368709120000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_14998f : ((0 : ℚ) < (1 / 1024)) ∧ (((83300535780041 / 4294967296000000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((83300535780041 / 4294967296000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_76938_41faf09f
#print axioms GloveAutoBatch_mcp_76938_41faf09f.cert_fourfold_B4_m18_1_1_10_10_16_16
#print axioms GloveAutoBatch_mcp_76938_41faf09f.cert_fourfold_B4_m18_1_1_12_12_14_14
#print axioms GloveAutoBatch_mcp_76938_41faf09f.cert_fourfold_B4_m20_1_1_11_11_18_18
#print axioms GloveAutoBatch_mcp_76938_41faf09f.cert_fourfold_B4_m20_1_1_12_12_17_17
#print axioms GloveAutoBatch_mcp_76938_41faf09f.cert_vortex_poly_0_25001c
#print axioms GloveAutoBatch_mcp_76938_41faf09f.cert_vortex_poly_1_14998f
