import Mathlib

namespace GloveAutoBatch_mcp_77133_2f38cdb7

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m84_2_2_48_48_76_76 : ∀ t, t < 84 → Nat.Coprime t 84 → (t * 2) % 84 + (t * 2) % 84 + (t * 48) % 84 + (t * 48) % 84 + (t * 76) % 84 + (t * 76) % 84 = 252 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m84_2_2_50_50_74_74 : ∀ t, t < 84 → Nat.Coprime t 84 → (t * 2) % 84 + (t * 2) % 84 + (t * 50) % 84 + (t * 50) % 84 + (t * 74) % 84 + (t * 74) % 84 = 252 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m84_2_2_58_58_66_66 : ∀ t, t < 84 → Nat.Coprime t 84 → (t * 2) % 84 + (t * 2) % 84 + (t * 58) % 84 + (t * 58) % 84 + (t * 66) % 84 + (t * 66) % 84 = 252 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m84_2_2_60_60_64_64 : ∀ t, t < 84 → Nat.Coprime t 84 → (t * 2) % 84 + (t * 2) % 84 + (t * 60) % 84 + (t * 60) % 84 + (t * 64) % 84 + (t * 64) % 84 = 252 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_df674f : ((0 : ℚ) < (1 / 1024)) ∧ (((3065347939663089 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((13 / 100000) : ℚ) ≤ (1 - ((3065347939663089 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_1d44fc : ((0 : ℚ) < (1 / 1024)) ∧ (((2963053409771761 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((9 / 100000) : ℚ) ≤ (1 - ((2963053409771761 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77133_2f38cdb7
#print axioms GloveAutoBatch_mcp_77133_2f38cdb7.cert_fourfold_B4_m84_2_2_48_48_76_76
#print axioms GloveAutoBatch_mcp_77133_2f38cdb7.cert_fourfold_B4_m84_2_2_50_50_74_74
#print axioms GloveAutoBatch_mcp_77133_2f38cdb7.cert_fourfold_B4_m84_2_2_58_58_66_66
#print axioms GloveAutoBatch_mcp_77133_2f38cdb7.cert_fourfold_B4_m84_2_2_60_60_64_64
#print axioms GloveAutoBatch_mcp_77133_2f38cdb7.cert_vortex_poly_0_df674f
#print axioms GloveAutoBatch_mcp_77133_2f38cdb7.cert_vortex_poly_1_1d44fc
