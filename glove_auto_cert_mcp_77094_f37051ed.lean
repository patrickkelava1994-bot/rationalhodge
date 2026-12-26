import Mathlib

namespace GloveAutoBatch_mcp_77094_f37051ed

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m72_3_3_39_39_66_66 : ∀ t, t < 72 → Nat.Coprime t 72 → (t * 3) % 72 + (t * 3) % 72 + (t * 39) % 72 + (t * 39) % 72 + (t * 66) % 72 + (t * 66) % 72 = 216 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m72_3_3_48_48_57_57 : ∀ t, t < 72 → Nat.Coprime t 72 → (t * 3) % 72 + (t * 3) % 72 + (t * 48) % 72 + (t * 48) % 72 + (t * 57) % 72 + (t * 57) % 72 = 216 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m72_3_3_51_51_54_54 : ∀ t, t < 72 → Nat.Coprime t 72 → (t * 3) % 72 + (t * 3) % 72 + (t * 51) % 72 + (t * 51) % 72 + (t * 54) % 72 + (t * 54) % 72 = 216 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m72_4_4_40_40_64_64 : ∀ t, t < 72 → Nat.Coprime t 72 → (t * 4) % 72 + (t * 4) % 72 + (t * 40) % 72 + (t * 40) % 72 + (t * 64) % 72 + (t * 64) % 72 = 216 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_058bb2 : ((0 : ℚ) < (1 / 1024)) ∧ (((92119487176853 / 4294967296000000) : ℚ) < 1 / 2) ∧ (((13 / 100000) : ℚ) ≤ (1 - ((92119487176853 / 4294967296000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_e9b90b : ((0 : ℚ) < (1 / 1024)) ∧ (((91772185908551 / 4294967296000000) : ℚ) < 1 / 2) ∧ (((1 / 10000) : ℚ) ≤ (1 - ((91772185908551 / 4294967296000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77094_f37051ed
#print axioms GloveAutoBatch_mcp_77094_f37051ed.cert_fourfold_B4_m72_3_3_39_39_66_66
#print axioms GloveAutoBatch_mcp_77094_f37051ed.cert_fourfold_B4_m72_3_3_48_48_57_57
#print axioms GloveAutoBatch_mcp_77094_f37051ed.cert_fourfold_B4_m72_3_3_51_51_54_54
#print axioms GloveAutoBatch_mcp_77094_f37051ed.cert_fourfold_B4_m72_4_4_40_40_64_64
#print axioms GloveAutoBatch_mcp_77094_f37051ed.cert_vortex_poly_0_058bb2
#print axioms GloveAutoBatch_mcp_77094_f37051ed.cert_vortex_poly_1_e9b90b
