import Mathlib

namespace GloveAutoBatch_mcp_77055_b88f74bb

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m60_2_2_34_34_54_54 : ∀ t, t < 60 → Nat.Coprime t 60 → (t * 2) % 60 + (t * 2) % 60 + (t * 34) % 60 + (t * 34) % 60 + (t * 54) % 60 + (t * 54) % 60 = 180 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m60_2_2_38_38_50_50 : ∀ t, t < 60 → Nat.Coprime t 60 → (t * 2) % 60 + (t * 2) % 60 + (t * 38) % 60 + (t * 38) % 60 + (t * 50) % 60 + (t * 50) % 60 = 180 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m60_2_2_40_40_48_48 : ∀ t, t < 60 → Nat.Coprime t 60 → (t * 2) % 60 + (t * 2) % 60 + (t * 40) % 60 + (t * 40) % 60 + (t * 48) % 60 + (t * 48) % 60 = 180 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m60_3_3_33_33_54_54 : ∀ t, t < 60 → Nat.Coprime t 60 → (t * 3) % 60 + (t * 3) % 60 + (t * 33) % 60 + (t * 33) % 60 + (t * 54) % 60 + (t * 54) % 60 = 180 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_7ed53c : ((0 : ℚ) < (1 / 1024)) ∧ (((791401701551967 / 26843545600000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((791401701551967 / 26843545600000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_8250e5 : ((0 : ℚ) < (1 / 1024)) ∧ (((697837313270987 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((1 / 12500) : ℚ) ≤ (1 - ((697837313270987 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77055_b88f74bb
#print axioms GloveAutoBatch_mcp_77055_b88f74bb.cert_fourfold_B4_m60_2_2_34_34_54_54
#print axioms GloveAutoBatch_mcp_77055_b88f74bb.cert_fourfold_B4_m60_2_2_38_38_50_50
#print axioms GloveAutoBatch_mcp_77055_b88f74bb.cert_fourfold_B4_m60_2_2_40_40_48_48
#print axioms GloveAutoBatch_mcp_77055_b88f74bb.cert_fourfold_B4_m60_3_3_33_33_54_54
#print axioms GloveAutoBatch_mcp_77055_b88f74bb.cert_vortex_poly_0_7ed53c
#print axioms GloveAutoBatch_mcp_77055_b88f74bb.cert_vortex_poly_1_8250e5
