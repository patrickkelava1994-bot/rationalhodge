import Mathlib

namespace GloveAutoBatch_mcp_77141_605770bb

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m84_3_3_45_45_78_78 : ∀ t, t < 84 → Nat.Coprime t 84 → (t * 3) % 84 + (t * 3) % 84 + (t * 45) % 84 + (t * 45) % 84 + (t * 78) % 84 + (t * 78) % 84 = 252 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m84_6_6_48_48_72_72 : ∀ t, t < 84 → Nat.Coprime t 84 → (t * 6) % 84 + (t * 6) % 84 + (t * 48) % 84 + (t * 48) % 84 + (t * 72) % 84 + (t * 72) % 84 = 252 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m84_6_6_54_54_66_66 : ∀ t, t < 84 → Nat.Coprime t 84 → (t * 6) % 84 + (t * 6) % 84 + (t * 54) % 84 + (t * 54) % 84 + (t * 66) % 84 + (t * 66) % 84 = 252 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m84_7_7_49_49_70_70 : ∀ t, t < 84 → Nat.Coprime t 84 → (t * 7) % 84 + (t * 7) % 84 + (t * 49) % 84 + (t * 49) % 84 + (t * 70) % 84 + (t * 70) % 84 = 252 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_1ad007 : ((0 : ℚ) < (1 / 1024)) ∧ (((3144682552316643 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 25000) : ℚ) ≤ (1 - ((3144682552316643 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_15e498 : ((0 : ℚ) < (1 / 1024)) ∧ (((2696657354801741 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 20000) : ℚ) ≤ (1 - ((2696657354801741 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77141_605770bb
#print axioms GloveAutoBatch_mcp_77141_605770bb.cert_fourfold_B4_m84_3_3_45_45_78_78
#print axioms GloveAutoBatch_mcp_77141_605770bb.cert_fourfold_B4_m84_6_6_48_48_72_72
#print axioms GloveAutoBatch_mcp_77141_605770bb.cert_fourfold_B4_m84_6_6_54_54_66_66
#print axioms GloveAutoBatch_mcp_77141_605770bb.cert_fourfold_B4_m84_7_7_49_49_70_70
#print axioms GloveAutoBatch_mcp_77141_605770bb.cert_vortex_poly_0_1ad007
#print axioms GloveAutoBatch_mcp_77141_605770bb.cert_vortex_poly_1_15e498
