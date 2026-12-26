import Mathlib

namespace GloveAutoBatch_mcp_77081_9751004c

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m68_1_1_35_35_66_66 : ∀ t, t < 68 → Nat.Coprime t 68 → (t * 1) % 68 + (t * 1) % 68 + (t * 35) % 68 + (t * 35) % 68 + (t * 66) % 68 + (t * 66) % 68 = 204 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m68_2_2_36_36_64_64 : ∀ t, t < 68 → Nat.Coprime t 68 → (t * 2) % 68 + (t * 2) % 68 + (t * 36) % 68 + (t * 36) % 68 + (t * 64) % 68 + (t * 64) % 68 = 204 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m70_1_1_36_36_68_68 : ∀ t, t < 70 → Nat.Coprime t 70 → (t * 1) % 70 + (t * 1) % 70 + (t * 36) % 70 + (t * 36) % 70 + (t * 68) % 70 + (t * 68) % 70 = 210 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m70_5_5_40_40_60_60 : ∀ t, t < 70 → Nat.Coprime t 70 → (t * 5) % 70 + (t * 5) % 70 + (t * 40) % 70 + (t * 40) % 70 + (t * 60) % 70 + (t * 60) % 70 = 210 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_f17b76 : ((0 : ℚ) < (1 / 1024)) ∧ (((2491159238034549 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 20000) : ℚ) ≤ (1 - ((2491159238034549 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_aeb3bc : ((0 : ℚ) < (1 / 1024)) ∧ (((2055578051728003 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((2055578051728003 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77081_9751004c
#print axioms GloveAutoBatch_mcp_77081_9751004c.cert_fourfold_B4_m68_1_1_35_35_66_66
#print axioms GloveAutoBatch_mcp_77081_9751004c.cert_fourfold_B4_m68_2_2_36_36_64_64
#print axioms GloveAutoBatch_mcp_77081_9751004c.cert_fourfold_B4_m70_1_1_36_36_68_68
#print axioms GloveAutoBatch_mcp_77081_9751004c.cert_fourfold_B4_m70_5_5_40_40_60_60
#print axioms GloveAutoBatch_mcp_77081_9751004c.cert_vortex_poly_0_f17b76
#print axioms GloveAutoBatch_mcp_77081_9751004c.cert_vortex_poly_1_aeb3bc
