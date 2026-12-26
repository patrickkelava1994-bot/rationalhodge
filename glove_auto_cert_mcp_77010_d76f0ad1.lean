import Mathlib

namespace GloveAutoBatch_mcp_77010_d76f0ad1

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m44_1_1_23_23_42_42 : ∀ t, t < 44 → Nat.Coprime t 44 → (t * 1) % 44 + (t * 1) % 44 + (t * 23) % 44 + (t * 23) % 44 + (t * 42) % 44 + (t * 42) % 44 = 132 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m44_2_2_24_24_40_40 : ∀ t, t < 44 → Nat.Coprime t 44 → (t * 2) % 44 + (t * 2) % 44 + (t * 24) % 44 + (t * 24) % 44 + (t * 40) % 44 + (t * 40) % 44 = 132 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m46_1_1_24_24_44_44 : ∀ t, t < 46 → Nat.Coprime t 46 → (t * 1) % 46 + (t * 1) % 46 + (t * 24) % 46 + (t * 24) % 46 + (t * 44) % 46 + (t * 44) % 46 = 138 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m48_1_1_25_25_46_46 : ∀ t, t < 48 → Nat.Coprime t 48 → (t * 1) % 48 + (t * 1) % 48 + (t * 25) % 48 + (t * 25) % 48 + (t * 46) % 48 + (t * 46) % 48 = 144 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_b4d8eb : ((0 : ℚ) < (1 / 1024)) ∧ (((630626290781481 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 20000) : ℚ) ≤ (1 - ((630626290781481 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_e459f4 : ((0 : ℚ) < (1 / 1024)) ∧ (((1076322769846629 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((1076322769846629 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77010_d76f0ad1
#print axioms GloveAutoBatch_mcp_77010_d76f0ad1.cert_fourfold_B4_m44_1_1_23_23_42_42
#print axioms GloveAutoBatch_mcp_77010_d76f0ad1.cert_fourfold_B4_m44_2_2_24_24_40_40
#print axioms GloveAutoBatch_mcp_77010_d76f0ad1.cert_fourfold_B4_m46_1_1_24_24_44_44
#print axioms GloveAutoBatch_mcp_77010_d76f0ad1.cert_fourfold_B4_m48_1_1_25_25_46_46
#print axioms GloveAutoBatch_mcp_77010_d76f0ad1.cert_vortex_poly_0_b4d8eb
#print axioms GloveAutoBatch_mcp_77010_d76f0ad1.cert_vortex_poly_1_e459f4
