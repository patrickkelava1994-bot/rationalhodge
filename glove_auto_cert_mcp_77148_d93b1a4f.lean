import Mathlib

namespace GloveAutoBatch_mcp_77148_d93b1a4f

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m84_7_7_56_56_63_63 : ∀ t, t < 84 → Nat.Coprime t 84 → (t * 7) % 84 + (t * 7) % 84 + (t * 56) % 84 + (t * 56) % 84 + (t * 63) % 84 + (t * 63) % 84 = 252 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m86_1_1_44_44_84_84 : ∀ t, t < 86 → Nat.Coprime t 86 → (t * 1) % 86 + (t * 1) % 86 + (t * 44) % 86 + (t * 44) % 86 + (t * 84) % 86 + (t * 84) % 86 = 258 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m88_1_1_45_45_86_86 : ∀ t, t < 88 → Nat.Coprime t 88 → (t * 1) % 88 + (t * 1) % 88 + (t * 45) % 88 + (t * 45) % 88 + (t * 86) % 88 + (t * 86) % 88 = 264 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m88_2_2_46_46_84_84 : ∀ t, t < 88 → Nat.Coprime t 88 → (t * 2) % 88 + (t * 2) % 88 + (t * 46) % 88 + (t * 46) % 88 + (t * 84) % 88 + (t * 84) % 88 = 264 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_d3e46e : ((0 : ℚ) < (1 / 1024)) ∧ (((5819382900925879 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((7 / 50000) : ℚ) ≤ (1 - ((5819382900925879 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_830d2f : ((0 : ℚ) < (1 / 1024)) ∧ (((3093889368801199 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((3093889368801199 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77148_d93b1a4f
#print axioms GloveAutoBatch_mcp_77148_d93b1a4f.cert_fourfold_B4_m84_7_7_56_56_63_63
#print axioms GloveAutoBatch_mcp_77148_d93b1a4f.cert_fourfold_B4_m86_1_1_44_44_84_84
#print axioms GloveAutoBatch_mcp_77148_d93b1a4f.cert_fourfold_B4_m88_1_1_45_45_86_86
#print axioms GloveAutoBatch_mcp_77148_d93b1a4f.cert_fourfold_B4_m88_2_2_46_46_84_84
#print axioms GloveAutoBatch_mcp_77148_d93b1a4f.cert_vortex_poly_0_d3e46e
#print axioms GloveAutoBatch_mcp_77148_d93b1a4f.cert_vortex_poly_1_830d2f
