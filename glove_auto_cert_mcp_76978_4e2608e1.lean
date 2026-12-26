import Mathlib

namespace GloveAutoBatch_mcp_76978_4e2608e1

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m32_4_4_20_20_24_24 : ∀ t, t < 32 → Nat.Coprime t 32 → (t * 4) % 32 + (t * 4) % 32 + (t * 20) % 32 + (t * 20) % 32 + (t * 24) % 32 + (t * 24) % 32 = 96 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m34_1_1_18_18_32_32 : ∀ t, t < 34 → Nat.Coprime t 34 → (t * 1) % 34 + (t * 1) % 34 + (t * 18) % 34 + (t * 18) % 34 + (t * 32) % 34 + (t * 32) % 34 = 102 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m36_1_1_19_19_34_34 : ∀ t, t < 36 → Nat.Coprime t 36 → (t * 1) % 36 + (t * 1) % 36 + (t * 19) % 36 + (t * 19) % 36 + (t * 34) % 36 + (t * 34) % 36 = 108 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m36_2_2_20_20_32_32 : ∀ t, t < 36 → Nat.Coprime t 36 → (t * 2) % 36 + (t * 2) % 36 + (t * 20) % 36 + (t * 20) % 36 + (t * 32) % 36 + (t * 32) % 36 = 108 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_d9b6c9 : ((0 : ℚ) < (1 / 1024)) ∧ (((989631606253149 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((7 / 50000) : ℚ) ≤ (1 - ((989631606253149 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_737da7 : ((0 : ℚ) < (1 / 1024)) ∧ (((902693057615807 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((1 / 25000) : ℚ) ≤ (1 - ((902693057615807 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_76978_4e2608e1
#print axioms GloveAutoBatch_mcp_76978_4e2608e1.cert_fourfold_B4_m32_4_4_20_20_24_24
#print axioms GloveAutoBatch_mcp_76978_4e2608e1.cert_fourfold_B4_m34_1_1_18_18_32_32
#print axioms GloveAutoBatch_mcp_76978_4e2608e1.cert_fourfold_B4_m36_1_1_19_19_34_34
#print axioms GloveAutoBatch_mcp_76978_4e2608e1.cert_fourfold_B4_m36_2_2_20_20_32_32
#print axioms GloveAutoBatch_mcp_76978_4e2608e1.cert_vortex_poly_0_d9b6c9
#print axioms GloveAutoBatch_mcp_76978_4e2608e1.cert_vortex_poly_1_737da7
