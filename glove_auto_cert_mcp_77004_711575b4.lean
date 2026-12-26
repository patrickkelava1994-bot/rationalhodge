import Mathlib

namespace GloveAutoBatch_mcp_77004_711575b4

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m42_1_1_29_29_33_33 : ∀ t, t < 42 → Nat.Coprime t 42 → (t * 1) % 42 + (t * 1) % 42 + (t * 29) % 42 + (t * 29) % 42 + (t * 33) % 42 + (t * 33) % 42 = 126 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m42_1_1_30_30_32_32 : ∀ t, t < 42 → Nat.Coprime t 42 → (t * 1) % 42 + (t * 1) % 42 + (t * 30) % 42 + (t * 30) % 42 + (t * 32) % 42 + (t * 32) % 42 = 126 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m42_3_3_24_24_36_36 : ∀ t, t < 42 → Nat.Coprime t 42 → (t * 3) % 42 + (t * 3) % 42 + (t * 24) % 42 + (t * 24) % 42 + (t * 36) % 42 + (t * 36) % 42 = 126 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m42_3_3_27_27_33_33 : ∀ t, t < 42 → Nat.Coprime t 42 → (t * 3) % 42 + (t * 3) % 42 + (t * 27) % 42 + (t * 27) % 42 + (t * 33) % 42 + (t * 33) % 42 = 126 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_1d0ef8 : ((0 : ℚ) < (1 / 1024)) ∧ (((1636142703667719 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((1636142703667719 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_35dbca : ((0 : ℚ) < (1 / 1024)) ∧ (((149441076411349 / 13421772800000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((149441076411349 / 13421772800000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77004_711575b4
#print axioms GloveAutoBatch_mcp_77004_711575b4.cert_fourfold_B4_m42_1_1_29_29_33_33
#print axioms GloveAutoBatch_mcp_77004_711575b4.cert_fourfold_B4_m42_1_1_30_30_32_32
#print axioms GloveAutoBatch_mcp_77004_711575b4.cert_fourfold_B4_m42_3_3_24_24_36_36
#print axioms GloveAutoBatch_mcp_77004_711575b4.cert_fourfold_B4_m42_3_3_27_27_33_33
#print axioms GloveAutoBatch_mcp_77004_711575b4.cert_vortex_poly_0_1d0ef8
#print axioms GloveAutoBatch_mcp_77004_711575b4.cert_vortex_poly_1_35dbca
