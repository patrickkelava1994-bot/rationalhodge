import Mathlib

namespace GloveAutoBatch_mcp_76985_901998b1

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m36_2_2_24_24_28_28 : ∀ t, t < 36 → Nat.Coprime t 36 → (t * 2) % 36 + (t * 2) % 36 + (t * 24) % 36 + (t * 24) % 36 + (t * 28) % 36 + (t * 28) % 36 = 108 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m36_3_3_21_21_30_30 : ∀ t, t < 36 → Nat.Coprime t 36 → (t * 3) % 36 + (t * 3) % 36 + (t * 21) % 36 + (t * 21) % 36 + (t * 30) % 36 + (t * 30) % 36 = 108 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m36_3_3_24_24_27_27 : ∀ t, t < 36 → Nat.Coprime t 36 → (t * 3) % 36 + (t * 3) % 36 + (t * 24) % 36 + (t * 24) % 36 + (t * 27) % 36 + (t * 27) % 36 = 108 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m38_1_1_20_20_36_36 : ∀ t, t < 38 → Nat.Coprime t 38 → (t * 1) % 38 + (t * 1) % 38 + (t * 20) % 38 + (t * 20) % 38 + (t * 36) % 38 + (t * 36) % 38 = 114 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_94c67a : ((0 : ℚ) < (1 / 1024)) ∧ (((149892727396427 / 6710886400000000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((149892727396427 / 6710886400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_3c4b26 : ((0 : ℚ) < (1 / 1024)) ∧ (((62662213754901 / 2147483648000000) : ℚ) < 1 / 2) ∧ (((7 / 100000) : ℚ) ≤ (1 - ((62662213754901 / 2147483648000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_76985_901998b1
#print axioms GloveAutoBatch_mcp_76985_901998b1.cert_fourfold_B4_m36_2_2_24_24_28_28
#print axioms GloveAutoBatch_mcp_76985_901998b1.cert_fourfold_B4_m36_3_3_21_21_30_30
#print axioms GloveAutoBatch_mcp_76985_901998b1.cert_fourfold_B4_m36_3_3_24_24_27_27
#print axioms GloveAutoBatch_mcp_76985_901998b1.cert_fourfold_B4_m38_1_1_20_20_36_36
#print axioms GloveAutoBatch_mcp_76985_901998b1.cert_vortex_poly_0_94c67a
#print axioms GloveAutoBatch_mcp_76985_901998b1.cert_vortex_poly_1_3c4b26
