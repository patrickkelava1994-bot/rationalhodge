import Mathlib

namespace GloveAutoBatch_mcp_77068_4b6a3bb7

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m60_6_6_36_36_48_48 : ∀ t, t < 60 → Nat.Coprime t 60 → (t * 6) % 60 + (t * 6) % 60 + (t * 36) % 60 + (t * 36) % 60 + (t * 48) % 60 + (t * 48) % 60 = 180 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m62_1_1_32_32_60_60 : ∀ t, t < 62 → Nat.Coprime t 62 → (t * 1) % 62 + (t * 1) % 62 + (t * 32) % 62 + (t * 32) % 62 + (t * 60) % 62 + (t * 60) % 62 = 186 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m64_1_1_33_33_62_62 : ∀ t, t < 64 → Nat.Coprime t 64 → (t * 1) % 64 + (t * 1) % 64 + (t * 33) % 64 + (t * 33) % 64 + (t * 62) % 64 + (t * 62) % 64 = 192 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m64_2_2_34_34_60_60 : ∀ t, t < 64 → Nat.Coprime t 64 → (t * 2) % 64 + (t * 2) % 64 + (t * 34) % 64 + (t * 34) % 64 + (t * 60) % 64 + (t * 60) % 64 = 192 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_7f7b2f : ((0 : ℚ) < (1 / 1024)) ∧ (((4622799641776717 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((7 / 100000) : ℚ) ≤ (1 - ((4622799641776717 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_87a376 : ((0 : ℚ) < (1 / 1024)) ∧ (((1978592955607479 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((3 / 20000) : ℚ) ≤ (1 - ((1978592955607479 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77068_4b6a3bb7
#print axioms GloveAutoBatch_mcp_77068_4b6a3bb7.cert_fourfold_B4_m60_6_6_36_36_48_48
#print axioms GloveAutoBatch_mcp_77068_4b6a3bb7.cert_fourfold_B4_m62_1_1_32_32_60_60
#print axioms GloveAutoBatch_mcp_77068_4b6a3bb7.cert_fourfold_B4_m64_1_1_33_33_62_62
#print axioms GloveAutoBatch_mcp_77068_4b6a3bb7.cert_fourfold_B4_m64_2_2_34_34_60_60
#print axioms GloveAutoBatch_mcp_77068_4b6a3bb7.cert_vortex_poly_0_7f7b2f
#print axioms GloveAutoBatch_mcp_77068_4b6a3bb7.cert_vortex_poly_1_87a376
