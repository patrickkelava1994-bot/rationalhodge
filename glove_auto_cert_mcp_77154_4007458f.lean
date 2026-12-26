import Mathlib

namespace GloveAutoBatch_mcp_77154_4007458f

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m88_4_4_48_48_80_80 : ∀ t, t < 88 → Nat.Coprime t 88 → (t * 4) % 88 + (t * 4) % 88 + (t * 48) % 88 + (t * 48) % 88 + (t * 80) % 88 + (t * 80) % 88 = 264 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m88_11_11_55_55_66_66 : ∀ t, t < 88 → Nat.Coprime t 88 → (t * 11) % 88 + (t * 11) % 88 + (t * 55) % 88 + (t * 55) % 88 + (t * 66) % 88 + (t * 66) % 88 = 264 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m90_1_1_46_46_88_88 : ∀ t, t < 90 → Nat.Coprime t 90 → (t * 1) % 90 + (t * 1) % 90 + (t * 46) % 90 + (t * 46) % 90 + (t * 88) % 90 + (t * 88) % 90 = 270 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m90_3_3_48_48_84_84 : ∀ t, t < 90 → Nat.Coprime t 90 → (t * 3) % 90 + (t * 3) % 90 + (t * 48) % 90 + (t * 48) % 90 + (t * 84) % 90 + (t * 84) % 90 = 270 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_0ce9c6 : ((0 : ℚ) < (1 / 1024)) ∧ (((3540031732457327 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((3 / 20000) : ℚ) ≤ (1 - ((3540031732457327 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_5c8df9 : ((0 : ℚ) < (1 / 1024)) ∧ (((446302966293461 / 13421772800000000) : ℚ) < 1 / 2) ∧ (((17 / 100000) : ℚ) ≤ (1 - ((446302966293461 / 13421772800000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77154_4007458f
#print axioms GloveAutoBatch_mcp_77154_4007458f.cert_fourfold_B4_m88_4_4_48_48_80_80
#print axioms GloveAutoBatch_mcp_77154_4007458f.cert_fourfold_B4_m88_11_11_55_55_66_66
#print axioms GloveAutoBatch_mcp_77154_4007458f.cert_fourfold_B4_m90_1_1_46_46_88_88
#print axioms GloveAutoBatch_mcp_77154_4007458f.cert_fourfold_B4_m90_3_3_48_48_84_84
#print axioms GloveAutoBatch_mcp_77154_4007458f.cert_vortex_poly_0_0ce9c6
#print axioms GloveAutoBatch_mcp_77154_4007458f.cert_vortex_poly_1_5c8df9
