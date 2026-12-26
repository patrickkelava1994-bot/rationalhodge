import Mathlib

namespace GloveAutoBatch_mcp_77049_7bd85b39

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m60_1_1_31_31_58_58 : ∀ t, t < 60 → Nat.Coprime t 60 → (t * 1) % 60 + (t * 1) % 60 + (t * 31) % 60 + (t * 31) % 60 + (t * 58) % 60 + (t * 58) % 60 = 180 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m60_1_1_40_40_49_49 : ∀ t, t < 60 → Nat.Coprime t 60 → (t * 1) % 60 + (t * 1) % 60 + (t * 40) % 60 + (t * 40) % 60 + (t * 49) % 60 + (t * 49) % 60 = 180 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m60_1_1_41_41_48_48 : ∀ t, t < 60 → Nat.Coprime t 60 → (t * 1) % 60 + (t * 1) % 60 + (t * 41) % 60 + (t * 41) % 60 + (t * 48) % 60 + (t * 48) % 60 = 180 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m60_2_2_32_32_56_56 : ∀ t, t < 60 → Nat.Coprime t 60 → (t * 2) % 60 + (t * 2) % 60 + (t * 32) % 60 + (t * 32) % 60 + (t * 56) % 60 + (t * 56) % 60 = 180 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_0c28ad : ((0 : ℚ) < (1 / 1024)) ∧ (((2596967262195679 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 20000) : ℚ) ≤ (1 - ((2596967262195679 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_9daffd : ((0 : ℚ) < (1 / 1024)) ∧ (((4456255509117769 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((9 / 100000) : ℚ) ≤ (1 - ((4456255509117769 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77049_7bd85b39
#print axioms GloveAutoBatch_mcp_77049_7bd85b39.cert_fourfold_B4_m60_1_1_31_31_58_58
#print axioms GloveAutoBatch_mcp_77049_7bd85b39.cert_fourfold_B4_m60_1_1_40_40_49_49
#print axioms GloveAutoBatch_mcp_77049_7bd85b39.cert_fourfold_B4_m60_1_1_41_41_48_48
#print axioms GloveAutoBatch_mcp_77049_7bd85b39.cert_fourfold_B4_m60_2_2_32_32_56_56
#print axioms GloveAutoBatch_mcp_77049_7bd85b39.cert_vortex_poly_0_0c28ad
#print axioms GloveAutoBatch_mcp_77049_7bd85b39.cert_vortex_poly_1_9daffd
