import Mathlib

namespace GloveAutoBatch_mcp_77101_4fa73ce1

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m72_4_4_48_48_56_56 : ∀ t, t < 72 → Nat.Coprime t 72 → (t * 4) % 72 + (t * 4) % 72 + (t * 48) % 72 + (t * 48) % 72 + (t * 56) % 72 + (t * 56) % 72 = 216 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m72_6_6_42_42_60_60 : ∀ t, t < 72 → Nat.Coprime t 72 → (t * 6) % 72 + (t * 6) % 72 + (t * 42) % 72 + (t * 42) % 72 + (t * 60) % 72 + (t * 60) % 72 = 216 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m72_6_6_48_48_54_54 : ∀ t, t < 72 → Nat.Coprime t 72 → (t * 6) % 72 + (t * 6) % 72 + (t * 48) % 72 + (t * 48) % 72 + (t * 54) % 72 + (t * 54) % 72 = 216 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m72_9_9_45_45_54_54 : ∀ t, t < 72 → Nat.Coprime t 72 → (t * 9) % 72 + (t * 9) % 72 + (t * 45) % 72 + (t * 45) % 72 + (t * 54) % 72 + (t * 54) % 72 = 216 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_e5d135 : ((0 : ℚ) < (1 / 1024)) ∧ (((2882807047810771 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 25000) : ℚ) ≤ (1 - ((2882807047810771 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_5f5793 : ((0 : ℚ) < (1 / 1024)) ∧ (((37230542599361 / 858993459200000) : ℚ) < 1 / 2) ∧ (((3 / 50000) : ℚ) ≤ (1 - ((37230542599361 / 858993459200000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77101_4fa73ce1
#print axioms GloveAutoBatch_mcp_77101_4fa73ce1.cert_fourfold_B4_m72_4_4_48_48_56_56
#print axioms GloveAutoBatch_mcp_77101_4fa73ce1.cert_fourfold_B4_m72_6_6_42_42_60_60
#print axioms GloveAutoBatch_mcp_77101_4fa73ce1.cert_fourfold_B4_m72_6_6_48_48_54_54
#print axioms GloveAutoBatch_mcp_77101_4fa73ce1.cert_fourfold_B4_m72_9_9_45_45_54_54
#print axioms GloveAutoBatch_mcp_77101_4fa73ce1.cert_vortex_poly_0_e5d135
#print axioms GloveAutoBatch_mcp_77101_4fa73ce1.cert_vortex_poly_1_5f5793
