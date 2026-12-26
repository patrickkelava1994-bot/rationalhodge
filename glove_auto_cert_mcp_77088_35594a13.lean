import Mathlib

namespace GloveAutoBatch_mcp_77088_35594a13

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m70_5_5_45_45_55_55 : ∀ t, t < 70 → Nat.Coprime t 70 → (t * 5) % 70 + (t * 5) % 70 + (t * 45) % 70 + (t * 45) % 70 + (t * 55) % 70 + (t * 55) % 70 = 210 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m70_7_7_42_42_56_56 : ∀ t, t < 70 → Nat.Coprime t 70 → (t * 7) % 70 + (t * 7) % 70 + (t * 42) % 70 + (t * 42) % 70 + (t * 56) % 70 + (t * 56) % 70 = 210 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m72_1_1_37_37_70_70 : ∀ t, t < 72 → Nat.Coprime t 72 → (t * 1) % 72 + (t * 1) % 72 + (t * 37) % 72 + (t * 37) % 72 + (t * 70) % 72 + (t * 70) % 72 = 216 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m72_2_2_38_38_68_68 : ∀ t, t < 72 → Nat.Coprime t 72 → (t * 2) % 72 + (t * 2) % 72 + (t * 38) % 72 + (t * 38) % 72 + (t * 68) % 72 + (t * 68) % 72 = 216 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_4932d3 : ((0 : ℚ) < (1 / 1024)) ∧ (((676455382964701 / 26843545600000000) : ℚ) < 1 / 2) ∧ (((1 / 10000) : ℚ) ≤ (1 - ((676455382964701 / 26843545600000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_d41438 : ((0 : ℚ) < (1 / 1024)) ∧ (((2126880669085373 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((2126880669085373 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77088_35594a13
#print axioms GloveAutoBatch_mcp_77088_35594a13.cert_fourfold_B4_m70_5_5_45_45_55_55
#print axioms GloveAutoBatch_mcp_77088_35594a13.cert_fourfold_B4_m70_7_7_42_42_56_56
#print axioms GloveAutoBatch_mcp_77088_35594a13.cert_fourfold_B4_m72_1_1_37_37_70_70
#print axioms GloveAutoBatch_mcp_77088_35594a13.cert_fourfold_B4_m72_2_2_38_38_68_68
#print axioms GloveAutoBatch_mcp_77088_35594a13.cert_vortex_poly_0_4932d3
#print axioms GloveAutoBatch_mcp_77088_35594a13.cert_vortex_poly_1_d41438
