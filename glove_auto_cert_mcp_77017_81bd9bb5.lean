import Mathlib

namespace GloveAutoBatch_mcp_77017_81bd9bb5

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m48_2_2_26_26_44_44 : ∀ t, t < 48 → Nat.Coprime t 48 → (t * 2) % 48 + (t * 2) % 48 + (t * 26) % 48 + (t * 26) % 48 + (t * 44) % 48 + (t * 44) % 48 = 144 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m48_2_2_32_32_38_38 : ∀ t, t < 48 → Nat.Coprime t 48 → (t * 2) % 48 + (t * 2) % 48 + (t * 32) % 48 + (t * 32) % 48 + (t * 38) % 48 + (t * 38) % 48 = 144 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m48_2_2_34_34_36_36 : ∀ t, t < 48 → Nat.Coprime t 48 → (t * 2) % 48 + (t * 2) % 48 + (t * 34) % 48 + (t * 34) % 48 + (t * 36) % 48 + (t * 36) % 48 = 144 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m48_3_3_27_27_42_42 : ∀ t, t < 48 → Nat.Coprime t 48 → (t * 3) % 48 + (t * 3) % 48 + (t * 27) % 48 + (t * 27) % 48 + (t * 42) % 48 + (t * 42) % 48 = 144 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_69ebcf : ((0 : ℚ) < (1 / 1024)) ∧ (((45944906389579 / 5368709120000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((45944906389579 / 5368709120000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_392a44 : ((0 : ℚ) < (1 / 1024)) ∧ (((3822879879250943 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((3822879879250943 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77017_81bd9bb5
#print axioms GloveAutoBatch_mcp_77017_81bd9bb5.cert_fourfold_B4_m48_2_2_26_26_44_44
#print axioms GloveAutoBatch_mcp_77017_81bd9bb5.cert_fourfold_B4_m48_2_2_32_32_38_38
#print axioms GloveAutoBatch_mcp_77017_81bd9bb5.cert_fourfold_B4_m48_2_2_34_34_36_36
#print axioms GloveAutoBatch_mcp_77017_81bd9bb5.cert_fourfold_B4_m48_3_3_27_27_42_42
#print axioms GloveAutoBatch_mcp_77017_81bd9bb5.cert_vortex_poly_0_69ebcf
#print axioms GloveAutoBatch_mcp_77017_81bd9bb5.cert_vortex_poly_1_392a44
