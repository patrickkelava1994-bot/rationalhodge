import Mathlib

namespace GloveAutoBatch_mcp_76965_51ddf218

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m30_1_1_16_16_28_28 : ∀ t, t < 30 → Nat.Coprime t 30 → (t * 1) % 30 + (t * 1) % 30 + (t * 16) % 30 + (t * 16) % 30 + (t * 28) % 30 + (t * 28) % 30 = 90 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m30_1_1_17_17_27_27 : ∀ t, t < 30 → Nat.Coprime t 30 → (t * 1) % 30 + (t * 1) % 30 + (t * 17) % 30 + (t * 17) % 30 + (t * 27) % 30 + (t * 27) % 30 = 90 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m30_1_1_19_19_25_25 : ∀ t, t < 30 → Nat.Coprime t 30 → (t * 1) % 30 + (t * 1) % 30 + (t * 19) % 30 + (t * 19) % 30 + (t * 25) % 30 + (t * 25) % 30 = 90 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m30_1_1_20_20_24_24 : ∀ t, t < 30 → Nat.Coprime t 30 → (t * 1) % 30 + (t * 1) % 30 + (t * 20) % 30 + (t * 20) % 30 + (t * 24) % 30 + (t * 24) % 30 = 90 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_87e884 : ((0 : ℚ) < (1 / 1024)) ∧ (((166185412231069 / 21474836480000000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((166185412231069 / 21474836480000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_dc0fdc : ((0 : ℚ) < (1 / 1024)) ∧ (((76111263852281 / 21474836480000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((76111263852281 / 21474836480000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_76965_51ddf218
#print axioms GloveAutoBatch_mcp_76965_51ddf218.cert_fourfold_B4_m30_1_1_16_16_28_28
#print axioms GloveAutoBatch_mcp_76965_51ddf218.cert_fourfold_B4_m30_1_1_17_17_27_27
#print axioms GloveAutoBatch_mcp_76965_51ddf218.cert_fourfold_B4_m30_1_1_19_19_25_25
#print axioms GloveAutoBatch_mcp_76965_51ddf218.cert_fourfold_B4_m30_1_1_20_20_24_24
#print axioms GloveAutoBatch_mcp_76965_51ddf218.cert_vortex_poly_0_87e884
#print axioms GloveAutoBatch_mcp_76965_51ddf218.cert_vortex_poly_1_dc0fdc
