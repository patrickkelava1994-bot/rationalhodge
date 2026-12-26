import Mathlib

namespace GloveAutoBatch_mcp_77042_24cf2910

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m56_4_4_32_32_48_48 : ∀ t, t < 56 → Nat.Coprime t 56 → (t * 4) % 56 + (t * 4) % 56 + (t * 32) % 56 + (t * 32) % 56 + (t * 48) % 56 + (t * 48) % 56 = 168 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m56_4_4_36_36_44_44 : ∀ t, t < 56 → Nat.Coprime t 56 → (t * 4) % 56 + (t * 4) % 56 + (t * 36) % 56 + (t * 36) % 56 + (t * 44) % 56 + (t * 44) % 56 = 168 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m56_7_7_35_35_42_42 : ∀ t, t < 56 → Nat.Coprime t 56 → (t * 7) % 56 + (t * 7) % 56 + (t * 35) % 56 + (t * 35) % 56 + (t * 42) % 56 + (t * 42) % 56 = 168 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m58_1_1_30_30_56_56 : ∀ t, t < 58 → Nat.Coprime t 58 → (t * 1) % 58 + (t * 1) % 58 + (t * 30) % 58 + (t * 30) % 58 + (t * 56) % 58 + (t * 56) % 58 = 174 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_12d74a : ((0 : ℚ) < (1 / 1024)) ∧ (((26811091375431 / 3355443200000000) : ℚ) < 1 / 2) ∧ (((3 / 20000) : ℚ) ≤ (1 - ((26811091375431 / 3355443200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_f6031f : ((0 : ℚ) < (1 / 1024)) ∧ (((2426464778829437 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((2426464778829437 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77042_24cf2910
#print axioms GloveAutoBatch_mcp_77042_24cf2910.cert_fourfold_B4_m56_4_4_32_32_48_48
#print axioms GloveAutoBatch_mcp_77042_24cf2910.cert_fourfold_B4_m56_4_4_36_36_44_44
#print axioms GloveAutoBatch_mcp_77042_24cf2910.cert_fourfold_B4_m56_7_7_35_35_42_42
#print axioms GloveAutoBatch_mcp_77042_24cf2910.cert_fourfold_B4_m58_1_1_30_30_56_56
#print axioms GloveAutoBatch_mcp_77042_24cf2910.cert_vortex_poly_0_12d74a
#print axioms GloveAutoBatch_mcp_77042_24cf2910.cert_vortex_poly_1_f6031f
