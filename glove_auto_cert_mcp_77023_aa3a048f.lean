import Mathlib

namespace GloveAutoBatch_mcp_77023_aa3a048f

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m48_4_4_28_28_40_40 : ∀ t, t < 48 → Nat.Coprime t 48 → (t * 4) % 48 + (t * 4) % 48 + (t * 28) % 48 + (t * 28) % 48 + (t * 40) % 48 + (t * 40) % 48 = 144 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m48_4_4_32_32_36_36 : ∀ t, t < 48 → Nat.Coprime t 48 → (t * 4) % 48 + (t * 4) % 48 + (t * 32) % 48 + (t * 32) % 48 + (t * 36) % 48 + (t * 36) % 48 = 144 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m48_6_6_30_30_36_36 : ∀ t, t < 48 → Nat.Coprime t 48 → (t * 6) % 48 + (t * 6) % 48 + (t * 30) % 48 + (t * 30) % 48 + (t * 36) % 48 + (t * 36) % 48 = 144 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m50_1_1_26_26_48_48 : ∀ t, t < 50 → Nat.Coprime t 50 → (t * 1) % 50 + (t * 1) % 50 + (t * 26) % 50 + (t * 26) % 50 + (t * 48) % 50 + (t * 48) % 50 = 150 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_95b12d : ((0 : ℚ) < (1 / 1024)) ∧ (((3200711433064163 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((7 / 100000) : ℚ) ≤ (1 - ((3200711433064163 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_1c1cf4 : ((0 : ℚ) < (1 / 1024)) ∧ (((991654764033263 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 25000) : ℚ) ≤ (1 - ((991654764033263 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77023_aa3a048f
#print axioms GloveAutoBatch_mcp_77023_aa3a048f.cert_fourfold_B4_m48_4_4_28_28_40_40
#print axioms GloveAutoBatch_mcp_77023_aa3a048f.cert_fourfold_B4_m48_4_4_32_32_36_36
#print axioms GloveAutoBatch_mcp_77023_aa3a048f.cert_fourfold_B4_m48_6_6_30_30_36_36
#print axioms GloveAutoBatch_mcp_77023_aa3a048f.cert_fourfold_B4_m50_1_1_26_26_48_48
#print axioms GloveAutoBatch_mcp_77023_aa3a048f.cert_vortex_poly_0_95b12d
#print axioms GloveAutoBatch_mcp_77023_aa3a048f.cert_vortex_poly_1_1c1cf4
