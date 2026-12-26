import Mathlib

namespace GloveAutoBatch_mcp_76933_9ea93418

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m14_1_1_8_8_12_12 : ∀ t, t < 14 → Nat.Coprime t 14 → (t * 1) % 14 + (t * 1) % 14 + (t * 8) % 14 + (t * 8) % 14 + (t * 12) % 14 + (t * 12) % 14 = 42 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m14_1_1_9_9_11_11 : ∀ t, t < 14 → Nat.Coprime t 14 → (t * 1) % 14 + (t * 1) % 14 + (t * 9) % 14 + (t * 9) % 14 + (t * 11) % 14 + (t * 11) % 14 = 42 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m16_1_1_9_9_14_14 : ∀ t, t < 16 → Nat.Coprime t 16 → (t * 1) % 16 + (t * 1) % 16 + (t * 9) % 16 + (t * 9) % 16 + (t * 14) % 16 + (t * 14) % 16 = 48 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m16_2_2_10_10_12_12 : ∀ t, t < 16 → Nat.Coprime t 16 → (t * 2) % 16 + (t * 2) % 16 + (t * 10) % 16 + (t * 10) % 16 + (t * 12) % 16 + (t * 12) % 16 = 48 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_ff353b : ((0 : ℚ) < (1 / 1024)) ∧ (((717432205880271 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((717432205880271 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_377e3d : ((0 : ℚ) < (1 / 1024)) ∧ (((1235204476332197 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 10000) : ℚ) ≤ (1 - ((1235204476332197 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_76933_9ea93418
#print axioms GloveAutoBatch_mcp_76933_9ea93418.cert_fourfold_B4_m14_1_1_8_8_12_12
#print axioms GloveAutoBatch_mcp_76933_9ea93418.cert_fourfold_B4_m14_1_1_9_9_11_11
#print axioms GloveAutoBatch_mcp_76933_9ea93418.cert_fourfold_B4_m16_1_1_9_9_14_14
#print axioms GloveAutoBatch_mcp_76933_9ea93418.cert_fourfold_B4_m16_2_2_10_10_12_12
#print axioms GloveAutoBatch_mcp_76933_9ea93418.cert_vortex_poly_0_ff353b
#print axioms GloveAutoBatch_mcp_76933_9ea93418.cert_vortex_poly_1_377e3d
