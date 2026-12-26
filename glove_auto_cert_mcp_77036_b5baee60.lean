import Mathlib

namespace GloveAutoBatch_mcp_77036_b5baee60

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m54_3_3_30_30_48_48 : ∀ t, t < 54 → Nat.Coprime t 54 → (t * 3) % 54 + (t * 3) % 54 + (t * 30) % 54 + (t * 30) % 54 + (t * 48) % 54 + (t * 48) % 54 = 162 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m54_3_3_36_36_42_42 : ∀ t, t < 54 → Nat.Coprime t 54 → (t * 3) % 54 + (t * 3) % 54 + (t * 36) % 54 + (t * 36) % 54 + (t * 42) % 54 + (t * 42) % 54 = 162 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m56_1_1_29_29_54_54 : ∀ t, t < 56 → Nat.Coprime t 56 → (t * 1) % 56 + (t * 1) % 56 + (t * 29) % 56 + (t * 29) % 56 + (t * 54) % 56 + (t * 54) % 56 = 168 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m56_2_2_30_30_52_52 : ∀ t, t < 56 → Nat.Coprime t 56 → (t * 2) % 56 + (t * 2) % 56 + (t * 30) % 56 + (t * 30) % 56 + (t * 52) % 56 + (t * 52) % 56 = 168 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_2e2953 : ((0 : ℚ) < (1 / 1024)) ∧ (((55880321477383 / 2147483648000000) : ℚ) < 1 / 2) ∧ (((3 / 50000) : ℚ) ≤ (1 - ((55880321477383 / 2147483648000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_5d48af : ((0 : ℚ) < (1 / 1024)) ∧ (((3298389130457559 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((9 / 100000) : ℚ) ≤ (1 - ((3298389130457559 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77036_b5baee60
#print axioms GloveAutoBatch_mcp_77036_b5baee60.cert_fourfold_B4_m54_3_3_30_30_48_48
#print axioms GloveAutoBatch_mcp_77036_b5baee60.cert_fourfold_B4_m54_3_3_36_36_42_42
#print axioms GloveAutoBatch_mcp_77036_b5baee60.cert_fourfold_B4_m56_1_1_29_29_54_54
#print axioms GloveAutoBatch_mcp_77036_b5baee60.cert_fourfold_B4_m56_2_2_30_30_52_52
#print axioms GloveAutoBatch_mcp_77036_b5baee60.cert_vortex_poly_0_2e2953
#print axioms GloveAutoBatch_mcp_77036_b5baee60.cert_vortex_poly_1_5d48af
