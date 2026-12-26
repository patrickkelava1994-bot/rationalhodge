import Mathlib

namespace GloveAutoBatch_mcp_77126_156afc6e

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m80_10_10_50_50_60_60 : ∀ t, t < 80 → Nat.Coprime t 80 → (t * 10) % 80 + (t * 10) % 80 + (t * 50) % 80 + (t * 50) % 80 + (t * 60) % 80 + (t * 60) % 80 = 240 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m82_1_1_42_42_80_80 : ∀ t, t < 82 → Nat.Coprime t 82 → (t * 1) % 82 + (t * 1) % 82 + (t * 42) % 82 + (t * 42) % 82 + (t * 80) % 82 + (t * 80) % 82 = 246 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m84_1_1_43_43_82_82 : ∀ t, t < 84 → Nat.Coprime t 84 → (t * 1) % 84 + (t * 1) % 84 + (t * 43) % 84 + (t * 43) % 84 + (t * 82) % 84 + (t * 82) % 84 = 252 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m84_2_2_44_44_80_80 : ∀ t, t < 84 → Nat.Coprime t 84 → (t * 2) % 84 + (t * 2) % 84 + (t * 44) % 84 + (t * 44) % 84 + (t * 80) % 84 + (t * 80) % 84 = 252 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_5d59b5 : ((0 : ℚ) < (1 / 1024)) ∧ (((2177740680185609 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((9 / 100000) : ℚ) ≤ (1 - ((2177740680185609 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_7a7276 : ((0 : ℚ) < (1 / 1024)) ∧ (((4397997365056951 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((3 / 20000) : ℚ) ≤ (1 - ((4397997365056951 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77126_156afc6e
#print axioms GloveAutoBatch_mcp_77126_156afc6e.cert_fourfold_B4_m80_10_10_50_50_60_60
#print axioms GloveAutoBatch_mcp_77126_156afc6e.cert_fourfold_B4_m82_1_1_42_42_80_80
#print axioms GloveAutoBatch_mcp_77126_156afc6e.cert_fourfold_B4_m84_1_1_43_43_82_82
#print axioms GloveAutoBatch_mcp_77126_156afc6e.cert_fourfold_B4_m84_2_2_44_44_80_80
#print axioms GloveAutoBatch_mcp_77126_156afc6e.cert_vortex_poly_0_5d59b5
#print axioms GloveAutoBatch_mcp_77126_156afc6e.cert_vortex_poly_1_7a7276
