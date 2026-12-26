import Mathlib

namespace GloveAutoBatch_mcp_77062_e105262e

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m60_3_3_36_36_51_51 : ∀ t, t < 60 → Nat.Coprime t 60 → (t * 3) % 60 + (t * 3) % 60 + (t * 36) % 60 + (t * 36) % 60 + (t * 51) % 60 + (t * 51) % 60 = 180 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m60_4_4_42_42_44_44 : ∀ t, t < 60 → Nat.Coprime t 60 → (t * 4) % 60 + (t * 4) % 60 + (t * 42) % 60 + (t * 42) % 60 + (t * 44) % 60 + (t * 44) % 60 = 180 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m60_5_5_35_35_50_50 : ∀ t, t < 60 → Nat.Coprime t 60 → (t * 5) % 60 + (t * 5) % 60 + (t * 35) % 60 + (t * 35) % 60 + (t * 50) % 60 + (t * 50) % 60 = 180 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m60_5_5_40_40_45_45 : ∀ t, t < 60 → Nat.Coprime t 60 → (t * 5) % 60 + (t * 5) % 60 + (t * 40) % 60 + (t * 40) % 60 + (t * 45) % 60 + (t * 45) % 60 = 180 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_05a442 : ((0 : ℚ) < (1 / 1024)) ∧ (((1174823106909301 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 25000) : ℚ) ≤ (1 - ((1174823106909301 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_bc3d20 : ((0 : ℚ) < (1 / 1024)) ∧ (((3177894675859423 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((9 / 50000) : ℚ) ≤ (1 - ((3177894675859423 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77062_e105262e
#print axioms GloveAutoBatch_mcp_77062_e105262e.cert_fourfold_B4_m60_3_3_36_36_51_51
#print axioms GloveAutoBatch_mcp_77062_e105262e.cert_fourfold_B4_m60_4_4_42_42_44_44
#print axioms GloveAutoBatch_mcp_77062_e105262e.cert_fourfold_B4_m60_5_5_35_35_50_50
#print axioms GloveAutoBatch_mcp_77062_e105262e.cert_fourfold_B4_m60_5_5_40_40_45_45
#print axioms GloveAutoBatch_mcp_77062_e105262e.cert_vortex_poly_0_05a442
#print axioms GloveAutoBatch_mcp_77062_e105262e.cert_vortex_poly_1_bc3d20
