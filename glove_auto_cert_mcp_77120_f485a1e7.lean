import Mathlib

namespace GloveAutoBatch_mcp_77120_f485a1e7

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m80_4_4_44_44_72_72 : ∀ t, t < 80 → Nat.Coprime t 80 → (t * 4) % 80 + (t * 4) % 80 + (t * 44) % 80 + (t * 44) % 80 + (t * 72) % 80 + (t * 72) % 80 = 240 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m80_4_4_48_48_68_68 : ∀ t, t < 80 → Nat.Coprime t 80 → (t * 4) % 80 + (t * 4) % 80 + (t * 48) % 80 + (t * 48) % 80 + (t * 68) % 80 + (t * 68) % 80 = 240 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m80_5_5_45_45_70_70 : ∀ t, t < 80 → Nat.Coprime t 80 → (t * 5) % 80 + (t * 5) % 80 + (t * 45) % 80 + (t * 45) % 80 + (t * 70) % 80 + (t * 70) % 80 = 240 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m80_8_8_48_48_64_64 : ∀ t, t < 80 → Nat.Coprime t 80 → (t * 8) % 80 + (t * 8) % 80 + (t * 48) % 80 + (t * 48) % 80 + (t * 64) % 80 + (t * 64) % 80 = 240 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_66416f : ((0 : ℚ) < (1 / 1024)) ∧ (((2422476322254333 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((2422476322254333 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_7ea413 : ((0 : ℚ) < (1 / 1024)) ∧ (((664859566751851 / 26843545600000000) : ℚ) < 1 / 2) ∧ (((7 / 100000) : ℚ) ≤ (1 - ((664859566751851 / 26843545600000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77120_f485a1e7
#print axioms GloveAutoBatch_mcp_77120_f485a1e7.cert_fourfold_B4_m80_4_4_44_44_72_72
#print axioms GloveAutoBatch_mcp_77120_f485a1e7.cert_fourfold_B4_m80_4_4_48_48_68_68
#print axioms GloveAutoBatch_mcp_77120_f485a1e7.cert_fourfold_B4_m80_5_5_45_45_70_70
#print axioms GloveAutoBatch_mcp_77120_f485a1e7.cert_fourfold_B4_m80_8_8_48_48_64_64
#print axioms GloveAutoBatch_mcp_77120_f485a1e7.cert_vortex_poly_0_66416f
#print axioms GloveAutoBatch_mcp_77120_f485a1e7.cert_vortex_poly_1_7ea413
