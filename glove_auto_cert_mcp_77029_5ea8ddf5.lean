import Mathlib

namespace GloveAutoBatch_mcp_77029_5ea8ddf5

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m50_5_5_30_30_40_40 : ∀ t, t < 50 → Nat.Coprime t 50 → (t * 5) % 50 + (t * 5) % 50 + (t * 30) % 50 + (t * 30) % 50 + (t * 40) % 50 + (t * 40) % 50 = 150 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m52_1_1_27_27_50_50 : ∀ t, t < 52 → Nat.Coprime t 52 → (t * 1) % 52 + (t * 1) % 52 + (t * 27) % 52 + (t * 27) % 52 + (t * 50) % 52 + (t * 50) % 52 = 156 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m52_2_2_28_28_48_48 : ∀ t, t < 52 → Nat.Coprime t 52 → (t * 2) % 52 + (t * 2) % 52 + (t * 28) % 52 + (t * 28) % 52 + (t * 48) % 52 + (t * 48) % 52 = 156 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m54_1_1_28_28_52_52 : ∀ t, t < 54 → Nat.Coprime t 54 → (t * 1) % 54 + (t * 1) % 54 + (t * 28) % 54 + (t * 28) % 54 + (t * 52) % 54 + (t * 52) % 54 = 162 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_bd22d8 : ((0 : ℚ) < (1 / 1024)) ∧ (((1099940634665623 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((1099940634665623 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_d052f3 : ((0 : ℚ) < (1 / 1024)) ∧ (((977229775947979 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((1 / 12500) : ℚ) ≤ (1 - ((977229775947979 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77029_5ea8ddf5
#print axioms GloveAutoBatch_mcp_77029_5ea8ddf5.cert_fourfold_B4_m50_5_5_30_30_40_40
#print axioms GloveAutoBatch_mcp_77029_5ea8ddf5.cert_fourfold_B4_m52_1_1_27_27_50_50
#print axioms GloveAutoBatch_mcp_77029_5ea8ddf5.cert_fourfold_B4_m52_2_2_28_28_48_48
#print axioms GloveAutoBatch_mcp_77029_5ea8ddf5.cert_fourfold_B4_m54_1_1_28_28_52_52
#print axioms GloveAutoBatch_mcp_77029_5ea8ddf5.cert_vortex_poly_0_bd22d8
#print axioms GloveAutoBatch_mcp_77029_5ea8ddf5.cert_vortex_poly_1_d052f3
