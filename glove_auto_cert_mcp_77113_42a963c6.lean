import Mathlib

namespace GloveAutoBatch_mcp_77113_42a963c6

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m78_1_1_55_55_61_61 : ∀ t, t < 78 → Nat.Coprime t 78 → (t * 1) % 78 + (t * 1) % 78 + (t * 55) % 78 + (t * 55) % 78 + (t * 61) % 78 + (t * 61) % 78 = 234 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m78_3_3_42_42_72_72 : ∀ t, t < 78 → Nat.Coprime t 78 → (t * 3) % 78 + (t * 3) % 78 + (t * 42) % 78 + (t * 42) % 78 + (t * 72) % 78 + (t * 72) % 78 = 234 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m80_1_1_41_41_78_78 : ∀ t, t < 80 → Nat.Coprime t 80 → (t * 1) % 80 + (t * 1) % 80 + (t * 41) % 80 + (t * 41) % 80 + (t * 78) % 80 + (t * 78) % 80 = 240 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m80_2_2_42_42_76_76 : ∀ t, t < 80 → Nat.Coprime t 80 → (t * 2) % 80 + (t * 2) % 80 + (t * 42) % 80 + (t * 42) % 80 + (t * 76) % 80 + (t * 76) % 80 = 240 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_738848 : ((0 : ℚ) < (1 / 1024)) ∧ (((1013895393646699 / 26843545600000000) : ℚ) < 1 / 2) ∧ (((7 / 100000) : ℚ) ≤ (1 - ((1013895393646699 / 26843545600000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_874416 : ((0 : ℚ) < (1 / 1024)) ∧ (((239831447926473 / 6710886400000000) : ℚ) < 1 / 2) ∧ (((7 / 50000) : ℚ) ≤ (1 - ((239831447926473 / 6710886400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77113_42a963c6
#print axioms GloveAutoBatch_mcp_77113_42a963c6.cert_fourfold_B4_m78_1_1_55_55_61_61
#print axioms GloveAutoBatch_mcp_77113_42a963c6.cert_fourfold_B4_m78_3_3_42_42_72_72
#print axioms GloveAutoBatch_mcp_77113_42a963c6.cert_fourfold_B4_m80_1_1_41_41_78_78
#print axioms GloveAutoBatch_mcp_77113_42a963c6.cert_fourfold_B4_m80_2_2_42_42_76_76
#print axioms GloveAutoBatch_mcp_77113_42a963c6.cert_vortex_poly_0_738848
#print axioms GloveAutoBatch_mcp_77113_42a963c6.cert_vortex_poly_1_874416
