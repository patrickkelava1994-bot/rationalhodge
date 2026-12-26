import Mathlib

namespace GloveAutoBatch_mcp_76998_268fa188

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m40_5_5_25_25_30_30 : ∀ t, t < 40 → Nat.Coprime t 40 → (t * 5) % 40 + (t * 5) % 40 + (t * 25) % 40 + (t * 25) % 40 + (t * 30) % 40 + (t * 30) % 40 = 120 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m42_1_1_22_22_40_40 : ∀ t, t < 42 → Nat.Coprime t 42 → (t * 1) % 42 + (t * 1) % 42 + (t * 22) % 42 + (t * 22) % 42 + (t * 40) % 42 + (t * 40) % 42 = 126 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m42_1_1_24_24_38_38 : ∀ t, t < 42 → Nat.Coprime t 42 → (t * 1) % 42 + (t * 1) % 42 + (t * 24) % 42 + (t * 24) % 42 + (t * 38) % 42 + (t * 38) % 42 = 126 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m42_1_1_25_25_37_37 : ∀ t, t < 42 → Nat.Coprime t 42 → (t * 1) % 42 + (t * 1) % 42 + (t * 25) % 42 + (t * 25) % 42 + (t * 37) % 42 + (t * 37) % 42 = 126 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_388a9d : ((0 : ℚ) < (1 / 1024)) ∧ (((43883377436687 / 1342177280000000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((43883377436687 / 1342177280000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_ad463d : ((0 : ℚ) < (1 / 1024)) ∧ (((475881636666491 / 26843545600000000) : ℚ) < 1 / 2) ∧ (((1 / 10000) : ℚ) ≤ (1 - ((475881636666491 / 26843545600000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_76998_268fa188
#print axioms GloveAutoBatch_mcp_76998_268fa188.cert_fourfold_B4_m40_5_5_25_25_30_30
#print axioms GloveAutoBatch_mcp_76998_268fa188.cert_fourfold_B4_m42_1_1_22_22_40_40
#print axioms GloveAutoBatch_mcp_76998_268fa188.cert_fourfold_B4_m42_1_1_24_24_38_38
#print axioms GloveAutoBatch_mcp_76998_268fa188.cert_fourfold_B4_m42_1_1_25_25_37_37
#print axioms GloveAutoBatch_mcp_76998_268fa188.cert_vortex_poly_0_388a9d
#print axioms GloveAutoBatch_mcp_76998_268fa188.cert_vortex_poly_1_ad463d
