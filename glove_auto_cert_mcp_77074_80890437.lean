import Mathlib

namespace GloveAutoBatch_mcp_77074_80890437

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m64_4_4_36_36_56_56 : ∀ t, t < 64 → Nat.Coprime t 64 → (t * 4) % 64 + (t * 4) % 64 + (t * 36) % 64 + (t * 36) % 64 + (t * 56) % 64 + (t * 56) % 64 = 192 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m64_8_8_40_40_48_48 : ∀ t, t < 64 → Nat.Coprime t 64 → (t * 8) % 64 + (t * 8) % 64 + (t * 40) % 64 + (t * 40) % 64 + (t * 48) % 64 + (t * 48) % 64 = 192 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m66_1_1_34_34_64_64 : ∀ t, t < 66 → Nat.Coprime t 66 → (t * 1) % 66 + (t * 1) % 66 + (t * 34) % 66 + (t * 34) % 66 + (t * 64) % 66 + (t * 64) % 66 = 198 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m66_3_3_36_36_60_60 : ∀ t, t < 66 → Nat.Coprime t 66 → (t * 3) % 66 + (t * 3) % 66 + (t * 36) % 66 + (t * 36) % 66 + (t * 60) % 66 + (t * 60) % 66 = 198 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_2e570a : ((0 : ℚ) < (1 / 1024)) ∧ (((233920982385889 / 13421772800000000) : ℚ) < 1 / 2) ∧ (((1 / 12500) : ℚ) ≤ (1 - ((233920982385889 / 13421772800000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_254981 : ((0 : ℚ) < (1 / 1024)) ∧ (((318161929680987 / 13421772800000000) : ℚ) < 1 / 2) ∧ (((3 / 20000) : ℚ) ≤ (1 - ((318161929680987 / 13421772800000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_77074_80890437
#print axioms GloveAutoBatch_mcp_77074_80890437.cert_fourfold_B4_m64_4_4_36_36_56_56
#print axioms GloveAutoBatch_mcp_77074_80890437.cert_fourfold_B4_m64_8_8_40_40_48_48
#print axioms GloveAutoBatch_mcp_77074_80890437.cert_fourfold_B4_m66_1_1_34_34_64_64
#print axioms GloveAutoBatch_mcp_77074_80890437.cert_fourfold_B4_m66_3_3_36_36_60_60
#print axioms GloveAutoBatch_mcp_77074_80890437.cert_vortex_poly_0_2e570a
#print axioms GloveAutoBatch_mcp_77074_80890437.cert_vortex_poly_1_254981
