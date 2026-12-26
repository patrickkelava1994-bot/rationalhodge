import Mathlib

namespace GloveAutoBatch_mcp_76945_6de04755

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m20_2_2_12_12_16_16 : ∀ t, t < 20 → Nat.Coprime t 20 → (t * 2) % 20 + (t * 2) % 20 + (t * 12) % 20 + (t * 12) % 20 + (t * 16) % 20 + (t * 16) % 20 = 60 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m22_1_1_12_12_20_20 : ∀ t, t < 22 → Nat.Coprime t 22 → (t * 1) % 22 + (t * 1) % 22 + (t * 12) % 22 + (t * 12) % 22 + (t * 20) % 22 + (t * 20) % 22 = 66 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m24_1_1_13_13_22_22 : ∀ t, t < 24 → Nat.Coprime t 24 → (t * 1) % 24 + (t * 1) % 24 + (t * 13) % 24 + (t * 13) % 24 + (t * 22) % 24 + (t * 22) % 24 = 72 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m24_1_1_16_16_19_19 : ∀ t, t < 24 → Nat.Coprime t 24 → (t * 1) % 24 + (t * 1) % 24 + (t * 16) % 24 + (t * 16) % 24 + (t * 19) % 24 + (t * 19) % 24 = 72 :=
  checkHodgeHex_sound (by decide)

theorem cert_vortex_poly_0_d17da5 : ((0 : ℚ) < (1 / 1024)) ∧ (((1626994859658843 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((7 / 50000) : ℚ) ≤ (1 - ((1626994859658843 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_73f21e : ((0 : ℚ) < (1 / 1024)) ∧ (((111017009000421 / 10737418240000000) : ℚ) < 1 / 2) ∧ (((1 / 6250) : ℚ) ≤ (1 - ((111017009000421 / 10737418240000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_mcp_76945_6de04755
#print axioms GloveAutoBatch_mcp_76945_6de04755.cert_fourfold_B4_m20_2_2_12_12_16_16
#print axioms GloveAutoBatch_mcp_76945_6de04755.cert_fourfold_B4_m22_1_1_12_12_20_20
#print axioms GloveAutoBatch_mcp_76945_6de04755.cert_fourfold_B4_m24_1_1_13_13_22_22
#print axioms GloveAutoBatch_mcp_76945_6de04755.cert_fourfold_B4_m24_1_1_16_16_19_19
#print axioms GloveAutoBatch_mcp_76945_6de04755.cert_vortex_poly_0_d17da5
#print axioms GloveAutoBatch_mcp_76945_6de04755.cert_vortex_poly_1_73f21e
