import Mathlib

namespace GloveAutoBatch_mcp_17806_e1745840

def checkHodgeHex (m a b c d e f : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m == 3 * m else true

lemma checkHodgeHex_sound {m a b c d e f : ℕ} (h : checkHodgeHex m a b c d e f = true) :
    ∀ t, t < m → Nat.Coprime t m → (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m + (t * e) % m + (t * f) % m = 3 * m := by
  intro t ht hcop; unfold checkHodgeHex at h; rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht); have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'; exact ht'

theorem cert_fourfold_B4_m6_1_1_4_4_4_4 : ∀ t, t < 6 → Nat.Coprime t 6 → (t * 1) % 6 + (t * 1) % 6 + (t * 4) % 6 + (t * 4) % 6 + (t * 4) % 6 + (t * 4) % 6 = 18 :=
  checkHodgeHex_sound (by decide)

theorem cert_fourfold_B4_m6_2_2_2_2_5_5 : ∀ t, t < 6 → Nat.Coprime t 6 → (t * 2) % 6 + (t * 2) % 6 + (t * 2) % 6 + (t * 2) % 6 + (t * 5) % 6 + (t * 5) % 6 = 18 :=
  checkHodgeHex_sound (by decide)

end GloveAutoBatch_mcp_17806_e1745840
#print axioms GloveAutoBatch_mcp_17806_e1745840.cert_fourfold_B4_m6_1_1_4_4_4_4
#print axioms GloveAutoBatch_mcp_17806_e1745840.cert_fourfold_B4_m6_2_2_2_2_5_5
