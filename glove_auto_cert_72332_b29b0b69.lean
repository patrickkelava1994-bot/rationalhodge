import Mathlib

namespace GloveAutoBatch_72332_b29b0b69

def checkHodgeQuad (m a b c d : ℕ) : Bool :=
  (List.range m).all fun t =>
    if Nat.gcd t m == 1 then
      (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m == 2 * m
    else true

lemma checkHodgeQuad_sound {m a b c d : ℕ} (h : checkHodgeQuad m a b c d = true) :
    ∀ t, t < m → Nat.Coprime t m →
      (t * a) % m + (t * b) % m + (t * c) % m + (t * d) % m = 2 * m := by
  intro t ht hcop
  unfold checkHodgeQuad at h
  rw [List.all_eq_true] at h
  have ht' := h t (List.mem_range.mpr ht)
  have hg : (Nat.gcd t m == 1) = true := beq_iff_eq.mpr hcop.gcd_eq_one
  simp only [hg, ite_true, beq_iff_eq] at ht'
  exact ht'

theorem cert_vortex_poly_0_47a8ef :
    ((0 : ℚ) < (1 / 1024)) ∧ (((519390256854743 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((3 / 50000) : ℚ) ≤ (1 - ((519390256854743 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_792eed :
    ((0 : ℚ) < (1 / 1024)) ∧ (((380778957260797 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((13 / 100000) : ℚ) ≤ (1 - ((380778957260797 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_2_adab93 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((283643679094751 / 26843545600000000) : ℚ) < 1 / 2) ∧ (((7 / 50000) : ℚ) ≤ (1 - ((283643679094751 / 26843545600000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_3_d9e5fe :
    ((0 : ℚ) < (1 / 1024)) ∧ (((200850198890313 / 21474836480000000) : ℚ) < 1 / 2) ∧ (((13 / 100000) : ℚ) ≤ (1 - ((200850198890313 / 21474836480000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_72332_b29b0b69
#print axioms GloveAutoBatch_72332_b29b0b69.cert_vortex_poly_0_47a8ef
#print axioms GloveAutoBatch_72332_b29b0b69.cert_vortex_poly_1_792eed
#print axioms GloveAutoBatch_72332_b29b0b69.cert_vortex_poly_2_adab93
#print axioms GloveAutoBatch_72332_b29b0b69.cert_vortex_poly_3_d9e5fe
