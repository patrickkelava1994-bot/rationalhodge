import Mathlib

namespace GloveAutoBatch_72342_afcc8e2d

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

theorem cert_vortex_poly_0_6b4200 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((1020563816252773 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 20000) : ℚ) ≤ (1 - ((1020563816252773 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_106852 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((138041085214869 / 26843545600000000) : ℚ) < 1 / 2) ∧ (((7 / 100000) : ℚ) ≤ (1 - ((138041085214869 / 26843545600000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_2_7101dd :
    ((0 : ℚ) < (1 / 1024)) ∧ (((4902776240247 / 671088640000000) : ℚ) < 1 / 2) ∧ (((3 / 50000) : ℚ) ≤ (1 - ((4902776240247 / 671088640000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_3_f70b61 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((1286163203288587 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((1286163203288587 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_72342_afcc8e2d
#print axioms GloveAutoBatch_72342_afcc8e2d.cert_vortex_poly_0_6b4200
#print axioms GloveAutoBatch_72342_afcc8e2d.cert_vortex_poly_1_106852
#print axioms GloveAutoBatch_72342_afcc8e2d.cert_vortex_poly_2_7101dd
#print axioms GloveAutoBatch_72342_afcc8e2d.cert_vortex_poly_3_f70b61
