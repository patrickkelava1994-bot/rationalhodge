import Mathlib

namespace GloveAutoBatch_72367_2eb7998e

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

theorem cert_vortex_poly_0_c6c71e :
    ((0 : ℚ) < (1 / 1024)) ∧ (((33529096150499 / 10737418240000000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((33529096150499 / 10737418240000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_cff242 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((558862223213027 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 20000) : ℚ) ≤ (1 - ((558862223213027 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_2_ea2f33 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((40773301445263 / 4294967296000000) : ℚ) < 1 / 2) ∧ (((1 / 20000) : ℚ) ≤ (1 - ((40773301445263 / 4294967296000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_72367_2eb7998e
#print axioms GloveAutoBatch_72367_2eb7998e.cert_vortex_poly_0_c6c71e
#print axioms GloveAutoBatch_72367_2eb7998e.cert_vortex_poly_1_cff242
#print axioms GloveAutoBatch_72367_2eb7998e.cert_vortex_poly_2_ea2f33
