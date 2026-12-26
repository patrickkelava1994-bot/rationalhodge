import Mathlib

namespace GloveAutoBatch_72357_c681b66e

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

theorem cert_vortex_poly_0_e6a29b :
    ((0 : ℚ) < (1 / 1024)) ∧ (((828953356788199 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((1 / 20000) : ℚ) ≤ (1 - ((828953356788199 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_15e91a :
    ((0 : ℚ) < (1 / 1024)) ∧ (((17578074724443 / 2684354560000000) : ℚ) < 1 / 2) ∧ (((3 / 20000) : ℚ) ≤ (1 - ((17578074724443 / 2684354560000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_2_2b293b :
    ((0 : ℚ) < (1 / 1024)) ∧ (((152571782508497 / 21474836480000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((152571782508497 / 21474836480000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_3_a2ff59 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((14812692953697 / 1342177280000000) : ℚ) < 1 / 2) ∧ (((1 / 12500) : ℚ) ≤ (1 - ((14812692953697 / 1342177280000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_72357_c681b66e
#print axioms GloveAutoBatch_72357_c681b66e.cert_vortex_poly_0_e6a29b
#print axioms GloveAutoBatch_72357_c681b66e.cert_vortex_poly_1_15e91a
#print axioms GloveAutoBatch_72357_c681b66e.cert_vortex_poly_2_2b293b
#print axioms GloveAutoBatch_72357_c681b66e.cert_vortex_poly_3_a2ff59
