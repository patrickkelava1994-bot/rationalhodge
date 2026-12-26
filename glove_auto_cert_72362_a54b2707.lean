import Mathlib

namespace GloveAutoBatch_72362_a54b2707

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

theorem cert_vortex_poly_0_89a832 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((250466098390973 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((250466098390973 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_fb16e2 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((27105537850373 / 5368709120000000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((27105537850373 / 5368709120000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_2_a87fe9 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((86298284987411 / 10737418240000000) : ℚ) < 1 / 2) ∧ (((13 / 100000) : ℚ) ≤ (1 - ((86298284987411 / 10737418240000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_3_d054c4 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((14812692953697 / 1342177280000000) : ℚ) < 1 / 2) ∧ (((1 / 12500) : ℚ) ≤ (1 - ((14812692953697 / 1342177280000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_72362_a54b2707
#print axioms GloveAutoBatch_72362_a54b2707.cert_vortex_poly_0_89a832
#print axioms GloveAutoBatch_72362_a54b2707.cert_vortex_poly_1_fb16e2
#print axioms GloveAutoBatch_72362_a54b2707.cert_vortex_poly_2_a87fe9
#print axioms GloveAutoBatch_72362_a54b2707.cert_vortex_poly_3_d054c4
