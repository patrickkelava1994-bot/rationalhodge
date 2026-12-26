import Mathlib

namespace GloveAutoBatch_72352_1f33d08d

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

theorem cert_vortex_poly_0_7d304b :
    ((0 : ℚ) < (1 / 1024)) ∧ (((472055074817119 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 6250) : ℚ) ≤ (1 - ((472055074817119 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_4ab063 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((342055038044511 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((342055038044511 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_2_dbedf8 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((782328774727691 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((782328774727691 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_3_a894a0 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((27566792399551 / 4294967296000000) : ℚ) < 1 / 2) ∧ (((13 / 100000) : ℚ) ≤ (1 - ((27566792399551 / 4294967296000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_72352_1f33d08d
#print axioms GloveAutoBatch_72352_1f33d08d.cert_vortex_poly_0_7d304b
#print axioms GloveAutoBatch_72352_1f33d08d.cert_vortex_poly_1_4ab063
#print axioms GloveAutoBatch_72352_1f33d08d.cert_vortex_poly_2_dbedf8
#print axioms GloveAutoBatch_72352_1f33d08d.cert_vortex_poly_3_a894a0
