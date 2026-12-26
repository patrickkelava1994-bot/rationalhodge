import Mathlib

namespace GloveAutoBatch_72337_d3e0467e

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

theorem cert_vortex_poly_0_892874 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((622953974843129 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 12500) : ℚ) ≤ (1 - ((622953974843129 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_e3a991 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((22277901801239 / 4294967296000000) : ℚ) < 1 / 2) ∧ (((7 / 100000) : ℚ) ≤ (1 - ((22277901801239 / 4294967296000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_2_59e3f7 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((3892017659169 / 858993459200000) : ℚ) < 1 / 2) ∧ (((1 / 20000) : ℚ) ≤ (1 - ((3892017659169 / 858993459200000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_3_d153e0 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((391881245335009 / 53687091200000000) : ℚ) < 1 / 2) ∧ (((1 / 50000) : ℚ) ≤ (1 - ((391881245335009 / 53687091200000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_72337_d3e0467e
#print axioms GloveAutoBatch_72337_d3e0467e.cert_vortex_poly_0_892874
#print axioms GloveAutoBatch_72337_d3e0467e.cert_vortex_poly_1_e3a991
#print axioms GloveAutoBatch_72337_d3e0467e.cert_vortex_poly_2_59e3f7
#print axioms GloveAutoBatch_72337_d3e0467e.cert_vortex_poly_3_d153e0
