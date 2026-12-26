import Mathlib

namespace GloveAutoBatch_72347_8dce7358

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

theorem cert_vortex_poly_0_8d90fc :
    ((0 : ℚ) < (1 / 1024)) ∧ (((548338576321187 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((7 / 100000) : ℚ) ≤ (1 - ((548338576321187 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_1_45da41 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((773623933087353 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((1 / 12500) : ℚ) ≤ (1 - ((773623933087353 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_2_8689b4 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((1000935654365341 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((3 / 25000) : ℚ) ≤ (1 - ((1000935654365341 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

theorem cert_vortex_poly_3_6d3d28 :
    ((0 : ℚ) < (1 / 1024)) ∧ (((1286163203288587 / 107374182400000000) : ℚ) < 1 / 2) ∧ (((11 / 100000) : ℚ) ≤ (1 - ((1286163203288587 / 107374182400000000) : ℚ)) * ((1 / 1024) : ℚ)) := by
  norm_num

end GloveAutoBatch_72347_8dce7358
#print axioms GloveAutoBatch_72347_8dce7358.cert_vortex_poly_0_8d90fc
#print axioms GloveAutoBatch_72347_8dce7358.cert_vortex_poly_1_45da41
#print axioms GloveAutoBatch_72347_8dce7358.cert_vortex_poly_2_8689b4
#print axioms GloveAutoBatch_72347_8dce7358.cert_vortex_poly_3_6d3d28
