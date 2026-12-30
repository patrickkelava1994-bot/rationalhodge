with open("hodge19.lean") as f:
    s = f.read()

old1 = """  have hgrp :
      curveG c r1 r2 r3 r4 s1 * curveG c r1 r2 r3 r4 s2 *
      curveG c r1 r2 r3 r4 s3 * curveG c r1 r2 r3 r4 s4 =
      c ^ 4 *
        ((s1 - r1) * (s2 - r1) * (s3 - r1) * (s4 - r1)) *
        ((s1 - r2) * (s2 - r2) * (s3 - r2) * (s4 - r2)) *
        ((s1 - r3) * (s2 - r3) * (s3 - r3) * (s4 - r3)) *
        ((s1 - r4) * (s2 - r4) * (s3 - r4) * (s4 - r4)) ^ 2 := by
    unfold curveG; ring
  rw [hgrp, hroot r1, hroot r2, hroot r3, hroot r4]"""

new1 = """  have hgrp :
      ∀ (a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 a4 b4 c4 d4 : R),
      (c * a1 * b1 * c1 * d1 ^ 2) * (c * a2 * b2 * c2 * d2 ^ 2) *
      (c * a3 * b3 * c3 * d3 ^ 2) * (c * a4 * b4 * c4 * d4 ^ 2) =
      c ^ 4 * (a1 * a2 * a3 * a4) * (b1 * b2 * b3 * b4) *
        (c1 * c2 * c3 * c4) * (d1 * d2 * d3 * d4) ^ 2 := by
    intros; ring
  unfold curveG
  rw [hgrp, hroot r1, hroot r2, hroot r3, hroot r4]"""

old2 = """  dsimp only
  have habg : al * be * ga ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hal hbe) (pow_ne_zero 2 hga)
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · field_simp [habg]
  · field_simp [habg, hden]
    ring
  · field_simp [hZ0]
  · field_simp [hZ0]"""

new2 = """  dsimp only
  set den : K := l1 / (al * be * ga ^ 2) + l2 * al + l3 * be
  set Z : K := (U ^ 2 - c0 - l4 * ga) / den
  have habg : al * be * ga ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hal hbe) (pow_ne_zero 2 hga)
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · field_simp [habg]
  · have hlin : l1 * (Z / (al * be * ga ^ 2)) + l2 * (al * Z) + l3 * (be * Z) = den * Z := by
      dsimp only [den]; ring
    have hmul : den * Z = U ^ 2 - c0 - l4 * ga := mul_div_cancel₀ _ hden
    calc c0 + l1 * (Z / (al * be * ga ^ 2)) + l2 * (al * Z) + l3 * (be * Z) + l4 * ga
        = c0 + (l1 * (Z / (al * be * ga ^ 2)) + l2 * (al * Z) + l3 * (be * Z)) + l4 * ga := by ring
      _ = c0 + den * Z + l4 * ga := by rw [hlin]
      _ = c0 + (U ^ 2 - c0 - l4 * ga) + l4 * ga := by rw [hmul]
      _ = U ^ 2 := by ring
  · exact mul_div_cancel_right₀ al hZ0
  · exact mul_div_cancel_right₀ be hZ0"""

old3 = """    rw [hmul, hv1_eq, halZ, hbeZ]
    linear_combination -hW2"""

new3 = """    rw [hmul, hv1_eq, halZ, hbeZ]
    linear_combination hW2"""

for i, (o, n) in enumerate([(old1, new1), (old2, new2), (old3, new3)], 1):
    assert o in s, f"Patch {i} not found!"
    s = s.replace(o, n, 1)

with open("hodge19.lean", "w") as f:
    f.write(s)
print("All 3 patches applied cleanly to hodge19.lean.")
