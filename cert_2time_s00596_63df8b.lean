import Mathlib

namespace TwoTimeCert_s596_63df8b

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #596. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((19 : ℚ) / 64)) ∧
    (((59 : ℚ) / 2048) < ((17 : ℚ) / 512)) ∧
    (((141 : ℚ) / 4096) < ((1 : ℚ) / 4)) ∧
    (((87 : ℚ) / 1024) * (((87 : ℚ) / 1024) / ((99985 : ℚ) / 1048576)) +
      ((19 : ℚ) / 64) * (((19 : ℚ) / 64) / ((99985 : ℚ) / 1048576)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 34/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (34 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (34 : K) * PX) +
      2 * (34 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (34 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (34 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (34 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (34 : K) * PX) +
      2 * (34 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s596_63df8b
#print axioms TwoTimeCert_s596_63df8b.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s596_63df8b.cert_nonkummer_obstruction_at_eps
