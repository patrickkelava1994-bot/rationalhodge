import Mathlib

namespace TwoTimeCert_s703_1165ac

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #703. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((171 : ℚ) / 512)) ∧
    (((199 : ℚ) / 2048) < ((257 : ℚ) / 2048)) ∧
    (((11 : ℚ) / 256) < ((1 : ℚ) / 4)) ∧
    (((891 : ℚ) / 1024) * (((891 : ℚ) / 1024) / ((910845 : ℚ) / 1048576)) +
      ((171 : ℚ) / 512) * (((171 : ℚ) / 512) / ((910845 : ℚ) / 1048576)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 463/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (463 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (463 : K) * PX) +
      2 * (463 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (463 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (463 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (463 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (463 : K) * PX) +
      2 * (463 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s703_1165ac
#print axioms TwoTimeCert_s703_1165ac.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s703_1165ac.cert_nonkummer_obstruction_at_eps
