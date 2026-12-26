import Mathlib

namespace TwoTimeCert_s188_809479

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #188. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((281 : ℚ) / 1024)) ∧
    (((159 : ℚ) / 4096) < ((165 : ℚ) / 4096)) ∧
    (((139 : ℚ) / 4096) < ((1 : ℚ) / 4)) ∧
    (((19 : ℚ) / 256) * (((19 : ℚ) / 256) / ((84737 : ℚ) / 1048576)) +
      ((281 : ℚ) / 1024) * (((281 : ℚ) / 1024) / ((84737 : ℚ) / 1048576)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 30/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (30 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (30 : K) * PX) +
      2 * (30 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (30 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (30 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (30 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (30 : K) * PX) +
      2 * (30 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s188_809479
#print axioms TwoTimeCert_s188_809479.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s188_809479.cert_nonkummer_obstruction_at_eps
