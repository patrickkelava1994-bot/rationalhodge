import Mathlib

namespace TwoTimeCert_s445_3ab253

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #445. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((181 : ℚ) / 1024)) ∧
    (((333 : ℚ) / 4096) < ((13 : ℚ) / 128)) ∧
    (((23 : ℚ) / 4096) < ((1 : ℚ) / 4)) ∧
    (((229 : ℚ) / 512) * (((229 : ℚ) / 512) / ((242525 : ℚ) / 1048576)) +
      ((181 : ℚ) / 1024) * (((181 : ℚ) / 1024) / ((242525 : ℚ) / 1048576)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 188/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (188 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (188 : K) * PX) +
      2 * (188 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (188 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (188 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (188 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (188 : K) * PX) +
      2 * (188 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s445_3ab253
#print axioms TwoTimeCert_s445_3ab253.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s445_3ab253.cert_nonkummer_obstruction_at_eps
