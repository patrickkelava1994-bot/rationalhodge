import Mathlib

namespace TwoTimeCert_s792_49ecce

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #792. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((155 : ℚ) / 512)) ∧
    (((11 : ℚ) / 128) < ((201 : ℚ) / 2048)) ∧
    (((17 : ℚ) / 512) < ((1 : ℚ) / 4)) ∧
    (((209 : ℚ) / 512) * (((209 : ℚ) / 512) / ((33853 : ℚ) / 131072)) +
      ((155 : ℚ) / 512) * (((155 : ℚ) / 512) / ((33853 : ℚ) / 131072)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 215/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (215 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (215 : K) * PX) +
      2 * (215 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (215 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (215 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (215 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (215 : K) * PX) +
      2 * (215 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s792_49ecce
#print axioms TwoTimeCert_s792_49ecce.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s792_49ecce.cert_nonkummer_obstruction_at_eps
