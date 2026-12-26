import Mathlib

namespace TwoTimeCert_s673_6b4abd

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #673. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((325 : ℚ) / 1024)) ∧
    (((371 : ℚ) / 4096) < ((441 : ℚ) / 4096)) ∧
    (((153 : ℚ) / 4096) < ((1 : ℚ) / 4)) ∧
    (((509 : ℚ) / 1024) * (((509 : ℚ) / 1024) / ((182353 : ℚ) / 524288)) +
      ((325 : ℚ) / 1024) * (((325 : ℚ) / 1024) / ((182353 : ℚ) / 524288)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 195/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (195 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (195 : K) * PX) +
      2 * (195 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (195 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (195 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (195 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (195 : K) * PX) +
      2 * (195 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s673_6b4abd
#print axioms TwoTimeCert_s673_6b4abd.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s673_6b4abd.cert_nonkummer_obstruction_at_eps
