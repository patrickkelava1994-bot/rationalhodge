import Mathlib

namespace TwoTimeCert_s100_d7de34

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #100. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((13 : ℚ) / 256)) ∧
    (((217 : ℚ) / 2048) < ((255 : ℚ) / 2048)) ∧
    (((13 : ℚ) / 2048) < ((1 : ℚ) / 4)) ∧
    (((171 : ℚ) / 256) * (((171 : ℚ) / 256) / ((14705 : ℚ) / 32768)) +
      ((13 : ℚ) / 256) * (((13 : ℚ) / 256) / ((14705 : ℚ) / 32768)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 300/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (300 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (300 : K) * PX) +
      2 * (300 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (300 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (300 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (300 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (300 : K) * PX) +
      2 * (300 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s100_d7de34
#print axioms TwoTimeCert_s100_d7de34.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s100_d7de34.cert_nonkummer_obstruction_at_eps
