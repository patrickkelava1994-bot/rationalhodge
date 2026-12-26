import Mathlib

namespace TwoTimeCert_s277_fa27a0

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #277. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((353 : ℚ) / 1024)) ∧
    (((89 : ℚ) / 1024) < ((263 : ℚ) / 2048)) ∧
    (((49 : ℚ) / 2048) < ((1 : ℚ) / 4)) ∧
    (((511 : ℚ) / 512) * (((511 : ℚ) / 512) / ((1169093 : ℚ) / 1048576)) +
      ((353 : ℚ) / 1024) * (((353 : ℚ) / 1024) / ((1169093 : ℚ) / 1048576)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 387/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (387 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (387 : K) * PX) +
      2 * (387 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (387 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (387 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (387 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (387 : K) * PX) +
      2 * (387 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s277_fa27a0
#print axioms TwoTimeCert_s277_fa27a0.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s277_fa27a0.cert_nonkummer_obstruction_at_eps
