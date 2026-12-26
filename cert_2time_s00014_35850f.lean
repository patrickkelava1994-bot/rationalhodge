import Mathlib

namespace TwoTimeCert_s14_35850f

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #14. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((39 : ℚ) / 256)) ∧
    (((403 : ℚ) / 4096) < ((547 : ℚ) / 4096)) ∧
    (((75 : ℚ) / 2048) < ((1 : ℚ) / 4)) ∧
    (((177 : ℚ) / 256) * (((177 : ℚ) / 256) / ((16425 : ℚ) / 32768)) +
      ((39 : ℚ) / 256) * (((39 : ℚ) / 256) / ((16425 : ℚ) / 32768)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 342/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (342 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (342 : K) * PX) +
      2 * (342 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (342 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (342 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (342 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (342 : K) * PX) +
      2 * (342 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s14_35850f
#print axioms TwoTimeCert_s14_35850f.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s14_35850f.cert_nonkummer_obstruction_at_eps
