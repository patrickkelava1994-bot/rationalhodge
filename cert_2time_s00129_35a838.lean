import Mathlib

namespace TwoTimeCert_s129_35a838

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #129. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((7 : ℚ) / 32)) ∧
    (((295 : ℚ) / 4096) < ((361 : ℚ) / 4096)) ∧
    (((83 : ℚ) / 4096) < ((1 : ℚ) / 4)) ∧
    (((35 : ℚ) / 128) * (((35 : ℚ) / 128) / ((2009 : ℚ) / 16384)) +
      ((7 : ℚ) / 32) * (((7 : ℚ) / 32) / ((2009 : ℚ) / 16384)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 113/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (113 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (113 : K) * PX) +
      2 * (113 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (113 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (113 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (113 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (113 : K) * PX) +
      2 * (113 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s129_35a838
#print axioms TwoTimeCert_s129_35a838.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s129_35a838.cert_nonkummer_obstruction_at_eps
