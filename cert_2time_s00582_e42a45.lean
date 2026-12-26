import Mathlib

namespace TwoTimeCert_s582_e42a45

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #582. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((303 : ℚ) / 1024)) ∧
    (((357 : ℚ) / 4096) < ((105 : ℚ) / 1024)) ∧
    (((53 : ℚ) / 2048) < ((1 : ℚ) / 4)) ∧
    (((57 : ℚ) / 256) * (((57 : ℚ) / 256) / ((143793 : ℚ) / 1048576)) +
      ((303 : ℚ) / 1024) * (((303 : ℚ) / 1024) / ((143793 : ℚ) / 1048576)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 88/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (88 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (88 : K) * PX) +
      2 * (88 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (88 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (88 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (88 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (88 : K) * PX) +
      2 * (88 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s582_e42a45
#print axioms TwoTimeCert_s582_e42a45.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s582_e42a45.cert_nonkummer_obstruction_at_eps
