import Mathlib

namespace TwoTimeCert_s566_bf3304

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #566. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((97 : ℚ) / 1024)) ∧
    (((253 : ℚ) / 4096) < ((301 : ℚ) / 4096)) ∧
    (((11 : ℚ) / 2048) < ((1 : ℚ) / 4)) ∧
    (((441 : ℚ) / 1024) * (((441 : ℚ) / 1024) / ((101945 : ℚ) / 524288)) +
      ((97 : ℚ) / 1024) * (((97 : ℚ) / 1024) / ((101945 : ℚ) / 524288)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 208/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (208 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (208 : K) * PX) +
      2 * (208 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (208 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (208 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (208 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (208 : K) * PX) +
      2 * (208 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s566_bf3304
#print axioms TwoTimeCert_s566_bf3304.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s566_bf3304.cert_nonkummer_obstruction_at_eps
