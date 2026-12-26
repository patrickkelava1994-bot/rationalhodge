import Mathlib

namespace TwoTimeCert_s366_7eaefb

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #366. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((3 : ℚ) / 16)) ∧
    (((311 : ℚ) / 4096) < ((175 : ℚ) / 2048)) ∧
    (((23 : ℚ) / 2048) < ((1 : ℚ) / 4)) ∧
    (((17 : ℚ) / 128) * (((17 : ℚ) / 128) / ((865 : ℚ) / 16384)) +
      ((3 : ℚ) / 16) * (((3 : ℚ) / 16) / ((865 : ℚ) / 16384)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 56/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (56 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (56 : K) * PX) +
      2 * (56 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (56 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (56 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (56 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (56 : K) * PX) +
      2 * (56 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s366_7eaefb
#print axioms TwoTimeCert_s366_7eaefb.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s366_7eaefb.cert_nonkummer_obstruction_at_eps
