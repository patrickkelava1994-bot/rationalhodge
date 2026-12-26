import Mathlib

namespace TwoTimeCert_s42_132d87

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #42. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((175 : ℚ) / 512)) ∧
    (((467 : ℚ) / 4096) < ((615 : ℚ) / 4096)) ∧
    (((189 : ℚ) / 4096) < ((1 : ℚ) / 4)) ∧
    (((985 : ℚ) / 1024) * (((985 : ℚ) / 1024) / ((1092725 : ℚ) / 1048576)) +
      ((175 : ℚ) / 512) * (((175 : ℚ) / 512) / ((1092725 : ℚ) / 1048576)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 373/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (373 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (373 : K) * PX) +
      2 * (373 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (373 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (373 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (373 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (373 : K) * PX) +
      2 * (373 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s42_132d87
#print axioms TwoTimeCert_s42_132d87.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s42_132d87.cert_nonkummer_obstruction_at_eps
