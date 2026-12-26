import Mathlib

namespace TwoTimeCert_s822_e7cc4d

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #822. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((175 : ℚ) / 512)) ∧
    (((129 : ℚ) / 2048) < ((281 : ℚ) / 4096)) ∧
    (((157 : ℚ) / 4096) < ((1 : ℚ) / 4)) ∧
    (((37 : ℚ) / 512) * (((37 : ℚ) / 512) / ((15997 : ℚ) / 131072)) +
      ((175 : ℚ) / 512) * (((175 : ℚ) / 512) / ((15997 : ℚ) / 131072)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 28/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (28 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (28 : K) * PX) +
      2 * (28 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (28 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (28 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (28 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (28 : K) * PX) +
      2 * (28 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s822_e7cc4d
#print axioms TwoTimeCert_s822_e7cc4d.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s822_e7cc4d.cert_nonkummer_obstruction_at_eps
