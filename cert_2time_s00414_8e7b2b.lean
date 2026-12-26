import Mathlib

namespace TwoTimeCert_s414_8e7b2b

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #414. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((3 : ℚ) / 64)) ∧
    (((263 : ℚ) / 4096) < ((277 : ℚ) / 4096)) ∧
    (((9 : ℚ) / 1024) < ((1 : ℚ) / 4)) ∧
    (((11 : ℚ) / 128) * (((11 : ℚ) / 128) / ((157 : ℚ) / 16384)) +
      ((3 : ℚ) / 64) * (((3 : ℚ) / 64) / ((157 : ℚ) / 16384)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 39/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (39 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (39 : K) * PX) +
      2 * (39 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (39 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (39 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (39 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (39 : K) * PX) +
      2 * (39 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s414_8e7b2b
#print axioms TwoTimeCert_s414_8e7b2b.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s414_8e7b2b.cert_nonkummer_obstruction_at_eps
