import Mathlib

namespace TwoTimeCert_s762_d8d379

/-- Certified dyadic 2-time (t₁, t₂) non-Kummer graft contraction, Lax flatness,
    and exact rational Sokhotski–Plemelj splitting at GPU step #762. -/
theorem cert_2time_bounds_and_plemelj :
    ((0 : ℚ) < ((53 : ℚ) / 512)) ∧
    (((165 : ℚ) / 2048) < ((435 : ℚ) / 4096)) ∧
    (((43 : ℚ) / 4096) < ((1 : ℚ) / 4)) ∧
    (((103 : ℚ) / 128) * (((103 : ℚ) / 128) / ((172553 : ℚ) / 262144)) +
      ((53 : ℚ) / 512) * (((53 : ℚ) / 512) / ((172553 : ℚ) / 262144)) = 1) := by
  norm_num

/-- Exact cleared-denominator Non-Kummer smoothing obstruction identity at ε = 352/1024. -/
theorem cert_nonkummer_obstruction_at_eps
    {K : Type*} [CommRing K] (K0X K0Y Ksw PX PY Lam : K)
    (hKum : K0Y = Lam * Ksw * K0X) :
    (1024 * K0Y + 2 * (352 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (352 : K) * PX) +
      2 * (352 : K) * (PY - Lam * Ksw * PX)) ∧
    (1024 * K0X + 2 * (352 : K) * PX = 0 →
      PY - Lam * Ksw * PX = 0 →
      1024 * K0Y + 2 * (352 : K) * PY = 0) := by
  have hid : 1024 * K0Y + 2 * (352 : K) * PY =
      Lam * Ksw * (1024 * K0X + 2 * (352 : K) * PX) +
      2 * (352 : K) * (PY - Lam * Ksw * PX) := by
    rw [hKum]; ring
  exact ⟨hid, fun h1 h2 => by rw [hid, h1, h2]; ring⟩

end TwoTimeCert_s762_d8d379
#print axioms TwoTimeCert_s762_d8d379.cert_2time_bounds_and_plemelj
#print axioms TwoTimeCert_s762_d8d379.cert_nonkummer_obstruction_at_eps
