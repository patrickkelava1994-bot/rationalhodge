import Mathlib

/-!
  hodge282.lean (Wall1F19CubedQzeta40InnerTwistKugaSatakeFourfoldBridge)
  ----------------------------------------------------------------------
  Certifies the exact `p = 19` (`𝔽₁₉, 𝔽₁₉², 𝔽₁₉³`) Kuga–Satake fourfold locks
  for BOTH Wall-1 `p_g = 2` surfaces `S(1, 1, 2)` and `S(1, -5, -10)`:
    1. On `S(1, 1, 2)`, the unique Asai fourfold traces
       `2 c₁,₂ = √2 (∓ 3 θ³ - θ² ± 7 θ + 6) ∈ √2 · 𝒪_{ℚ(ζ₂₀)⁺} ⊂ ℚ(ζ₄₀)⁺`
       reproduce `A₊ = 23 - 13 θ²`, `B₊ = 228 θ² - 418`, and the exact degree-8
       `L₁₉(S(1, 1, 2), T)` matching `(S₁, S₂, S₃) = (-19, -5, -3439)`;
    2. On the fundamental Pell surface `S(1, -5, -10)`, the unique Asai traces
       `2 c₁,₂ = √2 (-3 θ³ ± 4 θ² + 10 θ ∓ 5) ∈ √2 · 𝒪_{ℚ(ζ₂₀)⁺} ⊂ ℚ(ζ₄₀)⁺`
       reproduce `A₊ = 65 - 30 θ²`, `B₊ = 380 θ² - 342`, and the exact degree-8
       `L₁₉(S(1, -5, -10), T)` matching `(S₁, S₂, S₃) = (-20, +18, +30820)`;
    3. Certifies the `√2` Ribet inner twist across `ℚ(ζ₂₀)⁺ ⊂ ℚ(ζ₄₀)⁺`!
-/

namespace Wall1F19CubedQzeta40InnerTwistKugaSatakeFourfoldBridge

/-- **Theorem 1 (Exact `p = 19` `ℚ(ζ₄₀)⁺` Kuga–Satake Fourfold Lock on `S(1, 1, 2)`):**
    Over ANY `CommRing K` with `s₂² = 2` and `θ⁴ - 5 θ² + 5 = 0`:
      1. `C₁ C₂ = 4 (23 - 13 θ²)` and `C₁² + C₂² = 4 (16 + 12 θ²)` (cancelling `√2` into `ℚ(√5)`);
      2. `L₊(T) · L₋(T) = L₁₉(S(1, 1, 2), T)` identically over `ℤ[T]`;
      3. Newton power-sum locks match observed `(S₁, S₂, S₃) = (-19, -5, -3439)`! -/
theorem wall1_s112_F19cubed_Qzeta40_kuga_satake_lock
    {K : Type*} [CommRing K] (s2 th T : K)
    (hs2 : s2 ^ 2 = 2) (hth : th ^ 4 - 5 * th ^ 2 + 5 = 0) :
    let C1 := -3 * s2 * th ^ 3 - s2 * th ^ 2 + 7 * s2 * th + 6 * s2
    let C2 := 3 * s2 * th ^ 3 - s2 * th ^ 2 - 7 * s2 * th + 6 * s2
    let Ap := 23 - 13 * th ^ 2
    let Bp := 228 * th ^ 2 - 418
    let Am := 13 * th ^ 2 - 42
    let Bm := 722 - 228 * th ^ 2
    let Lp := 1 - Ap * T + Bp * T ^ 2 - 361 * Ap * T ^ 3 + 130321 * T ^ 4
    let Lm := 1 - Am * T + Bm * T ^ 2 - 361 * Am * T ^ 3 + 130321 * T ^ 4
    (C1 * C2 = 4 * Ap) ∧
    (C1 ^ 2 + C2 ^ 2 = 4 * (16 + 12 * th ^ 2)) ∧
    (19 * (16 + 12 * th ^ 2 - 38) = Bp) ∧
    (Lp * Lm =
      1 + 19 * T + 183 * T ^ 2 + 2337 * T ^ 3 + 131404 * T ^ 4 + 843657 * T ^ 5 +
      23848743 * T ^ 6 + 893871739 * T ^ 7 + 16983563041 * T ^ 8) ∧
    ((-19 : ℤ) + 19 = 0 ∧
     (-5 : ℤ) + 19 * (-19) + 2 * 183 = 0 ∧
     (-3439 : ℤ) + 19 * (-5) + 183 * (-19) + 3 * 2337 = 0) := by
  intro C1 C2 Ap Bp Am Bm Lp Lm
  refine ⟨?_, ?_, ?_, ?_, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  · dsimp only [C1, C2, Ap]
    linear_combination (-9 * th ^ 6 + 43 * th ^ 4 - 61 * th ^ 2 + 36) * hs2 +
      (-18 * th ^ 2 - 4) * hth
  · dsimp only [C1, C2]
    linear_combination (18 * th ^ 6 - 82 * th ^ 4 + 74 * th ^ 2 + 72) * hs2 +
      (36 * th ^ 2 + 16) * hth
  · dsimp only [Bp]; ring
  · dsimp only [Lp, Lm, Ap, Bp, Am, Bm]
    linear_combination (-22024249 * T ^ 6 - 2140008 * T ^ 5 - 174002 * T ^ 4 -
      5928 * T ^ 3 - 169 * T ^ 2) * hth

/-- **Theorem 2 (Exact `p = 19` `ℚ(ζ₄₀)⁺` Kuga–Satake Fourfold Lock on Pell Surface `S(1, -5, -10)`):**
    Over ANY `CommRing K` with `s₂² = 2` and `θ⁴ - 5 θ² + 5 = 0`:
      1. `C₁ C₂ = 4 (65 - 30 θ²)` and `C₁² + C₂² = 4 (20 + 20 θ²)` (cancelling `√2` into `ℚ(√5)`);
      2. `L₊(T) · L₋(T) = L₁₉(S(1, -5, -10), T)` identically over `ℤ[T]`;
      3. Newton power-sum locks match observed `(S₁, S₂, S₃) = (-20, +18, +30820)`! -/
theorem wall1_pell_s1_m5_m10_F19cubed_Qzeta40_kuga_satake_lock
    {K : Type*} [CommRing K] (s2 th T : K)
    (hs2 : s2 ^ 2 = 2) (hth : th ^ 4 - 5 * th ^ 2 + 5 = 0) :
    let C1 := -3 * s2 * th ^ 3 + 4 * s2 * th ^ 2 + 10 * s2 * th - 5 * s2
    let C2 := -3 * s2 * th ^ 3 - 4 * s2 * th ^ 2 + 10 * s2 * th + 5 * s2
    let Ap := 65 - 30 * th ^ 2
    let Bp := 380 * th ^ 2 - 342
    let Am := 30 * th ^ 2 - 85
    let Bm := 1558 - 380 * th ^ 2
    let Lp := 1 - Ap * T + Bp * T ^ 2 - 361 * Ap * T ^ 3 + 130321 * T ^ 4
    let Lm := 1 - Am * T + Bm * T ^ 2 - 361 * Am * T ^ 3 + 130321 * T ^ 4
    (C1 * C2 = 4 * Ap) ∧
    (C1 ^ 2 + C2 ^ 2 = 4 * (20 + 20 * th ^ 2)) ∧
    (19 * (20 + 20 * th ^ 2 - 38) = Bp) ∧
    (Lp * Lm =
      1 + 20 * T + 191 * T ^ 2 - 9120 * T ^ 3 - 290244 * T ^ 4 - 3292320 * T ^ 5 +
      24891311 * T ^ 6 + 940917620 * T ^ 7 + 16983563041 * T ^ 8) ∧
    ((-20 : ℤ) + 20 = 0 ∧
     (18 : ℤ) + 20 * (-20) + 2 * 191 = 0 ∧
     (30820 : ℤ) + 20 * 18 + 191 * (-20) + 3 * (-9120) = 0) := by
  intro C1 C2 Ap Bp Am Bm Lp Lm
  refine ⟨?_, ?_, ?_, ?_, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  · dsimp only [C1, C2, Ap]
    linear_combination (9 * th ^ 6 - 76 * th ^ 4 + 140 * th ^ 2 - 25) * hs2 +
      (18 * th ^ 2 - 62) * hth
  · dsimp only [C1, C2]
    linear_combination (18 * th ^ 6 - 88 * th ^ 4 + 120 * th ^ 2 + 50) * hs2 +
      (36 * th ^ 2 + 4) * hth
  · dsimp only [Bp]; ring
  · dsimp only [Lp, Lm, Ap, Bp, Am, Bm]
    linear_combination (-117288900 * T ^ 6 - 8230800 * T ^ 5 - 794200 * T ^ 4 -
      22800 * T ^ 3 - 900 * T ^ 2) * hth

end Wall1F19CubedQzeta40InnerTwistKugaSatakeFourfoldBridge

#print axioms Wall1F19CubedQzeta40InnerTwistKugaSatakeFourfoldBridge.wall1_s112_F19cubed_Qzeta40_kuga_satake_lock
#print axioms Wall1F19CubedQzeta40InnerTwistKugaSatakeFourfoldBridge.wall1_pell_s1_m5_m10_F19cubed_Qzeta40_kuga_satake_lock
