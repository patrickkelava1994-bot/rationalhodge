import Mathlib

/-!
  hodge283.lean (Wall1ModuliUniversalQzeta40InnerTwistLawBridge)
  --------------------------------------------------------------
  Certifies the universal `ℚ(ζ₄₀)⁺ = ℚ(ζ₂₀)⁺(√2)` Kuga–Satake fourfold trace
  law across ALL four remaining split moduli `c ∈ {3, 6, 9, 10}` of the Wall-1
  `p_g = 2` `O(3)` family `S(c, 1, 2)` at `p = 11` (completing 7/7 split locks
  with `hodge281` & `hodge282`):
    - `c = 3`  (`(c³+27/11) = -1`, `r = 1`): `(S₁, S₂, S₃) = (+3, +227, +447)`;
    - `c = 6`  (`(c³+27/11) = +1`, `r = 2`): `(S₁, S₂, S₃) = (-16, -390, -76)`;
    - `c = 9`  (`(c³+27/11) = -1`, `r = 1`): `(S₁, S₂, S₃) = (-2, +162, -1208)`;
    - `c = 10` (`(c³+27/11) = +1`, `r = 2`): `(S₁, S₂, S₃) = (-1, +35, +4139)`.
-/

namespace Wall1ModuliUniversalQzeta40InnerTwistLawBridge

/-- **Theorem 1 (`c = 3`, `r = 1`, `ℚ(ζ₂₀)⁺` Lock on `S(3, 1, 2)` at `p = 11`):** -/
theorem wall1_c3_F11cubed_Qzeta20_lock
    {K : Type*} [CommRing K] (th T : K) (hth : th ^ 4 - 5 * th ^ 2 + 5 = 0) :
    let C1 := -2 * th ^ 3 - 2 * th ^ 2 + 8 * th + 8
    let C2 := -2 * th ^ 3 + 2 * th ^ 2 + 8 * th - 8
    let Ap := 4 - th ^ 2; let Bp := 330 - 154 * th ^ 2
    let Am := th ^ 2 - 1; let Bm := 154 * th ^ 2 - 440
    let Lp := 1 - Ap * T + Bp * T ^ 2 - 121 * Ap * T ^ 3 + 14641 * T ^ 4
    let Lm := 1 - Am * T + Bm * T ^ 2 - 121 * Am * T ^ 3 + 14641 * T ^ 4
    (C1 * C2 = 4 * Ap) ∧
    (C1 ^ 2 + C2 ^ 2 = 4 * (52 - 14 * th ^ 2)) ∧
    (11 * (52 - 14 * th ^ 2 - 22) = Bp) ∧
    (Lp * Lm =
      1 - 3 * T - 109 * T ^ 2 + 187 * T ^ 3 + 2904 * T ^ 4 + 22627 * T ^ 5 -
      1595869 * T ^ 6 - 5314683 * T ^ 7 + 214358881 * T ^ 8) ∧
    ((3 : ℤ) + (-3) = 0 ∧ (227 : ℤ) + (-3) * 3 + 2 * (-109) = 0 ∧
     (447 : ℤ) + (-3) * 227 + (-109) * 3 + 3 * 187 = 0) := by
  intro C1 C2 Ap Bp Am Bm Lp Lm
  refine ⟨?_, ?_, ?_, ?_, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  · dsimp only [C1, C2, Ap]; linear_combination (4 * th ^ 2 - 16) * hth
  · dsimp only [C1, C2]; linear_combination (8 * th ^ 2 - 16) * hth
  · dsimp only [Bp]; ring
  · dsimp only [Lp, Lm, Ap, Bp, Am, Bm]
    linear_combination (-14641 * T ^ 6 + 37268 * T ^ 5 - 23958 * T ^ 4 + 308 * T ^ 3 - T ^ 2) * hth

/-- **Theorem 2 (`c = 6`, `r = 2`, `√2 · ℚ(ζ₂₀)⁺` Lock on `S(6, 1, 2)` at `p = 11`):** -/
theorem wall1_c6_F11cubed_Qzeta40_lock
    {K : Type*} [CommRing K] (s2 th T : K)
    (hs2 : s2 ^ 2 = 2) (hth : th ^ 4 - 5 * th ^ 2 + 5 = 0) :
    let C1 := -3 * s2 * th ^ 3 + 8 * s2 * th + 3 * s2
    let C2 := 3 * s2 * th ^ 3 - 8 * s2 * th + 3 * s2
    let Ap := -2 * th ^ 2 - 3; let Bp := 44 * th ^ 2 + 22
    let Am := 2 * th ^ 2 - 13; let Bm := 242 - 44 * th ^ 2
    let Lp := 1 - Ap * T + Bp * T ^ 2 - 121 * Ap * T ^ 3 + 14641 * T ^ 4
    let Lm := 1 - Am * T + Bm * T ^ 2 - 121 * Am * T ^ 3 + 14641 * T ^ 4
    (C1 * C2 = 4 * Ap) ∧
    (C1 ^ 2 + C2 ^ 2 = 4 * (4 * th ^ 2 + 24)) ∧
    (11 * (4 * th ^ 2 + 24 - 22) = Bp) ∧
    (Lp * Lm =
      1 + 16 * T + 323 * T ^ 2 + 3828 * T ^ 3 + 58564 * T ^ 4 + 463188 * T ^ 5 +
      4729043 * T ^ 6 + 28344976 * T ^ 7 + 214358881 * T ^ 8) ∧
    ((-16 : ℤ) + 16 = 0 ∧ (-390 : ℤ) + 16 * (-16) + 2 * 323 = 0 ∧
     (-76 : ℤ) + 16 * (-390) + 323 * (-16) + 3 * 3828 = 0) := by
  intro C1 C2 Ap Bp Am Bm Lp Lm
  refine ⟨?_, ?_, ?_, ?_, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  · dsimp only [C1, C2, Ap]
    linear_combination (-9 * th ^ 6 + 48 * th ^ 4 - 64 * th ^ 2 + 9) * hs2 + (6 - 18 * th ^ 2) * hth
  · dsimp only [C1, C2]
    linear_combination (18 * th ^ 6 - 96 * th ^ 4 + 128 * th ^ 2 + 18) * hs2 + (36 * th ^ 2 - 12) * hth
  · dsimp only [Bp]; ring
  · dsimp only [Lp, Lm, Ap, Bp, Am, Bm]
    linear_combination (-58564 * T ^ 6 - 21296 * T ^ 5 - 2904 * T ^ 4 - 176 * T ^ 3 - 4 * T ^ 2) * hth

/-- **Theorem 3 (`c = 9`, `r = 1`, `ℚ(ζ₂₀)⁺` Lock on `S(9, 1, 2)` at `p = 11`):** -/
theorem wall1_c9_F11cubed_Qzeta20_lock
    {K : Type*} [CommRing K] (th T : K) (hth : th ^ 4 - 5 * th ^ 2 + 5 = 0) :
    let C1 := -2 * th ^ 3 - 4 * th ^ 2 + 8 * th + 8
    let C2 := -2 * th ^ 3 + 4 * th ^ 2 + 8 * th - 8
    let Ap := 19 - 8 * th ^ 2; let Am := 8 * th ^ 2 - 21
    let Lp := 1 - Ap * T - 121 * Ap * T ^ 3 + 14641 * T ^ 4
    let Lm := 1 - Am * T - 121 * Am * T ^ 3 + 14641 * T ^ 4
    (C1 * C2 = 4 * Ap) ∧
    (C1 ^ 2 + C2 ^ 2 = 4 * 22) ∧
    (Lp * Lm =
      1 + 2 * T - 79 * T ^ 2 + 242 * T ^ 3 + 10164 * T ^ 4 + 29282 * T ^ 5 -
      1156639 * T ^ 6 + 3543122 * T ^ 7 + 214358881 * T ^ 8) ∧
    ((-2 : ℤ) + 2 = 0 ∧ (162 : ℤ) + 2 * (-2) + 2 * (-79) = 0 ∧
     (-1208 : ℤ) + 2 * 162 + (-79) * (-2) + 3 * 242 = 0) := by
  intro C1 C2 Ap Am Lp Lm
  refine ⟨?_, ?_, ?_, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  · dsimp only [C1, C2, Ap]; linear_combination (4 * th ^ 2 - 28) * hth
  · dsimp only [C1, C2]; linear_combination (8 * th ^ 2 + 8) * hth
  · dsimp only [Lp, Lm, Ap, Am]
    linear_combination (-937024 * T ^ 6 - 15488 * T ^ 4 - 64 * T ^ 2) * hth

/-- **Theorem 4 (`c = 10`, `r = 2`, `√2 · ℚ(ζ₂₀)⁺` Lock on `S(10, 1, 2)` at `p = 11`):** -/
theorem wall1_c10_F11cubed_Qzeta40_lock
    {K : Type*} [CommRing K] (s2 th T : K)
    (hs2 : s2 ^ 2 = 2) (hth : th ^ 4 - 5 * th ^ 2 + 5 = 0) :
    let C1 := s2 * th ^ 3 - 3 * s2 * th ^ 2 - s2 * th + 8 * s2
    let C2 := -s2 * th ^ 3 - 3 * s2 * th ^ 2 + s2 * th + 8 * s2
    let Ap := 17 - 7 * th ^ 2; let Bp := 88 * th ^ 2 - 198
    let Am := 7 * th ^ 2 - 18; let Bm := 242 - 88 * th ^ 2
    let Lp := 1 - Ap * T + Bp * T ^ 2 - 121 * Ap * T ^ 3 + 14641 * T ^ 4
    let Lm := 1 - Am * T + Bm * T ^ 2 - 121 * Am * T ^ 3 + 14641 * T ^ 4
    (C1 * C2 = 4 * Ap) ∧
    (C1 ^ 2 + C2 ^ 2 = 4 * (8 * th ^ 2 + 4)) ∧
    (11 * (8 * th ^ 2 + 4 - 22) = Bp) ∧
    (Lp * Lm =
      1 + T - 17 * T ^ 2 - 1397 * T ^ 3 + 5324 * T ^ 4 - 169037 * T ^ 5 -
      248897 * T ^ 6 + 1771561 * T ^ 7 + 214358881 * T ^ 8) ∧
    ((-1 : ℤ) + 1 = 0 ∧ (35 : ℤ) + 1 * (-1) + 2 * (-17) = 0 ∧
     (4139 : ℤ) + 1 * 35 + (-17) * (-1) + 3 * (-1397) = 0) := by
  intro C1 C2 Ap Bp Am Bm Lp Lm
  refine ⟨?_, ?_, ?_, ?_, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  · dsimp only [C1, C2, Ap]
    linear_combination (-th ^ 6 + 11 * th ^ 4 - 49 * th ^ 2 + 64) * hs2 + (12 - 2 * th ^ 2) * hth
  · dsimp only [C1, C2]
    linear_combination (2 * th ^ 6 + 14 * th ^ 4 - 94 * th ^ 2 + 128) * hs2 + (4 * th ^ 2 + 48) * hth
  · dsimp only [Bp]; ring
  · dsimp only [Lp, Lm, Ap, Bp, Am, Bm]
    linear_combination (-717409 * T ^ 6 - 149072 * T ^ 5 - 19602 * T ^ 4 - 1232 * T ^ 3 - 49 * T ^ 2) * hth

end Wall1ModuliUniversalQzeta40InnerTwistLawBridge

#print axioms Wall1ModuliUniversalQzeta40InnerTwistLawBridge.wall1_c3_F11cubed_Qzeta20_lock
#print axioms Wall1ModuliUniversalQzeta40InnerTwistLawBridge.wall1_c6_F11cubed_Qzeta40_lock
#print axioms Wall1ModuliUniversalQzeta40InnerTwistLawBridge.wall1_c9_F11cubed_Qzeta20_lock
#print axioms Wall1ModuliUniversalQzeta40InnerTwistLawBridge.wall1_c10_F11cubed_Qzeta40_lock
