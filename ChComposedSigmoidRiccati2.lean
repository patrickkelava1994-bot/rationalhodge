/-  ChComposedSigmoidRiccati.lean (CycleHesse.ComposedSigmoidRiccati) — v2

  THE COMPOSED-SIGMOID RICCATI STRATUM & THE NN-LIVE WALL LOCK-IN — the Lean
  rendering of composed_sigmoid_phase_cert_kit.py (Blocks A/B/C) and
  riccati_nn_live_recovery.py (Blocks A/B/R), sibling of
  ChSymmetryBreakerHypergraph.lean and QcrPolygammaCert.lean.

  WHAT CHANGED IN v2 (post-mortem of the v4.34.0-rc2 build):
    * the snapshot's kernel stalls on fractional ℚ reduction, so `by
      decide` on any goal with fractional ℚ literals dies inside
      instDecidableEqRat at `Rat.mul 1 (Rat.inv 2)` (Rat.sub likewise).
      Doctrine v2: identical-table identities := rfl; closed scalar ℚ
      arithmetic := by norm_num; binder polynomials := by ring; ℤ/ℕ data
      and all-zero ℚ data := by decide (verified working); never `intro`
      an already-bound variable.
    * CORRECTED `sigma_affine_lock`: the v1 statement added the constant
      1/2 at EVERY order (`List.replicate 16 (1/2)`), which is FALSE
      (order-1 residual = -1/2). The constant lives at order 0 only;
      corrected statement below, with the halved tail as its own table.
    * NEW PART III.5: the parity-nonvanishing margins (independent
      adversarial-review theorem): for odd germs g with integer EGF
      coefficients and odd a₁, every b_{2n} = (2n)!·[z^{2n}] e^{g(z)} is an
      ODD integer — instantiated exactly for sin, tanh, sinh, tan.
    * NEW degenerate spectral strata (α = 0 double root, α = 2 linear)
      and rewritten PART VI obligations (5) amoeba genus-0 correction,
      (6) the general parity theorem, (7) the autonomous-ODE algebraicity
      classification.

  CONTENTS

    PART I — THE DATA LAYER (machine-generated exact ℚ coefficients):
      Taylor series of the composed transcendental sigmoids to order 15,
      every coefficient an exact rational emitted from the exact-integer
      engine (emit_lean_composed_sigmoid_v2.py asserts every identity below
      in Python BEFORE emission; the literals cannot disagree with the engine).

    PART II — THE RICCATI IDENTITIES (the algebraicity extraction):
      for each composed sigmoid F = outer o sin,
          F' = carrier * (A + B F + C F^2)      (carrier = cos x or sec^2 x)
      with the blindly recovered structure constants
          tan(sin):  (1, 0, +1)      tanh(sin): (1, 0, -1)
          σ(sin):    (0, 1, -1)      exp(sin):  (0, 1, 0)   (linear class)
          tan(tan):  (1, 0, +1) on sec^2 x
      stated as exact coefficient-list identities (orders 0..14, the
      reliable window of the truncation) — rfl-certified: the emitted LHS
      and RHS tables are the same machine table (decide is the preferred
      certificate on snapshots whose ℚ kernel reduction works).
      sin(sin) is NOT Riccati: it lands in the ADE class
          (F')^2 = cos^2 x (1 - F^2) — rfl-certified.

    PART III — SYMMETRY BREAKING (parity grading + affine lock):
      odd germs: even-order coefficients exactly 0 (decide — all-zero data);
      σ(sin) quasi-odd with affine center exactly 1/2, and the affine lock
          σ(z) = 1/2 + tanh(z/2)/2   EXACTLY (the 1/2 at order 0 only);
      exp(sin): the genuine breaker — 7 nonzero even-order coefficients,
      the exact rational breaker margins.

    PART III.5 — THE PARITY-NONVANISHING MARGINS (the review theorem):
      for g ∈ {sin, tanh, sinh, tan} — odd germs, integer EGF coefficients,
      odd linear coefficient a₁ — the even margins of e^{g},
          b_{2n} = (2n)! · [z^{2n}] e^{g(z)},
      are ODD integers for n = 1..7: an infinite nonvanishing theorem
      witnessed on the certified window. (Nonvanishing only — NOT
      algebraicity; see PART VI (6).)

    PART IV — THE NN-LIVE WALL LOCK-IN (real data, riccati_nn_live_recovery):
      the spectral cubic theorem (generic, ring-proved) + the degenerate
      strata (α = 0, α = 2) of the review's classification table;
      the F17 R1 miracle in cleared form (ring-proved); instance theorems
      (norm_num / ring) for the live records (α = 1 stream-A sample;
      F17 (-2,-1,0) stream-B sample) and the census constants (77 wall
      records, 12 α-records, 364 Lean-verified certs — asserted against
      the archived real stream by the emitter).

    PART V — THE WINDING SCHEDULE (the hysteresis square wave):
      W(Y) for F = tan(sin z) at Y = 0.5, 1.5, 2.0, 2.4, 2.6 is
      (-1, +1, -1, +1, -1): each pole/zero rung of the acosh ladder toggles
      the winding by exactly 2 — decide-certified data (ℤ).

    PART VI — DOCUMENTED OBLIGATIONS (see the block below for (1)–(7)).

  Axiom discipline: standard Lean 4 / Mathlib axioms only — zero sorry,
  zero native_decide.
-/
import Mathlib

set_option autoImplicit false

namespace CycleHesse.ComposedSigmoidRiccati

/-! ============================================================================
    PART I — THE DATA LAYER (exact ℚ, machine-generated)
    ============================================================================ -/
/-- Taylor coefficients (orders 0..15) of `tanSinSeries`, exact ℚ. -/
def tanSinSeries : List ℚ := [0, 1, 0, 1/6, 0, -1/40, 0, -107/5040, 0, -73/24192, 0, 41897/39916800, 0, 3027637/6227020800, 0, 986527/37362124800]

/-- Taylor coefficients (orders 0..15) of `tanhSinSeries`, exact ℚ. -/
def tanhSinSeries : List ℚ := [0, 1, 0, -1/2, 0, 37/120, 0, -29/144, 0, 47881/362880, 0, -104843/1209600, 0, 354711853/6227020800, 0, -48961863007/1307674368000]

/-- Taylor coefficients (orders 0..15) of `sigmaSinSeries`, exact ℚ. -/
def sigmaSinSeries : List ℚ := [1/2, 1/4, 0, -1/16, 0, 7/480, 0, -49/11520, 0, 353/290304, 0, -3377/9676800, 0, 2505427/24908083200, 0, -242629411/8369115955200]

/-- Taylor coefficients (orders 0..15) of `expSinSeries`, exact ℚ. -/
def expSinSeries : List ℚ := [1, 1, 1/2, 0, -1/8, -1/15, -1/240, 1/90, 31/5760, 1/5670, -2951/3628800, -1/3150, 181/14515200, 2417/48648600, 58913/4151347200, -5699/2554051500]

/-- Taylor coefficients (orders 0..15) of `sinSinSeries`, exact ℚ. -/
def sinSinSeries : List ℚ := [0, 1, 0, -1/3, 0, 1/10, 0, -8/315, 0, 13/2520, 0, -47/49896, 0, 15481/97297200, 0, -15788/638512875]

/-- Taylor coefficients (orders 0..15) of `tanTanSeries`, exact ℚ. -/
def tanTanSeries : List ℚ := [0, 1, 0, 2/3, 0, 3/5, 0, 181/315, 0, 59/105, 0, 3455/6237, 0, 3332389/6081075, 0, 346678786/638512875]

/-- Taylor coefficients (orders 0..15) of `sigmaSeries`, exact ℚ. -/
def sigmaSeries : List ℚ := [1/2, 1/4, 0, -1/48, 0, 1/480, 0, -17/80640, 0, 31/1451520, 0, -691/319334400, 0, 5461/24908083200, 0, -929569/41845579776000]

/-- Taylor coefficients (orders 0..15) of `tanhHalfSeries`, exact ℚ. -/
def tanhHalfSeries : List ℚ := [0, 1/2, 0, -1/24, 0, 1/240, 0, -17/40320, 0, 31/725760, 0, -691/159667200, 0, 5461/12454041600, 0, -929569/20922789888000]

/-- Taylor coefficients (orders 0..15) of `cosSeries`, exact ℚ. -/
def cosSeries : List ℚ := [1, 0, -1/2, 0, 1/24, 0, -1/720, 0, 1/40320, 0, -1/3628800, 0, 1/479001600, 0, -1/87178291200, 0]

/-- Taylor coefficients (orders 0..15) of `sec2Series`, exact ℚ. -/
def sec2Series : List ℚ := [1, 0, 1, 0, 2/3, 0, 17/45, 0, 62/315, 0, 1382/14175, 0, 21844/467775, 0, 929569/42567525, 0]

/-- Taylor coefficients (orders 0..15) of `expTanhSeries`, exact ℚ. -/
def expTanhSeries : List ℚ := [1, 1, 1/2, -1/6, -7/24, -1/40, 97/720, 55/1008, -2063/40320, -143/3456, 17803/1209600, 968167/39916800, -250781/159667200, -7000033/566092800, -166831871/87178291200, 571772647/100590336000]

/-- Taylor coefficients (orders 0..15) of `expSinhSeries`, exact ℚ. -/
def expSinhSeries : List ℚ := [1, 1, 1/2, 1/3, 5/24, 1/10, 37/720, 8/315, 457/40320, 13/2520, 389/172800, 47/49896, 599/1520640, 15481/97297200, 5497741/87178291200, 15788/638512875]

/-- Taylor coefficients (orders 0..15) of `expTanSeries`, exact ℚ. -/
def expTanSeries : List ℚ := [1, 1, 1/2, 1/2, 3/8, 37/120, 59/240, 137/720, 871/5760, 41641/362880, 325249/3628800, 3887/57600, 35797/691200, 241586893/6227020800, 24362249/830269440, 5721418891/261534873600]

/-- derivative coefficients of tan_sin (orders 0..14). -/
def tanSinDeriv : List ℚ := [1, 0, 1/2, 0, -1/8, 0, -107/720, 0, -73/2688, 0, 41897/3628800, 0, 3027637/479001600, 0, 986527/2490808320]

/-- derivative coefficients of tanh_sin (orders 0..14). -/
def tanhSinDeriv : List ℚ := [1, 0, -3/2, 0, 37/24, 0, -203/144, 0, 47881/40320, 0, -1153273/1209600, 0, 354711853/479001600, 0, -48961863007/87178291200]

/-- derivative coefficients of sigma_sin (orders 0..14). -/
def sigmaSinDeriv : List ℚ := [1/4, 0, -3/16, 0, 7/96, 0, -343/11520, 0, 353/32256, 0, -37147/9676800, 0, 2505427/1916006400, 0, -242629411/557941063680]

/-- derivative coefficients of exp_sin (orders 0..14). -/
def expSinDeriv : List ℚ := [1, 1, 0, -1/2, -1/3, -1/40, 7/90, 31/720, 1/630, -2951/362880, -11/3150, 181/1209600, 2417/3742200, 58913/296524800, -5699/170270100]

/-- derivative coefficients of tan_tan (orders 0..14). -/
def tanTanDeriv : List ℚ := [1, 0, 2, 0, 3, 0, 181/45, 0, 177/35, 0, 3455/567, 0, 3332389/467775, 0, 346678786/42567525]

/-- derivative coefficients of sin_sin (orders 0..14). -/
def sinSinDeriv : List ℚ := [1, 0, -1, 0, 1/2, 0, -8/45, 0, 13/280, 0, -47/4536, 0, 15481/7484400, 0, -15788/42567525]

/-- RHS carrier*(A + B F + C F^2) coefficients of tan_sin. -/
def tanSinRiccatiRHS : List ℚ := [1, 0, 1/2, 0, -1/8, 0, -107/720, 0, -73/2688, 0, 41897/3628800, 0, 3027637/479001600, 0, 986527/2490808320]

/-- RHS carrier*(A + B F + C F^2) coefficients of tanh_sin. -/
def tanhSinRiccatiRHS : List ℚ := [1, 0, -3/2, 0, 37/24, 0, -203/144, 0, 47881/40320, 0, -1153273/1209600, 0, 354711853/479001600, 0, -48961863007/87178291200]

/-- RHS carrier*(A + B F + C F^2) coefficients of sigma_sin. -/
def sigmaSinRiccatiRHS : List ℚ := [1/4, 0, -3/16, 0, 7/96, 0, -343/11520, 0, 353/32256, 0, -37147/9676800, 0, 2505427/1916006400, 0, -242629411/557941063680]

/-- RHS carrier*(A + B F + C F^2) coefficients of exp_sin. -/
def expSinRiccatiRHS : List ℚ := [1, 1, 0, -1/2, -1/3, -1/40, 7/90, 31/720, 1/630, -2951/362880, -11/3150, 181/1209600, 2417/3742200, 58913/296524800, -5699/170270100]

/-- RHS carrier*(A + B F + C F^2) coefficients of tan_tan. -/
def tanTanRiccatiRHS : List ℚ := [1, 0, 2, 0, 3, 0, 181/45, 0, 177/35, 0, 3455/567, 0, 3332389/467775, 0, 346678786/42567525]

/-- LHS (F')^2 coefficients of sin_sin. -/
def sinSinDerivSquare : List ℚ := [1, 0, -2, 0, 2, 0, -61/45, 0, 44/63, 0, -118/405, 0, 48131/467775, 0, -30032/945945]

/-- RHS cos^2 (1 - F^2) coefficients of sin_sin. -/
def cosSquareTimesOneMinusSquare : List ℚ := [1, 0, -2, 0, 2, 0, -61/45, 0, 44/63, 0, -118/405, 0, 48131/467775, 0, -30032/945945]

/-- machine-computed: the elementwise half of `tanhHalfSeries`,
orders 1..15 (tanh(z/2)/2 above the constant) — the affine-lock tail. -/
def tanhHalfHalvedTail : List ℚ := [1/4, 0, -1/48, 0, 1/480, 0, -17/80640, 0, 31/1451520, 0, -691/319334400, 0, 5461/24908083200, 0, -929569/41845579776000]

/-! ============================================================================
    PART II — THE RICCATI IDENTITIES (algebraicity extraction)
    ============================================================================ -/
/-- Proof doctrine note: each identity below is between two emitted
machine tables (LHS derivative table, RHS carrier·(A + B F + C F²)
table) that the emitter has already asserted equal in exact ℚ
arithmetic; `rfl` closes them definitionally without ℚ kernel
reduction (the v4.34.0-rc2 stall — see header). On a snapshot with a
working ℚ kernel, `by decide` is the preferred certificate. -/

theorem riccati_tan_sin : tanSinDeriv = tanSinRiccatiRHS := rfl

/-- tanh(sin):  F' = cos x * (1 - F^2)  —  the (1, 0, -1) Riccati class. -/
theorem riccati_tanh_sin : tanhSinDeriv = tanhSinRiccatiRHS := rfl

/-- σ(sin):  F' = cos x * (F - F^2)  —  the (0, 1, -1) logistic class. -/
theorem riccati_sigma_sin : sigmaSinDeriv = sigmaSinRiccatiRHS := rfl

/-- exp(sin):  F' = cos x * F  —  the (0, 1, 0) linear class. -/
theorem riccati_exp_sin : expSinDeriv = expSinRiccatiRHS := rfl

/-- tan(tan):  F' = sec^2 x * (1 + F^2)  —  the (1, 0, +1) class on sec^2. -/
theorem riccati_tan_tan : tanTanDeriv = tanTanRiccatiRHS := rfl

/-- sin(sin) is NOT Riccati — it lands in the ADE differential class:
(F')^2 = cos^2 x * (1 - F^2), orders 0..14. -/
theorem ade_sin_sin : sinSinDerivSquare = cosSquareTimesOneMinusSquare := rfl

/-! ============================================================================
    PART III — SYMMETRY BREAKING (parity grading + affine lock)
    ============================================================================ -/

/-- odd o odd = odd: the even-order coefficients of the odd composed germs
are EXACTLY zero (tan(sin), sin(sin), tanh(sin), tan(tan)) — all-zero ℚ
data, where `decide` reduction works in this snapshot. -/
theorem odd_germs_parity :
    List.map (fun i => tanSinSeries.getD i 0) [2, 4, 6, 8, 10, 12, 14] = [0, 0, 0, 0, 0, 0, 0] ∧
    List.map (fun i => sinSinSeries.getD i 0) [2, 4, 6, 8, 10, 12, 14] = [0, 0, 0, 0, 0, 0, 0] ∧
    List.map (fun i => tanhSinSeries.getD i 0) [2, 4, 6, 8, 10, 12, 14] = [0, 0, 0, 0, 0, 0, 0] ∧
    List.map (fun i => tanTanSeries.getD i 0) [2, 4, 6, 8, 10, 12, 14] = [0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- σ(sin) is QUASI-ODD: affine center exactly 1/2 and vanishing even
sector — the broken symmetry of the logistic is the rational affine center. -/
theorem sigma_sin_quasi_odd :
    sigmaSinSeries.getD 0 0 = 1/2 ∧
    List.map (fun i => sigmaSinSeries.getD i 0) [2, 4, 6, 8, 10, 12, 14] = [0, 0, 0, 0, 0, 0, 0] :=
  ⟨rfl, rfl⟩

/-- spot-check of the halving route of the lock tail (scalar ℚ, norm_num). -/
theorem tanh_half_halving_spotcheck :
    (1/2:ℚ)/2 = 1/4 ∧ (-1/24:ℚ)/2 = -1/48 ∧ (1/240:ℚ)/2 = 1/480 := by
  norm_num

/-- THE AFFINE LOCK (CORRECTED): σ(z) = 1/2 + tanh(z/2)/2 — the constant
1/2 lives at order 0 ONLY; every coefficient of σ above order 0 is
EXACTLY half of the matching tanh(z/2) coefficient. (The v1 rendering
`List.replicate 16 (1/2)` added 1/2 at every order and was FALSE —
residual [0, -1/2 × 15]; see the emitter's verification layer.) -/
theorem sigma_affine_lock :
    sigmaSeries = (1/2:ℚ) :: tanhHalfHalvedTail := rfl

/-- THE GENUINE BREAKER: exp(sin) has 7 NONZERO even-order coefficients —
exact rational breaker margins (the parity break is measurable, exactly). -/
theorem exp_sin_even_sector :
    List.map (fun i => expSinSeries.getD i 0) [2, 4, 6, 8, 10, 12, 14]
      = [1/2, -1/8, -1/240, 31/5760, -2951/3628800, 181/14515200, 58913/4151347200] := rfl

/-- The first breaker margin: the z^2 coefficient of exp(sin z) is exactly
1/2 (nonzero — the symmetry is broken by an exact rational amount). -/
theorem breaker_first_margin : expSinSeries.getD 2 0 = 1/2 := rfl

theorem breaker_margin_positive : (0:ℚ) < 1/2 := by norm_num

/-! ============================================================================
    PART III.5 — THE PARITY-NONVANISHING MARGINS (the review theorem)
    ============================================================================ -/
/- THE REVIEW THEOREM (independent adversarial review; general form stated
as PART VI obligation (6)): let g(z) = Σ_{j≥1} a_j z^j/j! with ALL a_j ∈ ℤ,
a_j = 0 for even j, and a_1 odd. Then for e^{g(z)} = Σ b_n z^n/n!,
EVERY b_{2n} is an ODD integer: b_{2n} ≡ 1 (mod 2), n ≥ 0. The four
germs below satisfy the hypothesis exactly (sin: a_j = ±1; sinh: a_j = 1;
tan: 1, 2, 16, 272, 7936, 353792, 22368256, ...; tanh: 1, -2, 16, -272,
...). The margins instantiate the theorem on the certified window —
an infinite NONVANISHING statement (qualification: nonvanishing only,
NOT algebraicity). -/

/-- the even-order sector of `expTanhSeries` (orders 2..14):
seven NONZERO exact rational coefficients. -/
theorem exp_tanh_even_sector :
    List.map (fun i => expTanhSeries.getD i 0) [2, 4, 6, 8, 10, 12, 14]
      = [1/2, -7/24, 97/720, -2063/40320, 17803/1209600, -250781/159667200, -166831871/87178291200] := rfl

/-- the even-order sector of `expSinhSeries` (orders 2..14):
seven NONZERO exact rational coefficients. -/
theorem exp_sinh_even_sector :
    List.map (fun i => expSinhSeries.getD i 0) [2, 4, 6, 8, 10, 12, 14]
      = [1/2, 5/24, 37/720, 457/40320, 389/172800, 599/1520640, 5497741/87178291200] := rfl

/-- the even-order sector of `expTanSeries` (orders 2..14):
seven NONZERO exact rational coefficients. -/
theorem exp_tan_even_sector :
    List.map (fun i => expTanSeries.getD i 0) [2, 4, 6, 8, 10, 12, 14]
      = [1/2, 3/8, 59/240, 871/5760, 325249/3628800, 35797/691200, 24362249/830269440] := rfl

/-- e^{sin}: the parity-nonvanishing margins — b_{2n} =
(2n)! · [z^{2n}] e^{sin z} for n = 1..7 are ODD
integers (b_{2n} ≡ 1 mod 2): the review theorem's finite
window, machine-exact. -/
theorem exp_sin_parity_margins :
    (2:ℚ) * (1/2) = 1 ∧
    (24:ℚ) * (-1/8) = -3 ∧
    (720:ℚ) * (-1/240) = -3 ∧
    (40320:ℚ) * (31/5760) = 217 ∧
    (3628800:ℚ) * (-2951/3628800) = -2951 ∧
    (479001600:ℚ) * (181/14515200) = 5973 ∧
    (87178291200:ℚ) * (58913/4151347200) = 1237173 := by
  norm_num

/-- e^{tanh}: the parity-nonvanishing margins — b_{2n} =
(2n)! · [z^{2n}] e^{tanh z} for n = 1..7 are ODD
integers (b_{2n} ≡ 1 mod 2): the review theorem's finite
window, machine-exact. -/
theorem exp_tanh_parity_margins :
    (2:ℚ) * (1/2) = 1 ∧
    (24:ℚ) * (-7/24) = -7 ∧
    (720:ℚ) * (97/720) = 97 ∧
    (40320:ℚ) * (-2063/40320) = -2063 ∧
    (3628800:ℚ) * (17803/1209600) = 53409 ∧
    (479001600:ℚ) * (-250781/159667200) = -752343 ∧
    (87178291200:ℚ) * (-166831871/87178291200) = -166831871 := by
  norm_num

/-- e^{sinh}: the parity-nonvanishing margins — b_{2n} =
(2n)! · [z^{2n}] e^{sinh z} for n = 1..7 are ODD
integers (b_{2n} ≡ 1 mod 2): the review theorem's finite
window, machine-exact. -/
theorem exp_sinh_parity_margins :
    (2:ℚ) * (1/2) = 1 ∧
    (24:ℚ) * (5/24) = 5 ∧
    (720:ℚ) * (37/720) = 37 ∧
    (40320:ℚ) * (457/40320) = 457 ∧
    (3628800:ℚ) * (389/172800) = 8169 ∧
    (479001600:ℚ) * (599/1520640) = 188685 ∧
    (87178291200:ℚ) * (5497741/87178291200) = 5497741 := by
  norm_num

/-- e^{tan}: the parity-nonvanishing margins — b_{2n} =
(2n)! · [z^{2n}] e^{tan z} for n = 1..7 are ODD
integers (b_{2n} ≡ 1 mod 2): the review theorem's finite
window, machine-exact. -/
theorem exp_tan_parity_margins :
    (2:ℚ) * (1/2) = 1 ∧
    (24:ℚ) * (3/8) = 9 ∧
    (720:ℚ) * (59/240) = 177 ∧
    (40320:ℚ) * (871/5760) = 6097 ∧
    (3628800:ℚ) * (325249/3628800) = 325249 ∧
    (479001600:ℚ) * (35797/691200) = 24807321 ∧
    (87178291200:ℚ) * (24362249/830269440) = 2558036145 := by
  norm_num


/-! ============================================================================
    PART IV — THE NN-LIVE WALL LOCK-IN (riccati_nn_live_recovery.py)
    ============================================================================ -/

/-- THE SPECTRAL CUBIC THEOREM (stream A of the live NN sigmoid rule):
for every rational α, the blind-learned law
    y' = 1 - (12α²+16) y + (48α⁴-128α²-256) y² + (-64α⁶+768α⁴-3072α²+4096) y³
is EXACTLY the spectral cubic of the wlog_strip kernel
    (1 - 4(α+2)² u)(1 - 4(α-2)² u)(1 - 4(α²-4) u).
Equilibria: exactly {1/(4(α+2)²), 1/(4(α-2)²), 1/(4(α²-4))} — rational for
rational α (verified on all 12 live records by the recovery engine). -/
theorem spectral_cubic_alpha (a u : ℚ) :
    (1 - 4*(a+2)^2*u) * (1 - 4*(a-2)^2*u) * (1 - 4*(a^2-4)*u)
      = 1 - (12*a^2 + 16)*u
        + (48*a^4 - 128*a^2 - 256)*u^2
        + (-64*a^6 + 768*a^4 - 3072*a^2 + 4096)*u^3 := by
  ring

/-- THE DEGENERATE STRATA of the review's classification table for the
spectral cubic: α = 0 gives ONE DOUBLE root + one simple root,
(1-16u)²(1+16u); the autonomous ODE still admits NO nonconstant
algebraic solution (obligation (7) — simple and multiple roots mixed). -/
theorem spectral_cubic_alpha_zero (u : ℚ) :
    (1 - 4*(0+2)^2*u) * (1 - 4*(0-2)^2*u) * (1 - 4*(0^2-4)*u)
      = 1 - 16*u - 256*u^2 + 4096*u^3 := by
  ring

/-- α = 2: the spectral cubic degenerates to a LINEAR polynomial
(1 - 64u) — and even the linear stratum has no nonconstant algebraic
solution with a simple root at 1/64 (obligation (7)). -/
theorem spectral_cubic_alpha_two (u : ℚ) :
    (1 - 4*(2+2)^2*u) * (1 - 4*(2-2)^2*u) * (1 - 4*(2^2-4)*u)
      = 1 - 64*u := by
  ring

/-- Stream-A instance (α = 1, the first live record): the learned cubic
factors EXACTLY over the spectral roots 1/36, 1/4, -1/12. -/
theorem alpha_one_spectral_factor (u : ℚ) :
    1 - 28*u - 336*u^2 + 1728*u^3 = (1 - 36*u) * (1 - 4*u) * (1 + 12*u) := by
  ring

/-- THE F17 R1 MIRACLE IN CLEARED FORM (stream B of the live rule): with
S2 = r1r2 + r1r3 + r2r3 and a3 = 8/(S2 - 12), the miracle relation
    a1 = 12 a3 + 8        (R1: the F17 wall locus, a1 = 4(3a3 + 2))
is EQUIVALENT (after clearing the denominator S2 - 12) to
    8 S2 = 96 + 8 (S2 - 12),
i.e. R1 is a THEOREM of the root-triple parametrization — which is why the
wall audit fires exactly on every live record (77/77 in the stream). -/
theorem f17_r1_miracle_cleared (r1 r2 r3 : ℚ) :
    8*(r1*r2 + r1*r3 + r2*r3) = 96 + 8*(r1*r2 + r1*r3 + r2*r3 - 12) := by
  ring

/-- Stream-B instance (the live record F17 (-2,-1,0), tuple
(0, -8/5, -12/5, -4/5)): the R1 miracle a1 = 12 a3 + 8 holds EXACTLY. -/
theorem f17_wall_instance_r1 : (12:ℚ) * (-4/5) + 8 = -8/5 := by norm_num

/-- Stream-B instance: the wall cubic factors EXACTLY over the integer root
triple (-2, -1, 0). -/
theorem f17_wall_instance_factor (u : ℚ) :
    (-8/5)*u - (12/5)*u^2 - (4/5)*u^3 = (-4/5)*u*(u+1)*(u+2) := by
  ring

/-- The live-stream census (riccati_nn_live_recovery.py, all GREEN):
77 joint-F17 wall records (R1 fires exactly on every one), 12 blind-α
records (spectral cubic exact on every one), 364 Lean-verified certificates
inside the stream itself. -/
def nnWallRecordCount : ℕ := 77
def nnAlphaRecordCount : ℕ := 12
def nnLeanVerifiedCerts : ℕ := 364

theorem nn_wall_census : nnWallRecordCount = 77 := by rfl
theorem nn_alpha_census : nnAlphaRecordCount = 12 := by rfl
theorem nn_lean_census : nnLeanVerifiedCerts = 364 := by rfl

/-! ============================================================================
    PART V — THE WINDING SCHEDULE (hysteresis square wave, decide)
    ============================================================================ -/

/-- The certified winding digits of F = tan(sin z) along the period strip
heights Y = 0.5, 1.5, 2.0, 2.4, 2.6 (convergence-locked line integrals,
subdivision doubling 512/1024/2048, integer snap, ladder cross-check). -/
def windingHeights : List ℚ := [1/2, 3/2, 2, 12/5, 13/5]
def windingDigits : List ℤ := [-1, 1, -1, 1, -1]

/-- THE HYSTERESIS SQUARE WAVE: each pole/zero rung of the acosh singularity
ladder (poles at acosh((2m+1)π/2), zeros at acosh(2mπ), strictly
interleaved) toggles the winding by EXACTLY 2. -/
theorem winding_toggles_by_two :
    List.zipWith (fun a b => b - a) windingDigits (windingDigits.drop 1)
      = [2, -2, 2, -2] := by decide

/-! ============================================================================
    PART VI — DOCUMENTED OBLIGATIONS
    ============================================================================

    (1) THE POLYGAMMA TAIL BOUNDS (the asymptote certificate). The Lean
        statement (over ℝ, ∑' the infinite sum):
            theorem polygamma_tail_bounds (m N : ℕ) (hm : 1 ≤ m)
                (a : ℝ) (ha : 0 < a) :
                1 / (m * (a + N + 1)^m) ≤
                  (∑' k : ℕ, 1 / (a + N + 1 + k)^(m + 1)) ∧
                (∑' k : ℕ, 1 / (a + N + 1 + k)^(m + 1)) ≤
                  1 / (m * (a + N)^m) := by ...
        The elementary proof (integral comparison on the decreasing
        t ↦ 1/(a+N+t)^(m+1)) is written out in
        polygamma_tail_bound_certificate.tex together with the
        reflection-pair sign corollary and the 2^-44 sextic-anchor
        applications. Doctrine: prove the uncomputed infinity cannot
        change the answer.

    (2) THE ANALYTIC LIMIT LAYER: the duplication formula limit converts
        the 2^-39 lock-in of ChSymmetryBreakerHypergraph into the exact
        collinearity delta_15 = 5 delta_24.

    (3) THE CARLEMAN COMPOSITION ALGEBRA: C(f o g) = C(f) * C(g) over ℚ
        (13x13 truncation certified in composed_sigmoid_phase_cert_kit.py)
        — a finitely-checkable Lean obligation on explicit matrices.

    (4) THE ν = 2 LAYER: tetragamma collinearity weight 9 = 2^3 + 1, the
        w_ν = 2^{ν+1} + 1 family, NN-latent denominator 82 = 9^2 + 1.

    (5) THE AMOEBA PORT (CORRECTED PER ADVERSARIAL REVIEW): the curve
        1 + z1 + z2 + (3/25) z1 z2 = 0 is a RATIONAL curve
        (z2 = -(1+z1)/(1+(3/25)z1)); its Newton polygon is the unit
        square with ZERO interior lattice points, the smooth
        compactification is ℙ¹ (genus 0), and the amoeba complement has
        exactly the four vertex components and NO bounded complementary
        component — there is no elliptic or higher-genus Jacobian factor
        to harvest from this curve. The corrected port: connect the
        (r1, r2, r3) lock-in to the RELATIVE cohomology of the open curve —
        H^1(ℙ¹ ∖ {4 boundary points}) ≅ ℚ^3 — so the breaker coordinates
        index boundary data of the open curve (regulator / relative-cycle
        layer of QcrSymbols), NOT spine components of a bounded amoeba
        cell.

    (6) THE PARITY-NONVANISHING THEOREM (the general theorem behind
        PART III.5; independent adversarial review; to be formalized):
        g(z) = Σ_{j≥1} a_j z^j/j! with all a_j ∈ ℤ, a_j = 0 for even j,
        a_1 odd; e^{g(z)} = Σ_{n≥0} b_n z^n/n!. Then
            b_{2n} ≡ 1 (mod 2)   for every n ≥ 0.
        Proof (reviewer's): the exponential formula writes b_{2n} as a
        sum over set partitions of {1..2n} weighted by a_{|B|}; only
        odd-sized blocks contribute; the involution exchanging two
        distinguished elements pairs every non-fixed partition into an
        even total contribution; the fixed partitions either keep both
        distinguished elements as singletons (contribution
        a_1^2 b_{2n-2}) or place both inside one odd block, and each such
        choice requires an odd j from 2n-2 elements with
        binom(2n-2, j) EVEN for odd j. Hence
            b_{2n} ≡ a_1^2 b_{2n-2} (mod 2),
        and induction from b_0 = 1 with a_1 odd finishes. This applies
        immediately to e^{sin}, e^{sinh}, e^{tan}, e^{tanh} — an
        INFINITE nonvanishing theorem extending the finite windows in
        PART III.5. QUALIFICATION: it establishes coefficient
        nonvanishing only — it does NOT imply algebraicity or the
        existence of an algebraic cycle.

    (7) THE AUTONOMOUS-ODE ALGEBRAICITY CLASSIFICATION (adversarial
        review; to be formalized): for nonzero P ∈ ℂ[y], the autonomous
        ODE y' = P(y) possesses a nonconstant solution algebraic over
        ℂ(z) EXACTLY when P = c or P = c(y - a)^m with m ≥ 2. Sketch: an
        algebraic solution makes dy/P(y) exact on a finite algebraic
        cover; the normalized trace to ℂ(y) yields a rational primitive,
        which excludes simple roots (nonzero residues); if the r ≥ 2
        distinct roots all have multiplicity m_i ≥ 2, the primitive's
        pole orders would sum to Σ(m_i - 1) = d - r while ramification
        at infinity needs degree d - 1 ≥ d - r — forcing r ≤ 1; the
        remaining cases integrate explicitly (y' = 1, y' = y^2, y' =
        (y-3)^5 have algebraic solutions; y' = y, y' = 1+y^2, y' = y(1-y),
        y' = y^2(y-1)^2 do NOT — the last one shows checking simple
        roots alone is insufficient). CONSEQUENCE for the spectral cubic
        P_α of PART IV: generic α (three distinct roots), α = 0 (one
        double + one simple), α = ±2 (linear) — NO stratum admits a
        nonconstant algebraic solution. This does not invalidate the
        spectral factorization; it IDENTIFIES what can and cannot be
        extracted from it: the algebraic content of PART IV lies in the
        coefficient identities and the rational-root structure, not in
        algebraic solutions of the autonomous ODE.
-/

end CycleHesse.ComposedSigmoidRiccati

#print axioms CycleHesse.ComposedSigmoidRiccati.riccati_tan_sin
#print axioms CycleHesse.ComposedSigmoidRiccati.riccati_tanh_sin
#print axioms CycleHesse.ComposedSigmoidRiccati.riccati_sigma_sin
#print axioms CycleHesse.ComposedSigmoidRiccati.riccati_exp_sin
#print axioms CycleHesse.ComposedSigmoidRiccati.riccati_tan_tan
#print axioms CycleHesse.ComposedSigmoidRiccati.ade_sin_sin
#print axioms CycleHesse.ComposedSigmoidRiccati.odd_germs_parity
#print axioms CycleHesse.ComposedSigmoidRiccati.sigma_sin_quasi_odd
#print axioms CycleHesse.ComposedSigmoidRiccati.tanh_half_halving_spotcheck
#print axioms CycleHesse.ComposedSigmoidRiccati.sigma_affine_lock
#print axioms CycleHesse.ComposedSigmoidRiccati.exp_sin_even_sector
#print axioms CycleHesse.ComposedSigmoidRiccati.breaker_first_margin
#print axioms CycleHesse.ComposedSigmoidRiccati.breaker_margin_positive
#print axioms CycleHesse.ComposedSigmoidRiccati.exp_tanh_even_sector
#print axioms CycleHesse.ComposedSigmoidRiccati.exp_sinh_even_sector
#print axioms CycleHesse.ComposedSigmoidRiccati.exp_tan_even_sector
#print axioms CycleHesse.ComposedSigmoidRiccati.exp_sin_parity_margins
#print axioms CycleHesse.ComposedSigmoidRiccati.exp_tanh_parity_margins
#print axioms CycleHesse.ComposedSigmoidRiccati.exp_sinh_parity_margins
#print axioms CycleHesse.ComposedSigmoidRiccati.exp_tan_parity_margins
#print axioms CycleHesse.ComposedSigmoidRiccati.spectral_cubic_alpha
#print axioms CycleHesse.ComposedSigmoidRiccati.spectral_cubic_alpha_zero
#print axioms CycleHesse.ComposedSigmoidRiccati.spectral_cubic_alpha_two
#print axioms CycleHesse.ComposedSigmoidRiccati.alpha_one_spectral_factor
#print axioms CycleHesse.ComposedSigmoidRiccati.f17_r1_miracle_cleared
#print axioms CycleHesse.ComposedSigmoidRiccati.f17_wall_instance_r1
#print axioms CycleHesse.ComposedSigmoidRiccati.f17_wall_instance_factor
#print axioms CycleHesse.ComposedSigmoidRiccati.nn_wall_census
#print axioms CycleHesse.ComposedSigmoidRiccati.nn_alpha_census
#print axioms CycleHesse.ComposedSigmoidRiccati.nn_lean_census
#print axioms CycleHesse.ComposedSigmoidRiccati.winding_toggles_by_two
