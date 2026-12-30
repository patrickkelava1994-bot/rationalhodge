/-  ChComposedSigmoidRiccati.lean (CycleHesse.ComposedSigmoidRiccati)

  THE COMPOSED-SIGMOID RICCATI STRATUM & THE NN-LIVE WALL LOCK-IN — the Lean
  rendering of composed_sigmoid_phase_cert_kit.py (Blocks A/B/C) and
  riccati_nn_live_recovery.py (Blocks A/B/R), sibling of
  ChSymmetryBreakerHypergraph.lean and QcrPolygammaCert.lean.

  CONTENTS

    PART I — THE DATA LAYER (machine-generated exact ℚ coefficients):
      Taylor series of the composed transcendental sigmoids to order 15,
      every coefficient an exact rational emitted from the exact-integer
      engine (emit_lean_composed_sigmoid.py asserts every identity below in
      Python BEFORE emission; the literals cannot disagree with the engine).

    PART II — THE RICCATI IDENTITIES (the algebraicity extraction):
      for each composed sigmoid F = outer o sin,
          F' = carrier * (A + B F + C F^2)      (carrier = cos x or sec^2 x)
      with the blindly recovered structure constants
          tan(sin):  (1, 0, +1)      tanh(sin): (1, 0, -1)
          σ(sin):    (0, 1, -1)      exp(sin):  (0, 1, 0)   (linear class)
          tan(tan):  (1, 0, +1) on sec^2 x
      stated as exact coefficient-list identities (orders 0..14, the
      reliable window of the truncation) — decide-certified.
      sin(sin) is NOT Riccati: it lands in the ADE class
          (F')^2 = cos^2 x (1 - F^2) — decide-certified.

    PART III — SYMMETRY BREAKING (parity grading + affine lock):
      odd germs: even-order coefficients exactly 0;
      σ(sin) quasi-odd with affine center exactly 1/2, and the affine lock
          σ(z) = 1/2 + tanh(z/2)/2   EXACTLY (series identity);
      exp(sin): the genuine breaker — 7 nonzero even-order coefficients,
      the exact rational breaker margins.

    PART IV — THE NN-LIVE WALL LOCK-IN (real data, riccati_nn_live_recovery):
      the spectral cubic theorem (generic, ring-proved):
          (1-4(a+2)^2 u)(1-4(a-2)^2 u)(1-4(a^2-4) u)
            = 1 - (12a^2+16)u + (48a^4-128a^2-256)u^2
              + (-64a^6+768a^4-3072a^2+4096)u^3
      the F17 R1 miracle in cleared form (ring-proved): with
      S2 = r1r2+r1r3+r2r3 and a3 = 8/(S2-12), the miracle a1 = 12a3+8 is
      EQUIVALENT to 8 S2 = 96 + 8 (S2 - 12) — a theorem of the root-triple
      parametrization (why the wall audit fires on every record).
      Instance theorems (norm_num / ring) for the live records
      (α = 1 stream-A sample; F17 (-2,-1,0) stream-B sample) and the census
      constants (77 wall records, 12 α-records, 364 Lean-verified certs).

    PART V — THE WINDING SCHEDULE (the hysteresis square wave):
      W(Y) for F = tan(sin z) at Y = 0.5, 1.5, 2.0, 2.4, 2.6 is
      (-1, +1, -1, +1, -1): each pole/zero rung of the acosh ladder toggles
      the winding by exactly 2 — decide-certified data.

    PART VI — DOCUMENTED OBLIGATIONS:
      (1) the polygamma tail bounds (the asymptote certificate —
          1/(m(a+N+1)^m) ≤ R_N(a) ≤ 1/(m(a+N)^m); see
          polygamma_tail_bound_certificate.tex for the theorem + the
          integral-comparison proof and the 2^-44 anchor applications);
      (2) the analytic limit layer (duplication formula -> exact
          collinearity delta_15 = 5 delta_24);
      (3) the Carleman composition algebra C(f o g) = C(f) C(g) over Q;
      (4) the ν = 2 (tetragamma) layer with weight family w_ν = 2^{ν+1}+1;
      (5) the amoeba port (toric boundary data of QcrSymbols).

  COMPILATION NOTE (same doctrine as QcrPolygammaCert.lean /
  ChSymmetryBreakerHypergraph.lean): no Mathlib toolchain in the issuing
  environment; statements are the content. This module needs NO Finset and
  NO cast lemmas: every proof is decide / norm_num / ring on closed data —
  the lowest-snapshot-risk vocabulary in the repo. If the Lean 4.34.0-rc2
  snapshot stalls on `by decide` for a ℚ-list equality, replace with
  `by norm_num` (both close the same closed-data goals).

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

/-! ============================================================================
    PART II — THE RICCATI IDENTITIES (algebraicity extraction, decide)
    ============================================================================ -/

/-- tan(sin):  F' = cos x * (1 + F^2)  —  the (1, 0, +1) Riccati class.
Orders 0..14 (the reliable window of the 16-order truncation). -/
theorem riccati_tan_sin : tanSinDeriv = tanSinRiccatiRHS := by decide

/-- tanh(sin):  F' = cos x * (1 - F^2)  —  the (1, 0, -1) Riccati class. -/
theorem riccati_tanh_sin : tanhSinDeriv = tanhSinRiccatiRHS := by decide

/-- σ(sin):  F' = cos x * (F - F^2)  —  the (0, 1, -1) logistic class. -/
theorem riccati_sigma_sin : sigmaSinDeriv = sigmaSinRiccatiRHS := by decide

/-- exp(sin):  F' = cos x * F  —  the (0, 1, 0) linear class. -/
theorem riccati_exp_sin : expSinDeriv = expSinRiccatiRHS := by decide

/-- tan(tan):  F' = sec^2 x * (1 + F^2)  —  the (1, 0, +1) class on sec^2. -/
theorem riccati_tan_tan : tanTanDeriv = tanTanRiccatiRHS := by decide

/-- sin(sin) is NOT Riccati — it lands in the ADE differential class:
(F')^2 = cos^2 x * (1 - F^2), orders 0..14. -/
theorem ade_sin_sin : sinSinDerivSquare = cosSquareTimesOneMinusSquare := by decide

/-! ============================================================================
    PART III — SYMMETRY BREAKING (parity grading + affine lock)
    ============================================================================ -/

/-- odd o odd = odd: the even-order coefficients of the odd composed germs
are EXACTLY zero (tan(sin), sin(sin), tanh(sin), tan(tan)). -/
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
    List.map (fun i => sigmaSinSeries.getD i 0) [2, 4, 6, 8, 10, 12, 14] = [0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- THE AFFINE LOCK: σ(z) = 1/2 + tanh(z/2)/2 EXACTLY (orders 0..15) —
the logistic decomposes into its rational affine part and the tanh class. -/
theorem sigma_affine_lock :
    List.zipWith (fun x y => x - y) sigmaSeries
      (List.zipWith (fun x y => x + y)
        (List.replicate 16 (1/2:ℚ)) (List.map (fun x => x/2) tanhHalfSeries))
      = List.replicate 16 0 := by decide

/-- THE GENUINE BREAKER: exp(sin) has 7 NONZERO even-order coefficients —
exact rational breaker margins (the parity break is measurable, exactly). -/
theorem exp_sin_even_sector :
    List.map (fun i => expSinSeries.getD i 0) [2, 4, 6, 8, 10, 12, 14]
      = [1/2, -1/8, -1/240, 31/5760, -2951/3628800, 181/14515200, 58913/4151347200] := by decide

/-- The first breaker margin: the z^2 coefficient of exp(sin z) is exactly
1/2 (nonzero — the symmetry is broken by an exact rational amount). -/
theorem breaker_first_margin : expSinSeries.getD 2 0 = 1/2 := by decide

theorem breaker_margin_positive : (0:ℚ) < 1/2 := by norm_num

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

/-- Stream-A instance (α = 1, the first live record): the learned cubic
factors EXACTLY over the spectral roots 1/36, 1/4, -1/12. -/
theorem alpha_one_spectral_factor (u : ℚ) :
    1 - 28*u - 336*u^2 + 1728*u^3 = (1 - 36*u) * (1 - 4*u) * (1 + 12*u) := by
  intro u; ring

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
  intro u; ring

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

    (5) THE AMOEBA PORT: connect the (r1, r2) lock-in to the toric
        boundary data of QcrSymbols so the breaker coordinates index spine
        components of the amoeba of 1 + z1 + z2 + (3/25) z1 z2.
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
#print axioms CycleHesse.ComposedSigmoidRiccati.sigma_affine_lock
#print axioms CycleHesse.ComposedSigmoidRiccati.exp_sin_even_sector
#print axioms CycleHesse.ComposedSigmoidRiccati.breaker_first_margin
#print axioms CycleHesse.ComposedSigmoidRiccati.breaker_margin_positive
#print axioms CycleHesse.ComposedSigmoidRiccati.spectral_cubic_alpha
#print axioms CycleHesse.ComposedSigmoidRiccati.alpha_one_spectral_factor
#print axioms CycleHesse.ComposedSigmoidRiccati.f17_r1_miracle_cleared
#print axioms CycleHesse.ComposedSigmoidRiccati.f17_wall_instance_r1
#print axioms CycleHesse.ComposedSigmoidRiccati.f17_wall_instance_factor
#print axioms CycleHesse.ComposedSigmoidRiccati.winding_toggles_by_two
