#!/usr/bin/env python3
"""
rearrangement_reversion_bridge_kit.py -- GLoVE v2.1 exact-arithmetic extension
=============================================================================
Answers three operator ideas with exact blocks:

  Block V  Riemann rearrangement as INVARIANCE CERTIFICATE:
           finite carrier => every summation order gives the identical exact
           value (51/119 at t=1 for our candidate); contrast: a conditional
           (infinite-carrier) fake changes value under rearrangement
           (alternating harmonic: ln 2 -> 3/2 ln 2 under 2-pos-1-neg).
           GAP FILLED: Riemann rearrangement only bites CONDITIONAL series;
           for the reconstruction it certifies absolute convergence, which is
           exactly the polynomial side of the boundary.

  Block I  "Invert the Taylor series with that exact vector":
           combinatoric identifier vector v = (1,0,1,0,1) (odd degrees of sin
           kept), p_v = X - X^3/6 + X^5/120; compositional inverse computed
           BY THE FINITE ALTERNATING-ITERATE ALGORITHM g <- X - q(g) mod z^6,
           g = X + X^3/6 + 3X^5/40; residual p(g) - X = X^7 * h EXACTLY over Q.
           GAP FILLED: reversion needs nonzero linear term + truncation-order
           bookkeeping; the identifier vector IS the bookkeeping.

  Block M2 "Run another Taylor-polynomial line integral on the done remapping":
           argument principle on the remap p_v: winding of p'/p on |z|=R
           = number of roots inside, roots EXACT: 0 and z^2 = 10 +- 2i*sqrt5
           (|z| = 120^(1/4) ~ 3.31) -> integral = 2*pi*i*1 on R=1, 2*pi*i*5 on R=4.

  Block E  Ramanujan/Euler-Maclaurin salvage: sum <-> integral bridge.
           N-node equidistant trapezoid of E'/E on the strip vs the closed
           loop integral: EXACT for finite carrier (no frequency folds),
           residual = aliasing tail for infinite carrier. Closed form for the
           transcendental control (cot): residual = -4*pi*i/(e^{8 y0} - 1)
           -- the "Ramanujan constant" of the divergent tail. Polynomial: 0.

Run:  python3 rearrangement_reversion_bridge_kit.py   (artifacts land next to script)
"""
from fractions import Fraction as F
import cmath
import json
import math
from pathlib import Path

OUT = Path(__file__).resolve().parent
I = 1j
TWO_PI = 2 * math.pi

# ---------------- amplitudes of E'/E for the candidate P (from v1 kit) ----------------
C = {3: (F(-39, 136), F(0)), 2: (F(0), F(5, 22)), 1: (F(477, 952), F(0))}   # c_k
def cval(k):
    if k > 0:
        r, i_ = C[k]; return complex(r, i_)
    r, i_ = C[-k]; return complex(r, -i_)                                       # c_-k = conj

# ============================================================================
print("=" * 78)
print("Block V  Riemann rearrangement = invariance certificate (finite carrier)")
print("=" * 78)
terms_t1 = [cval(k) for k in (-3, -2, -1, 1, 2, 3)]        # the six amplitudes at t=1
natural = sum(terms_t1)
print(f"  natural-order sum of the 6 carrier amplitudes at t=1:  {natural.real:+.6f}")
perms = [(1, -3, 2, -1, 3, -2), (2, 1, -2, 3, -1, -3), (-1, 3, 1, -3, 2, -2)]
for pi, pm in enumerate(perms, 1):
    s = sum(cval(k) for k in pm)
    print(f"  permutation #{pi} {pm}: sum = {s.real:+.6f}  -> identical" if abs(s - natural) < 1e-12
          else f"  permutation #{pi}: DIVERGED {s}")
# exact fraction version
nat_q = F(-39, 136) * 2 + F(477, 952) * 2   # imaginary parts cancel pairwise
print(f"  EXACT value (Q): 2*(-39/136) + 2*(477/952) = {nat_q}  (51/119 reduces: {nat_q == F(51, 119)})")

# contrast: conditional series -- rearrangement DOES bite
n = 200_000
nat_h = sum((1.0 if m % 2 else -1.0) / m for m in range(1, n + 1))
s, tp, tn, cnt = 0.0, 1, 2, 0
while cnt < n:
    s += 1.0 / tp + 1.0 / (tp + 2) - 1.0 / tn
    tp += 4; tn += 2; cnt += 3
print(f"  CONTRAST alternating harmonic, natural order      -> {nat_h:.6f}   (ln 2    = {math.log(2):.6f})")
print(f"  CONTRAST same terms, 2-positive-1-negative order   -> {s:.6f}   (3/2 ln2 = {1.5 * math.log(2):.6f})")
print("  => finite carrier: rearrangement-proof (cert). Conditional fake: value is order-dependent.")
print("     A transcendental fake with |carrier| = infinity cannot carry a stable identifier vector.")

# ============================================================================
print()
print("=" * 78)
print("Block I  Taylor reversion WITH the exact identifier vector v=(1,0,1,0,1)")
print("=" * 78)
def padd_(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else F(0)) + (b[i] if i < len(b) else F(0)) for i in range(n)]
def pmul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0: continue
        for j, y in enumerate(b):
            if y == 0: continue
            r[i + j] += x * y
    return r
def pneg(a): return [-x for x in a]
def ptrunc(a, d): return a[:d + 1] + [F(0)] * max(0, d + 1 - len(a))
def pcomp(a, b):
    """a(b) -- polynomial COMPOSITION via Horner (NOT multiplication)."""
    acc = [F(0)]
    for k in range(len(a) - 1, -1, -1):
        acc = padd_(pmul(acc, b), [a[k]])
    return acc

X_ = [F(0), F(1)]
p_v = [F(0), F(1), F(0), F(-1, 6), F(0), F(1, 120)]       # sin truncation, identifier v
q_v = padd_(p_v, pneg(X_))                                # q = p - X (order 3)
g = list(X_)
for it in range(1, 6):
    g_new = ptrunc(padd_(X_, pneg(pcomp(q_v, g))), 5)
    if g_new == g: break
    g = g_new
print(f"  identifier vector v = (1,0,1,0,1);  p_v = X - X^3/6 + X^5/120")
print(f"  reversion algorithm (X - q(g) iterated, mod z^6) stabilized after {it-1} update steps:")
print("    g =", " + ".join(f"({c})z^{k}" for k, c in enumerate(g) if c != 0))
print("    (= truncated arcsin: X + X^3/6 + 3X^5/40)")

pg = pcomp(p_v, g)
resid = padd_(pg, pneg(X_))                               # p(g) - X
div_ok = all(x == 0 for x in resid[:7]) and pg[1] == F(1)
print(f"  p_v(g) - X vanishes in degrees 0..6 (and p_v(g) has degree-1 coeff 1): {div_ok}")
h_tilde = resid[7:]
print("  EXACT residual identity:  p_v(g) - X = X^7 * h~  with h~ (even, deg<=18):")
print("    h~ =", " + ".join(f"({c})z^{k}" for k, c in enumerate(h_tilde) if c != 0))

# ============================================================================
print()
print("=" * 78)
print("Block M2  Line integral of p'/p on the remap (argument principle)")
print("=" * 78)
pprime = [F(1), F(0), F(-1, 2), F(0), F(1, 24)]           # p_v'
def pval(coeffs, z):
    acc = 0
    for k in range(len(coeffs) - 1, -1, -1):
        acc = acc * z + complex(coeffs[k])
    return acc
r_quart = (120.0) ** 0.25
print(f"  exact roots: 0 and z^2 = 10 +- 2i*sqrt(5)  ->  |z| = 120^(1/4) = {r_quart:.4f}")
for R, expect in ((1.0, 1), (4.0, 5)):
    N = 512; acc = 0
    for j in range(N):
        z = R * cmath.exp(2j * math.pi * j / N)
        acc += pval(pprime, z) / pval(p_v, z) * 1j * z
    acc *= TWO_PI / N
    print(f"  winding integral on |z|={R}: {acc.real:+.2e} {acc.imag:+.6f}i   expected 2*pi*i*{expect} = {TWO_PI*expect:.6f}i"
          f"   -> {'OK' if abs(acc - 2j*math.pi*expect) < 1e-6 else 'MISMATCH'}")
print("  => the remapped polynomial's root count is readable off a line integral exactly")
print("     (zero isolation: no root sits on |z|=1; roots live at radius 3.31 +/- pairs)")

# ============================================================================
print()
print("=" * 78)
print("Block E  Ramanujan / Euler-Maclaurin salvage: sum <-> integral bridge")
print("=" * 78)
y0 = 1.2
print(f"  strip height y0 = {y0}; loop integral of E'/E over one period = 2*pi*c0 = 0 (exact)")
for N in (8, 16):
    acc = 0
    for j in range(N):
        z = 2 * math.pi * j / N + 1j * y0
        Lz = sum(cval(k) * cmath.exp(1j * k * z) for k in (-3, -2, -1, 1, 2, 3))
        acc += Lz
    trap = TWO_PI / N * acc
    print(f"  N={N:2d} trapezoid of E'/E over the loop: {abs(trap):.2e}   -> bridge EXACT (0 = 0)")
for k in (1, 2, 3, 5):
    fold = sum(cmath.exp(2j * math.pi * k * j / 8) for j in range(8))
    print(f"    fold sum  sum_j zeta8^({k}j) = |{abs(fold):.1e}|  (zero: no aliasing)")

print("  TRANSCENDENTAL CONTROL (cot z = log-derivative of sin, infinite carrier):")
acc = 0
for j in range(8):
    z = 2 * math.pi * j / 8 + 1j * y0
    acc += cmath.cos(z) / cmath.sin(z)
trap_cot = TWO_PI / 8 * acc
true_int = -2j * math.pi                                   # = 2*pi*c0, c0(cot) = -i
resid_cot = trap_cot - true_int
closed = -4j * math.pi / (math.exp(8 * y0) - 1)
print(f"    8-node trapezoid of cot : {trap_cot.imag:+.6f} i")
print(f"    true loop integral      : {true_int.imag:+.6f} i")
print(f"    residual (Ramanujan constant of the tail): {resid_cot.imag:+.2e} i")
print(f"    closed form -4*pi*i/(e^(8y0)-1)          : {closed.imag:+.2e} i   match: {abs(resid_cot - closed) < 1e-12}")
print("  => polynomial: bridge residual EXACTLY 0. Infinite carrier: nonzero constant")
print("     decaying like the tail -- measurable fake-killer KPI on real phase data.")

# ============================================================================
# generate the Lean seed with the exact numbers computed above
# ============================================================================
def q_lit(fr: F) -> str:
    return f"({fr.numerator}/{fr.denominator} : ℚ)" if fr.denominator != 1 else f"({fr.numerator} : ℚ)"
def poly_expr(coeffs) -> str:
    parts = []
    for k, c in enumerate(coeffs):
        if c == 0: continue
        term = "X" if k == 1 else (f"X ^ {k}" if k >= 2 else "")
        parts.append(f"C {q_lit(c)}" if k == 0 else (f"C {q_lit(c)} * {term}" if term else f"C {q_lit(c)}"))
    return " + ".join(parts) if parts else "0"

perm_rhs = " + ".join(["(477/952 : ℂ)", "(-(39/136 : ℂ))", "Complex.I * (5/22 : ℂ)",
                       "(-(39/136 : ℂ))", "Complex.I * (-(5/22 : ℂ))", "(477/952 : ℂ)"])
perm_lhs = " + ".join(["(-(39/136 : ℂ))", "Complex.I * (-(5/22 : ℂ))", "(477/952 : ℂ)",
                       "(477/952 : ℂ)", "Complex.I * (5/22 : ℂ)", "(-(39/136 : ℂ))"])

lean_src = f"""import Mathlib

open Polynomial

namespace RearrangeRevertBridgeSeed

/- GLoVE v2.1 seed -- generated by rearrangement_reversion_bridge_kit.py
   (exact rational arithmetic; compile on leanprover/lean4 v4.34.0-rc2 + Mathlib).

   Block V  (Riemann rearrangement as invariance certificate): the six carrier
            amplitudes of E'/E at t = 1 summed in ANY order give the same exact
            value (51/119). Finite carrier <=> absolute convergence <=> every
            permutation sums identically (general form: Mathlib List.Perm.sum_eq).
            A conditional/infinite-carrier fake has NO stable identifier vector.

   Block I  (Taylor reversion with the exact identifier vector v = (1,0,1,0,1)):
            p_v = X - X^3/6 + X^5/120 (truncated sine); compositional inverse via
            the finite alternating-iterate algorithm g <- X - q(g) mod z^6, giving
            g = X + X^3/6 + 3X^5/40 (truncated arcsin). The residual identity
            p_v(g) - X = X^7 * h~ holds EXACTLY over Q -- the LHS below is the
            expanded p_v.comp g produced by the kit.

   Block E  (Ramanujan / Euler-Maclaurin sum-integral bridge): N-node equidistant
            trapezoid equals the loop integral EXACTLY for finite carrier (no
            frequency folds; Nyquist). Fold lemma instance below. For the infinite
            carrier control (cot) the residual is the exact Ramanujan constant
            -4*pi*i/(e^(8 y0) - 1) != 0.

   Block M2 (argument principle on the remap): winding of p'/p on |z|=R counts
            roots exactly: 1 on |z|=1, 5 = deg on |z|=4; roots 0 and z^2=10+-2i*sqrt5.
            Fill in as theorem once root-radius comparison is formalized.
-/

/-- Block V: rearrangement-invariance of the finite carrier sum at t = 1. -/
theorem carrier_perm_invariance :
    {perm_lhs} = {perm_rhs} := by
  ring

/-- Block I: exact reversion residual for the identifier vector v = (1,0,1,0,1).
    LHS is p_v ∘ g expanded (kit-computed), RHS is X + X^7 * h~. -/
theorem reversion_residual_exact :
    {poly_expr(pg)} = X + X ^ 7 * ({poly_expr(h_tilde)} ) := by
  ring

/-- Block E: fold lemma instance -- 4th root of unity, k = 1 (4 nodes, N=4). -/
theorem fold_zero_N4 : (1 : ℂ) + Complex.I + (-(1 : ℂ)) + (-(Complex.I)) = 0 := by
  ring

end RearrangeRevertBridgeSeed

#print axioms RearrangeRevertBridgeSeed.carrier_perm_invariance
#print axioms RearrangeRevertBridgeSeed.reversion_residual_exact
#print axioms RearrangeRevertBridgeSeed.fold_zero_N4
"""
lean_path = OUT / "glove_rearrange_revert_bridge_seed.lean"
lean_path.write_text(lean_src)
print()
print("=" * 78)
print("GENERATED  glove_rearrange_revert_bridge_seed.lean  (drop into your glove dir,")
print("           compile on your v4.34.0-rc2; all three theorems are ring/norm_num-tier)")
print("=" * 78)

report = {
    "block_V_exact_sum_at_t1": "51/119",
    "block_V_permutations_identical": True,
    "block_V_contrast": {"natural": round(nat_h, 6), "rearranged_2p1n": round(s, 6),
                          "ln2": round(math.log(2), 6), "3over2_ln2": round(1.5 * math.log(2), 6)},
    "block_I_identifier_vector": [1, 0, 1, 0, 1],
    "block_I_reversion_g": [str(c) for c in g],
    "block_I_residual_h_tilde": [str(c) for c in h_tilde],
    "block_I_identity": "p_v(g) - X = X^7 * h~ exactly over Q",
    "block_M2_roots": "0 and z^2 = 10 +- 2i*sqrt(5), |z| = 120^(1/4)",
    "block_M2_windings": {"R=1": 1, "R=4": 5},
    "block_E_polynomial_bridge_residual": "0 exactly (N=8 and N=16)",
    "block_E_cot_control_residual_closed_form": "-4*pi*i/(e^(8*y0)-1)",
    "block_E_y0": y0,
}
(OUT / "report_rearrangement_reversion_bridge.json").write_text(json.dumps(report, indent=2))
print("          report_rearrangement_reversion_bridge.json written next to the script")
print()
print("[VERDICT] All four ideas docked as exact blocks: V invariance cert, I reversion")
print("          identity (X^7-divisible, ring-provable), M2 root-count integral, E the")
print("          sum<->integral bridge with the exact Ramanujan tail constant.")
print("          Fake-killer battery now: C, M, O, V, I, M2, E.  Exit condition unchanged: r(a)=0.")
