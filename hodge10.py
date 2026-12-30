#!/usr/bin/env python3
"""
find_Sstar_section.py

Fast hunter for the rank-2 Mordell-Weil sections P*(r) = (X(r), Y(r)) on the
jumping elliptic K3 surface E*(r) at psi^6 = -16/9:
    Y^2 = d * (X^3 + P(r)*X + Q(r))
    P(r) = 6*r^3*(9*r^2 - 40*r - 16)
    Q(r) = r^4*(81*r^4 - 2016*r^3 + 5344*r^2 + 3584*r + 256) / 4

Any non-torsion section lifts directly to the sporadic algebraic surface
S* subset X_{6,psi*}^4 realizing the +240 jumping (2,2) Hodge classes!
"""
import sympy as sp
import numpy as np
from scipy.optimize import least_squares

r = sp.Symbol('r')
P_poly = 6 * r**3 * (9 * r**2 - 40 * r - 16)
Q_poly = r**4 * (81 * r**4 - 2016 * r**3 + 5344 * r**2 + 3584 * r + 256) / 4

def eval_rhs(rv, xv):
    p = 6 * rv**3 * (9 * rv**2 - 40 * rv - 16)
    q = rv**4 * (81 * rv**4 - 2016 * rv**3 + 5344 * rv**2 + 3584 * rv + 256) / 4.0
    return xv**3 + p * xv + q

# ==============================================================================
# 1. VERIFY THE EXACT INVOLUTION r <-> -16/(9*r) AND 3-TORSION X = 12*r^2
# ==============================================================================
print("=== 1. SANITY CHECK: 3-TORSION SECTION X = 12*r^2 AND INVOLUTION r <-> -16/(9r) ===")
f12 = sp.factor((12 * r**2)**3 + P_poly * (12 * r**2) + Q_poly)
print("  f(12*r^2) =", f12)
tau = sp.Rational(-16, 9) / r
print("  P(-16/(9r)) / P(r) =", sp.factor(P_poly.subs(r, tau) / P_poly))
print("  Q(-16/(9r)) / Q(r) =", sp.factor(Q_poly.subs(r, tau) / Q_poly))

# ==============================================================================
# 2. FAST MOD-p EXHAUSTIVE SEARCH FOR POLE-FREE SECTIONS X(r) = sum_{k=0}^4 c_k r^k
#    Passing through I_3 singular fibers r = -4 and r = 4/9 constrains X(-4) and X(4/9)!
# ==============================================================================
print("\n=== 2. SINGULAR FIBER CONSTRAINTS AT I_3 (r = -4, 4/9) AND I_1 (r = 4, -4/9) ===")
for name, r0 in [("I_3 at r = -4  ", sp.Integer(-4)),
                 ("I_3 at r = 4/9 ", sp.Rational(4, 9)),
                 ("I_1 at r = 4   ", sp.Integer(4)),
                 ("I_1 at r = -4/9", sp.Rational(-4, 9))]:
    X = sp.Symbol('X')
    fac = sp.factor(X**3 + P_poly.subs(r, r0) * X + Q_poly.subs(r, r0))
    print(f"  {name}:  f(X) = {fac}")

# Note: At r = -4, the singular node of I_3 is at X = 192 (= 12*(-4)^2)!
#       At r = 4/9, the singular node of I_3 is at X = 64/27 (= 12*(4/9)^2)!
# Any section hitting the non-identity component of I_3 at r = -4 satisfies X(-4) = 192!
# Any section hitting the non-identity component of I_3 at r = 4/9 satisfies X(4/9) = 64/27!
# That IMMEDIATELY kills 2 degrees of freedom in X(r)!!

# ==============================================================================
# 3. EXACT SYMBOLIC SOLVE FOR ALL HEIGHT <= 4 SECTIONS PASSING THROUGH BOTH I_3 NODES!
#    Write X(r) = 12*r^2 + (r + 4)*(9*r - 4) * L(r)!!
#    Look how tiny L(r) is for deg(X) <= 4:
#      L(r) = a2*r^2 + a1*r + a0   (ONLY 3 UNKNOWNS — INSTANT EXACT SOLVE!!)
# ==============================================================================
print("\n=== 3. EXACT SEARCH: X(r) = 12*r^2 + (r + 4)*(9*r - 4) * (a2*r^2 + a1*r + a0) ===")
a2, a1, a0 = sp.symbols('a2 a1 a0')
X_ans = 12 * r**2 + (r + 4) * (9 * r - 4) * (a2 * r**2 + a1 * r + a0)
# Notice f(X_ans) is AUTOMATICALLY divisible by (r + 4)^2 * (9*r - 4)^2!
quot = sp.Poly(sp.cancel(sp.expand(X_ans**3 + P_poly * X_ans + Q_poly) / ((r + 4)**2 * (9 * r - 4)**2)), r)
print("  Degree of reduced polynomial f(X_ans) / ((r+4)^2*(9r-4)^2):", quot.degree())
# Wait: for a2 = a0 = 0 (L = a1*r, so X = 12*r^2 + a1*r*(r+4)*(9r-4), deg 3 -> wait: deg 3 gives deg 9 unless...):
# Test 3a: L(r) = a2*r^2 + a1*r + a0 with deg(X) = 4, v_0(X) = 0, AND r-involution symmetry!
# Under r -> -16/(9r):
#   X_new(r) = (9/16)^2 * r^4 * X(-16/(9r))  [check: for 12*r^2, (81/256)*r^4 * 12*(256/(81*r^2)) = 12*r^2!!]
#   And (r + 4)*(9r - 4) -> (-16/(9r) + 4)*(-16/r - 4) = -(4/9)*(9r - 4)*(r + 4) * (4/r^2) ...
#   Check symmetry on L(r): L(r) = c*(9*r^2 + k*r - 16) or c*(9*r^2 + k*r + 16)!
c, k = sp.symbols('c k')
for sgn_sym in (+1, -1):
    L_sym = c * (9 * r**2 + k * r + sgn_sym * 16)
    X_sym = 12 * r**2 + (r + 4) * (9 * r - 4) * L_sym
    Q_red = sp.Poly(sp.cancel(sp.expand(X_sym**3 + P_poly * X_sym + Q_poly) / ((r + 4)**2 * (9 * r - 4)**2)), r)
    # Q_red has degree 8 in r -> test if it is a perfect square of a degree-4 polynomial (up to constant d)!
    # Even better: test if Q_red(r) has a DOUBLE ROOT by factoring or checking small rational (c, k)
    # using fast numerical least_squares over R and C!
    def resid_fn(params):
        # params = [c_re, c_im, k_re, k_im, d_re, d_im, b3_r, b3_i, b2_r, b2_i, b1_r, b1_i, b0_r, b0_i]
        cv = params[0] + 1j * params[1]
        kv = params[2] + 1j * params[3]
        dv = params[4] + 1j * params[5]
        b = [1.0 + 0j] + [params[6 + 2*j] + 1j * params[7 + 2*j] for j in range(4)]
        # Sample at 10 points r_m on unit circle * 1.3
        out = []
        for m in range(11):
            rv = 1.3 * np.exp(2j * np.pi * m / 11)
            xv = 12 * rv**2 + (rv + 4) * (9 * rv - 4) * cv * (9 * rv**2 + kv * rv + sgn_sym * 16)
            lhs = eval_rhs(rv, xv) / ((rv + 4)**2 * (9 * rv - 4)**2)
            poly_b = b[0] * rv**4 + b[1] * rv**3 + b[2] * rv**2 + b[3] * rv + b[4]
            diff = lhs - dv * (poly_b ** 2)
            out.extend([diff.real, diff.imag])
        return np.array(out)

    rng = np.random.default_rng(100 + sgn_sym)
    hits = []
    for trial in range(40):
        x0 = rng.normal(scale=1.0, size=14)
        res = least_squares(resid_fn, x0, ftol=1e-13, xtol=1e-13, gtol=1e-13, max_nfev=600)
        if res.cost < 1e-18 and abs(res.x[0] + 1j * res.x[1]) > 1e-4:
            cv = res.x[0] + 1j * res.x[1]
            kv = res.x[2] + 1j * res.x[3]
            dv = res.x[4] + 1j * res.x[5]
            key = (round(cv.real, 4), round(cv.imag, 4), round(kv.real, 4), round(kv.imag, 4))
            if key not in hits:
                hits.append(key)
                print(f"  [HIT sgn={sgn_sym:+d}!] cost={res.cost:.2e} | c={cv:.6f} | k={kv:.6f} | twist d={dv:.6f}")
    if not hits:
        print(f"  [sgn={sgn_sym:+d}] no symmetric deg-4 I_3-both hits in 40 starts.")

# ==============================================================================
# 4. GENERAL DEGREE <= 4 SECTION SEARCH (NO SYMMETRY ASSUMPTION, ONLY ONE I_3 OR NONE)
#    AND 1-POLE SECTION SEARCH X(r) = (sum_{k=0}^6 c_k r^k) / (r - p)^2
# ==============================================================================
print("\n=== 4. GENERAL DEGREE <= 4 POLYNOMIAL SECTION SEARCH (PASSING THROUGH r = -4 I_3 ONLY) ===")
# Write X(r) = 12*r^2 + (r + 4) * (c3*r^3 + c2*r^2 + c1*r + c0) -> f(X) / (r + 4)^2 has deg 10 (square of deg 5!)
def resid_one_I3(params):
    c_coeffs = [params[2*j] + 1j * params[2*j + 1] for j in range(4)]  # c3, c2, c1, c0
    dv = params[8] + 1j * params[9]
    b = [params[10 + 2*j] + 1j * params[11 + 2*j] for j in range(6)]   # b5..b0
    out = []
    for m in range(13):
        rv = 1.4 * np.exp(2j * np.pi * m / 13 + 0.1)
        L = c_coeffs[0]*rv**3 + c_coeffs[1]*rv**2 + c_coeffs[2]*rv + c_coeffs[3]
        xv = 12 * rv**2 + (rv + 4) * L
        lhs = eval_rhs(rv, xv) / ((rv + 4)**2)
        poly_b = sum(b[j] * rv**(5 - j) for j in range(6))
        diff = lhs - dv * (poly_b ** 2)
        out.extend([diff.real, diff.imag])
    return np.array(out)

rng = np.random.default_rng(777)
hits4 = []
for trial in range(60):
    x0 = rng.normal(scale=0.8, size=22)
    res = least_squares(resid_one_I3, x0, ftol=1e-13, xtol=1e-13, gtol=1e-13, max_nfev=800)
    norm_c = sum(abs(res.x[2*j] + 1j * res.x[2*j + 1]) for j in range(4))
    if res.cost < 1e-18 and norm_c > 1e-3:
        cs = [complex(round(res.x[2*j], 5), round(res.x[2*j+1], 5)) for j in range(4)]
        key = tuple((z.real, z.imag) for z in cs)
        if key not in hits4:
            hits4.append(key)
            print(f"  [HIT!] cost={res.cost:.2e} | c3..c0 = {cs}")
if not hits4:
    print("  No deg-4 one-I_3 hits in 60 starts (next: try r = s^3 base-changed sections or 1-pole sections!).")
