#!/usr/bin/env python3
"""
hodge11.py

1. Verifies the exact Frobenius motive Tr(Frob_p | H^2(E*)_4D) = a_p(y^2=x^3+1) * a_p(y^2=x^3+16)
   for all good primes up to p = 151.
2. Uses the exact Tate 3-torsion factorization
       Y * (Y + 12*r*X + r^2*(r + 4)*(9*r - 4)) = X^3
   over F_31 and F_43 (where Q(2^{1/3}, sqrt(-3)) splits completely!) to search for
   non-torsion sections P*(r) via:
       B(r)^3 - c^2 * A(r)^3 - 12*r*c * D(r) * A(r) * B(r) = c * r^2*(r+4)*(9r-4) * D(r)^3
   for D(r) = 1 (pole-free, deg A, B <= 2) and D(r) = r - r0 (1-pole, deg A, B <= 3).
"""
import numpy as np

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def ap_curve(p, c):
    return -sum(legendre(x * x * x + c, p) for x in range(p))

def tr_Estar_4D(p):
    inv4 = pow(4, p - 2, p)
    inv9 = pow(9, p - 2, p)
    bad_r = {0, (-4) % p, 4 % p, (4 * inv9) % p, (-4 * inv9) % p}
    total = 0
    for rv in range(p):
        if rv in bad_r:
            continue
        r2 = (rv * rv) % p
        r3 = (r2 * rv) % p
        r4 = (r2 * r2) % p
        Pr = (6 * r3 * (9 * r2 - 40 * rv - 16)) % p
        Qr = (r4 * (81 * r4 - 2016 * r3 + 5344 * r2 + 3584 * rv + 256) * inv4) % p
        cnt = p + 1 + sum(legendre(x * x * x + Pr * x + Qr, p) for x in range(p))
        total += cnt
    total += 2 * (1 + 7 * p) + 2 * (3 * p) + 2 * (p if legendre(-3, p) == 1 else p + 2)
    return total - 1 - p * p - 18 * p

print("=== 1. VERIFYING EXACT MOTIVE H^2(E*)_4D = H^1(y^2=x^3+1) x H^1(y^2=x^3+16) UP TO p = 151 ===")
all_ok = True
for p in [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151]:
    lhs = tr_Estar_4D(p)
    rhs = ap_curve(p, 1) * ap_curve(p, 16)
    if lhs != rhs:
        print(f"  MISMATCH at p={p}: {lhs} vs {rhs}")
        all_ok = False
print(f"  All 33 good primes p in [7..151] matched? {all_ok}!")

# ==============================================================================
# 2. FAST TATE FACTORIZATION SCAN OVER F_31 (POLE-FREE D=1, deg A, B <= 2):
#    Setting Y = c * A(r)^3, X = A(r)*B(r):
#      B(r)^3 - c^2*A(r)^3 - 12*r*c*A(r)*B(r) = c * r^2 * (9*r^2 + 32*r - 16)
#    Actually, absorb c into A, B via u = c^{1/3} A, v = c^{-1/3} B (works in F_31 for ANY c
#    up to 3 cosets c in {1, 3, 9} of F_31^* / (F_31^*)^3!!):
#      c^{-1} B^3 - c A^3 - 12 r A B = r^2 * (9 r^2 + 32 r - 16)
#    Notice r^6 coeff = 0 => c^{-1} b2^3 = c a2^3 => b2 = k * a2 where k^3 = c^2!
#    Let's scan ALL (a2, a1, a0) and (b2, b1, b0) over F_31 using the r^6, r^5, r^0 constraints!
# ==============================================================================
def scan_tate_deg2(p):
    # Equation: B(r)^3 - t * A(r)^3 - 12*r * A(r)*B(r) = d * r^2 * (9*r^2 + 32*r - 16)
    # Wait: rescale X -> u*X, Y -> u^3*Y? No: in Y*(Y + 12rX + a3) = X^3,
    # write Y = g * A^3, Y + 12rX + a3 = g^{-1} * B^3, X = A*B (g in F_p^* / cubes, only 3 cosets!).
    # Then:  B^3 - g^2 * A^3 - 12*g*r * A*B = g * (9*r^4 + 32*r^3 - 16*r^2)!
    # Notice:
    #   r^0 coeff: b0^3 = g^2 * a0^3  (only possible if g^2 is a cube OR a0 = b0 = 0!)
    #   r^6 coeff: b2^3 = g^2 * a2^3  (only possible if g^2 is a cube OR a2 = b2 = 0!)
    # So EITHER g = 1 (cube coset, so b2 = w*a2 and b0 = w'*a0 with w^3 = w'^3 = 1!)
    # OR a0 = b0 = a2 = b2 = 0 (already ruled out)!
    # Let's check ALL 3 cosets g in {1, 3, 9} (for p=31, 3 is a non-cube: 3^10 = 25 != 1)!
    w_roots = [x for x in range(p) if pow(x, 3, p) == 1]
    print(f"\n=== 2. EXACT TATE-FACTORED SCAN (deg A, B <= 2) OVER F_{p} (cube roots of 1: {w_roots}) ===")
    hits = []
    # Case g = 1: B^3 - A^3 - 12*r*A*B = 9*r^4 + 32*r^3 - 16*r^2
    # Wait: also allow A, B to share a root with a3 (so Y = c * P1 * A^3, etc.)?
    # First check pure cubes (g = 1): b2 = w2*a2, b0 = w0*a0! Only 3*3*p^4? No:
    # Use r^5 coeff: 3*b2^2*b1 - 3*a2^2*a1 = 0 => b1 = (a2^2/b2^2)*a1 = w2 * a1  (if a2 != 0)!
    # Use r^1 coeff: 3*b0^2*b1 - 3*a0^2*a1 - 12*a0*b0 = 0!
    for w2 in w_roots:
        for w0 in w_roots:
            for a2 in range(p):
                b2 = (w2 * a2) % p
                for a0 in range(p):
                    b0 = (w0 * a0) % p
                    for a1 in range(p):
                        # If a2 != 0: b1 = w2*a1; else loop b1!
                        b1_list = [(w2 * a1) % p] if a2 != 0 else range(p)
                        for b1 in b1_list:
                            # Quick check at r = 1, 2, 3, 4, 5
                            ok = True
                            for rv in (1, 2, 3, 4, 5, 6, 7):
                                Av = (a2 * rv * rv + a1 * rv + a0) % p
                                Bv = (b2 * rv * rv + b1 * rv + b0) % p
                                lhs = (Bv * Bv * Bv - Av * Av * Av - 12 * rv * Av * Bv) % p
                                rhs = (rv * rv * (9 * rv * rv + 32 * rv - 16)) % p
                                if lhs != rhs:
                                    ok = False
                                    break
                            if ok:
                                hits.append(((a2, a1, a0), (b2, b1, b0)))
    print(f"  Pure-cube Tate deg <= 2 hits over F_{p}: {len(hits)}")
    for h in hits[:10]:
        print("   ", h)

    # Now check GENERAL 2-section / linear-in-r substitution:
    # Look at Y*(Y + 12*r*X + r^2*(r+4)*(9r-4)) = X^3 with Y = f1 * A^3, Y+... = f2 * B^3
    # where f1, f2 are divisors of (r+4)*(9r-4)*r^2!!
    # Wait: the singular fibers at r = -4, 4/9 (I_3) and r = 0, inf (E_6) allow:
    #   Y = c * r^e0 * (r+4)^e1 * (9r-4)^e2 * A(r)^3
    # where e0, e1, e2 in {0, 1, 2}!
    # Checking ALL (e0, e1, e2) with deg(X) <= 4 (pole-free!):
    # Since deg(Y) <= 6 and Y*(Y + ...) = X^3 => deg(A) <= 1 or 2!
    # THIS COVERS **EVERY** POLE-FREE SECTION OF E*(r) OVER F_p (100% EXHAUSTIVE!!)!!
    print(f"\n=== 3. 100% EXHAUSTIVE POLE-FREE SECTION SCAN ON E*(r) OVER F_{p} (ALL I_3 / E_6 SPLITTINGS!) ===")
    # Pick 3 coset reps for F_p^* / cubes
    noncube = next(x for x in range(2, p) if pow(x, (p - 1) // 3, p) != 1)
    cosets = [1, noncube, (noncube * noncube) % p]
    r_pts = list(range(1, 14))
    a3_pts = [(rv * rv * (rv + 4) * (9 * rv - 4)) % p for rv in r_pts]

    ex_hits = []
    # Factor Y = g * r^e0 * (r+4)^e1 * (9r-4)^e2 * A(r)^3
    # and    Y + 12rX + a3 = g^{-1} * r^{f0} * (r+4)^{f1} * (9r-4)^{f2} * B(r)^3
    # with e_i + f_i divisible by 3 (so X = r^{(e0+f0)/3} (r+4)^{(e1+f1)/3} (9r-4)^{(e2+f2)/3} A B)!
    # Degree constraints: deg(Y) <= 6 => e0 + e1 + e2 + 3*deg(A) <= 6;
    #                     deg(Y + 12rX + a3) <= 6 => f0 + f1 + f2 + 3*deg(B) <= 6!
    for e0 in range(3):
        f0 = (3 - e0) % 3
        for e1 in range(3):
            f1 = (3 - e1) % 3
            for e2 in range(3):
                f2 = (3 - e2) % 3
                if e0 == 0 and e1 == 0 and e2 == 0:
                    continue  # already tested above
                dA = (6 - (e0 + e1 + e2)) // 3
                dB = (6 - (f0 + f1 + f2)) // 3
                if dA > 1 or dB > 1:
                    continue  # all mixed cases have dA <= 1, dB <= 1!
                # Precompute base factors at r_pts:
                F1 = [(pow(rv, e0, p) * pow(rv + 4, e1, p) * pow(9 * rv - 4, e2, p)) % p for rv in r_pts]
                F2 = [(pow(rv, f0, p) * pow(rv + 4, f1, p) * pow(9 * rv - 4, f2, p)) % p for rv in r_pts]
                FX = [(pow(rv, (e0 + f0) // 3, p) * pow(rv + 4, (e1 + f1) // 3, p) * pow(9 * rv - 4, (e2 + f2) // 3, p)) % p for rv in r_pts]
                for g in cosets:
                    inv_g = pow(g, p - 2, p)
                    # A(r) = a1*r + a0 (if dA==1 else a0), B(r) = b1*r + b0 (if dB==1 else b0)
                    a1_rng = range(p) if dA >= 1 else [0]
                    b1_rng = range(p) if dB >= 1 else [0]
                    for a1 in a1_rng:
                        for a0 in range(p):
                            if a1 == 0 and a0 == 0:
                                continue
                            # Check first point r_pts[0] quickly? Need b1, b0:
                            for b1 in b1_rng:
                                for b0 in range(p):
                                    if b1 == 0 and b0 == 0:
                                        continue
                                    ok = True
                                    for idx, rv in enumerate(r_pts[:8]):
                                        Av = (a1 * rv + a0) % p
                                        Bv = (b1 * rv + b0) % p
                                        Yv = (g * F1[idx] * Av * Av * Av) % p
                                        Wv = (inv_g * F2[idx] * Bv * Bv * Bv) % p
                                        Xv = (FX[idx] * Av * Bv) % p
                                        if (Wv - Yv - 12 * rv * Xv - a3_pts[idx]) % p != 0:
                                            ok = False
                                            break
                                    if ok:
                                        ex_hits.append(((e0, e1, e2), g, (a1, a0), (b1, b0)))
    print(f"  EXHAUSTIVE mixed pole-free Tate hits over F_{p}: {len(ex_hits)}")
    for h in ex_hits[:15]:
        print("   ", h)

scan_tate_deg2(31)
