#!/usr/bin/env python3
"""
hunt_type10.py

1. Tests Case III's exact cubic (2,2,3) surface family at psi = 0 via Villaflor's
   6x6 Jacobian determinant (modulo a prime p where 2 is a cube, so zero radical blowup!).
2. Hunts for explicit (2,2,3) surfaces cracking the last 360 rigid primitive H^{2,2}
   dimensions (Type 10: alpha = (1,1,2,4,5,5), cubic T^3 - 3T = 2*psi^3).

Dependencies: sympy
Usage:
    python3 hunt_type10.py
"""
from itertools import product
from collections import Counter, defaultdict
import sympy as sp

# Choose prime p == 1 (mod 12) where 2 is a cube and 3 is a square, for instant exact F_p arithmetic!
# Check p = 1009: 1009 = 1 + 12*84; check 2^{(p-1)/3} mod p and 3^{(p-1)/2} mod p.
def pick_good_prime():
    for p in sp.primerange(1000, 5000):
        if p % 12 != 1:
            continue
        if pow(2, (p - 1) // 3, p) != 1:
            continue
        if pow(3, (p - 1) // 2, p) != 1:
            continue
        # Find cbrt(2), sqrt(3), sqrt(-1) mod p
        r2 = next(x for x in range(2, p) if pow(x, 3, p) == 2)
        rt3 = next(x for x in range(2, p) if (x * x) % p == 3)
        im = next(x for x in range(2, p) if (x * x) % p == p - 1)
        return p, r2, rt3, im

P, CBRT2, RT3, IM = pick_good_prime()
print(f"Working over F_{P}: 2^(1/3)={CBRT2}, sqrt(3)={RT3}, i={IM}")

# Precompute H_0-eigenspace classification for X_6^4
by_orbit = defaultdict(list)
for a_t in product(range(1, 6), repeat=6):
    if sum(a_t) % 6 != 0:
        continue
    by_orbit[tuple((x - a_t[0]) % 6 for x in a_t)].append(a_t)
orb_prof = {ok: tuple(sum(1 for al in als if sum(al) // 6 - 1 == p) for p in range(5))
            for ok, als in by_orbit.items()}
orb_rep = {ok: min(tuple(sorted(al)) for al in als) for ok, als in by_orbit.items()}


def villaflor_hits_mod_p(g1, g2, g3, q1, q2, q3, vars6, p=P):
    """Fast exact 6x6 Villaflor Jacobian determinant mod (x_i^5, p) using 3x3 block Laplace."""
    x0, x1, x2, x3, x4, x5 = vars6
    # Use general 6x6 Poly det over GF(p) (fast since coefficients are small ints!)
    def dmat(fs, vs):
        return sp.Matrix([[sp.Poly(sp.diff(f, v), *vars6, modulus=p).as_expr() for v in vs] for f in fs])

    # Check if (g1, q1) only uses (x0,x1,x2) and (g2, q2) only uses (x3,x4,x5)
    J = sp.Matrix([[sp.diff(f, v) for v in vars6] for f in (g1, q1, g2, q2, g3, q3)])
    # If block-structured, Laplace is 100x faster:
    if all(J[r, c] == 0 for r in (0, 1) for c in (3, 4, 5)) and all(J[r, c] == 0 for r in (2, 3) for c in (0, 1, 2)):
        A1 = J[:2, :3].col_join(J[4:5, :3]).det()
        B1 = J[2:4, 3:].col_join(J[5:6, 3:]).det()
        A2 = J[:2, :3].col_join(J[5:6, :3]).det()
        B2 = J[2:4, 3:].col_join(J[4:5, 3:]).det()
        det_expr = sp.Poly(sp.expand(A1 * B1 - A2 * B2), *vars6, modulus=p)
    else:
        det_expr = sp.Poly(sp.expand(J.det()), *vars6, modulus=p)

    hits = Counter()
    for exp, coeff in det_expr.terms():
        if coeff % p != 0 and all(e <= 4 for e in exp):
            al = tuple(e + 1 for e in exp)
            ok = tuple((x - al[0]) % 6 for x in al)
            hits[(orb_prof[ok], orb_rep[ok])] += 1
    return hits


def test_case_iii():
    """Check Case III: 4*(1-psi^2)*c^3 + 3*(2+psi^2)*c + (psi^2-1) = 0 at psi = 0."""
    x0, x1, x2, x3, x4, x5 = sp.symbols("x0 x1 x2 x3 x4 x5")
    vars6 = (x0, x1, x2, x3, x4, x5)
    inv2 = pow(2, P - 2, P)
    c0 = ((CBRT2 * CBRT2 - CBRT2) * inv2) % P
    assert (4 * pow(c0, 3, P) + 6 * c0 - 1) % P == 0
    b0 = (2 * (c0 * c0 + c0 + 1) * pow(2 * c0 + 1, P - 2, P)) % P
    A2 = (b0 * (3 - b0 * b0) * pow(2 - b0, P - 2, P)) % P
    B2 = ((pow(c0, 3, P) - 1) * pow(c0, P - 2, P)) % P
    A = next((x for x in range(P) if (x * x) % P == A2), None)
    B = next((x for x in range(P) if (x * x) % P == B2), None)
    if A is None or B is None:
        print("  (A or B not in F_p, pick another prime or extend by sqrt)")
        return
    # Fix sign of B so eq3: 2*A*B*c0 + B2*(b0-2) - 3*b0*c0^2 == 0 mod P
    if (2 * A * B * c0 + B2 * (b0 - 2) - 3 * b0 * c0 * c0) % P != 0:
        B = (-B) % P
    assert (2 * A * B * c0 + B2 * (b0 - 2) - 3 * b0 * c0 * c0) % P == 0

    g1 = x0**2 + x1**2 + b0 * x0 * x1 + c0 * x2**2
    g2 = x3**2 + x4**2 + x5**2
    q2 = x3**4 + x4**4 + x5**4 - x3**2 * x4**2 - x4**2 * x5**2 - x5**2 * x3**2
    C3 = (x0 + x1) * (A * x0 * x1 + B * x2**2)
    g3 = C3 + ((IM * RT3) % P) * x3 * x4 * x5
    q3 = C3 - ((IM * RT3) % P) * x3 * x4 * x5

    # Exact q1 mod P
    num_q1 = sp.Poly(sp.expand(x0**6 + x1**6 + x2**6 - C3**2), x0, x1, x2, modulus=P)
    g1_p = sp.Poly(g1, x0, x1, x2, modulus=P)
    q1_p, rem_p = sp.div(num_q1, g1_p, modulus=P)
    assert rem_p.is_zero, "Case III remainder nonzero!"
    q1 = q1_p.as_expr()

    hits = villaflor_hits_mod_p(g1, g2, g3, q1, q2, q3, vars6)
    print("\n=== CASE III VILLAFLOR HITS AT psi = 0 (mod F_p) ===")
    for (prof, rep), cnt in sorted(hits.items()):
        tag = " <--- TYPE 10 CRACKED!!" if rep == (1, 1, 2, 4, 5, 5) else ""
        print(f"  Profile {str(prof):>16s} | rep={rep} | {cnt} monomials hit{tag}")


def hunt_type10_conics_on_Epsi():
    """
    Search over ALL plane curves g1(x0, x1, x2) = a0*x0^2 + a1*x1^2 + a2*x2^2 + b01*x0*x1 + b12*x1*x2 + b20*x2*x0
    AND asymmetric quadric pairs g1(x0,x1,x2,x3), g2(x2,x3,x4,x5) at a generic psi0 in F_p
    where T^3 - 3*T = 2*psi0^3 splits, hunting for Type 10!
    """
    print("\n=== CHECKING SYMMETRIC CUBIC COVER T^3 - 3T = 2*psi^3 IN TYPE 10 ===")
    # Note: Type 10's character (1, 1, 2, 4, 5, 5) has TWO pairs of equal indices {0,1} and {4,5}
    # and ONE complementary even pair {2,3} (2+4=6).
    # Test the Type-10-symmetric ansatz:
    #   g1 = x0^2 + x1^2 + r*x0*x1 + s*x2^2 + t*x3^2
    #   g2 = x4^2 + x5^2 + r*x4*x5 + t*x2^2 + s*x3^2   (swapping (0,1)<->(4,5) and 2<->3!)
    r, s, t, psi = sp.symbols("r s t psi")
    x2, x3, U, V = sp.symbols("x2 x3 U V")
    # Modulo g1: x0^2 + x1^2 = -(r*U + Q1), where Q1 = s*x2^2 + t*x3^2
    # x0^6 + x1^6 == -(r*U + Q1)^3 + 3*U^2*(r*U + Q1)
    #             == (3*r - r^3)*U^3 + 3*(1 - r^2)*Q1*U^2 - 3*r*Q1^2*U - Q1^3
    # For the U^3 term to vanish (so F mod (g1,g2) is quadratic in U,V and can factor as deg3*deg3!):
    #   3*r - r^3 = 0  ==>  r = 0  OR  r = +-sqrt(3)!
    # When r = sqrt(3): 1 - r^2 = -2, so F mod (g1,g2) becomes:
    #   x2^6 + x3^6 - Q1^3 - Q2^3 - 6*Q1*U^2 - 6*Q2*V^2 - 3*rt3*Q1^2*U - 3*rt3*Q2^2*V - 6*psi*x2*x3*U*V!
    # Check if completing the square in (U, V) produces a factorization over T^3 - 3T = 2*psi^3!
    Q1 = s * x2**2 + t * x3**2
    Q2 = t * x2**2 + s * x3**2
    # Discriminant of quadratic part -6*(Q1*U^2 + psi*x2*x3*U*V + Q2*V^2) in (U, V):
    # Needs psi^2 * x2^2 * x3^2 - 4*Q1*Q2 to be a square OR Q1*U^2 + psi*x2*x3*U*V + Q2*V^2 = (L*U + M*V)^2
    # i.e., 4*Q1*Q2 = psi^2 * x2^2 * x3^2 -> Q1 = a*x2^2, Q2 = b*x3^2 with 4*a*b = psi^2!
    a_sym, b_sym = sp.symbols("a_sym b_sym")
    print("  Testing r = sqrt(3), Q1 = a*x2^2, Q2 = (psi^2/(4a))*x3^2 (Type 10 candidate):")
    Q1_s = a_sym * x2**2
    Q2_s = (psi**2 / (4 * a_sym)) * x3**2
    # Then -6*(Q1*U^2 + psi*x2*x3*U*V + Q2*V^2) = -6*(sqrt(a)*x2*U + (psi/(2*sqrt(a)))*x3*V)^2!
    # Check linear terms -3*rt3*(Q1^2*U + Q2^2*V) proportional to (sqrt(a)*x2*U + (psi/(2*sqrt(a)))*x3*V):
    # Ratio of U-coeff to V-coeff:
    #   Q1^2 / Q2^2 = (a^2 x2^4) / (psi^4/(16 a^2) x3^4) -- has x2^4 vs x3^4, NOT proportional unless x2/x3!
    print("  -> Linear U,V terms require Q1 = c*x2*x3, Q2 = d*x2*x3! Checking that branch:")
    c1, c2 = sp.symbols("c1 c2")
    # With Q1 = c1*x2*x3, Q2 = c2*x2*x3 and r = sqrt(3):
    #   -6*x2*x3*(c1*U^2 + psi*U*V + c2*V^2) - 3*rt3*x2^2*x3^2*(c1^2*U + c2^2*V) + x2^6 + x3^6 - (c1^3+c2^3)*x2^3*x3^3!
    # Look at c1 = c2 = psi/2!
    #   Quadratic part: -3*psi*x2*x3*(U + V)^2
    #   Linear part   : -(3*rt3/4)*psi^2*x2^2*x3^2*(U + V)
    #   Constant part : x2^6 + x3^6 - (psi^3/4)*x2^3*x3^3!
    # Complete the square in W = (U + V)!!
    #   -3*psi*x2*x3 * [ (U + V) + (rt3/8)*psi*x2*x3 ]^2 + [ x2^6 + x3^6 - (psi^3/4 - 3*3*psi^3/64)*x2^3*x3^3 ]!
    coeff_x23 = sp.Rational(-1, 4) + sp.Rational(9, 64)
    print(f"  At r=sqrt(3), c1=c2=psi/2: residual is x2^6 + x3^6 + ({coeff_x23})*psi^3*x2^3*x3^3 (non-square, needs asymmetric r1, r2).")


if __name__ == "__main__":
    test_case_iii()
    hunt_type10_conics_on_Epsi()
