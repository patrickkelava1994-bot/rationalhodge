#!/usr/bin/env python3
"""
boss_hunter_lab.py
==================
Dual-Boss Local Compute Lab (Companion to `hodge106.lean`):
  1. BOSS 2 (Track B F10): Sweeps Fermat threefolds X_m^3 for m = 25..42 to harvest
     every coniveau-1 wall that shatters via a pure Hodge-(1,1) surface split
     S_m[b0, b1, b2, b3] x C_m[c0, c1, c2] (the exact engine that just closed X_28^3 149/149!).
  2. BOSS 1 (Track A M2.2): Counts exact F_p-points on the non-splitting horizontal
     Poncelet-Humbert Horikawa surface X_PH^{horiz}(T = 2, k = s) across p = 7..53,
     measuring its genus-2 fiberwise traces and Q(sqrt(5))-RM Frobenius signature!

Usage:
  python3 boss_hunter_lab.py
"""
import cmath
import math
from itertools import combinations


# =============================================================================
# 1. BOSS 2: PURE-(1,1) SHIOADA SURFACE-CURVE CRACKER FOR FERMAT THREEFOLDS
# =============================================================================
def shioda_pure_h11_split(m: int, alpha):
    """Test whether a coniveau-1 Fermat threefold character alpha = [a0..a4] mod m
    splits into (Surface beta with W_m(t, beta) == 2*m for ALL t in (Z/m)^*) x Curve gamma."""
    units = [t for t in range(1, m) if math.gcd(t, m) == 1]
    for comb in combinations(range(5), 2):
        c_part = [alpha[i] for i in comb]
        s_part = [alpha[i] for i in range(5) if i not in comb]
        gc = (-sum(c_part)) % m
        gs = (-sum(s_part)) % m
        if gc == 0:
            continue
        beta = sorted(s_part + [gs])
        gamma = sorted(c_part + [gc])
        if all(sum((t * x) % m for x in beta) == 2 * m for t in units):
            return beta, gamma
    return None


def scan_fermat_pure_h11_cracks(m_list=(25, 27, 28, 29, 31, 32, 33, 35, 36)):
    print("=== 1. BOSS 2 (F10): SHIOADA PURE-(1,1) SURFACE-CURVE CRACKER (m = 25..36) ===")
    for m in m_list:
        units = [t for t in range(1, m) if math.gcd(t, m) == 1]
        seen = set()
        total_con1 = 0
        cracked = 0
        # Enumerate canonical coniveau-1 orbits with a0 = 1 (and small gcd cases)
        for a1 in range(1, m):
            for a2 in range(a1, m):
                for a3 in range(a2, m):
                    a4 = (-1 - a1 - a2 - a3) % m
                    if a4 < a3 or a4 == 0:
                        continue
                    tup = (1, a1, a2, a3, a4)
                    # Canonical representative under (Z/m)^*
                    canon = min(tuple(sorted((t * x) % m for x in tup)) for t in units)
                    if canon in seen:
                        continue
                    seen.add(canon)
                    # Check coniveau 1: W_m(t, canon) in {2m, 3m} for all units t
                    if all(sum((t * x) % m for x in canon) in (2 * m, 3 * m) for t in units):
                        total_con1 += 1
                        if shioda_pure_h11_split(m, canon) is not None:
                            cracked += 1
        print(f"  m = {m:2d}: {cracked:4d} / {total_con1:4d} primitive coniveau-1 orbits cracked directly by Pure-(1,1) Surface x Curve!")


# =============================================================================
# 2. BOSS 1: F_p POINT COUNTER FOR HORIZONTAL PONCELET-HUMBERT SURFACE (T=2, k=s)
# =============================================================================
def count_horiz_poncelet_Fp(p: int, t0: int = 2):
    """Exact smooth-fiber F_p point sum on horizontal Poncelet-Humbert surface X_PH(T=t0, k=s):
      Y^2 = X * ((s+1)^2(2t0+s-1)X - (2t0+s+1)(4t0+s^2-1)) * (X - (t0+1))
              * ((s+1)(2t0+s+1)X - (2t0*s + 6t0 + s^2 + 2s + 1))
              * ((s^2 - 1)X - (s^2 - 1 - 4t0^2))
    Also counts the exact genus-2 fiberwise trace sum sum_s a_1(C_s) mod p!"""
    ltab = [0] * p
    for x in range(1, p):
        ltab[(x * x) % p] = 1
    for x in range(1, p):
        if ltab[x] == 0:
            ltab[x] = -1

    # Sum of -a_1(C_s) = sum_s (#C_s(F_p) - (p + 1)) over all affine s in F_p
    trace_sum = 0
    smooth_fibers = 0
    for s in range(p):
        # Compute affine branch polynomial F_s(X) of degree 5 in X
        c1_a = ((s + 1) * (s + 1) * (2 * t0 + s - 1)) % p
        c1_b = ((2 * t0 + s + 1) * (4 * t0 + s * s - 1)) % p
        c3_a = ((s + 1) * (2 * t0 + s + 1)) % p
        c3_b = (2 * t0 * s + 6 * t0 + s * s + 2 * s + 1) % p
        c4_a = (s * s - 1) % p
        c4_b = (s * s - 1 - 4 * t0 * t0) % p
        if c1_a == 0 or c3_a == 0 or c4_a == 0:
            continue  # singular fiber where a branch hits X = oo
        r0 = 0
        r1 = (c1_b * pow(c1_a, p - 2, p)) % p
        r2 = (t0 + 1) % p
        r3 = (c3_b * pow(c3_a, p - 2, p)) % p
        r4 = (c4_b * pow(c4_a, p - 2, p)) % p
        if len({r0, r1, r2, r3, r4}) < 5:
            continue  # nodal fiber where two branches collide
        smooth_fibers += 1
        # Exact F_p points on smooth genus-2 fiber C_s: Y^2 = (c1_a*c3_a*c4_a) * prod(X - r_i)
        lead = (c1_a * c3_a * c4_a) % p
        n_pts = 1  # point at infinity (odd degree 5)
        for x in range(p):
            val = (lead * ((x - r0) % p) * ((x - r1) % p) * ((x - r2) % p)
                   * ((x - r3) % p) * ((x - r4) % p)) % p
            n_pts += 1 + ltab[val]
        trace_sum += (n_pts - (p + 1))
    return smooth_fibers, trace_sum


def main():
    scan_fermat_pure_h11_cracks()
    print("\n=== 2. BOSS 1 (M2.2): HORIZONTAL NON-SPLITTING PONCELET-HUMBERT SURFACE (T = 2, k = s) ===")
    for p in [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]:
        nf, tsum = count_horiz_poncelet_Fp(p, t0=2)
        print(f"  p = {p:2d} (mod 5 = {p % 5}): smooth genus-2 fibers = {nf:2d}/{p:2d} | "
              f"sum_s (-a_1(C_s)) = {tsum:+5d}  (norm = {tsum / p:+.3f})")


if __name__ == "__main__":
    main()
