#!/usr/bin/env python3
"""wall1_wall2_lab.py — Live verification of Wall-2 CM fibers + Wall-1 2-parameter CY4."""
from math import factorial

def legendre(a, p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def tr_Rtw_4D(p, zg_num, zg_den):
    zg_p = (zg_num * pow(zg_den, p - 2, p)) % p
    d4_roots = [w for w in range(p) if (w * w - 4 * zg_p) % p == 0]
    bad = {2 % p, (-2) % p, *d4_roots}
    total = 0
    for w in range(p):
        if w in bad: continue
        aw = (-3 * (2 * w + 5)) % p
        bw = (w * w + 14 * w + 22) % p
        tw = (w * w - 4 * zg_p) % p
        total += p + 1 + sum(legendre(tw * (u**3 + aw * u + bw), p) for u in range(p))
    i3_split = legendre(1 - zg_p, p) == 1
    d4_pts = tr_d4 = 0
    for r0 in d4_roots:
        aw, bw = (-3 * (2 * r0 + 5)) % p, (r0 * r0 + 14 * r0 + 22) % p
        nr = sum(1 for u in range(p) if (u**3 + aw * u + bw) % p == 0)
        d4_pts += 1 + (2 + nr) * p
        tr_d4 += 1 + nr
    total += (1 + 7 * p) + (3 * p if i3_split else p + 2) + (p if legendre(-3 * (1 - zg_p), p) == 1 else p + 2) + d4_pts
    return (total - 1 - p * p) - p * (8 + (2 if i3_split else 0) + tr_d4)

print("=== 1. WALL-2 UNIVERSAL FRICKE TWIST R_tw(w; zg) FROBENIUS TRACE TABLE ===")
primes = [7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 61]
for name, zn, zd in [
    ("psi^6 =  27/2  (Q(√-3), JUMP rho=20!)", 2, 27),
    ("psi^6 = -80    (Q(√-3), JUMP rho=20!)", -1, 80),
    ("psi^6 =   2/27 (Q(√-2),  no jump 18)", 27, 2),
    ("psi^6 =  16/27 (Q(√-11), no jump 18)", 27, 16),
]:
    row = " ".join(f"{p}:{tr_Rtw_4D(p, zn, zd):+d}" for p in primes if zn % p and zd % p and (zd - zn) % p)
    print(f"  {name}\n    {row}")

print("\n=== 2. WALL-1 2-PARAMETER WEIGHTED CY4 P^5_{[1,1,2,2,2,2]}[10] PERIOD COEFFS c(n1, n2) ===")
for n1 in range(6):
    vals = [factorial(5 * n1) // (factorial(n1)**4 * factorial(n2)**2 * factorial(n1 - 2 * n2))
            for n2 in range(n1 // 2 + 1)]
    print(f"  n1 = {n1}: {vals}")
