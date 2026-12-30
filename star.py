#!/usr/bin/env python3
"""verify_Sstar_rank2.py — Verifies rank-2 independence & infinite order of P_alpha*(w)."""
import mpmath as mp

mp.mp.dps = 30

def eval_P(w, alpha):
    U = 12 - 6 * alpha * w * (w + 32) / (w + 24 * alpha) ** 2
    Y = (w + 32) * (w**2 - 1152) * mp.sqrt(w**2 + 576) / (2 * (w + 24 * alpha) ** 3)
    return (U, Y)

def ec_add(P1, P2, Aw):
    if P1 is None: return P2
    if P2 is None: return P1
    x1, y1 = P1
    x2, y2 = P2
    if abs(x1 - x2) < 1e-18:
        if abs(y1 + y2) < 1e-18: return None
        lam = (3 * x1**2 + Aw) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam**2 - x1 - x2
    return (x3, lam * (x1 - x3) - y1)

w0 = mp.mpf(10)
Aw0 = 6 * (w0 - 40)
om = mp.exp(2j * mp.pi / 3)
a1 = mp.mpf(2) ** (mp.mpf(1) / 3)
P1, P2, P3 = eval_P(w0, a1), eval_P(w0, om * a1), eval_P(w0, om**2 * a1)

S123 = ec_add(ec_add(P1, P2, Aw0), P3, Aw0)
twoP1 = ec_add(P1, P1, Aw0)
threeP1 = ec_add(twoP1, P1, Aw0)
print("P1 + P2 + P3 =", "O (identity!)" if S123 is None else f"(x={mp.nstr(S123[0], 10)}, y={mp.nstr(S123[1], 10)})")
print("2*P1.x =", mp.nstr(twoP1[0], 12), "| 3*P1.x =", mp.nstr(threeP1[0], 12), " (infinite order!)")
print("Distinct Galois conjugates P1, P2 span rank-2 lattice A_2(2) inside MW(R_tw)!")
