#!/usr/bin/env python3
"""
unmarked_poncelet_3mod_lab.py
=============================
High-prime Frobenius & Sato-Tate audit for the new 3-moduli unmarked Poncelet O(3)
surface E'_U(k, w_+, w_-) (`hodge107.lean`: 2 I_0* + 12 I_2, p_g = 2, rk(T) = 12, det = 64^2).

Usage:
  python3 unmarked_poncelet_3mod_lab.py
"""
import math
import numpy as np


def primes_up_to(n: int):
    sieve = [True] * (n + 1)
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [p for p in range(11, n + 1) if sieve[p]]


def count_Eprime_Fp(p: int, kv: int, wpv: int, wmv: int):
    lt = [0] * p
    for x in range(1, p):
        lt[(x * x) % p] = 1
    for x in range(1, p):
        if lt[x] == 0:
            lt[x] = -1

    def ev_P1(u): return ((kv - 1) * u * u + 2 * (kv * kv + 2 * wpv - 1) * u + (kv + 1) * (kv * kv + 4 * wpv + 3)) % p
    def ev_R1(u): return ((kv - 1) * u * u + 2 * (kv * kv + 2 * wmv - 1) * u + (kv + 1) * (kv * kv + 4 * wmv + 3)) % p
    def ev_P2(u): return ((kv + 1) * (kv + wpv) * u * u + 2 * ((kv * kv + 2 * kv - 1) * wpv + kv**3 + 2 * kv * kv - kv - 2) * u + (kv - 1) * ((kv * kv + 4 * kv + 3) * wpv + kv**3 + 4 * kv * kv + 3 * kv - 4)) % p
    def ev_R2(u): return ((kv + 1) * (kv + wmv) * u * u + 2 * ((kv * kv + 2 * kv - 1) * wmv + kv**3 + 2 * kv * kv - kv - 2) * u + (kv - 1) * ((kv * kv + 4 * kv + 3) * wmv + kv**3 + 4 * kv * kv + 3 * kv - 4)) % p

    if 0 in ((kv - 1) % p, ((kv + 1) * (kv + wpv)) % p, ((kv + 1) * (kv + wmv)) % p, (wpv - wmv) % p):
        return None

    tot = 5 * p + 1  # U = oo (split I_0*)
    tr_alg = 2 + 4   # U + D_4(oo)

    for u in range(p):
        if u == 0:
            a0 = (ev_R1(0) * ev_P2(0)) % p
            b0 = (ev_R2(0) * ev_P1(0)) % p
            if a0 == 0 or b0 == 0 or (a0 - b0) % p == 0:
                return None
            tot += 5 * p + 1
            tr_alg += 4
            continue
        av = (-u * ev_R1(u) * ev_P2(u)) % p
        bv = (-u * ev_R2(u) * ev_P1(u)) % p
        dv = (av - bv) % p
        zeros = (av == 0) + (bv == 0) + (dv == 0)
        if zeros >= 2:
            return None
        if zeros == 1:
            if av == 0:
                tot += (2 * p) if lt[(-bv) % p] == 1 else (2 * p + 2)
            elif bv == 0:
                tot += (2 * p) if lt[(-av) % p] == 1 else (2 * p + 2)
            else:
                tot += (2 * p) if lt[av] == 1 else (2 * p + 2)
            tr_alg += 1
        else:
            cnt = 1
            for xv in range(p):
                cnt += 1 + lt[(xv * ((xv - av) % p) * ((xv - bv) % p)) % p]
            tot += cnt

    tr_H2 = tot - (1 + p * p)
    return tr_H2 - tr_alg * p


def main():
    plist = primes_up_to(101)
    for name, params in [
        ("Witness A (k=2, w+=5, w-=2)", (2, 5, 2)),
        ("Witness B (k=2, w+=7, w-=3)", (2, 7, 3)),
        ("Witness C (k=3, w+=5, w-=2)", (3, 5, 2)),
        ("Witness D (k=5, w+=4, w-=1)", (5, 4, 1)),
    ]:
        xs, in5, sp5 = [], [], []
        for p in plist:
            tr = count_Eprime_Fp(p, *params)
            if tr is not None:
                v = tr / p
                xs.append((p, v))
                (in5 if p % 5 in (2, 3) else sp5).append(v)
        arr = np.array([v for _, v in xs])
        print(f"=== {name} (n={len(xs)} good primes <= 101) ===")
        print(f"  mean(Tr/p) = {np.mean(arr):+.3f} | E[(Tr/p)^2] = {np.mean(arr**2):.3f} "
              f"(inert-5: {np.mean(np.array(in5)**2):.3f}, split-5: {np.mean(np.array(sp5)**2):.3f}) | max|Tr/p| = {np.max(np.abs(arr)):.2f}")
        print("  sample:", " ".join(f"{p}:{v:+.2f}" for p, v in xs[:12]))


if __name__ == "__main__":
    main()
