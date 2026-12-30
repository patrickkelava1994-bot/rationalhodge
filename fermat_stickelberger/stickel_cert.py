#!/usr/bin/env python3
"""Generate finite Stickelberger certificates for Fermat Hodge characters of degree m.

For a unit t mod m put g_t(b) = 2*((t*b) % m) - m.  A count vector c (c_b = multiplicity of b)
of a Fermat Hodge character satisfies sum_b c_b g_t(b) = 0 for every unit t.  A certificate for m is
an integer D != 0 and, for every a with 1 <= 2a < m, integers lam[a][t] (t ranging over `ts`) with

    sum_t lam[a][t] * g_t(b) = D * ([b == a] - [b == m - a])   for every 1 <= b <= m - 1.

It forces c_a = c_{m-a}, i.e. every Hodge character is a join of vanishing pairs [a, m - a].
"""
import json
import sys
from fractions import Fraction
from math import gcd, lcm


def g(m, t, b):
    return 2 * ((t * b) % m) - m


def solve(A, rhs):
    """Solve A x = rhs over Q (A square). Return None if singular."""
    n = len(A)
    M = [[Fraction(v) for v in row] + [Fraction(r)] for row, r in zip(A, rhs)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col] / M[col][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    return [M[i][n] / M[i][i] for i in range(n)]


def certificate(m):
    h = (m - 1) // 2
    units = [t for t in range(1, m) if gcd(t, m) == 1]
    ts = [t for t in units if 2 * t < m] or units
    if len(ts) < h:
        return None
    ts = ts[:h]
    # columns b = 1..h ; S^T lam = e_a
    ST = [[g(m, t, b) for t in ts] for b in range(1, h + 1)]
    rows = []
    for a in range(1, h + 1):
        sol = solve(ST, [1 if b == a else 0 for b in range(1, h + 1)])
        if sol is None:
            return None
        rows.append(sol)
    D = 1
    for r in rows:
        for x in r:
            D = lcm(D, x.denominator)
    lam = [[int(x * D) for x in r] for r in rows]
    # full verification on all b in 1..m-1
    for a in range(1, h + 1):
        for b in range(1, m):
            lhs = sum(l * g(m, t, b) for l, t in zip(lam[a - 1], ts))
            rhs = D * ((1 if b == a else 0) - (1 if b == m - a else 0))
            if lhs != rhs:
                return None
    return {"m": m, "ts": ts, "D": D, "lam": lam}


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    out = {}
    for m in range(lo, hi + 1):
        c = certificate(m)
        if c is None:
            print(f"m={m:3d}: NO certificate (Stickelberger kernel nontrivial)")
        else:
            mx = max(abs(x) for r in c["lam"] for x in r)
            print(f"m={m:3d}: certificate  D={c['D']}  max|lam|={mx}  ts={c['ts']}")
            out[m] = c
    json.dump(out, open("/home/pat/.gemini/antigravity/brain/0de7efd6-11e1-4964-bcb6-65df19ac5679/scratch/stickel_certs.json", "w"))
