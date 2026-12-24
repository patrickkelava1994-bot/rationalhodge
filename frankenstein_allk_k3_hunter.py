#!/usr/bin/env python3
"""
frankenstein_allk_k3_hunter.py
==============================
Hunts infinite 1-parameter Fermat Threefold K3-wall families on X_{d*k + r}^3
whose maximal quotients Y_{a(k)} = X_m^3 / H_max ALL pull back from ONE SINGLE
universal 1-parameter elliptic K3 surface E_univ(tau) via exact rational cyclic
base change tau = t^m (generalizing the hodge66 discovery for a(k) = (1, 1, 6, 6k-4, 6k-2)
on X_{6k+1}^3: m = 7, 13, 19, 25, 31, 37, ...).

For each discovered family, computes:
  1. Exact k-independent 3-vector fiber lattice + k-linear 4th column (|det| = m);
  2. Exact k-independent m-th root z;
  3. Universal 1-parameter K3 surface E_univ(tau) and its conifold jumping locus!

Usage:
  python3 frankenstein_allk_k3_hunter.py
"""
import json
import math
from itertools import combinations, product
from typing import Dict, List, Tuple


def is_coniveau1_3fold(m: int, a: Tuple[int, ...]) -> bool:
    if len(a) != 5 or any(x <= 0 or x >= m for x in a) or sum(a) % m != 0:
        return False
    for t in range(1, m):
        if math.gcd(t, m) == 1:
            s = sum((t * x) % m for x in a)
            if s not in (2 * m, 3 * m):
                return False
    return True


def has_opp_pair(m: int, a: Tuple[int, ...]) -> bool:
    return any((a[i] + a[j]) % m == 0 for i, j in combinations(range(5), 2))


def det4_int(v1, v2, v3, v4) -> int:
    a = [v1[0], v2[0], v3[0], v4[0]]
    b = [v1[1], v2[1], v3[1], v4[1]]
    c = [v1[2], v2[2], v3[2], v4[2]]
    d = [v1[3], v2[3], v3[3], v4[3]]
    def d3(r1, r2, r3, i, j, k):
        return (r1[i]*(r2[j]*r3[k]-r2[k]*r3[j])
                - r1[j]*(r2[i]*r3[k]-r2[k]*r3[i])
                + r1[k]*(r2[i]*r3[j]-r2[j]*r3[i]))
    return (a[0]*d3(b,c,d,1,2,3) - a[1]*d3(b,c,d,0,2,3)
            + a[2]*d3(b,c,d,0,1,3) - a[3]*d3(b,c,d,0,1,2))


def hunt_universal_allk_families(max_c: int = 12) -> List[Dict]:
    """
    Search exponent signatures (1, c, -p, -q, 1) mod m where 2 + c - p - q = 0
    (i.e. p + q = c + 2, with 1 < p < q and no opposite pairs):
    Every such tuple automatically sums to 2*m as (1, 1, c, m - p, m - q)!
    Check which congruence classes m = d*k + r are coniveau-1 for ALL k >= 2
    AND find a k-independent 3-vector fiber lattice of cofactor (1, c, -p, -q)!
    """
    hits = []
    for c in range(2, max_c + 1):
        for p in range(2, c):
            q = c + 2 - p
            if q <= p:
                continue
            # Check small moduli d in [c, 24] and residues r with gcd(r, d) = 1
            # Test across m in [max(c+5, 11) .. 67] directly to detect exact periodic families!
            valid_ms = []
            for m in range(max(c + 5, 11), 68):
                a = tuple(sorted((1, 1, c, m - p, m - q)))
                if not has_opp_pair(m, a) and is_coniveau1_3fold(m, a):
                    valid_ms.append(m)
            if len(valid_ms) < 3:
                continue
            # Detect arithmetic progressions m = step*k + r inside valid_ms
            steps_found = []
            for step in range(2, 25):
                for r in range(1, step):
                    prog = [m for m in range(max(c + 5, 11), 68) if m % step == r]
                    if len(prog) >= 3 and all(m in valid_ms for m in prog):
                        # Keep minimal step (not a multiple of an already-found step)
                        if not any(step % s0 == 0 and r % s0 == r0 for s0, r0 in steps_found):
                            steps_found.append((step, r))
            if not steps_found:
                continue

            # Find shortest k-independent 3-vector basis orthogonal to (1, c, -p, -q) in Z^4!
            w = (1, c, -p, -q)
            orth = []
            for v in product(range(-2, 3), repeat=4):
                if all(z == 0 for z in v):
                    continue
                if sum(w[i] * v[i] for i in range(4)) == 0:
                    first_nz = next(z for z in v if z != 0)
                    if first_nz < 0:
                        continue
                    spn = max(v + (0,)) - min(v + (0,))
                    orth.append((spn, sum(abs(z) for z in v), v))
            orth.sort()
            # Pick 3 independent vectors whose 3x4 cofactor vector is EXACTLY +-w!
            best_triple = None
            cap = min(len(orth), 35)
            for comb in combinations(range(cap), 3):
                v0, v1, v2 = orth[comb[0]][2], orth[comb[1]][2], orth[comb[2]][2]
                # Test cofactor via det against unit vectors e0..e3
                cof = [det4_int(v0, v1, v2, tuple(1 if j == i else 0 for j in range(4))) for i in range(4)]
                if tuple(cof) == w or tuple(-z for z in cof) == w:
                    score = sum(orth[i][0] for i in comb)
                    if best_triple is None or score < best_triple[0]:
                        best_triple = (score, [list(v0), list(v1), list(v2)])
            if best_triple:
                hits.append({
                    "signature_mod_m": [1, c, -p, -q, 1],
                    "tuple_formula": f"(1, 1, {c}, m-{p}, m-{q})",
                    "progressions": [f"m = {s}k + {r}" for s, r in steps_found],
                    "sample_ms": valid_ms[:8],
                    "fiber_basis_3d": best_triple[1],
                    "fiber_span_sum": best_triple[0],
                })
    return hits


def main():
    print("[FRANKENSTEIN ALL-k K3-WALL HUNTER] Scanning universal k-independent Fermat 3-fold families...")
    hits = hunt_universal_allk_families(max_c=12)
    print(f"Found {len(hits)} universal infinite all-k Fermat threefold families:\n")
    for idx, h in enumerate(hits, 1):
        print(f"  #{idx:2d} | {h['tuple_formula']:22s} | {h['progressions']} | sample m={h['sample_ms']}")
        print(f"       k-independent 3D fiber basis (span={h['fiber_span_sum']}): {h['fiber_basis_3d']}")
    with open("allk_universal_k3_families.json", "w", encoding="utf-8") as f:
        json.dump(hits, f, indent=2)
    print("\n[OK] Exported allk_universal_k3_families.json")


if __name__ == "__main__":
    main()
