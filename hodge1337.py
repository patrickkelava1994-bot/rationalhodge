#!/usr/bin/env python3
"""
boss_b1_phi16_shatter_lab.py
============================
Shattering the phi(m) = 16 Barrier on High-Degree Fermat Threefolds X_m^3:
Combines pair-cancel + Pure-(1,1) Surface x Curve + 2-Pair Shioda Component Cascade
+ exact |det| = m LLL Toric Conic-Bundle extraction (alpha^T * E == 0 mod m, deg <= 2).

Usage:
  python3 boss_b1_phi16_shatter_lab.py
"""
import json
import math
from itertools import combinations
from pathlib import Path
import numpy as np
import sympy as sp


def lll_reduce(basis, delta=0.75):
    B = [np.array(row, dtype=float) for row in basis]
    n = len(B)
    def gs(vecs):
        ortho, mu = [], np.zeros((n, n))
        for i in range(n):
            v_i = vecs[i].copy()
            for j in range(i):
                mu[i, j] = np.dot(vecs[i], ortho[j]) / np.dot(ortho[j], ortho[j])
                v_i = v_i - mu[i, j] * ortho[j]
            ortho.append(v_i)
        return ortho, mu
    ortho, mu = gs(B)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k, j]) > 0.5:
                B[k] = B[k] - round(mu[k, j]) * B[j]
                ortho, mu = gs(B)
        if np.dot(ortho[k], ortho[k]) >= (delta - mu[k, k - 1] ** 2) * np.dot(ortho[k - 1], ortho[k - 1]):
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            ortho, mu = gs(B)
            k = max(k - 1, 1)
    return sp.Matrix([[int(round(x)) for x in row] for row in B])


t0, t1, t2, t3 = sp.symbols("t0 t1 t2 t3")
vs4 = [t0, t1, t2, t3]


def exact_toric_conic_seed(m, alpha):
    best_res = (999, 999, None, None, None)
    for piv_z in range(5):
        idxs = [i for i in range(5) if i != piv_z]
        a4 = [alpha[i] for i in idxs]
        if math.gcd(m, *a4) != 1:
            continue
        vals = a4 + [m]
        cols = [[1 if r == c else 0 for r in range(5)] for c in range(5)]
        while True:
            nz = [(abs(vals[c]), c) for c in range(5) if vals[c] != 0]
            if len(nz) == 1:
                break
            _, piv = min(nz)
            for c in range(5):
                if c != piv and vals[c] != 0:
                    q = vals[c] // vals[piv]
                    vals[c] -= q * vals[piv]
                    cols[c] = [cols[c][r] - q * cols[piv][r] for r in range(5)]
        ker4 = [cols[c][:4] for c in range(5) if vals[c] == 0]
        L_red = lll_reduce(ker4)
        if abs(int(L_red.det())) != m:
            continue
        E = sp.zeros(5, 4)
        for j in range(4):
            vec5 = [0] * 5
            for r_k, idx_i in enumerate(idxs):
                vec5[idx_i] = int(L_red[j, r_k])
            mn = min(vec5)
            for i in range(5):
                E[i, j] = vec5[i] - mn
        F = sp.expand(sum(
            vs4[0] ** int(E[i, 0]) * vs4[1] ** int(E[i, 1]) * vs4[2] ** int(E[i, 2]) * vs4[3] ** int(E[i, 3])
            for i in range(5)
        ))
        degs = [sp.Poly(F, v).degree() for v in vs4]
        key = (min(degs), sum(degs))
        if key < (best_res[0], best_res[1]):
            best_res = (key[0], key[1], degs, F, E)
    return best_res


def close_degree(m: int):
    units = [t for t in range(1, m) if math.gcd(t, m) == 1]
    half_u = [t for t in units if t < m - t]
    divs = [d for d in range(1, m) if m % d == 0]

    quad_set, canon_quads = set(), set()
    for b0 in divs:
        for b1 in range(b0, m):
            if (b0 + b1) % m == 0: continue
            for b2 in range(b1, m):
                if (b0 + b2) % m == 0 or (b1 + b2) % m == 0: continue
                b3 = (-b0 - b1 - b2) % m
                if b3 < b2 or b3 == 0: continue
                if (b0 + b3) % m == 0 or (b1 + b3) % m == 0 or (b2 + b3) % m == 0: continue
                tup = (b0, b1, b2, b3)
                if all(sum((t * x) % m for x in tup) == 2 * m for t in half_u):
                    c = min(tuple(sorted((t * x) % m for x in tup)) for t in units)
                    if c not in canon_quads:
                        canon_quads.add(c)
                        for t in units:
                            quad_set.add(tuple(sorted((t * x) % m for x in c)))

    pair_xfers = {}
    for q in quad_set:
        for i, j in combinations(range(4), 2):
            a, b = q[i], q[j]
            rem = [q[k] for k in range(4) if k not in (i, j)]
            c, d = (m - rem[0]) % m, (m - rem[1]) % m
            pair_xfers.setdefault((min(a, b), max(a, b)), set()).add((min(c, d), max(c, d)))

    nonpair, pair_cnt, seen = [], 0, set()
    t_first = half_u[1] if len(half_u) > 1 else half_u[0]
    for a0 in divs:
        for a1 in range(a0, m):
            s01 = a0 + a1
            for a2 in range(a1, m):
                s012 = s01 + a2
                for a3 in range(a2, m):
                    a4 = (-(s012 + a3)) % m
                    if a4 < a3 or a4 == 0: continue
                    w1 = s012 + a3 + a4
                    if w1 != 2 * m and w1 != 3 * m: continue
                    wf = (t_first*a0)%m + (t_first*a1)%m + (t_first*a2)%m + (t_first*a3)%m + (t_first*a4)%m
                    if wf != 2 * m and wf != 3 * m: continue
                    tup = (a0, a1, a2, a3, a4)
                    if not all(sum((t * x) % m for x in tup) in (2 * m, 3 * m) for t in half_u):
                        continue
                    c = min(tuple(sorted((t * x) % m for x in tup)) for t in units)
                    if c in seen: continue
                    seen.add(c)
                    if any((c[i] + c[j]) % m == 0 for i, j in combinations(range(5), 2)):
                        pair_cnt += 1
                    else:
                        nonpair.append(c)

    closed = set()
    for o in nonpair:
        for comb in combinations(range(5), 2):
            s_part = [o[i] for i in range(5) if i not in comb]
            gs = (-sum(s_part)) % m
            if gs == 0: continue
            beta = tuple(sorted(s_part + [gs]))
            if beta in quad_set or any((beta[i] + beta[j]) % m == 0 for i, j in combinations(range(4), 2)):
                closed.add(o); break

    while True:
        added = 0
        for o in nonpair:
            if o in closed: continue
            hit = False
            for i, j in combinations(range(5), 2):
                a, b = o[i], o[j]
                rem = [o[k] for k in range(5) if k not in (i, j)]
                for (c, d) in pair_xfers.get((min(a, b), max(a, b)), ()):
                    nxt_raw = rem + [c, d]
                    if any((nxt_raw[p] + nxt_raw[q]) % m == 0 for p, q in combinations(range(5), 2)):
                        closed.add(o); added += 1; hit = True; break
                    nxt = min(tuple(sorted((t * x) % m for x in nxt_raw)) for t in units)
                    if nxt in closed:
                        closed.add(o); added += 1; hit = True; break
                if hit: break
        if added == 0: break

    surv = [o for o in nonpair if o not in closed]
    surv_set = set(surv)
    adj = {o: set() for o in surv}
    for o in surv:
        for i, j in combinations(range(5), 2):
            a, b = o[i], o[j]
            rem = [o[k] for k in range(5) if k not in (i, j)]
            for (c, d) in pair_xfers.get((min(a, b), max(a, b)), ()):
                nxt = min(tuple(sorted((t * x) % m for x in (rem + [c, d]))) for t in units)
                if nxt in surv_set and nxt != o:
                    adj[o].add(nxt); adj[nxt].add(o)

    visited, comps = set(), []
    for o in surv:
        if o in visited: continue
        comp, stack = [], [o]
        visited.add(o)
        while stack:
            cur = stack.pop(); comp.append(cur)
            for nb in adj[cur]:
                if nb not in visited: visited.add(nb); stack.append(nb)
        comps.append(sorted(comp))
    comps.sort(key=len, reverse=True)

    tot = pair_cnt + len(nonpair)
    comp_reports, open_cnt = [], 0
    for comp in comps:
        best_c = (999, 999, comp[0], None, None, None)
        for o in comp:
            g = math.gcd(*o, m)
            if g > 1:
                best_c = (0, 0, o, [0], f"divisor-lift(m={m // g})", None)
                break
            res = exact_toric_conic_seed(m, list(o))
            if res[4] is not None and (res[0], res[1]) < (best_c[0], best_c[1]):
                best_c = (res[0], res[1], o, res[2], str(res[3]), res[4].tolist())
        cracked = best_c[0] <= 2
        if not cracked:
            open_cnt += len(comp)
        comp_reports.append({
            "size": len(comp), "cracked_by_conic": cracked, "min_deg": int(best_c[0]),
            "seed": list(best_c[2]), "degs": best_c[3], "F": best_c[4], "E_matrix": best_c[5],
        })

    row = {
        "m": m, "phi": len(units), "total": tot, "pure_shioda": pair_cnt + len(closed),
        "shioda_quads": len(canon_quads), "survivor_components": len(comps),
        "final_closed": tot - open_cnt, "final_open": open_cnt,
        "closure_pct": round(100.0 * (tot - open_cnt) / tot, 2), "components": comp_reports,
    }
    print(f"m={m:2d} (phi={len(units):2d}): {row['final_closed']:4d}/{tot:4d} ({row['closure_pct']:6.2f}%) | "
          f"quads={len(canon_quads):2d} | comps={len(comps):2d} | open={open_cnt}")
    return row


if __name__ == "__main__":
    print("=== BOSS B1: SHATTERING THE phi(m) = 16 BARRIER ===")
    rows = [close_degree(m) for m in (32, 34, 38, 40, 48, 60)]
    Path("boss_b1_phi16_shatter_report.json").write_text(json.dumps(rows, indent=2), encoding="utf-8")
    print("[OK] Exported boss_b1_phi16_shatter_report.json")
