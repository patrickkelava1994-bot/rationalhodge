#!/usr/bin/env python3
"""
fermat_holdout_census.py

Exact Smith Normal Form (SNF) torsion census of L_Hodge(m) / G(m) across
composite Fermat degrees, MILP minimum-length obstruction extraction,
4+4 K3-type p_g screening, and degree-doubling (m -> 2m) collapse tests.

Dependencies: numpy, scipy, sympy
Usage:
    python3 fermat_holdout_census.py
"""
import math
from itertools import combinations
from collections import Counter
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
import sympy as sp


def get_half_units(m):
    return [u for u in range(1, m // 2 + 1) if math.gcd(u, m) == 1]


def get_all_units(m):
    return [u for u in range(1, m) if math.gcd(u, m) == 1]


def to_signed_vec(t, m):
    if m % 2 == 0:
        half = m // 2
        v = [0] * half
        for x in t:
            if x < half:
                v[x - 1] += 1
            elif x == half:
                v[half - 1] += 1
            else:
                v[(m - x) - 1] -= 1
        return v
    half = (m - 1) // 2
    v = [0] * half
    for x in t:
        if x <= half:
            v[x - 1] += 1
        else:
            v[(m - x) - 1] -= 1
    return v


def vec_to_tuple(v, m):
    tup = []
    for idx, c in enumerate(v):
        if c > 0:
            tup.extend([idx + 1] * c)
        elif c < 0:
            tup.extend([m - (idx + 1)] * (-c))
    tup.sort()
    return tuple(tup)


def canon_orbit(t, m, units):
    best = tuple(sorted(t))
    for u in units:
        if u == 1:
            continue
        c = tuple(sorted((u * x) % m for x in t))
        if c < best:
            best = c
    return best


def all_novp_B2(m, hu):
    target = 2 * m
    res = set()
    for a0 in range(1, m // 2 + 1):
        for a1 in range(a0, m):
            if a0 + a1 == m:
                continue
            s1 = a0 + a1
            if s1 + 2 * a1 > target:
                break
            if s1 + 2 * (m - 1) < target:
                continue
            for a2 in range(a1, m):
                a3 = target - s1 - a2
                if a3 < a2:
                    break
                if a3 >= m:
                    continue
                if any(x + y == m for x, y in ((a0, a2), (a1, a2), (a0, a3), (a1, a3), (a2, a3))):
                    continue
                t = (a0, a1, a2, a3)
                if all(sum((u * x) % m for x in t) == target for u in hu):
                    res.add(t)
    return sorted(res)


def all_aoki_all_d(m):
    elems = []
    for d in range(2, m):
        if m % d != 0:
            continue
        q = m // d
        for a in range(1, m):
            if (d * a) % m == 0:
                continue
            base = [(a + j * q) % m for j in range(d)] + [m - (d * a) % m]
            if d % 2 == 0:
                base.append(m // 2)
            elems.append((d, a, tuple(sorted(base))))
    return elems


def all_zst_B4(m, hu):
    triples_by_sig = {}
    for a in range(1, m):
        for b in range(a, m):
            c = (m - (a + b) % m) % m
            if c < b or c == 0:
                continue
            if a + b == m or a + c == m or b + c == m:
                continue
            sig = tuple(((u * a) % m + (u * b) % m + (u * c) % m) // m for u in hu)
            triples_by_sig.setdefault(sig, []).append((a, b, c))
    zsts = []
    seen_sigs = set()
    for sig, ts1 in triples_by_sig.items():
        comp = tuple(3 - x for x in sig)
        if comp in triples_by_sig and comp not in seen_sigs:
            seen_sigs.add(sig)
            ts2 = triples_by_sig[comp]
            t1_0, t2_0 = ts1[0], ts2[0]
            for t2 in ts2:
                zsts.append(t1_0 + t2)
            for t1 in ts1[1:]:
                zsts.append(t1 + t2_0)
    return zsts


def snf_exact(A_int, need_UV=True):
    r, n = len(A_int), len(A_int[0])
    A = [row[:] for row in A_int]
    U = [[1 if i == j else 0 for j in range(r)] for i in range(r)] if need_UV else None
    V = [[1 if i == j else 0 for j in range(n)] for i in range(n)] if need_UV else None
    piv = 0
    while piv < r and piv < n:
        best = None
        for i in range(piv, r):
            for j in range(piv, n):
                val = abs(A[i][j])
                if val > 0 and (best is None or val < best[0]):
                    best = (val, i, j)
        if best is None:
            break
        _, bi, bj = best
        if bi != piv:
            A[piv], A[bi] = A[bi], A[piv]
            if need_UV:
                U[piv], U[bi] = U[bi], U[piv]
        if bj != piv:
            for row in A:
                row[piv], row[bj] = row[bj], row[piv]
            if need_UV:
                for row in V:
                    row[piv], row[bj] = row[bj], row[piv]
        if A[piv][piv] < 0:
            for k in range(n):
                A[piv][k] = -A[piv][k]
            if need_UV:
                for k in range(r):
                    U[piv][k] = -U[piv][k]
        changed = True
        while changed:
            changed = False
            for i in range(piv + 1, r):
                if A[i][piv] != 0:
                    q = A[i][piv] // A[piv][piv]
                    for k in range(n):
                        A[i][k] -= q * A[piv][k]
                    if need_UV:
                        for k in range(r):
                            U[i][k] -= q * U[piv][k]
                    if A[i][piv] != 0:
                        A[piv], A[i] = A[i], A[piv]
                        if need_UV:
                            U[piv], U[i] = U[i], U[piv]
                        changed = True
            for j in range(piv + 1, n):
                if A[piv][j] != 0:
                    q = A[piv][j] // A[piv][piv]
                    for k in range(r):
                        A[k][j] -= q * A[k][piv]
                    if need_UV:
                        for k in range(n):
                            V[k][j] -= q * V[k][piv]
                    if A[piv][j] != 0:
                        for row in A:
                            row[piv], row[j] = row[j], row[piv]
                        if need_UV:
                            for row in V:
                                row[piv], row[j] = row[j], row[piv]
                        changed = True
            if not changed:
                p_val = A[piv][piv]
                bad = None
                for i in range(piv + 1, r):
                    for j in range(piv + 1, n):
                        if A[i][j] % p_val != 0:
                            bad = (i, j)
                            break
                    if bad:
                        break
                if bad:
                    for k in range(n):
                        A[piv][k] += A[bad[0]][k]
                    if need_UV:
                        for k in range(r):
                            U[piv][k] += U[bad[0]][k]
                    changed = True
        piv += 1
    return A, U, V, piv


def build_hodge_lattice(m):
    hu = get_half_units(m)
    dim_v = m // 2 if m % 2 == 0 else (m - 1) // 2
    if m % 2 == 0:
        H_rows = [[((u * x) % m) - (m // 2) for x in range(1, dim_v)] + [0] for u in hu]
    else:
        H_rows = [[2 * ((u * x) % m) - m for x in range(1, dim_v + 1)] for u in hu]
    _, _, V_H, rk_H = snf_exact(H_rows, need_UV=True)
    ker_cols = [[V_H[i][j] for i in range(dim_v)] for j in range(rk_H, dim_v)]
    if not ker_cols:
        return None, [], None
    parities = [sum(v) % 2 for v in ker_cols]
    odd_idxs = [i for i, p in enumerate(parities) if p == 1]
    L_basis = [ker_cols[i] for i, p in enumerate(parities) if p == 0]
    if odd_idxs:
        v0 = ker_cols[odd_idxs[0]]
        L_basis.append([2 * x for x in v0])
        for idx in odd_idxs[1:]:
            L_basis.append([a - b for a, b in zip(ker_cols[idx], v0)])
    L_mat = sp.Matrix(L_basis).T
    _, piv_rows = L_mat.T.rref()
    L_sq_inv = L_mat[list(piv_rows), :].inv()
    return L_mat, list(piv_rows), L_sq_inv


def shortest_in_coset(v_rep, G_basis, m):
    dim_v = len(v_rep)
    rk = len(G_basis)
    G_np = np.array(G_basis, dtype=float).T
    v_np = np.array(v_rep, dtype=float)
    n_vars = 2 * dim_v + rk
    A_eq = np.hstack([np.eye(dim_v), -np.eye(dim_v), -G_np])
    obj = np.concatenate([np.ones(2 * dim_v), np.zeros(rk)])
    lb = np.concatenate([np.zeros(2 * dim_v), -25 * np.ones(rk)])
    ub = np.concatenate([25 * np.ones(2 * dim_v), 25 * np.ones(rk)])
    res = milp(c=obj, integrality=np.ones(n_vars), bounds=Bounds(lb, ub),
               constraints=LinearConstraint(A_eq, v_np, v_np))
    if not res.success:
        return None
    v_min = [int(round(res.x[i] - res.x[dim_v + i])) for i in range(dim_v)]
    return int(round(res.fun)), vec_to_tuple(v_min, m)


def pg_surface(m, tup):
    g = math.gcd(m, *tup)
    mr = m // g
    tr = tuple(x // g for x in tup)
    return sum(
        1 for k in range(1, mr)
        if 0 not in tuple((k * a) % mr for a in tr)
        and sum((k * a) % mr for a in tr) == mr
    )


def gf2_rank(mat):
    A = [[x % 2 for x in row] for row in mat]
    R, C = len(A), len(A[0])
    r = 0
    for c in range(C):
        piv = next((i for i in range(r, R) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(R):
            if i != r and A[i][c] != 0:
                A[i] = [(A[i][j] ^ A[r][j]) for j in range(C)]
        r += 1
    return r


def run_census(m_min=30, m_max=76):
    print(f"{'m':>3s} | {'fact':>10s} | {'rkL':>3s} | {'torsion':>10s} | {'min_len':>7s} | canonical shortest rep & 4+4 p_g / 2m lift")
    print("-" * 102)
    for m in range(m_min, m_max + 1):
        if sp.isprime(m):
            continue
        hu = get_half_units(m)
        units = get_all_units(m)
        L_mat, piv_rows, L_sq_inv = build_hodge_lattice(m)
        if L_mat is None:
            continue
        dim_L, dim_v = L_mat.cols, L_mat.rows
        L_inv_np = np.array(L_sq_inv.tolist(), dtype=object)

        def to_L(vec):
            sub = [vec[i] for i in piv_rows]
            return [int(sum(L_inv_np[r, c] * sub[c] for c in range(dim_L))) for r in range(dim_L)]

        b2 = all_novp_B2(m, hu)
        aoki = all_aoki_all_d(m)
        zst = all_zst_B4(m, hu)
        vp_half = [[0] * (dim_v - 1) + [2]] if m % 2 == 0 else []
        G = list({tuple(v) for v in (
            [to_signed_vec(t, m) for t in b2]
            + [to_signed_vec(t, m) for _, _, t in aoki]
            + [to_signed_vec(t, m) for t in zst]
            + vp_half
        )})
        M_T = [list(col) for col in zip(*[to_L(v) for v in G])]
        S_f, U_f, _, rk_f = snf_exact(M_T, need_UV=True)
        tors = [S_f[i][i] for i in range(rk_f) if S_f[i][i] > 1]
        if rk_f == dim_L and not tors:
            continue

        fac = "*".join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in sorted(sp.factorint(m).items()))
        U_f_inv = sp.Matrix(U_f).inv()
        G_basis = [[int(x) for x in L_mat * U_f_inv[:, i] * S_f[i][i]] for i in range(rk_f)]
        idx_t = next(i for i in range(rk_f) if S_f[i][i] > 1)
        v_raw = [int(x) for x in L_mat * U_f_inv[:, idx_t]]
        min_len, t_min = shortest_in_coset(v_raw, G_basis, m)
        t_can = canon_orbit(t_min, m, units)

        extra = ""
        if min_len == 8:
            splits, seen = [], set()
            for c in combinations(t_can, 4):
                if sum(c) % m == 0:
                    rem = list(t_can)
                    for e in c:
                        rem.remove(e)
                    rem = tuple(sorted(rem))
                    pair = tuple(sorted([c, rem]))
                    if pair in seen:
                        continue
                    seen.add(pair)
                    splits.append((pg_surface(m, c), pg_surface(m, rem)))
            if splits:
                bp = min(splits, key=lambda x: (max(x), min(x)))
                extra += f"  [best 4+4 p_g={bp}]"

        # Fast GF(2) test of degree-doubling lift m -> 2m (for m <= 60)
        if m <= 60:
            m2 = 2 * m
            hu2 = get_half_units(m2)
            G2 = ([to_signed_vec(t, m2) for t in all_novp_B2(m2, hu2)]
                  + [to_signed_vec(t, m2) for _, _, t in all_aoki_all_d(m2)]
                  + [[0] * (m2 // 2 - 1) + [2]])
            lifted = tuple(2 * x for x in t_can)
            rb = gf2_rank(G2)
            rp = gf2_rank(G2 + [to_signed_vec(lifted, m2)])
            extra += "  [2m: DISSOLVES!]" if rp == rb else "  [2m: PERSISTS]"

        print(f"{m:3d} | {fac:>10s} | {dim_L:3d} | {str(tors):>10s} | {min_len:3d} (n={min_len-2:2d}) | {t_can}{extra}")


if __name__ == "__main__":
    run_census(30, 76)
