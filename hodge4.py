#!/usr/bin/env python3
"""
hodge_oracle_hunter.py

Two-Stage Hybrid Oracle Hunter for Fermat Hodge Cycles:
  - Stage 1 : Exact SNF + Dual GF(p) Obstruction Functional phi : L_Hodge(m) -> Z/pZ
              (O(1) dot-product coset oracle across all even dimensions 2k).
  - Stage 2A: Primal MILP Witness Synthesizer + Backward Reversal Fan-Out counter
              + automatic Lean 4 `IsAlgCert` proof emitter for phi(alpha) == 0.
  - Stage 2B: Degree-Lift Ascent Hunter (m -> d*m) with automatic Lean 4
              `IsAlgCert.ascent` emission whenever a Z/2Z wall dissolves.

Dependencies: numpy, scipy, sympy
Usage:
    python3 hodge_oracle_hunter.py
"""
import math
from collections import Counter
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
import sympy as sp


def get_half_units(m):
    return [u for u in range(1, m // 2 + 1) if math.gcd(u, m) == 1]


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
    zsts, seen = [], set()
    for sig, ts1 in triples_by_sig.items():
        comp = tuple(3 - x for x in sig)
        if comp in triples_by_sig and comp not in seen:
            seen.add(sig)
            ts2 = triples_by_sig[comp]
            t1_0, t2_0 = ts1[0], ts2[0]
            for t2 in ts2:
                zsts.append(t1_0 + t2)
            for t1 in ts1[1:]:
                zsts.append(t1 + t2_0)
    return zsts


def snf_exact(A_int):
    r, n = len(A_int), len(A_int[0])
    A = [row[:] for row in A_int]
    U = [[1 if i == j else 0 for j in range(r)] for i in range(r)]
    V = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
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
            U[piv], U[bi] = U[bi], U[piv]
        if bj != piv:
            for row in A:
                row[piv], row[bj] = row[bj], row[piv]
            for row in V:
                row[piv], row[bj] = row[bj], row[piv]
        if A[piv][piv] < 0:
            for k in range(n):
                A[piv][k] = -A[piv][k]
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
                    for k in range(r):
                        U[i][k] -= q * U[piv][k]
                    if A[i][piv] != 0:
                        A[piv], A[i] = A[i], A[piv]
                        U[piv], U[i] = U[i], U[piv]
                        changed = True
            for j in range(piv + 1, n):
                if A[piv][j] != 0:
                    q = A[piv][j] // A[piv][piv]
                    for k in range(r):
                        A[k][j] -= q * A[k][piv]
                    for k in range(n):
                        V[k][j] -= q * V[k][piv]
                    if A[piv][j] != 0:
                        for row in A:
                            row[piv], row[j] = row[j], row[piv]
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
                    for k in range(r):
                        U[piv][k] += U[bad[0]][k]
                    changed = True
        piv += 1
    return A, U, V, piv


def gf2_in_span(basis_rows, target_row):
    """Fast bitset GF(2) membership test."""
    pivots = {}
    for row in basis_rows:
        x = 0
        for j, bit in enumerate(row):
            if bit & 1:
                x |= 1 << j
        while x:
            lsb = x & -x
            if lsb in pivots:
                x ^= pivots[lsb]
            else:
                pivots[lsb] = x
                break
    t = 0
    for j, bit in enumerate(target_row):
        if bit & 1:
            t |= 1 << j
    while t:
        lsb = t & -t
        if lsb in pivots:
            t ^= pivots[lsb]
        else:
            return False
    return True


class DualHodgeOracle:
    """Stage 1 Dual Functional Oracle for L_Hodge(m) / G(m)."""

    def __init__(self, m):
        self.m = m
        self.hu = get_half_units(m)
        dim_v = m // 2 if m % 2 == 0 else (m - 1) // 2
        if m % 2 == 0:
            H_rows = [[((u * x) % m) - (m // 2) for x in range(1, dim_v)] + [0] for u in self.hu]
        else:
            H_rows = [[2 * ((u * x) % m) - m for x in range(1, dim_v + 1)] for u in self.hu]
        _, _, V_H, rk_H = snf_exact(H_rows)
        ker_cols = [[V_H[i][j] for i in range(dim_v)] for j in range(rk_H, dim_v)]
        parities = [sum(v) % 2 for v in ker_cols]
        odd_idxs = [i for i, p in enumerate(parities) if p == 1]
        L_basis = [ker_cols[i] for i, p in enumerate(parities) if p == 0]
        if odd_idxs:
            v0 = ker_cols[odd_idxs[0]]
            L_basis.append([2 * x for x in v0])
            for idx in odd_idxs[1:]:
                L_basis.append([a - b for a, b in zip(ker_cols[idx], v0)])
        L_mat = sp.Matrix(L_basis).T
        self.dim_L = L_mat.cols
        _, piv_rows = L_mat.T.rref()
        self.piv_rows = list(piv_rows)
        self.L_inv = np.array(L_mat[self.piv_rows, :].inv().tolist(), dtype=object)

        self.b2 = all_novp_B2(m, self.hu)
        self.aoki = all_aoki_all_d(m)
        self.zst = all_zst_B4(m, self.hu)
        vp_half = [[0] * (dim_v - 1) + [2]] if m % 2 == 0 else []
        G_vecs = list({tuple(v) for v in (
            [to_signed_vec(t, m) for t in self.b2]
            + [to_signed_vec(t, m) for _, _, t in self.aoki]
            + [to_signed_vec(t, m) for t in self.zst]
            + vp_half
        )})
        M_T = [list(col) for col in zip(*[self._to_L(v) for v in G_vecs])]
        S_f, U_f, _, rk_f = snf_exact(M_T)
        self.duals = [
            (S_f[i][i], [x % S_f[i][i] for x in U_f[i]])
            for i in range(rk_f)
            if S_f[i][i] > 1
        ]

    def _to_L(self, vec):
        sub = [vec[i] for i in self.piv_rows]
        return [int(sum(self.L_inv[r, c] * sub[c] for c in range(self.dim_L))) for r in range(self.dim_L)]

    def eval_phi(self, alpha):
        """Instant O(dim_L) Stage 1 dual functional evaluation phi(alpha)."""
        c_L = self._to_L(to_signed_vec(alpha, self.m))
        return tuple(sum(u[j] * c_L[j] for j in range(self.dim_L)) % p for p, u in self.duals)


def milp_synthesize(target_alpha, m, b2_list, aoki_list, zst_list=()):
    """Stage 2A sparse integer decomposition in Z-span(B_m^2 + Aoki + ZST + VP)."""
    gens = [("B2", t) for t in b2_list]
    gens += [(f"Aoki{d}", t) for d, _, t in aoki_list]
    gens += [("ZST", t) for t in zst_list]
    target_vec = to_signed_vec(target_alpha, m)
    dim_v = len(target_vec)
    if m % 2 == 0:
        gens.append(("VP_half", (m // 2, m // 2)))
    cols, meta = [], []
    for kind, t in gens:
        v = [0] * (dim_v - 1) + [2] if kind == "VP_half" else to_signed_vec(t, m)
        cols.append(v); meta.append((+1, kind, t))
        cols.append([-x for x in v]); meta.append((-1, kind, t))
    A = np.array(cols, dtype=float).T
    y = np.array(target_vec, dtype=float)
    res = milp(c=np.ones(A.shape[1]), integrality=np.ones(A.shape[1]),
               bounds=Bounds(0, 5), constraints=LinearConstraint(A, y, y))
    if not res.success:
        return None
    terms = []
    for i, val in enumerate(res.x):
        c = int(round(val))
        if c:
            sgn, kind, t = meta[i]
            t_eff = t if sgn == 1 else tuple(sorted(m - x for x in t))
            for _ in range(c):
                terms.append((kind, t_eff))
    return terms


def extract_vps(lhs_list, rhs_list, m):
    cl, cr = Counter(lhs_list), Counter(rhs_list)
    diff = cr - cl
    rem = Counter(diff)
    vps = []
    for x in sorted(list(rem.keys())):
        while rem[x] > 0:
            y = m - x
            if x == y:
                rem[x] -= 2
                vps.append(x)
            else:
                rem[x] -= 1
                rem[y] -= 1
                vps.append(min(x, y))
    return vps


def emit_lean_surface_cancel(thm_name, m, alpha, terms, lift_d=None):
    """Auto-emit a zero-sorry Lean 4 `IsAlgCert` proof (supports B2-only & ascent)."""
    if not all(k == "B2" for k, _ in terms):
        return f"-- [MILP uses mixed generators {[k for k, _ in terms]}; adapt with aokiOdd/aokiEven/zst]"
    target = tuple(lift_d * x for x in alpha) if lift_d else tuple(alpha)
    m_work = m * lift_d if lift_d else m
    rhs_flat = [x for _, t in terms for x in t]
    vps = extract_vps(list(target), rhs_flat, m_work)

    lines = [f"theorem {thm_name} : IsHodge {m} {list(alpha)} ∧ IsAlgCert {m} {list(alpha)} := by"]
    lines.append("  have hh : IsHodge " + f"{m} {list(alpha)} := checkIsHodge_sound (by decide)")
    lines.append("  refine ⟨hh, ?_⟩")
    for idx, (_, t) in enumerate(terms, 1):
        lines.append(f"  have hb{idx} : IsAlgCert {m_work} {list(t)} := IsAlgCert.surface rfl (checkIsHodge_sound (by decide))")
    join_expr = "hb1"
    join_list = f"{list(terms[0][1])}"
    for idx, (_, t) in enumerate(terms[1:], 2):
        join_expr = f"IsAlgCert.joinZero ({join_expr}) hb{idx}"
        join_list = f"({join_list} ++ {list(t)})"
    lines.append(f"  have hjoin : IsAlgCert {m_work} {join_list} := {join_expr}")
    aug_list = f"{list(target)}"
    for x in vps:
        aug_list = f"({aug_list} ++ [{x}, {m_work} - {x}])"
    lines.append(f"  have hperm : {aug_list}.Perm {join_list} := checkPerm_sound (by decide)")
    lines.append("  have haug := IsAlgCert.perm hperm hjoin")
    cancel_expr = "haug"
    for _ in vps:
        cancel_expr = f"IsAlgCert.cancelVP (by decide) (by decide) ({cancel_expr})"
    if lift_d:
        lines.append(f"  have hlift : IsAlgCert {m_work} {list(target)} := {cancel_expr}")
        lines.append(
            f"  exact IsAlgCert.ascent (m := {m_work}) (d := {lift_d}) (α := {list(alpha)}) "
            f"(by decide) ⟨{m}, rfl⟩ hh hlift"
        )
    else:
        lines.append(f"  exact {cancel_expr}")
    return "\n".join(lines)


def hunt(m, candidates, lift_multipliers=(2, 3)):
    oracle = DualHodgeOracle(m)
    print(f"================ DUAL ORACLE HUNTER: m = {m} (rkL={oracle.dim_L}, torsion={[p for p,_ in oracle.duals]}) ================")
    for name, alpha in candidates:
        phi = oracle.eval_phi(alpha)
        print(f"\n[Target {name}] alpha = {alpha}  |  Stage 1 Dual Oracle phi(alpha) = {phi}")
        if all(x == 0 for x in phi):
            print("  -> Stage 1 PASS (phi = 0): Guaranteed inside G(m)! Running Stage 2A MILP synthesizer...")
            terms = milp_synthesize(alpha, m, oracle.b2, oracle.aoki, oracle.zst)
            fanout = 2 ** len(terms) - 2
            print(f"  -> Stage 2A CERTIFIED ({len(terms)} terms, implicit backward reversal fan-out = {fanout} joins):")
            for kind, t in terms:
                print(f"       + {kind:8s} {t}")
            if all(k == "B2" for k, _ in terms):
                print("  -> Emitted Lean 4 certificate:")
                print(emit_lean_surface_cancel(f"cert_{name}", m, alpha, terms))
        else:
            print("  -> Stage 1 WALL (phi != 0): Provably outside G(m)! Running Stage 2B Degree-Lift Ascent Hunter...")
            cracked = False
            for d in lift_multipliers:
                md = m * d
                hu_d = get_half_units(md)
                b2_d = all_novp_B2(md, hu_d)
                aoki_d = all_aoki_all_d(md)
                G_d = [to_signed_vec(t, md) for t in b2_d] + [to_signed_vec(t, md) for _, _, t in aoki_d]
                if md % 2 == 0:
                    G_d.append([0] * (md // 2 - 1) + [2])
                lifted = tuple(d * x for x in alpha)
                if gf2_in_span(G_d, to_signed_vec(lifted, md)):
                    print(f"  -> [ASCENT BREAKTHROUGH!] Lift x{d} -> m = {md} DISSOLVES the Z/2Z wall!")
                    # Try B2-only first for cleanest Lean emission, else full B2+Aoki
                    terms = milp_synthesize(lifted, md, b2_d, []) or milp_synthesize(lifted, md, b2_d, aoki_d)
                    print(f"     Lifted decomposition at m={md} ({len(terms)} terms):")
                    for kind, t in terms:
                        print(f"       + {kind:8s} {t}")
                    print("\n  -> Auto-emitted Lean 4 `IsAlgCert.ascent` proof:")
                    print(emit_lean_surface_cancel(f"cert_{name}_via_m{md}", m, alpha, terms, lift_d=d))
                    cracked = True
                    break
                else:
                    print(f"     Lift x{d} -> m = {md}: Z/2Z wall persists.")
            if not cracked:
                print(f"  -> Persistent obstruction across lifts {lift_multipliers} (requires new geometric cycle in phi = {phi} coset).")


if __name__ == "__main__":
    hunt(33, [
        ("m33_orb1",    (1, 4, 15, 23, 26, 30)),
        ("m33_holdout", (1, 4, 16, 22, 25, 31)),
    ], lift_multipliers=(2, 3))

    hunt(70, [
        ("m70_u1",     (1, 6, 43, 45, 57, 58)),
        ("m70_u2",     (1, 20, 24, 42, 61, 62)),
        ("m70_2xi35",  tuple(2 * x for x in (1, 2, 16, 17, 21, 22, 30, 31))),
    ], lift_multipliers=(2,))
