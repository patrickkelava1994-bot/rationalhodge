#!/usr/bin/env python3
"""
cm_hodge_dim10_frontier_hunter.py
=================================
Pushes our exhaustive CM Hodge Subfield-Invariance Collapse Scanner from g <= 9
(where 0 / 616 non-subfield atoms exist!) straight into g = 10 (order 20:
Z/20 [Q(zeta_25)] and Z/10 x Z/2 [Q(zeta_33), Q(zeta_44)]) to test whether
ANY truly primitive non-subfield exotic Pohlmann class exists at codimension p = 2, 3!
"""
import itertools
import json
from pathlib import Path
import numpy as np


def make_group(moduli):
    elems = list(itertools.product(*(range(m) for m in moduli)))
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    add = [[idx[tuple((elems[i][k] + elems[j][k]) % moduli[k] for k in range(len(moduli)))]
            for j in range(n)] for i in range(n)]
    return elems, add


def all_subgroups(n, add):
    subs = {frozenset([0])}
    changed = True
    while changed:
        changed = False
        for H in list(subs):
            for x in range(n):
                if x not in H:
                    cl = set(H); q = [x]; cl.add(x)
                    while q:
                        cur = q.pop()
                        for y in list(cl):
                            z = add[cur][y]
                            if z not in cl:
                                cl.add(z); q.append(z)
                    fcl = frozenset(cl)
                    if fcl not in subs:
                        subs.add(fcl); changed = True
    return sorted(subs, key=len)


def scan_group(name, moduli, rho_tuple, max_p=3):
    elems, add = make_group(moduli)
    n = len(elems); g = n // 2
    rho = elems.index(rho_tuple)
    pairs, used = [], set()
    for x in range(n):
        if x not in used:
            y = add[x][rho]
            pairs.append((x, y)); used.add(x); used.add(y)

    subs = all_subgroups(n, add)
    nontriv_H = [H for H in subs if len(H) > 1 and rho not in H]

    seen, deg_orbits = set(), []
    for bits in itertools.product([0, 1], repeat=g):
        if bits[0] != 0:
            continue
        Phi = frozenset(pairs[i][bits[i]] for i in range(g))
        if any(frozenset(add[s][t] for t in Phi) == Phi for s in range(1, n)):
            continue
        orb = min(tuple(sorted(add[s][t] for t in Phi)) for s in range(n))
        if orb in seen:
            continue
        seen.add(orb)
        M = np.array([[1 if add[s][t] in Phi else 0 for t in range(n)] for s in range(n)], dtype=np.float64)
        rk = int(np.linalg.matrix_rank(M))
        if rk < g + 1:
            deg_orbits.append((Phi, rk, g + 1 - rk))

    print(f"\n[{name}] g={g} (real dim {2*g}): degenerate simple CM orbits = {len(deg_orbits)}")
    report_orbits = []
    for oid, (Phi, rk, defect) in enumerate(deg_orbits):
        all_h = {1: set(frozenset(pr) for pr in pairs)}
        orb_rec = {"orbit": oid, "Phi": sorted(Phi), "mt_rank": rk, "defect": defect, "by_p": {}}
        for p in range(2, max_p + 1):
            hp, ex, h_inv, red, atoms = set(), 0, 0, 0, []
            for comb in itertools.combinations(range(n), 2 * p):
                S = frozenset(comb)
                if all(sum(1 for t in S if add[s][t] in Phi) == p for s in range(n)):
                    hp.add(S)
                    if all(add[t][rho] in S for t in S):
                        continue
                    ex += 1
                    is_h = any(all(add[x][h] in S for x in S for h in H) for H in nontriv_H)
                    is_r = any(S1.issubset(S) and (S - S1) in all_h.get(p - q, ())
                               for q in range(1, p) for S1 in all_h.get(q, ()))
                    if is_h:
                        h_inv += 1
                    if is_r:
                        red += 1
                    if not is_h and not is_r:
                        atoms.append(sorted(S))
            all_h[p] = hp
            orb_rec["by_p"][str(p)] = {
                "exotic": ex, "H_invariant": h_inv, "reducible": red,
                "TRUE_ATOMS": len(atoms), "sample_atoms": atoms[:3],
            }
            if ex > 0:
                print(f"  Orb #{oid:2d} (MT={rk}/{g+1}, def={defect}) p={p}: "
                      f"exotic={ex:3d} | H-inv={h_inv:3d} | red={red:3d} | TRUE_ATOMS={len(atoms)} {atoms[:2]}")
        report_orbits.append(orb_rec)
    return {"group": name, "g": g, "deg_orbits": len(deg_orbits), "orbits": report_orbits}


def main():
    out = [
        scan_group("Z/20 (rho=10) [Q(zeta_25)]", (20,), (10,), max_p=3),
        scan_group("Z/10 x Z/2 (rho=(5,0)) [Q(zeta_33/44)]", (10, 2), (5, 0), max_p=3),
        scan_group("Z/10 x Z/2 (rho=(0,1)) [Q(zeta_33/44)]", (10, 2), (0, 1), max_p=3),
    ]
    Path("cm_hodge_dim10_frontier_report.json").write_text(json.dumps(out, indent=2))
    print("\n[OK] Saved cm_hodge_dim10_frontier_report.json")


if __name__ == "__main__":
    main()
