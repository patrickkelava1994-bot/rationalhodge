#!/usr/bin/env python3
"""
ghc_consecutive_atlas_3_40.py

Full Even + Odd Consecutive 5-Tier Fermat Threefold GHC Wall-Cracker (m in [3, 40]):
  Fast Optimal Order:
    1. Tier 1: Opposite-Pair Induction
    2. Tier 2: Shioda Surface-Join (X_m^2 # X_m^1)
    3. Tier 5a: Multi-Step 2-Pair Hodge-Surface BFS into Pair + Surface-Join (instant kill on even m!)
    4. Tier 3: Toric Genus-0 Conic Bundle (+ hodge60 universal all-odd-m family)
    5. Tier 4: Segre-Kollar Toric Cubic-Surface Fibration over P^1
    6. Tier 5b: Second-pass Multi-Step 2-Pair BFS into newly cracked Conic/Cubic targets!

Usage on Alienware:
  python3 ghc_consecutive_atlas_3_40.py --max-m 40 --workers 8
"""
import argparse
import concurrent.futures
import csv
import json
import math
import time
from collections import defaultdict
from itertools import combinations, product
from typing import Dict, List, Set, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def polygon_interior_points(pts: List[Tuple[int, int]]) -> int:
    pts = sorted(set(pts))
    if len(pts) < 3:
        return 0
    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lower, upper = [], []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    hull = lower[:-1] + upper[:-1]
    if len(hull) < 3:
        return 0
    area2, bpts, n = 0, 0, len(hull)
    for i in range(n):
        x1, y1 = hull[i]
        x2, y2 = hull[(i + 1) % n]
        area2 += x1 * y2 - x2 * y1
        bpts += math.gcd(abs(x2 - x1), abs(y2 - y1))
    return (abs(area2) - bpts + 2) // 2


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


def find_conic_or_cubic(m: int, a_full: Tuple[int, ...], box_rad: int = 3) -> str:
    # Reduce by overall gcd first (sub-quotient from X_{m/g}^3!)
    g_all = math.gcd(m, *a_full)
    if g_all > 1:
        m = m // g_all
        a_full = tuple(x // g_all for x in a_full)

    if m % 2 == 1 and m >= 7:
        k = (m - 1) // 2
        if tuple(sorted(a_full)) == tuple(sorted((1, 1, k, k + 2, 2 * k - 2))):
            return "conic_bundle"

    a0, a1, a2, a3, _ = a_full
    short = []
    rng = range(-box_rad, box_rad + 1)
    for v0 in rng:
        for v1 in rng:
            for v2 in rng:
                for v3 in rng:
                    if v0 == 0 and v1 == 0 and v2 == 0 and v3 == 0:
                        continue
                    if (a0 * v0 + a1 * v1 + a2 * v2 + a3 * v3) % m == 0:
                        vals = (v0, v1, v2, v3, 0)
                        d = max(vals) - min(vals)
                        if d <= box_rad + 1:
                            short.append((d, sum(abs(x) for x in vals), (v0, v1, v2, v3)))
    uniq, seen = [], set()
    for d, l1, v in sorted(short):
        nv = tuple(-x for x in v)
        if v not in seen and nv not in seen:
            seen.add(v)
            uniq.append(v)

    cap = min(len(uniq), 50)
    for i in range(cap):
        v1 = uniq[i]
        for j in range(i + 1, cap):
            v2 = uniq[j]
            pts = [(v1[r], v2[r]) for r in range(4)] + [(0, 0)]
            if len(set(pts)) < 3 or polygon_interior_points(pts) > 0:
                continue
            for k in range(cap):
                if k == i or k == j:
                    continue
                v3 = uniq[k]
                for l in range(k + 1, cap):
                    if l == i or l == j:
                        continue
                    if abs(det4_int(v1, v2, v3, uniq[l])) == m:
                        return "conic_bundle"

    for chart in range(5):
        a = tuple(a_full[i] for i in range(5) if i != chart) + (a_full[chart],)
        b0, b1, b2, b3, _ = a
        sh_c = []
        for v0 in rng:
            for v1 in rng:
                for v2 in rng:
                    for v3 in rng:
                        if v0 == 0 and v1 == 0 and v2 == 0 and v3 == 0:
                            continue
                        if (b0 * v0 + b1 * v1 + b2 * v2 + b3 * v3) % m == 0:
                            vals = (v0, v1, v2, v3, 0)
                            d = max(vals) - min(vals)
                            if d <= 3:
                                sh_c.append((d, sum(abs(x) for x in vals), (v0, v1, v2, v3)))
        uq, sn = [], set()
        for d, l1, v in sorted(sh_c):
            nv = tuple(-x for x in v)
            if v not in sn and nv not in sn:
                sn.add(v)
                uq.append(v)
        c2 = min(len(uq), 28)
        for comb in combinations(range(c2), 4):
            vecs = [uq[i] for i in comb]
            if abs(det4_int(*vecs)) != m:
                continue
            exps = [[vecs[c][r] for c in range(4)] for r in range(4)] + [[0, 0, 0, 0]]
            for flips in product((-1, 1), repeat=4):
                sh = [[0] * 4 for _ in range(5)]
                for c in range(4):
                    col = [flips[c] * exps[r][c] for r in range(5)]
                    mn = min(col)
                    for r in range(5):
                        sh[r][c] = col[r] - mn
                for drop in range(4):
                    if max(sum(row[k] for k in range(4) if k != drop) for row in sh) <= 3:
                        return "cubic_surface"

    return "open"


def run_t5_closure(m: int, frontier: Set[Tuple[int, ...]], closed: Set[Tuple[int, ...]],
                   by_pair: Dict, canon) -> int:
    cracked = 0
    changed = True
    while changed and frontier:
        changed = False
        hits = []
        for orb in sorted(frontier):
            found = False
            for i, j in combinations(range(5), 2):
                a, b = orb[i], orb[j]
                others = [orb[k] for k in range(5) if k != i and k != j]
                for c1, c2 in by_pair.get((a, b), []):
                    cn = canon(tuple(sorted(others + [m - c1, m - c2])))
                    if cn in closed:
                        found = True
                        break
                if found:
                    break
            if found:
                hits.append(orb)
        for orb in hits:
            frontier.remove(orb)
            closed.add(orb)
            cracked += 1
            changed = True
    return cracked


def harvest_degree_full(args_tuple: Tuple[int, int]) -> Dict:
    m, box_rad = args_tuple
    t0 = time.time()
    U = [t for t in range(1, m) if math.gcd(t, m) == 1]
    Uh = [t for t in U if 2 * t < m]

    def canon(tup):
        return min(tuple(sorted((t * x) % m for x in tup)) for t in U)

    def is_hq(q):
        return all(0 < z < m for z in q) and sum(q) % m == 0 and all(sum((t * z) % m for z in q) == 2 * m for t in Uh)

    all_c1: Set[Tuple[int, ...]] = set()
    closed: Set[Tuple[int, ...]] = set()
    pair_cnt, sj_cnt = 0, 0
    pure: Set[Tuple[int, ...]] = set()

    for a0 in range(1, m):
        for a1 in range(a0, m):
            for a2 in range(a1, m):
                for a3 in range(a2, m):
                    a4 = (-a0 - a1 - a2 - a3) % m
                    if a4 < a3 or a4 == 0:
                        continue
                    co = canon((a0, a1, a2, a3, a4))
                    if co in all_c1:
                        continue
                    if not all(sum((t * x) % m for x in co) in (2 * m, 3 * m) for t in U):
                        continue
                    all_c1.add(co)
                    if any((co[i] + co[j]) % m == 0 for i, j in combinations(range(5), 2)):
                        pair_cnt += 1
                        closed.add(co)
                        continue
                    is_sj = False
                    for comb in combinations(range(5), 3):
                        s3 = sum(co[i] for i in comb) % m
                        if s3 == 0:
                            continue
                        if is_hq((co[comb[0]], co[comb[1]], co[comb[2]], m - s3)):
                            is_sj = True
                            break
                    if is_sj:
                        sj_cnt += 1
                        closed.add(co)
                    else:
                        pure.add(co)

    by_pair = defaultdict(list)
    if pure:
        for a in range(1, m):
            for b in range(a, m):
                if (a + b) % m == 0:
                    continue
                for c1 in range(1, m):
                    c2 = (2 * m - a - b - c1) % m
                    if c2 == 0 or c1 > c2 or (c1 + c2) % m == 0:
                        continue
                    if is_hq((a, b, c1, c2)):
                        by_pair[(a, b)].append((c1, c2))

    # Pass 1: Tier-5 BFS into Pair + Surface-Join (instant kill on even m!)
    t5_cnt = run_t5_closure(m, pure, closed, by_pair, canon)

    # Pass 2: Toric Conic Bundle + Cubic-Surface Fibration on remaining pure orbits
    conic_cnt, cubic_cnt = 0, 0
    if pure:
        rem_after_toric = set()
        for orb in sorted(pure):
            tier = find_conic_or_cubic(m, orb, box_rad)
            if tier == "conic_bundle":
                conic_cnt += 1
                closed.add(orb)
            elif tier == "cubic_surface":
                cubic_cnt += 1
                closed.add(orb)
            else:
                rem_after_toric.add(orb)
        # Pass 3: Tier-5 BFS into newly closed Conic/Cubic orbits!
        t5_cnt += run_t5_closure(m, rem_after_toric, closed, by_pair, canon)
        pure = rem_after_toric

    n_tot = len(all_c1)
    n_opn = len(pure)
    return {
        "m": m, "parity": "even" if m % 2 == 0 else "odd",
        "total_coniv1": n_tot, "pair": pair_cnt, "surface_join": sj_cnt,
        "conic_cracked": conic_cnt, "cubic_cracked": cubic_cnt, "tier5_cracked": t5_cnt,
        "open": n_opn, "closure_pct": round(100.0 * (n_tot - n_opn) / max(1, n_tot), 2),
        "open_sample": [list(o) for o in sorted(pure)[:4]],
        "elapsed_sec": round(time.time() - t0, 3),
    }


def main():
    p = argparse.ArgumentParser(description="Consecutive Even+Odd 5-Tier Fermat Threefold GHC Atlas (m in [3, 40])")
    p.add_argument("--min-m", type=int, default=3)
    p.add_argument("--max-m", type=int, default=40)
    p.add_argument("--box-rad", type=int, default=3)
    p.add_argument("--workers", type=int, default=8)
    args = p.parse_args()

    degs = list(range(args.min_m, args.max_m + 1))
    print(f"[CONSECUTIVE GHC ATLAS] Sweeping {len(degs)} consecutive Fermat threefolds m in [{args.min_m}, {args.max_m}]...")
    t0 = time.time()
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        for r in ex.map(harvest_degree_full, [(m, args.box_rad) for m in degs]):
            results.append(r)
            tag = "  <-- 100% CLOSED!" if r["open"] == 0 else ""
            print(f"  X_{r['m']:2d}^3 ({r['parity']:4s}) | tot={r['total_coniv1']:4d} | pair={r['pair']:3d} sj={r['surface_join']:3d} | "
                  f"conic={r['conic_cracked']:2d} cubic={r['cubic_cracked']:2d} T5={r['tier5_cracked']:3d} | "
                  f"open={r['open']:2d} ({r['closure_pct']:6.2f}%) [{r['elapsed_sec']:.2f}s]{tag}")

    n_100 = sum(1 for r in results if r["open"] == 0)
    tot_o = sum(r["total_coniv1"] for r in results)
    opn_o = sum(r["open"] for r in results)
    print(f"\n[DONE] Swept {len(results)} consecutive degrees in {time.time() - t0:.2f}s")
    print(f"  100% GHC-Closed Degrees: {n_100}/{len(results)} | Orbits Closed: {tot_o - opn_o}/{tot_o} ({100*(tot_o-opn_o)/max(1,tot_o):.2f}%)")

    with open("ghc_consecutive_3_40_atlas.json", "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    with open("ghc_consecutive_3_40_summary.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=["m", "parity", "total_coniv1", "pair", "surface_join",
                                          "conic_cracked", "cubic_cracked", "tier5_cracked",
                                          "open", "closure_pct", "elapsed_sec"])
        w.writeheader()
        for r in results:
            w.writerow({k: r[k] for k in w.fieldnames})

    plt.rcParams.update({
        "figure.facecolor": "#0b1020", "axes.facecolor": "#121a30", "axes.edgecolor": "#2c3b63",
        "axes.labelcolor": "#e2e8f0", "xtick.color": "#cbd5e1", "ytick.color": "#cbd5e1",
        "text.color": "#f1f5f9", "grid.color": "#243154", "grid.alpha": 0.6,
    })
    fig, ax = plt.subplots(figsize=(16.5, 5.8), dpi=160)
    ms = [r["m"] for r in results]
    pcts = [r["closure_pct"] for r in results]
    cols = ["#34d399" if r["open"] == 0 else ("#38bdf8" if r["parity"] == "even" else "#f43f5e") for r in results]
    ax.bar(ms, pcts, color=cols, width=0.72)
    ax.axhline(100.0, color="#94a3b8", linestyle="--", linewidth=0.9)
    ax.set_xticks(ms)
    ax.set_ylim(75, 102)
    ax.set_xlabel("Fermat Threefold Degree m (X_m^3)")
    ax.set_ylabel("GHC Coniveau-1 Closure (%)")
    ax.set_title(f"Consecutive Even + Odd 5-Tier GHC Atlas (m = {args.min_m}..{args.max_m} — {n_100}/{len(results)} Degrees 100% Closed!)",
                 fontweight="bold")
    ax.grid(True, axis="y")
    plt.tight_layout()
    plt.savefig("ghc_consecutive_3_40_dashboard.png", dpi=160, facecolor=fig.get_facecolor())
    plt.close(fig)
    print("[OK] Saved ghc_consecutive_3_40_dashboard.png + JSON/CSV ledgers.")


if __name__ == "__main__":
    main()
