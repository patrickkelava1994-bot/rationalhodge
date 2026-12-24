#!/usr/bin/env python3
"""
ghc_tier5_harvester.py

5-Tier Fermat Threefold GHC Wall-Cracker (X_m^3):
  Tier 1: Opposite-Pair Induction (X_m^1 join)
  Tier 2: Shioda Surface-Join (X_m^2 # X_m^1)
  Tier 3: Toric Genus-0 Conic Bundle (+ hodge60 universal all-odd-m family (1,1,k,k+2,2k-2))
  Tier 4: Toric Cubic-Surface Fibration over P^1 (Segre-Kollar unirational)
  Tier 5: Multi-Step 2-Pair Hodge-Surface Transfer BFS (orig --Q--> target in Tiers 1-4!)

Usage on Alienware:
  python3 ghc_tier5_harvester.py --degs 11,13,15,17,19,21,23,25,27,29,31 --workers 8
"""
import argparse
import concurrent.futures
import csv
import json
import math
import time
from collections import defaultdict, deque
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
    # Instant check: hodge60 universal all-odd-m unirational family (1, 1, k, k+2, 2k-2)
    if m % 2 == 1 and m >= 7:
        k = (m - 1) // 2
        if tuple(sorted(a_full)) == tuple(sorted((1, 1, k, k + 2, 2 * k - 2))):
            return "conic_bundle"

    a0, a1, a2, a3, a4 = a_full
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

    cap = min(len(uniq), 55)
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
        c2 = min(len(uq), 32)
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


def harvest_degree_t5(args_tuple: Tuple[int, int]) -> Dict:
    m, box_rad = args_tuple
    t0 = time.time()
    U = [t for t in range(1, m) if math.gcd(t, m) == 1]
    Uh = [t for t in U if 2 * t < m]

    def canon(tup):
        return min(tuple(sorted((t * x) % m for x in tup)) for t in U)

    def is_hq(q):
        return all(0 < z < m for z in q) and sum(q) % m == 0 and all(sum((t * z) % m for z in q) == 2 * m for t in Uh)

    all_c1: Set[Tuple[int, ...]] = set()
    closed_orbits: Set[Tuple[int, ...]] = set()
    pair_cnt, sj_cnt, conic_cnt, cubic_cnt = 0, 0, 0, 0
    post_t4_open: List[Tuple[int, ...]] = []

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
                        closed_orbits.add(co)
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
                        closed_orbits.add(co)
                    else:
                        tier = find_conic_or_cubic(m, co, box_rad)
                        if tier == "conic_bundle":
                            conic_cnt += 1
                            closed_orbits.add(co)
                        elif tier == "cubic_surface":
                            cubic_cnt += 1
                            closed_orbits.add(co)
                        else:
                            post_t4_open.append(co)

    # Tier 5: Multi-step 2-pair Hodge-surface transfer BFS from post_t4_open into closed_orbits!
    t5_cnt = 0
    t5_witnesses = []
    still_open = []

    if post_t4_open:
        by_pair = defaultdict(list)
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

        # Iteratively close connected components via multi-step BFS into closed_orbits!
        frontier = set(post_t4_open)
        changed = True
        while changed and frontier:
            changed = False
            newly_closed = []
            for orb in sorted(frontier):
                hit = None
                for i, j in combinations(range(5), 2):
                    a, b = orb[i], orb[j]
                    others = [orb[k] for k in range(5) if k != i and k != j]
                    for c1, c2 in by_pair.get((a, b), []):
                        nxt = tuple(sorted(others + [m - c1, m - c2]))
                        cn = canon(nxt)
                        if cn in closed_orbits:
                            hit = {"orig": list(orb), "quad": [a, b, c1, c2], "target_raw": list(nxt), "target_canon": list(cn)}
                            break
                    if hit:
                        break
                if hit:
                    newly_closed.append((orb, hit))
            for orb, hit in newly_closed:
                frontier.remove(orb)
                closed_orbits.add(orb)
                t5_cnt += 1
                t5_witnesses.append(hit)
                changed = True
        still_open = [list(o) for o in sorted(frontier)]

    n_tot = len(all_c1)
    n_opn = len(still_open)
    return {
        "m": m, "total_coniv1": n_tot, "pair": pair_cnt, "surface_join": sj_cnt,
        "conic_cracked": conic_cnt, "cubic_cracked": cubic_cnt, "tier5_2pair_cracked": t5_cnt,
        "open": n_opn, "closure_pct": round(100.0 * (n_tot - n_opn) / max(1, n_tot), 2),
        "t5_samples": t5_witnesses[:4], "open_sample": still_open[:6],
        "elapsed_sec": round(time.time() - t0, 3),
    }


def main():
    p = argparse.ArgumentParser(description="5-Tier Fermat Threefold GHC Wall-Cracker")
    p.add_argument("--degs", type=str, default="11,13,15,17,19,21,23,25,27,29,31")
    p.add_argument("--box-rad", type=int, default=3)
    p.add_argument("--workers", type=int, default=8)
    args = p.parse_args()

    degs = [int(x) for x in args.degs.split(",") if x.strip()]
    print(f"[GHC TIER-5 HARVEST] Sweeping {len(degs)} Fermat threefolds (Pair + SJ + Conic + Cubic + Tier-5 2-Pair)...")
    t0 = time.time()
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        for r in ex.map(harvest_degree_t5, [(m, args.box_rad) for m in degs]):
            results.append(r)
            tag = "  <-- 100% GHC CLOSED!" if r["open"] == 0 else ""
            print(f"  X_{r['m']:2d}^3 | tot={r['total_coniv1']:3d} | pair={r['pair']:2d} sj={r['surface_join']:2d} | "
                  f"conic={r['conic_cracked']:2d} cubic={r['cubic_cracked']:2d} T5={r['tier5_2pair_cracked']:2d} | "
                  f"open={r['open']:2d} ({r['closure_pct']:6.2f}%) [{r['elapsed_sec']:.2f}s]{tag}")

    tot = sum(r["total_coniv1"] for r in results)
    opn = sum(r["open"] for r in results)
    t5s = sum(r["tier5_2pair_cracked"] for r in results)
    print(f"[DONE] Swept {len(results)} degrees in {time.time() - t0:.2f}s | Tier-5 cracked +{t5s} orbits | Overall: {tot - opn}/{tot} ({100*(tot-opn)/tot:.2f}%)")

    with open("ghc_tier5_atlas.json", "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    with open("ghc_tier5_summary.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=["m", "total_coniv1", "pair", "surface_join", "conic_cracked",
                                          "cubic_cracked", "tier5_2pair_cracked", "open", "closure_pct", "elapsed_sec"])
        w.writeheader()
        for r in results:
            w.writerow({k: r[k] for k in w.fieldnames})

    plt.rcParams.update({
        "figure.facecolor": "#0b1020", "axes.facecolor": "#121a30", "axes.edgecolor": "#2c3b63",
        "axes.labelcolor": "#e2e8f0", "xtick.color": "#cbd5e1", "ytick.color": "#cbd5e1",
        "text.color": "#f1f5f9", "grid.color": "#243154", "grid.alpha": 0.6,
    })
    fig, ax = plt.subplots(figsize=(14.0, 5.6), dpi=160)
    ms = [f"X_{r['m']}^3" for r in results]
    x = np.arange(len(results))
    c_con = np.array([r["conic_cracked"] for r in results])
    c_cub = np.array([r["cubic_cracked"] for r in results])
    c_t5  = np.array([r["tier5_2pair_cracked"] for r in results])
    c_opn = np.array([r["open"] for r in results])
    ax.bar(x, c_con, color="#34d399", label="Tier 3: Toric Conic Bundle + Universal All-Odd-m")
    ax.bar(x, c_cub, bottom=c_con, color="#38bdf8", label="Tier 4: Segre–Kollár Cubic-Surface Fibration")
    ax.bar(x, c_t5,  bottom=c_con + c_cub, color="#fbbf24", label="Tier 5: Multi-Step 2-Pair Hodge-Surface Transfer")
    ax.bar(x, c_opn, bottom=c_con + c_cub + c_t5, color="#f43f5e", label="Remaining Open K3-Fibration Orbits")
    ax.set_xticks(x); ax.set_xticklabels(ms)
    ax.set_ylabel("Pure Non-Inductive Coniveau-1 Galois Orbits")
    ax.set_title("5-Tier Fermat Threefold GHC Wall-Cracker (X_11^3 through X_31^3)", fontweight="bold")
    ax.grid(True, axis="y"); ax.legend(facecolor="#0f172a", edgecolor="#334155")
    plt.tight_layout()
    plt.savefig("ghc_tier5_dashboard.png", dpi=160, facecolor=fig.get_facecolor())
    plt.close(fig)
    print("[OK] Saved ghc_tier5_dashboard.png + JSON/CSV ledgers.")


if __name__ == "__main__":
    main()
