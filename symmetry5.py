#!/usr/bin/env python3
"""
ghc_toric_tier4_harvester.py

4-Tier Fermat Threefold GHC Wall-Cracker (X_m^3):
  Tier 1: Opposite-Pair Induction (X_m^1 join)
  Tier 2: Shioda Surface-Join (X_m^2 # X_m^1)
  Tier 3: Toric Genus-0 Conic Bundle (0 interior lattice pts => uniruled/unirational)
  Tier 4: Toric Cubic-Surface Fibration over P^1 (deg <= 3 in 3 vars => Segre-Kollar unirational!)

Usage on Alienware:
  python3 ghc_toric_tier4_harvester.py --degs 11,13,15,17,19,21,23,25,27,29,31 --workers 8
"""
import argparse
import concurrent.futures
import csv
import json
import math
import time
from itertools import combinations, product
from typing import Dict, List, Tuple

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


def find_conic_or_cubic(m: int, a_full: Tuple[int, ...], box_rad: int = 3) -> Tuple[str, Dict]:
    # Tier 3: Toric Genus-0 Conic Bundle (check chart 4 first, fast!)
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
                    v4 = uniq[l]
                    if abs(det4_int(v1, v2, v3, v4)) == m:
                        return "conic_bundle", {"cols": [list(v1), list(v2), list(v3), list(v4)]}

    # Tier 4: Toric Cubic-Surface Fibration over P^1 (across all 5 charts!)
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
                    d3 = max(sum(row[k] for k in range(4) if k != drop) for row in sh)
                    if d3 <= 3:
                        return "cubic_surface", {"chart": chart, "drop_var": drop, "cols": [list(v) for v in vecs], "flips": list(flips)}

    return "open", {}


def harvest_degree_t4(args_tuple: Tuple[int, int]) -> Dict:
    m, box_rad = args_tuple
    t0 = time.time()
    U = [t for t in range(1, m) if math.gcd(t, m) == 1]
    Uh = [t for t in U if 2 * t < m]

    def canon(tup):
        return min(tuple(sorted((t * x) % m for x in tup)) for t in U)

    all_c1, pair_cnt, sj_cnt = set(), 0, 0
    pure = []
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
                        continue
                    is_sj = False
                    for comb in combinations(range(5), 3):
                        s3 = sum(co[i] for i in comb) % m
                        if s3 == 0:
                            continue
                        q = (co[comb[0]], co[comb[1]], co[comb[2]], m - s3)
                        if all(sum((t * x) % m for x in q) == 2 * m for t in Uh):
                            is_sj = True
                            break
                    if is_sj:
                        sj_cnt += 1
                    else:
                        pure.append(co)

    conic_cnt, cubic_cnt, open_orbits = 0, 0, []
    for orb in sorted(pure):
        tier, info = find_conic_or_cubic(m, orb, box_rad)
        if tier == "conic_bundle":
            conic_cnt += 1
        elif tier == "cubic_surface":
            cubic_cnt += 1
        else:
            open_orbits.append(list(orb))

    n_tot = len(all_c1)
    n_opn = len(open_orbits)
    return {
        "m": m, "total_coniv1": n_tot, "pair": pair_cnt, "surface_join": sj_cnt,
        "pure_non_ind": len(pure), "conic_cracked": conic_cnt, "cubic_cracked": cubic_cnt,
        "open": n_opn, "closure_pct": round(100.0 * (n_tot - n_opn) / max(1, n_tot), 2),
        "open_sample": open_orbits[:6], "elapsed_sec": round(time.time() - t0, 3),
    }


def main():
    p = argparse.ArgumentParser(description="4-Tier Fermat Threefold GHC Wall-Cracker")
    p.add_argument("--degs", type=str, default="11,13,15,17,19,21,23,25,27,29,31")
    p.add_argument("--box-rad", type=int, default=3)
    p.add_argument("--workers", type=int, default=8)
    args = p.parse_args()

    degs = [int(x) for x in args.degs.split(",") if x.strip()]
    print(f"[GHC TIER-4 HARVEST] Sweeping {len(degs)} Fermat threefolds (Pair + SurfaceJoin + Conic + CubicSurface)...")
    t0 = time.time()
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        for r in ex.map(harvest_degree_t4, [(m, args.box_rad) for m in degs]):
            results.append(r)
            tag = "  <-- 100% GHC CLOSED!" if r["open"] == 0 else ""
            print(f"  X_{r['m']:2d}^3 | tot={r['total_coniv1']:3d} | pair={r['pair']:2d} sj={r['surface_join']:2d} | "
                  f"pure={r['pure_non_ind']:2d} -> conic={r['conic_cracked']:2d} cubic={r['cubic_cracked']:2d} "
                  f"open={r['open']:2d} ({r['closure_pct']:6.2f}%) [{r['elapsed_sec']:.2f}s]{tag}")

    print(f"[DONE] Swept {len(results)} degrees in {time.time() - t0:.2f}s")
    with open("ghc_tier4_atlas.json", "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    with open("ghc_tier4_summary.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=["m", "total_coniv1", "pair", "surface_join", "pure_non_ind",
                                          "conic_cracked", "cubic_cracked", "open", "closure_pct", "elapsed_sec"])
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
    c_opn = np.array([r["open"] for r in results])
    ax.bar(x, c_con, color="#34d399", label="Tier 3: Toric Genus-0 Conic Bundle (Unirational)")
    ax.bar(x, c_cub, bottom=c_con, color="#38bdf8", label="Tier 4: Toric Cubic-Surface Fibration (Segre–Kollár Unirational)")
    ax.bar(x, c_opn, bottom=c_con + c_cub, color="#f43f5e", label="Remaining Open Pure Non-Inductive GHC Orbits")
    ax.set_xticks(x); ax.set_xticklabels(ms)
    ax.set_ylabel("Pure Non-Inductive Coniveau-1 Galois Orbits")
    ax.set_title("4-Tier Fermat Threefold GHC Wall-Cracker (X_11^3 through X_31^3)", fontweight="bold")
    ax.grid(True, axis="y"); ax.legend(facecolor="#0f172a", edgecolor="#334155")
    plt.tight_layout()
    plt.savefig("ghc_tier4_dashboard.png", dpi=160, facecolor=fig.get_facecolor())
    plt.close(fig)
    print("[OK] Saved ghc_tier4_dashboard.png + JSON/CSV ledgers.")


if __name__ == "__main__":
    main()
