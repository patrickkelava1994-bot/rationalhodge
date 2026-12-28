#!/usr/bin/env python3
"""Composite-modulus extension: centred operator ranks and GCD-shell residuals.

This companion investigates why the prime argument does not simply extend to
composite degrees.  Residue classes are split by n = m/gcd(a,m); a=d*u with
u a unit modulo n.  Such a residue contributes a copy of the centred kernel
modulo n, inflated along U_m -> U_n.

For each m, the full operator has rows indexed by U_m and columns indexed by
nonzero residue classes {a,-a}; the self-opposite class m/2 is omitted when m
is even because its centred residue is identically zero.  Its rows are odd
under t -> -t, so rank <= phi(m)/2.  If a modular rank computation reaches
that upper bound, it proves the same rank over Q for that concrete m (a
maximal minor is nonzero modulo the auxiliary prime).

The finite Hodge scan is exact, with all units t checked. It is intended as a
frontier diagnostic, not a proof for all moduli.
"""
from __future__ import annotations

import argparse
import collections
import itertools
import json
import math
from typing import Iterable

AUX_PRIMES = (1_000_003, 1_000_033)


def phi(n: int) -> int:
    r, x, d = n, n, 2
    while d * d <= x:
        if x % d == 0:
            while x % d == 0:
                x //= d
            r -= r // d
        d += 1
    if x > 1:
        r -= r // x
    return r


def units(m: int) -> list[int]:
    return [t for t in range(1, m) if math.gcd(t, m) == 1]


def rank_mod(matrix: list[list[int]], q: int) -> int:
    if not matrix:
        return 0
    a = [[x % q for x in row] for row in matrix]
    nr, nc = len(a), len(a[0])
    rank = 0
    for col in range(nc):
        pivot = next((i for i in range(rank, nr) if a[i][col]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        inv = pow(a[rank][col], q - 2, q)
        a[rank] = [(x * inv) % q for x in a[rank]]
        for i in range(nr):
            if i != rank and a[i][col]:
                k = a[i][col]
                a[i] = [(x - k * y) % q for x, y in zip(a[i], a[rank])]
        rank += 1
        if rank == nr:
            break
    return rank


def layer_columns(m: int) -> dict[int, list[int]]:
    """Columns represented by positive a<m/2, grouped by n=m/gcd(a,m)."""
    out: dict[int, list[int]] = {}
    for a in range(1, (m + 1) // 2):
        n = m // math.gcd(a, m)
        out.setdefault(n, []).append(a)
    return out


def centered_matrix(m: int, columns: list[int] | None = None) -> list[list[int]]:
    if columns is None:
        columns = list(range(1, (m + 1) // 2))
    return [[2 * ((t * a) % m) - m for a in columns] for t in units(m)]


def certified_rank(m: int, matrix: list[list[int]]) -> tuple[int, int]:
    """Find a modular rank; reaching phi(m)/2 certifies rational full row-odd rank."""
    ranks = [rank_mod(matrix, q) for q in AUX_PRIMES]
    return max(ranks), max(ranks)


def operator_report(m: int) -> dict[str, object]:
    cols = list(range(1, (m + 1) // 2))
    full = centered_matrix(m, cols)
    target = phi(m) // 2
    total_rank, _ = certified_rank(m, full)
    layers = []
    for n, xs in sorted(layer_columns(m).items()):
        mat = centered_matrix(m, xs)
        r, _ = certified_rank(m, mat)
        layers.append({
            "reduced_modulus_n": n,
            "gcd_layer_d": m // n,
            "column_count": len(xs),
            "rank_mod_auxiliary_primes": r,
            "odd_output_dimension_phi_n_over_2": phi(n) // 2,
            "columns": xs,
        })
    return {
        "m": m,
        "unit_count_phi_m": phi(m),
        "domain_signed_residue_pairs": len(cols),
        "odd_output_upper_bound_phi_m_over_2": target,
        "observed_full_operator_rank_mod_auxiliary_primes": total_rank,
        "rational_rank_certified_at_maximum": total_rank == target,
        "kernel_dimension_if_maximal": len(cols) - target,
        "nonunit_signed_residue_pair_count": len(cols) - target,
        "gcd_layers": layers,
    }


def gen_six_sum(m: int) -> Iterable[tuple[int, ...]]:
    target = 3 * m
    def rec(prefix: tuple[int, ...], lo: int, slots: int, rem: int):
        if slots == 0:
            if rem == 0:
                yield prefix
            return
        hi = min(m - 1, rem // slots)
        for x in range(lo, hi + 1):
            rest, ns = rem - x, slots - 1
            if ns == 0:
                if rest == 0:
                    yield prefix + (x,)
            elif ns * x <= rest <= ns * (m - 1):
                yield from rec(prefix + (x,), x, ns, rest)
    yield from rec((), 1, 6, target)


def is_hodge(m: int, alpha: tuple[int, ...], us: list[int]) -> bool:
    return all(sum((t * a) % m for a in alpha) == 3 * m for t in us)


def has_pair(alpha: tuple[int, ...], m: int) -> bool:
    c = collections.Counter(alpha)
    return any(c[a] and c[m - a] for a in range(1, m))


def has_zero_sum_triple(alpha: tuple[int, ...], m: int) -> bool:
    return any(sum(tri) % m == 0 for tri in itertools.combinations(alpha, 3))


def signed_shell_tokens(alpha: tuple[int, ...], m: int) -> tuple[tuple[int, int, int], ...]:
    """(reduced modulus n, projective unit label u, orientation +/-1; 0=self)."""
    tokens = []
    for x in alpha:
        r = min(x, m - x)
        if 2 * r == m:
            tokens.append((2, 1, 0))
            continue
        d = math.gcd(r, m)
        n = m // d
        u = r // d
        sign = 1 if x == r else -1
        tokens.append((n, u, sign))
    return tuple(sorted(tokens))


def transform_token(token: tuple[int, int, int], t: int, m: int) -> tuple[int, int, int]:
    n, u, sign = token
    if sign == 0:
        return token
    r = (t * u) % n
    v = min(r, n - r)
    new_sign = sign if r == v else -sign
    return (n, v, new_sign)


def shell_orbit_key(alpha: tuple[int, ...], m: int, us: list[int]) -> tuple[tuple[int, int, int], ...]:
    base = signed_shell_tokens(alpha, m)
    return min(tuple(sorted(transform_token(tok, t, m) for tok in base)) for t in us)


def hodge_residual_report(m: int, max_samples: int = 5) -> dict[str, object]:
    us = units(m)
    scanned = hodge_count = pairfree = residual = 0
    residual_orbits: dict[tuple[tuple[int, int, int], ...], tuple[int, ...]] = {}
    residual_examples: list[dict[str, object]] = []
    for alpha in gen_six_sum(m):
        scanned += 1
        if not is_hodge(m, alpha, us):
            continue
        hodge_count += 1
        if has_pair(alpha, m):
            continue
        pairfree += 1
        if has_zero_sum_triple(alpha, m):
            continue
        residual += 1
        key = shell_orbit_key(alpha, m, us)
        residual_orbits.setdefault(key, alpha)
        if len(residual_examples) < max_samples:
            residual_examples.append({
                "alpha": list(alpha),
                "signed_gcd_shell_tokens": [list(x) for x in signed_shell_tokens(alpha, m)],
                "gcd_profile": dict(collections.Counter(
                    str(n) for n, _, _ in signed_shell_tokens(alpha, m))),
                "galois_orbit_key": [list(x) for x in key],
            })
    return {
        "m": m,
        "six_multisets_sum_3m_scanned": scanned,
        "hodge_six_multisets": hodge_count,
        "pair_free_hodge_six_multisets": pairfree,
        "pair_free_and_no_zero_sum_triple": residual,
        "residual_galois_orbit_count": len(residual_orbits),
        "sample_residuals": residual_examples,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-modulus", type=int, default=60)
    parser.add_argument("--scan-degrees", default="12,16,18,20,21,24,25,27,30,32,33,35,36,39,40")
    parser.add_argument("--json-out", default="composite_gcd_shell_report.json")
    args = parser.parse_args()
    op = [operator_report(m) for m in range(3, args.max_modulus + 1)]
    degrees = sorted({int(x.strip()) for x in args.scan_degrees.split(",") if x.strip()})
    hodge = [hodge_residual_report(m) for m in degrees]
    report = {
        "scope": "finite exact/modular-rank audit; no uniform theorem inferred from the scan",
        "rank_claim_checked": "rank(T_m)=phi(m)/2 for each tested m; row anti-symmetry gives the upper bound",
        "auxiliary_primes_for_rank_certificates": list(AUX_PRIMES),
        "operator_rank_results": op,
        "residual_character_scans": hodge,
        "all_operator_ranks_reached_odd_upper_bound": all(x["rational_rank_certified_at_maximum"] for x in op),
    }
    rendered = json.dumps(report, indent=2)
    print(rendered)
    with open(args.json_out, "w", encoding="utf-8") as f:
        f.write(rendered + "\n")


if __name__ == "__main__":
    main()
