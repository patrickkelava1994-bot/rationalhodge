#!/usr/bin/env python3
"""Exact parallel-track audit for prime-degree Shioda six-tuples.

Track A — centred-residue / odd-Fourier operator:
  K_p(t,a) = 2*((t*a) mod p) - p.
  For a six-tuple alpha, the prime Shioda equations are equivalent to
  sum_a multiplicity(a) K_p(t,a) = 0 for every t in F_p^*.
  Since K_p(t,p-a) = -K_p(t,a), the unknowns are the pair defects
  c_a = mult(a)-mult(p-a), 1 <= a <= (p-1)/2.
  The script checks an exact square minor (rows/columns 1..(p-1)/2)
  using fraction-free Bareiss elimination. A nonzero determinant proves
  injectivity for that particular prime. Uniform nonvanishing is the open
  theorem target; see README.md.

Track B — residual Galois-orbit map:
  When pair symmetry holds, a length-six character is a multiset of three
  projective residue labels [a]={a,-a} in F_p^*/{+/-1}. This quotient has
  h=(p-1)/2 elements, and Galois scaling acts on it by the regular cyclic
  action. We compute exact orbits and compare with Burnside's formula.

The full candidate enumeration is independent of Track A's determinant.
It checks every sorted six-multiset of nonzero residues with sum 3p and
then checks every unit t (all nonzero residues because p is prime).
Only the Python standard library is used.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
from collections import Counter
from typing import Iterable


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def primes_up_to(n: int) -> list[int]:
    return [p for p in range(3, n + 1, 2) if is_prime(p)]


def gen_six_sum(p: int) -> Iterable[tuple[int, ...]]:
    """Generate sorted 6-multisets in [1,p-1] with sum exactly 3p."""
    target = 3 * p

    def rec(prefix: tuple[int, ...], lo: int, slots: int, remaining: int):
        if slots == 0:
            if remaining == 0:
                yield prefix
            return
        hi = min(p - 1, remaining // slots)
        for x in range(lo, hi + 1):
            rest = remaining - x
            nslots = slots - 1
            if nslots == 0:
                if rest == 0:
                    yield prefix + (x,)
            elif nslots * x <= rest <= nslots * (p - 1):
                yield from rec(prefix + (x,), x, nslots, rest)

    yield from rec((), 1, 6, target)


def is_hodge_prime(p: int, alpha: tuple[int, ...]) -> bool:
    # t=1 is guaranteed by the generated total sum 3p.
    return all(sum((t * a) % p for a in alpha) == 3 * p
               for t in range(2, p))


def has_vanishing_pair(alpha: tuple[int, ...], p: int) -> bool:
    counts = Counter(alpha)
    return any(counts[a] and counts[p - a] for a in range(1, p))


def has_zero_sum_triple(alpha: tuple[int, ...], p: int) -> bool:
    return any(sum(tri) % p == 0 for tri in itertools.combinations(alpha, 3))


def pair_defects_vanish(alpha: tuple[int, ...], p: int) -> bool:
    counts = Counter(alpha)
    h = (p - 1) // 2
    return all(counts[a] == counts[p - a] for a in range(1, h + 1))


def projective_pair_multiset(alpha: tuple[int, ...], p: int) -> tuple[int, ...]:
    """Encode a pair-symmetric six-tuple by its three labels in F_p^*/±1."""
    if not pair_defects_vanish(alpha, p):
        raise ValueError("tuple is not symmetric under a -> p-a")
    counts = Counter(alpha)
    labels: list[int] = []
    for a in range(1, (p - 1) // 2 + 1):
        labels.extend([a] * counts[a])
    if len(labels) != 3:
        raise ValueError(f"expected 3 pair labels, found {len(labels)}")
    return tuple(sorted(labels))


def scale_pair_label(a: int, t: int, p: int) -> int:
    r = (t * a) % p
    return min(r, p - r)


def orbit_key(labels: tuple[int, ...], p: int) -> tuple[int, ...]:
    """Canonical Galois orbit representative of an unordered triple of pair labels."""
    return min(
        tuple(sorted(scale_pair_label(a, t, p) for a in labels))
        for t in range(1, p)
    )


def binom3(h: int) -> int:
    """Number of multisets of cardinality 3 drawn from h labels."""
    return h * (h + 1) * (h + 2) // 6


def burnside_orbit_count(h: int) -> int:
    """Orbits of 3-multisets on cyclic group C_h under translation."""
    fixed_nonidentity = 2 * (h // 3) if h % 3 == 0 else 0
    numerator = binom3(h) + fixed_nonidentity
    if numerator % h:
        raise ArithmeticError("Burnside numerator unexpectedly not divisible by h")
    return numerator // h


def bareiss_det(matrix: list[list[int]]) -> int:
    """Exact determinant by fraction-free Bareiss elimination."""
    a = [list(map(int, row)) for row in matrix]
    n = len(a)
    if n == 0:
        return 1
    if any(len(row) != n for row in a):
        raise ValueError("matrix must be square")
    sign = 1
    previous_pivot = 1
    for k in range(n - 1):
        pivot = a[k][k]
        if pivot == 0:
            swap = next((i for i in range(k + 1, n) if a[i][k] != 0), None)
            if swap is None:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
            pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = a[i][j] * pivot - a[i][k] * a[k][j]
                quotient, remainder = divmod(numerator, previous_pivot)
                if remainder:
                    raise ArithmeticError("Bareiss division was not exact")
                a[i][j] = quotient
        for i in range(k + 1, n):
            a[i][k] = 0
        previous_pivot = pivot
    return sign * a[n - 1][n - 1]


def centered_minor(p: int) -> list[list[int]]:
    h = (p - 1) // 2
    return [[2 * ((t * a) % p) - p for a in range(1, h + 1)]
            for t in range(1, h + 1)]


def run_prime(p: int, show_orbits: int = 0) -> dict[str, object]:
    if not is_prime(p) or p == 2:
        raise ValueError(f"{p} is not an odd prime")
    h = (p - 1) // 2
    det = bareiss_det(centered_minor(p))

    total_sum_tuples = 0
    hodge_count = 0
    pair_symmetric_count = 0
    pair_free_count = 0
    pair_free_and_no_zst_count = 0
    orbit_keys: set[tuple[int, ...]] = set()
    orbit_examples: dict[tuple[int, ...], tuple[int, ...]] = {}

    for alpha in gen_six_sum(p):
        total_sum_tuples += 1
        if not is_hodge_prime(p, alpha):
            continue
        hodge_count += 1
        if pair_defects_vanish(alpha, p):
            pair_symmetric_count += 1
            labels = projective_pair_multiset(alpha, p)
            key = orbit_key(labels, p)
            orbit_keys.add(key)
            orbit_examples.setdefault(key, labels)
        else:
            pair_free_count += 1
            if not has_zero_sum_triple(alpha, p):
                pair_free_and_no_zst_count += 1

    expected_hodge = binom3(h)
    expected_orbits = burnside_orbit_count(h)
    result: dict[str, object] = {
        "p": p,
        "h=(p-1)/2": h,
        "sum_3p_six_multisets_scanned": total_sum_tuples,
        "hodge_six_multisets": hodge_count,
        "pair_symmetric_hodge_multisets": pair_symmetric_count,
        "pair_free_hodge_multisets": pair_free_count,
        "pair_free_hodge_without_zero_sum_triple": pair_free_and_no_zst_count,
        "expected_pair_multisets_binomial": expected_hodge,
        "actual_pair_orbits_under_galois_scaling": len(orbit_keys),
        "burnside_orbit_count": expected_orbits,
        "centered_minor_determinant": str(det),
        "centered_minor_full_rank": det != 0,
        "checks": {
            "all_hodge_multisets_pair_symmetric": pair_free_count == 0,
            "hodge_count_matches_pair_multisets": hodge_count == expected_hodge,
            "pair_classification_exhaustive": pair_symmetric_count == hodge_count,
            "orbit_count_matches_burnside": len(orbit_keys) == expected_orbits,
            "centered_minor_invertible": det != 0,
        },
    }
    if show_orbits > 0:
        result["sample_orbit_keys"] = [list(x) for x in sorted(orbit_keys)[:show_orbits]]
        result["sample_input_label_triples"] = [
            list(orbit_examples[x]) for x in sorted(orbit_keys)[:show_orbits]
        ]
    result["all_checks_pass"] = all(result["checks"].values())  # type: ignore[union-attr]
    return result


def parse_primes(spec: str | None, max_prime: int | None) -> list[int]:
    if spec:
        values = sorted({int(x.strip()) for x in spec.split(",") if x.strip()})
    elif max_prime:
        values = primes_up_to(max_prime)
    else:
        values = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
    if not values:
        raise ValueError("no primes requested")
    for p in values:
        if not is_prime(p) or p == 2:
            raise ValueError(f"{p} is not an odd prime")
    return values


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primes", help="comma-separated odd primes, e.g. 3,5,7,11")
    parser.add_argument("--max-prime", type=int, help="test every odd prime up to this bound")
    parser.add_argument("--show-orbits", type=int, default=0,
                        help="include this many sample pair-orbit representatives per prime")
    parser.add_argument("--json-out", help="write full machine-readable report to this path")
    args = parser.parse_args()

    report = {
        "scope": "finite exact audit; not a proof of uniform prime nonvanishing",
        "tracks": {
            "A": "centred-residue odd operator; exact determinant of a prime-specific minor",
            "B": "projective pair-label multiset orbits under Galois scaling",
        },
        "results": [run_prime(p, args.show_orbits) for p in parse_primes(args.primes, args.max_prime)],
    }
    report["all_checks_pass"] = all(x["all_checks_pass"] for x in report["results"])
    rendered = json.dumps(report, indent=2)
    print(rendered)
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            f.write(rendered + "\n")


if __name__ == "__main__":
    main()
