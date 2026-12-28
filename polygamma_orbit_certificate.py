#!/usr/bin/env python3
"""Exact rational-interval trigamma fingerprints for Fermat Hodge residuals.

This is a diagnostic certificate, not an algebraic-cycle certificate.
It proves that the scalar trigamma profile

    P_alpha(t) = sum_{a in alpha} psi_1(((t*a) mod m) / m),  t in (Z/mZ)^x,

separates the Galois cosets of the stabilizer for the supplied finite examples.

Only Python's standard library is used. Every endpoint and gap is a Fraction.
"""
from __future__ import annotations

import argparse
import json
import math
from collections import defaultdict
from fractions import Fraction
from typing import Dict, Iterable, List, Sequence, Tuple


RESIDUALS: Dict[int, Tuple[int, ...]] = {
    32: (1, 9, 17, 20, 24, 25),
    33: (1, 4, 16, 22, 25, 31),
    50: (1, 7, 27, 30, 41, 44),
}

# Conservative rational lower bounds for the smallest gap between distinct
# profile intervals in the three checked cases.
GAP_THRESHOLDS: Dict[int, Fraction] = {
    32: Fraction(27, 1),
    33: Fraction(18, 1),
    50: Fraction(7, 50),
}


def units_mod(m: int) -> List[int]:
    if m < 2:
        raise ValueError("modulus must be at least 2")
    return [t for t in range(1, m) if math.gcd(t, m) == 1]


def denominator_layers(m: int, alpha: Sequence[int]) -> Dict[int, List[Tuple[int, int, int]]]:
    """Return q -> [(reduced residue, original residue, gcd), ...], q=m/gcd."""
    layers: Dict[int, List[Tuple[int, int, int]]] = defaultdict(list)
    for a in alpha:
        if not (0 < a < m):
            raise ValueError(f"entry {a} is not in 1..m-1")
        g = math.gcd(a, m)
        q = m // g
        layers[q].append((a // g, a, g))
    return dict(sorted(layers.items()))


def galois_stabilizer(m: int, alpha: Sequence[int]) -> List[int]:
    target = sorted(alpha)
    return [u for u in units_mod(m) if sorted((u * a) % m for a in alpha) == target]


def trigamma_rational_interval(x: Fraction, N: int) -> Tuple[Fraction, Fraction]:
    """Enclose psi_1(x)=sum_{n>=0}(n+x)^(-2) using integral tail bounds.

    For f(t)=(t+x)^(-2), positive and decreasing:
        integral_N^inf f <= sum_{n=N}^inf f(n)
                                  <= f(N) + integral_N^inf f.
    The integral equals 1/(N+x), giving a fully rational interval.
    """
    if x <= 0 or N < 1:
        raise ValueError("x must be positive and N must be >= 1")
    partial = sum((Fraction(1, 1) / (n + x) ** 2 for n in range(N)), Fraction(0, 1))
    tail_integral = Fraction(1, 1) / (N + x)
    lower = partial + tail_integral
    upper = lower + Fraction(1, 1) / (N + x) ** 2
    return lower, upper


def profile_interval(m: int, alpha: Sequence[int], t: int, N: int) -> Tuple[Fraction, Fraction]:
    """Exact interval for sum_a psi_1(((t*a) mod m)/m)."""
    lower = Fraction(0, 1)
    upper = Fraction(0, 1)
    for a in alpha:
        r = (t * a) % m
        if r == 0:
            raise AssertionError("unit scaling cannot send a nonzero residue to zero")
        lo, hi = trigamma_rational_interval(Fraction(r, m), N)
        lower += lo
        upper += hi
    return lower, upper


def frac_obj(x: Fraction) -> Dict[str, object]:
    return {"numerator": x.numerator, "denominator": x.denominator,
            "decimal": float(x)}


def certify_residual(m: int, alpha: Sequence[int], N: int = 120) -> Dict[str, object]:
    units = units_mod(m)
    stabilizer = galois_stabilizer(m, alpha)
    if not stabilizer:
        raise AssertionError("the identity must stabilize every tuple")

    # An interval is keyed by its exact rational endpoints. Stabilizer-related
    # units yield exactly the same transformed multiset and hence the same key.
    by_interval: Dict[Tuple[Fraction, Fraction], List[int]] = defaultdict(list)
    for t in units:
        by_interval[profile_interval(m, alpha, t, N)].append(t)

    groups = sorted(
        ((lo, hi, sorted(ts)) for (lo, hi), ts in by_interval.items()),
        key=lambda row: row[0],
    )

    # Check that every signature fibre is exactly a coset of the tuple stabilizer.
    expected_fibres = []
    for _, _, ts in groups:
        coset = sorted({(ts[0] * h) % m for h in stabilizer})
        if coset != ts:
            raise AssertionError(
                f"m={m}: signature fibre {ts} is not a stabilizer coset {coset}"
            )
        expected_fibres.append(coset)

    # Distinct profile intervals must be disjoint; this is the key exact check.
    gaps: List[Fraction] = []
    for left, right in zip(groups, groups[1:]):
        gap = right[0] - left[1]
        if gap <= 0:
            raise AssertionError(f"m={m}: profile intervals overlap")
        gaps.append(gap)

    orbit_size = len(units) // len(stabilizer)
    if len(groups) != orbit_size:
        raise AssertionError(
            f"m={m}: {len(groups)} signature groups but orbit size is {orbit_size}"
        )
    if any(len(ts) != len(stabilizer) for _, _, ts in groups):
        raise AssertionError("unexpected nonuniform stabilizer coset sizes")

    min_gap = min(gaps) if gaps else None
    threshold = GAP_THRESHOLDS.get(m)
    if threshold is not None and (min_gap is None or min_gap <= threshold):
        raise AssertionError(
            f"m={m}: certified minimum gap {min_gap} does not exceed {threshold}"
        )

    layers = denominator_layers(m, alpha)
    return {
        "modulus": m,
        "alpha": list(alpha),
        "trigamma_order": 1,
        "series_terms_per_entry": N,
        "phi_m": len(units),
        "stabilizer": stabilizer,
        "stabilizer_order": len(stabilizer),
        "orbit_size": orbit_size,
        "denominator_layers": {
            str(q): [
                {"reduced_residue": b, "original_residue": a, "gcd": g}
                for b, a, g in rows
            ]
            for q, rows in layers.items()
        },
        "signature_cosets": [
            {
                "units": ts,
                "lower": frac_obj(lo),
                "upper": frac_obj(hi),
                "width": frac_obj(hi - lo),
            }
            for lo, hi, ts in groups
        ],
        "minimum_inter_coset_gap": frac_obj(min_gap) if min_gap is not None else None,
        "proved_gap_threshold": frac_obj(threshold) if threshold is not None else None,
        "verified": True,
        "interpretation": (
            "The rational intervals prove that this scalar trigamma profile "
            "is constant on each exact Galois-stabilizer coset and separates "
            "different cosets for this finite residual. This is an orbit-" 
            "symmetry certificate, not an IsAlgCert or a geometric cycle."
        ),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--terms", type=int, default=120,
                    help="number of explicit trigamma-series terms per residue")
    ap.add_argument("--json", default="polygamma_orbit_certificate.json",
                    help="output JSON path")
    args = ap.parse_args()
    if args.terms < 1:
        ap.error("--terms must be >= 1")

    reports = [certify_residual(m, a, args.terms) for m, a in RESIDUALS.items()]
    result = {
        "method": "exact rational interval bounds for the trigamma series",
        "tail_bound": (
            "For x>0 and N>=1: sum_{n=N}^inf (n+x)^(-2) lies between "
            "1/(N+x) and 1/(N+x)+1/(N+x)^2."
        ),
        "degrees": reports,
        "scope_warning": (
            "This proves finite orbit-profile separation only. It does not "
            "prove that a residual is algebraically certified or instantiate "
            "the geometric Chow-to-Betti bridge."
        ),
    }
    with open(args.json, "w", encoding="utf-8") as f:
        json.dump(result, f, indent=2)
        f.write("\n")

    for row in reports:
        gap = row["minimum_inter_coset_gap"]["decimal"]
        print(
            f"m={row['modulus']}: |U_m|={row['phi_m']}, "
            f"stabilizer={row['stabilizer']} (order {row['stabilizer_order']}), "
            f"orbit-size={row['orbit_size']}, "
            f"polygamma-cosets={len(row['signature_cosets'])}, "
            f"min certified gap={gap:.12g}"
        )
    print(f"Exact certificate JSON -> {args.json}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
