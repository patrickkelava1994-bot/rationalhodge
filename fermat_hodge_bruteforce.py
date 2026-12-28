#!/usr/bin/env python3
"""Independent finite audit of Fermat fourfold character coverage.

This script re-enumerates sorted length-six Shioda characters for the finite
Fermat degrees handled by FermatFourfoldHodge.lean.  It checks the Hodge
condition against *all* units modulo m, removes characters with a vanishing
pair or zero-sum triple, then checks that each remaining character lies in
exactly one Galois orbit represented in the Lean certificate tables.

It is an independent combinatorial cross-check.  It does NOT construct
algebraic cycles, a Chow group, a Betti cohomology group, or a cycle-class map.
The Lean file's checkCert_sound theorem is what validates the supplied
certificate objects as IsAlgCert proofs; this Python script does not replay
that proof calculus.

Usage:
    python3 fermat_hodge_bruteforce.py
    python3 fermat_hodge_bruteforce.py --lean-file FermatFourfoldHodge.lean
    python3 fermat_hodge_bruteforce.py --json-out fermat_hodge_bruteforce_report.json
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import re
import sys
from pathlib import Path
from typing import Iterable

DEGREES = tuple(range(3, 19)) + (20, 22)
TABLE_NAMES = {
    12: "table12",
    14: "table14",
    16: "table16",
    18: "table18Orbits",
    20: "table20Orbits",
    22: "table22Orbits",
}


def parse_lean_tables(source: str) -> dict[int, list[tuple[int, ...]]]:
    """Read only the character representatives from the Lean certificate tables."""
    tables: dict[int, list[tuple[int, ...]]] = {}
    for m, name in TABLE_NAMES.items():
        pattern = re.compile(
            rf"private\s+def\s+{re.escape(name)}\s*:\s*.*?\s*:=\s*\[(.*?)\n\]",
            re.DOTALL,
        )
        match = pattern.search(source)
        if not match:
            raise ValueError(f"Could not locate Lean table declaration {name!r}")
        body = match.group(1)
        reps = [
            tuple(int(x.strip()) for x in raw.split(",") if x.strip())
            for raw in re.findall(r"\(\[([0-9,\s]+)\],\s*\.", body)
        ]
        if any(len(rep) != 6 for rep in reps):
            raise ValueError(f"A representative in {name} is not a length-six tuple")
        tables[m] = reps
    # Degrees with no exceptional table have no indecomposable representatives.
    for m in DEGREES:
        tables.setdefault(m, [])
    return tables


def units_mod_m(m: int) -> tuple[int, ...]:
    return tuple(t for t in range(1, m) if math.gcd(t, m) == 1)


def is_hodge_character(m: int, alpha: tuple[int, ...], units: tuple[int, ...]) -> bool:
    """Shioda's type-(2,2) condition for a length-six character."""
    if len(alpha) != 6 or not all(0 < a < m for a in alpha):
        return False
    if sum(alpha) % m != 0:
        return False
    # For a length-six Fermat fourfold character, the required weight is 3*m.
    return all(sum((t * a) % m for a in alpha) == 3 * m for t in units)


def has_vanishing_pair(alpha: tuple[int, ...], m: int) -> bool:
    return any(alpha[i] + alpha[j] == m
               for i in range(len(alpha))
               for j in range(i + 1, len(alpha)))


def has_zero_sum_triple(alpha: tuple[int, ...], m: int) -> bool:
    return any(sum(triple) % m == 0 for triple in itertools.combinations(alpha, 3))


def galois_orbit(m: int, alpha: tuple[int, ...], units: tuple[int, ...]) -> set[tuple[int, ...]]:
    return {
        tuple(sorted((t * a) % m for a in alpha))
        for t in units
    }


def audit_degree(m: int, reps: list[tuple[int, ...]]) -> dict[str, object]:
    units = units_mod_m(m)
    all_hodge: list[tuple[int, ...]] = []
    indecomposable: list[tuple[int, ...]] = []

    # combinations_with_replacement enumerates each permutation class once.
    for alpha in itertools.combinations_with_replacement(range(1, m), 6):
        if sum(alpha) != 3 * m:
            continue
        if not is_hodge_character(m, alpha, units):
            continue
        all_hodge.append(alpha)
        if not has_vanishing_pair(alpha, m) and not has_zero_sum_triple(alpha, m):
            indecomposable.append(alpha)

    rep_orbits = [galois_orbit(m, rep, units) for rep in reps]
    bad_reps = [
        rep for rep in reps
        if not is_hodge_character(m, rep, units)
        or has_vanishing_pair(rep, m)
        or has_zero_sum_triple(rep, m)
    ]

    hit_counts: list[int] = []
    missing: list[tuple[int, ...]] = []
    for alpha in indecomposable:
        hits = sum(alpha in orbit for orbit in rep_orbits)
        hit_counts.append(hits)
        if hits == 0:
            missing.append(alpha)

    # Independently count the Galois orbits found in the enumerated set.
    independent_orbit_reps = {
        min(galois_orbit(m, alpha, units)) for alpha in indecomposable
    }
    table_orbit_reps = {
        min(orbit) for orbit in rep_orbits
    }
    overlaps = sum(1 for hits in hit_counts if hits > 1)

    passed = (
        not missing
        and overlaps == 0
        and not bad_reps
        and len(independent_orbit_reps) == len(reps)
        and independent_orbit_reps == table_orbit_reps
    )

    return {
        "degree_m": m,
        "sorted_hodge_multisets": len(all_hodge),
        "indecomposable_sorted_hodge_multisets": len(indecomposable),
        "independent_galois_orbit_count": len(independent_orbit_reps),
        "lean_table_representative_count": len(reps),
        "uncovered_indec_characters": len(missing),
        "overlapping_table_orbits": overlaps,
        "invalid_table_representatives": len(bad_reps),
        "coverage_check": "PASS" if passed else "FAIL",
        "missing_examples": [list(x) for x in missing[:20]],
        "bad_table_representatives": [list(x) for x in bad_reps],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean-file", type=Path,
        default=Path(__file__).with_name("FermatFourfoldHodge.lean"),
        help="Path to FermatFourfoldHodge.lean (default: next to this script)",
    )
    parser.add_argument(
        "--json-out", type=Path,
        help="Optional path to save the machine-readable report as JSON",
    )
    args = parser.parse_args()

    if not args.lean_file.is_file():
        print(f"ERROR: Lean source not found: {args.lean_file}", file=sys.stderr)
        return 2

    try:
        source = args.lean_file.read_text(encoding="utf-8")
        tables = parse_lean_tables(source)
        rows = [audit_degree(m, tables[m]) for m in DEGREES]
    except (OSError, UnicodeError, ValueError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    print("Independent finite enumeration: Fermat fourfold Hodge characters")
    print("Sorted length-six multisets; Hodge test checks every unit modulo m.")
    print("m | Hodge multisets | indecomposable | Galois orbits | Lean reps | missing | result")
    print("--|----------------|----------------|---------------|-----------|---------|-------")
    for row in rows:
        print(
            f"{row['degree_m']:>2} | {row['sorted_hodge_multisets']:>14} | "
            f"{row['indecomposable_sorted_hodge_multisets']:>14} | "
            f"{row['independent_galois_orbit_count']:>13} | "
            f"{row['lean_table_representative_count']:>9} | "
            f"{row['uncovered_indec_characters']:>7} | {row['coverage_check']}"
        )

    report = {
        "scope": "finite combinatorial audit only; not a proof of the classical Hodge conjecture",
        "source_lean_file": str(args.lean_file),
        "degrees": list(DEGREES),
        "checks": rows,
        "all_coverage_checks_pass": all(r["coverage_check"] == "PASS" for r in rows),
        "interpretation": (
            "Every enumerated indecomposable sorted Hodge-character multiset in the listed "
            "degrees belongs to exactly one orbit represented in the Lean tables. This does "
            "not establish the geometric realization of IsAlgCert as actual algebraic cycles."
        ),
    }

    if args.json_out:
        try:
            args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        except OSError as exc:
            print(f"ERROR writing JSON report: {exc}", file=sys.stderr)
            return 2
        print(f"\nJSON report written to: {args.json_out}")

    if report["all_coverage_checks_pass"]:
        print("\nPASS: no uncovered indecomposable character or Galois orbit in the audited finite degrees.")
        print("LIMIT: this does not build the Chow-to-Betti cycle-class bridge.")
        return 0

    print("\nFAIL: at least one finite orbit-coverage check failed.", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
