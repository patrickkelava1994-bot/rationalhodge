#!/usr/bin/env python3
"""Finite Shioda-character frontier scanner for Fermat fourfolds.

This is a research-side enumerator, not a proof of algebraicity. It scans
length-six characters (Fermat fourfold type (2,2)) at selected degrees and
classifies them using explicit elementary/certificate base patterns:

  * vanishing pair: some a_i + a_j = m;
  * zero-sum triple: some three entries sum to 0 modulo m;
  * Aoki d=4 or d=5 standard-element Galois orbit;
  * da Silva quasi-decomposability: adjoining one vanishing pair and
    splitting into two grade-2 Hodge quadruples;
  * residual: not covered by those explicit patterns.

For degrees 12, 14, 16, 18, 20 and 22, optionally compare the independently
computed residual Galois orbits with the representative tables in
FermatFourfoldHodge.lean. For degrees outside the repo's certified lanes, the
result is a candidate frontier census only.

No network access or third-party packages are needed.

Examples (from repository root):
  python3 hodge_frontier_aoki.py --degrees 3-22 --lean-file FermatFourfoldHodge.lean
  python3 hodge_frontier_aoki.py --degrees 23-35 --json-out frontier_23_35.json
  python3 hodge_frontier_aoki.py --degrees 33 --show-residual 20

The scan checks the Shioda weight condition against every unit modulo m.
It does NOT construct Chow groups, Betti cohomology, cycle-class maps, or
actual algebraic cycles. The Aoki and Shioda rules used for classification
are recorded as candidate reductions; the Lean source provides the formal
certificate calculus for the currently proved lanes.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import re
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Iterable

TABLE_NAMES = {
    12: "table12",
    14: "table14",
    16: "table16",
    18: "table18Orbits",
    20: "table20Orbits",
    22: "table22Orbits",
}


def parse_degrees(spec: str) -> list[int]:
    out: set[int] = set()
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        if "-" in part:
            lo_s, hi_s = part.split("-", 1)
            lo, hi = int(lo_s), int(hi_s)
            if lo > hi:
                raise ValueError(f"descending range: {part}")
            out.update(range(lo, hi + 1))
        else:
            out.add(int(part))
    if not out or any(m < 3 for m in out):
        raise ValueError("degrees must be nonempty integers >= 3")
    return sorted(out)


def units_mod_m(m: int) -> tuple[int, ...]:
    return tuple(t for t in range(1, m) if math.gcd(t, m) == 1)


def hodge_weight_ok(m: int, alpha: tuple[int, ...], units: tuple[int, ...]) -> bool:
    # The t=1 weight forces sum(alpha)=3m; caller also checks it.
    return all(sum((t * a) % m for a in alpha) == 3 * m for t in units)


def has_vanishing_pair(alpha: tuple[int, ...], m: int) -> bool:
    # alpha is sorted, but the simple six-entry loop is cheap and clear.
    return any(alpha[i] + alpha[j] == m
               for i in range(6) for j in range(i + 1, 6))


def has_zero_sum_triple(alpha: tuple[int, ...], m: int) -> bool:
    return any(sum(tri) % m == 0 for tri in itertools.combinations(alpha, 3))


def orbit_key(alpha: tuple[int, ...], m: int, units: tuple[int, ...]) -> tuple[int, ...]:
    """Canonical representative of permutation + Galois-scaling orbit."""
    return min(tuple(sorted((t * a) % m for a in alpha)) for t in units)


def aoki_standard_elements(m: int) -> set[tuple[int, ...]]:
    """Aoki d=4 even and d=5 odd standard elements, as sorted tuples."""
    found: set[tuple[int, ...]] = set()
    for d in (4, 5):
        if m % d:
            continue
        q = m // d
        for a in range(1, m):
            if (d * a) % m == 0:
                continue
            first = [((a + j * q) % m) for j in range(d)]
            tail = [m - ((d * a) % m)]
            if d == 4:
                values = first + tail + [m // 2]
            else:
                values = first + tail
            if len(values) == 6 and all(0 < x < m for x in values):
                found.add(tuple(sorted(values)))
    return found


def is_grade_hodge(m: int, alpha: tuple[int, ...], units: tuple[int, ...]) -> bool:
    """Shioda grade-g condition for an even-length character of any size."""
    if len(alpha) % 2 != 0 or not all(0 < x < m for x in alpha):
        return False
    grade = len(alpha) // 2
    return all(sum((t * a) % m for a in alpha) == grade * m for t in units)


def has_quasi_decomposition(alpha: tuple[int, ...], m: int,
                            units: tuple[int, ...]) -> tuple[int, tuple[int, ...], tuple[int, ...]] | None:
    """Find da Silva-style (4,4) splitting after adjoining one vanishing pair.

    `alpha` is a pair-free six-tuple. Repeated entries are tracked by position,
    not collapsed as a set. A return value gives k and the two sorted grade-2
    quadruples in alpha + (k, m-k).
    """
    for k in range(1, m):
        values = alpha + (k, m - k)
        for idx in itertools.combinations(range(8), 4):
            comp = tuple(j for j in range(8) if j not in idx)
            if idx > comp:  # each unordered 4+4 split exactly once
                continue
            left = tuple(sorted(values[j] for j in idx))
            right = tuple(sorted(values[j] for j in comp))
            if is_grade_hodge(m, left, units) and is_grade_hodge(m, right, units):
                return k, left, right
    return None


def audit_degree33_level_lift() -> dict[str, object]:
    """Exact arithmetic replay of the published m=33 -> 66 witness identities."""
    w = (1, 4, 16, 22, 25, 31)
    lift = tuple((2 * x) % 66 for x in w)
    delta = (1, 65, 25, 41)
    s = (2, 8, 32, 41, 50, 65)
    q = (1, 25, 44, 62)
    beta = (2, 32, 65, 33)
    gamma = (8, 41, 50, 33)
    units33, units66 = units_mod_m(33), units_mod_m(66)
    checks = {
        "w_is_grade3_hodge_at_33": is_grade_hodge(33, w, units33),
        "lift_2w_is_grade3_hodge_at_66": is_grade_hodge(66, lift, units66),
        "delta_is_grade2_hodge_at_66": is_grade_hodge(66, delta, units66),
        "S_is_grade3_hodge_at_66": is_grade_hodge(66, s, units66),
        "Q_is_grade2_hodge_at_66": is_grade_hodge(66, q, units66),
        "beta_is_grade2_hodge_at_66": is_grade_hodge(66, beta, units66),
        "gamma_is_grade2_hodge_at_66": is_grade_hodge(66, gamma, units66),
        "lift_plus_delta_equals_S_plus_Q": sorted(lift + delta) == sorted(s + q),
        "S_plus_33_pair_equals_beta_plus_gamma": sorted(s + (33, 33)) == sorted(beta + gamma),
    }
    return {
        "level_33_witness": list(w),
        "level_66_lift_2w": list(lift),
        "delta_two_vanishing_pairs": list(delta),
        "S_level_66": list(s),
        "Q_grade2_quadruple": list(q),
        "beta_grade2_quadruple": list(beta),
        "gamma_grade2_quadruple": list(gamma),
        "checks": checks,
        "all_exact_arithmetic_checks_pass": all(checks.values()),
        "interpretation": (
            "This verifies the displayed finite residue/grade/multiset identities. "
            "It does not itself construct the cycles, correspondences, or the geometric "
            "inflation/descent maps used in the paper's level-lifted argument."
        ),
    }


def enumerate_hodge_characters(m: int, max_candidates: int) -> Iterable[tuple[int, ...]]:
    """Generate sorted 6-multisets with sum 3m, pruning by remaining bounds."""
    # Recursive combinations-with-replacement. This avoids generating all
    # C(m+4,6) multisets before applying the fixed-sum condition.
    emitted = 0

    def rec(prefix: tuple[int, ...], next_value: int, remaining_slots: int, remaining_sum: int):
        nonlocal emitted
        if remaining_slots == 0:
            if remaining_sum == 0:
                emitted += 1
                if emitted > max_candidates:
                    raise RuntimeError(
                        f"candidate cap {max_candidates:,} exceeded at degree {m}; "
                        "raise --max-candidates explicitly"
                    )
                yield prefix
            return
        min_possible = remaining_slots * next_value
        max_possible = remaining_slots * (m - 1)
        if remaining_sum < min_possible or remaining_sum > max_possible:
            return
        last = min(m - 1, remaining_sum // remaining_slots)
        for x in range(next_value, last + 1):
            rest = remaining_sum - x
            slots = remaining_slots - 1
            if slots and (rest < slots * x or rest > slots * (m - 1)):
                continue
            if not slots and rest != 0:
                continue
            yield from rec(prefix + (x,), x, slots, rest)

    yield from rec((), 1, 6, 3 * m)


def parse_lean_tables(path: Path | None) -> dict[int, list[tuple[int, ...]]]:
    if path is None:
        return {}
    source = path.read_text(encoding="utf-8")
    tables: dict[int, list[tuple[int, ...]]] = {}
    for m, name in TABLE_NAMES.items():
        # Tables are list literals whose entries begin with ([a,b,...], ...).
        pattern = re.compile(
            rf"private\s+def\s+{re.escape(name)}\s*:\s*.*?\s*:=\s*\[(.*?)\n\]",
            re.DOTALL,
        )
        match = pattern.search(source)
        if not match:
            raise ValueError(f"could not locate Lean declaration {name!r} in {path}")
        reps = []
        for raw in re.findall(r"\(\[([0-9,\s]+)\],\s*\.", match.group(1)):
            rep = tuple(int(x.strip()) for x in raw.split(",") if x.strip())
            if len(rep) != 6:
                raise ValueError(f"non-length-six representative in {name}: {rep}")
            reps.append(tuple(sorted(rep)))
        tables[m] = reps
    return tables


def audit_degree(m: int, tables: dict[int, list[tuple[int, ...]]],
                 max_candidates: int, keep_residual: int) -> dict[str, object]:
    start = time.perf_counter()
    units = units_mod_m(m)
    aoki_keys = {orbit_key(a, m, units) for a in aoki_standard_elements(m)}
    counts: Counter[str] = Counter()
    residual: list[tuple[int, ...]] = []
    all_orbit_keys: set[tuple[int, ...]] = set()
    residual_orbit_keys: set[tuple[int, ...]] = set()
    residual_orbit_examples: dict[tuple[int, ...], tuple[int, ...]] = {}
    indecomposable_orbit_keys: set[tuple[int, ...]] = set()
    quasi_orbit_examples: dict[tuple[int, ...], dict[str, object]] = {}
    hodge_total = 0

    for alpha in enumerate_hodge_characters(m, max_candidates):
        if not hodge_weight_ok(m, alpha, units):
            continue
        hodge_total += 1
        key = orbit_key(alpha, m, units)
        all_orbit_keys.add(key)
        if has_vanishing_pair(alpha, m):
            counts["vanishing_pair"] += 1
        elif has_zero_sum_triple(alpha, m):
            counts["zero_sum_triple"] += 1
        else:
            indecomposable_orbit_keys.add(key)
            if key in aoki_keys:
                counts["Aoki_d4_or_d5_orbit"] += 1
                continue
            qd = has_quasi_decomposition(alpha, m, units)
            if qd is not None:
                counts["da_Silva_quasi_decomposable"] += 1
                k, left, right = qd
                quasi_orbit_examples.setdefault(key, {
                    "representative": list(key),
                    "example_character": list(alpha),
                    "adjoined_pair": [k, m - k],
                    "grade2_quadruple_left": list(left),
                    "grade2_quadruple_right": list(right),
                })
                continue
            counts["residual_after_explicit_patterns"] += 1
            residual_orbit_keys.add(key)
            residual_orbit_examples.setdefault(key, alpha)
            if len(residual) < keep_residual:
                residual.append(alpha)

    row: dict[str, object] = {
        "degree_m": m,
        "ambient_variety": f"Fermat fourfold X_{m}^4",
        "character_length": 6,
        "units_checked": len(units),
        "hodge_character_multisets": hodge_total,
        "permutation_plus_galois_orbits": len(all_orbit_keys),
        "classification_multiset_counts": dict(counts),
        "indecomposable_orbit_count_before_Aoki_quasi": len(indecomposable_orbit_keys),
        "Aoki_orbit_count": sum(1 for k in indecomposable_orbit_keys if k in aoki_keys),
        "quasi_decomposable_orbit_count": len(quasi_orbit_examples),
        "quasi_decomposition_examples": [quasi_orbit_examples[k] for k in sorted(quasi_orbit_examples)],
        "residual_orbit_count": len(residual_orbit_keys),
        "residual_orbit_representatives": [list(x) for x in sorted(residual_orbit_keys)],
        "residual_examples": [list(x) for x in residual],
        "seconds": round(time.perf_counter() - start, 4),
        "scope_warning": "finite combinatorial census; not a Chow/Betti cycle-class proof",
    }

    if m in tables:
        rep_keys = {orbit_key(rep, m, units) for rep in tables[m]}
        missing = sorted(indecomposable_orbit_keys - rep_keys)
        extra = sorted(rep_keys - indecomposable_orbit_keys)
        row["lean_table_representatives"] = len(tables[m])
        row["lean_table_comparison_basis"] = "all pair-free, non-zero-sum-triple Galois orbits (before Aoki/quasi refinements)"
        row["lean_table_comparison"] = "PASS" if not missing and not extra else "FAIL"
        row["missing_from_lean_table"] = [list(x) for x in missing[:keep_residual]]
        row["extra_in_lean_table"] = [list(x) for x in extra[:keep_residual]]
    elif m in (20, 22):
        row["lean_table_comparison"] = "TABLE_NOT_LOADED"
    else:
        row["lean_table_comparison"] = "NOT_APPLICABLE"
    return row


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--degrees", default="3-22",
                    help="Comma-separated degrees and/or inclusive ranges, e.g. 3-22,33-35")
    ap.add_argument("--lean-file", type=Path,
                    help="Optional path to FermatFourfoldHodge.lean for table cross-checks")
    ap.add_argument("--json-out", type=Path, help="Write full report to this JSON file")
    ap.add_argument("--show-residual", type=int, default=10,
                    help="Maximum residual representatives retained per degree")
    ap.add_argument("--max-candidates", type=int, default=5_000_000,
                    help="Safety cap on fixed-sum multisets examined per degree")
    args = ap.parse_args()

    try:
        degrees = parse_degrees(args.degrees)
        tables = parse_lean_tables(args.lean_file)
        rows = [audit_degree(m, tables, args.max_candidates, args.show_residual) for m in degrees]
    except (OSError, UnicodeError, ValueError, RuntimeError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    print("Fermat-fourfold Shioda Hodge-character frontier")
    print("All units modulo m checked; tuples sorted, length 6, sum 3m.")
    print("m | Hodge tuples | orbits | VP | ZST | Aoki | quasi | residual | Lean table")
    print("--|--------------|--------|----|-----|------|-------|----------|------------")
    for r in rows:
        c = r["classification_multiset_counts"]
        print(f"{r['degree_m']:>2} | {r['hodge_character_multisets']:>12} | "
              f"{r['permutation_plus_galois_orbits']:>6} | "
              f"{c.get('vanishing_pair',0):>3} | {c.get('zero_sum_triple',0):>3} | "
              f"{c.get('Aoki_d4_or_d5_orbit',0):>4} | "
              f"{c.get('da_Silva_quasi_decomposable',0):>5} | "
              f"{r['residual_orbit_count']:>8} | {r['lean_table_comparison']}")

    m33_lift = audit_degree33_level_lift() if 33 in degrees else None
    report = {
        "title": "Fermat-fourfold Shioda-character frontier scan",
        "degrees": degrees,
        "source_lean_file": str(args.lean_file) if args.lean_file else None,
        "rows": rows,
        "degree33_level_lift_arithmetic": m33_lift,
        "all_loaded_lean_table_comparisons_pass": all(
            r.get("lean_table_comparison") in ("PASS", "NOT_APPLICABLE", "TABLE_NOT_LOADED")
            for r in rows
        ),
        "interpretation": (
            "Residual means not caught by vanishing-pair, zero-sum-triple, Aoki d=4/d=5, "
            "or the one-pair 4+4 quasi-decomposition search. It is not a claim that the "
            "character is non-algebraic or that no other IsAlgCert derivation exists."
        ),
        "not_proved": [
            "geometric realization of the formal IsAlgCert calculus",
            "construction of the actual Chow-to-Betti cycle-class map",
            "universal rational Hodge conjecture for arbitrary smooth projective varieties",
        ],
    }
    if args.json_out:
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"\nWrote {args.json_out}")

    failed = [r for r in rows if r.get("lean_table_comparison") == "FAIL"]
    if failed:
        print("\nFAIL: a loaded Lean orbit table differs from the independently enumerated residual set.")
        return 1
    print("\nScan complete. Residuals are research candidates, not counterexamples.")
    print("No output here identifies an actual algebraic cycle or closes the geometric bridge.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
