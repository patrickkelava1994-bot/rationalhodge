#!/usr/bin/env python3
"""Exact arithmetic certificate for the Euler-totient-weighted Kalmár grid.

For distinct primes p,q, define
    K_phi(1) = 1,
    K_phi(n) = sum_{d|n, d>1} phi(d) K_phi(n/d).

This script independently checks the finite coefficient grid against the
closed bivariate generating function

    C_{p,q}(X,Y)
      = (1-pX)(1-qY) /
        (2(1-pX)(1-qY) - (1-X)(1-Y)).

It uses only the Python standard library. It does NOT compute periods,
prove a Picard-Fuchs equation, or formalize the construction in Lean.
"""
from __future__ import annotations

import argparse
import json
import math
from functools import lru_cache
from pathlib import Path
from typing import Any


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    k = 3
    while k * k <= n:
        if n % k == 0:
            return False
        k += 2
    return True


@lru_cache(maxsize=None)
def phi(n: int) -> int:
    if n < 1:
        raise ValueError("phi is defined only for positive integers")
    return sum(math.gcd(a, n) == 1 for a in range(1, n + 1))


def divisors(n: int) -> list[int]:
    if n < 1:
        raise ValueError("n must be positive")
    out: set[int] = set()
    k = 1
    while k * k <= n:
        if n % k == 0:
            out.add(k)
            out.add(n // k)
        k += 1
    return sorted(out)


@lru_cache(maxsize=None)
def kalmar_phi(n: int) -> int:
    """Totient-weighted ordered-factorization count."""
    if n < 1:
        raise ValueError("n must be positive")
    if n == 1:
        return 1
    return sum(phi(d) * kalmar_phi(n // d) for d in divisors(n) if d > 1)


def kalmar_grid(p: int, q: int, imax: int, jmax: int) -> list[list[int]]:
    """Rows are i=0..imax; columns are j=0..jmax."""
    if not (is_prime(p) and is_prime(q) and p != q):
        raise ValueError("p and q must be distinct primes")
    if imax < 0 or jmax < 0:
        raise ValueError("exponent bounds must be nonnegative")
    return [
        [kalmar_phi((p ** i) * (q ** j)) for j in range(jmax + 1)]
        for i in range(imax + 1)
    ]


def numerator_coefficient(i: int, j: int, p: int, q: int) -> int:
    """Coefficient of X^i Y^j in (1-pX)(1-qY)."""
    if (i, j) == (0, 0):
        return 1
    if (i, j) == (1, 0):
        return -p
    if (i, j) == (0, 1):
        return -q
    if (i, j) == (1, 1):
        return p * q
    return 0


def rational_gf_grid(p: int, q: int, imax: int, jmax: int) -> list[list[int]]:
    """Expand the rational bivariate generating function by its exact recurrence.

    The denominator is
      1 + (1-2p)X + (1-2q)Y + (2pq-1)XY.
    """
    if not (is_prime(p) and is_prime(q) and p != q):
        raise ValueError("p and q must be distinct primes")
    if imax < 0 or jmax < 0:
        raise ValueError("exponent bounds must be nonnegative")

    c = [[0 for _ in range(jmax + 1)] for _ in range(imax + 1)]
    dx = 1 - 2 * p
    dy = 1 - 2 * q
    dxy = 2 * p * q - 1

    for i in range(imax + 1):
        for j in range(jmax + 1):
            value = numerator_coefficient(i, j, p, q)
            if i >= 1:
                value -= dx * c[i - 1][j]
            if j >= 1:
                value -= dy * c[i][j - 1]
            if i >= 1 and j >= 1:
                value -= dxy * c[i - 1][j - 1]
            c[i][j] = value
    return c


def formula_text(p: int, q: int) -> dict[str, str]:
    dx = 1 - 2 * p
    dy = 1 - 2 * q
    dxy = 2 * p * q - 1
    return {
        "numerator": f"1 - ({p})*X - ({q})*Y + ({p*q})*X*Y",
        "denominator": f"1 + ({dx})*X + ({dy})*Y + ({dxy})*X*Y",
        "generating_function":
            f"(1-{p}X)(1-{q}Y) / "
            f"(2(1-{p}X)(1-{q}Y)-(1-X)(1-Y))",
        "coefficient_recurrence":
            f"c[i,j] + ({dx})c[i-1,j] + ({dy})c[i,j-1] "
            f"+ ({dxy})c[i-1,j-1] = numerator[i,j]",
        "dirichlet_series":
            "sum_{n>=1} K_phi(n)n^(-s) = zeta(s)/(2*zeta(s)-zeta(s-1)) "
            "(for Re(s) sufficiently large that the geometric Dirichlet-series "
            "expansion converges absolutely)",
    }


def validate_report(path: Path, expected: list[list[int]]) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    report_grid = data.get("coefficient_table_rows_i_columns_j")
    if report_grid is None:
        raise ValueError(
            "report has no 'coefficient_table_rows_i_columns_j' field; "
            "use the Euler-totient K3 report, not a PF-only report"
        )
    if report_grid != expected:
        raise AssertionError("report coefficient table differs from recomputed grid")
    return {
        "path": str(path),
        "schema": data.get("schema"),
        "coefficient_table_matches": True,
        "branch_bidegree": data.get("branch_bidegree"),
    }


def build_result(p: int, q: int, imax: int, jmax: int,
                 report: Path | None = None) -> dict[str, Any]:
    direct = kalmar_grid(p, q, imax, jmax)
    via_gf = rational_gf_grid(p, q, imax, jmax)
    if direct != via_gf:
        raise AssertionError("Kalmár recurrence and rational-GF recurrence disagree")
    result: dict[str, Any] = {
        "schema": "kalmar-totient-bivariate-gf-certificate/v1",
        "parameters": {"p": p, "q": q, "imax": imax, "jmax": jmax},
        "formula": formula_text(p, q),
        "coefficient_table_rows_i_columns_j": direct,
        "checks": {
            "p_q_distinct_primes": True,
            "direct_weighted_kalmar_equals_rational_gf": True,
            "coefficient_count": (imax + 1) * (jmax + 1),
        },
        "scope": (
            "Exact finite arithmetic and coefficient recurrence only. "
            "This does not certify the K3 smoothness calculation, the "
            "Gauss-Manin connection, the Picard-Fuchs operator, or any "
            "Hodge/cycle-class correspondence."
        ),
    }
    if report is not None:
        result["upstream_report_check"] = validate_report(report, direct)
    return result


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--p", type=int, default=2)
    ap.add_argument("--q", type=int, default=3)
    ap.add_argument("--imax", type=int, default=4)
    ap.add_argument("--jmax", type=int, default=4)
    ap.add_argument("--report", type=Path,
                    help="optional Euler-totient K3 report JSON to cross-check")
    ap.add_argument("--json-out", type=Path,
                    help="optional path to write the exact certificate JSON")
    args = ap.parse_args()

    result = build_result(args.p, args.q, args.imax, args.jmax, args.report)
    print("Bivariate totient-Kalmár generating-function check: PASS")
    print("C(X,Y) =", result["formula"]["generating_function"])
    print("denominator =", result["formula"]["denominator"])
    for row in result["coefficient_table_rows_i_columns_j"]:
        print(row)
    if "upstream_report_check" in result:
        print("upstream report coefficient table: MATCH")
    if args.json_out:
        args.json_out.write_text(
            json.dumps(result, indent=2) + "\n", encoding="utf-8"
        )
        print(f"wrote {args.json_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
