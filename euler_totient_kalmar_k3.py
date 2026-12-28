#!/usr/bin/env python3
"""Exact Euler-totient-weighted Kalmár K3 surface certificate prototype.

Requires SymPy for exact resultants and polynomial gcds:
    python3 -m pip install sympy
    python3 euler_totient_kalmar_k3.py --out euler_totient_kalmar_k3_report.json

Definition:
  K_phi(1) = 1,
  K_phi(n) = sum_{d|n, d>1} phi(d) K_phi(n/d).

This is the weighted count of ordered factorizations n=a_1...a_r, a_i>1,
where each factorization has weight product_i phi(a_i).

The 5x5 table c_ij = K_phi(2^i 3^j), 0<=i,j<=4, defines a (4,4)
branch curve in P^1 x P^1. The double cover branched over a smooth (4,4)
curve is a K3 surface. Smoothness is checked exactly, chart by chart, by
resultants and a univariate Bezout identity.

This certifies the explicitly constructed K3 model. It does NOT prove that
the K3 is a geometric realization of any Fermat Hodge class or that its
periods equal an existing Taylor-graft series.
"""
from __future__ import annotations

import argparse
import json
from functools import lru_cache
from pathlib import Path
from typing import Dict, List, Tuple

import sympy as sp


def divisors(n: int) -> List[int]:
    if n < 1:
        raise ValueError("n must be positive")
    out: List[int] = []
    for d in range(1, int(n**0.5) + 1):
        if n % d == 0:
            out.append(d)
            if d * d != n:
                out.append(n // d)
    return sorted(out)


@lru_cache(maxsize=None)
def phi(n: int) -> int:
    if n < 1:
        raise ValueError("phi is defined here only for positive n")
    return sum(1 for a in range(1, n + 1) if __import__("math").gcd(a, n) == 1)


@lru_cache(maxsize=None)
def kalmar_phi(n: int) -> int:
    """Totient-weighted ordered-factorization count; K_phi(1)=1."""
    if n < 1:
        raise ValueError("n must be positive")
    if n == 1:
        return 1
    return sum(phi(d) * kalmar_phi(n // d) for d in divisors(n) if d > 1)


def poly_sparse(poly: sp.Poly) -> List[List[str]]:
    """Sparse univariate polynomial coefficients as [degree, numerator, denominator]."""
    ans = []
    for (degree,), coeff in sorted(poly.terms(), key=lambda z: z[0][0]):
        coeff = sp.Rational(coeff)
        ans.append([str(degree), str(coeff.p), str(coeff.q)])
    return ans


def build_certificate() -> Dict[str, object]:
    x, y, u, v = sp.symbols("x y u v")
    coeffs = [[kalmar_phi((2**i) * (3**j)) for j in range(5)] for i in range(5)]

    # Affine equation of the (4,4) branch curve on P^1 x P^1.
    F = sp.expand(sum(coeffs[i][j] * x**i * y**j
                      for i in range(5) for j in range(5)))

    # Four standard affine charts cover P^1 x P^1. In an inverted coordinate,
    # multiply by its fourth power to clear the denominator and retain a
    # local equation for the same divisor.
    charts: Dict[str, Tuple[sp.Expr, sp.Symbol, sp.Symbol]] = {
        "finite_finite": (F, x, y),
        "x_infinity_y_finite": (sp.expand(F.subs(x, 1/u) * u**4), u, y),
        "x_finite_y_infinity": (sp.expand(F.subs(y, 1/v) * v**4), x, v),
        "infinity_infinity": (sp.expand(F.subs({x: 1/u, y: 1/v}) * u**4 * v**4), u, v),
    }

    chart_rows = []
    for name, (G, s, t) in charts.items():
        G = sp.expand(G)
        Gs = sp.diff(G, s)
        Gt = sp.diff(G, t)
        # A singular point would satisfy G=Gs=Gt=0. It would therefore force
        # both resultants (eliminating t) to vanish at the same s-coordinate.
        R_t = sp.Poly(sp.resultant(G, Gt, t), s, domain=sp.QQ)
        R_s = sp.Poly(sp.resultant(G, Gs, t), s, domain=sp.QQ)
        if R_t.is_zero or R_s.is_zero:
            raise AssertionError(f"zero resultant in chart {name}")
        A, B, H = sp.gcdex(R_t, R_s)
        identity = sp.Poly(A.as_expr() * R_t.as_expr() + B.as_expr() * R_s.as_expr(), s, domain=sp.QQ)
        if H != sp.Poly(1, s, domain=sp.QQ) or identity != sp.Poly(1, s, domain=sp.QQ):
            raise AssertionError(f"resultant gcd is not 1 in chart {name}")
        chart_rows.append({
            "chart": name,
            "local_equation_bidegree_bound": [sp.Poly(G, s, t).degree(s), sp.Poly(G, s, t).degree(t)],
            "resultant_G_Gt_degree_in_s": R_t.degree(),
            "resultant_G_Gs_degree_in_s": R_s.degree(),
            "resultant_G_Gt_coefficients_low_to_high": [str(c) for c in reversed(R_t.all_coeffs())],
            "resultant_G_Gs_coefficients_low_to_high": [str(c) for c in reversed(R_s.all_coeffs())],
            "bezout_A_low_to_high": poly_sparse(A),
            "bezout_B_low_to_high": poly_sparse(B),
            "bezout_identity": "A(s)*Res_t(G,G_t) + B(s)*Res_t(G,G_s) = 1",
            "gcd_is_one": True,
        })

    return {
        "schema": "euler-totient-weighted-kalmar-k3/v1",
        "definition": {
            "K_phi(1)": 1,
            "recurrence": "K_phi(n)=sum_{d|n,d>1} phi(d)*K_phi(n/d)",
            "combinatorial_meaning": "sum over ordered factorizations n=a_1*...*a_r (all a_i>1) of product_i phi(a_i)",
            "dirichlet_series_for_Re_s_large": "sum_n K_phi(n)n^(-s) = 1/(2-zeta(s-1)/zeta(s)) = zeta(s)/(2*zeta(s)-zeta(s-1))",
        },
        "base": "P1 x P1 over C",
        "grid": {"primes": [2, 3], "max_exponents": [4, 4]},
        "coefficient_table_rows_i_columns_j": coeffs,
        "affine_branch_polynomial": str(F),
        "homogeneous_branch_section": "sum_{i,j=0}^4 K_phi(2^i*3^j) X1^i X0^(4-i) Y1^j Y0^(4-j), a section of O(4,4)",
        "double_cover": "S -> P1 x P1 defined by w^2 = F_h in Tot(O(2,2)); branch divisor F_h=0",
        "smoothness_certificate": {
            "method": "four affine charts; a singular point forces both elimination resultants in the first coordinate to vanish; explicit Bezout identity with gcd 1 excludes this",
            "all_four_charts_smooth": True,
            "charts": chart_rows,
        },
        "surface_conclusion": {
            "conditional_theorem": "A smooth double cover of P1 x P1 branched along a smooth (4,4) divisor is a K3 surface",
            "canonical_bundle_check": "K_(P1xP1)=O(-2,-2), L=O(2,2), K_S=pi^*(K_B tensor L)=O_S",
            "irregularity_check": "pi_*O_S=O_B plus O_B(-2,-2); h^1(O_B)=h^1(O_B(-2,-2))=0",
            "status": "The exact branch smoothness calculation is replayable in this script. The standard double-cover formula identifies the resulting smooth projective surface as K3.",
        },
        "scope_boundary": [
            "This constructs an explicit algebraic K3 from finite Euler-totient-weighted Kalmár data.",
            "It does not show that the K3 realizes a rational Hodge class on a Fermat variety.",
            "A Taylor/Hermite-Pade fit to finitely many period coefficients is only a candidate relation; an exact Picard-Fuchs or algebraic de Rham identity is still required.",
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", default="euler_totient_kalmar_k3_report.json")
    args = parser.parse_args()
    report = build_certificate()
    out = Path(args.out)
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"wrote {out}")
    print("K_phi coefficient table (i rows, j columns):")
    for row in report["coefficient_table_rows_i_columns_j"]:
        print("  ", row)
    print("smoothness checks:", len(report["smoothness_certificate"]["charts"]), "charts; all gcds = 1")
    print("branch bidegree: (4,4); double-cover candidate: K3")


if __name__ == "__main__":
    main()
