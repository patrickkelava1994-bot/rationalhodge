"""Numerical 3-Q Pythagorean probe adapted from the uploaded experiment.

All relation searches here are finite-precision heuristics, not certificates.
"""

from __future__ import annotations

from decimal import Decimal, localcontext
from fractions import Fraction
import itertools
from typing import Any, Sequence


PI_DEC = Decimal("3.1415926535897932384626433832795028841971693993751058209749445923078164")
EXP_PI_DEC = Decimal("23.140692632779269005729086367948547380266106242600211993445046409524342")
GAMMA_1_4_DEC = Decimal("3.6256099082219083119306851558676720029951676828800654674333779995729695")


def _board36_frame() -> tuple[Decimal, Decimal, Decimal]:
    u0 = Decimal(1) / (EXP_PI_DEC + GAMMA_1_4_DEC)
    t0 = Decimal(1) / (
        PI_DEC + (PI_DEC + EXP_PI_DEC) * (EXP_PI_DEC - GAMMA_1_4_DEC) / EXP_PI_DEC
    )
    v0 = Decimal(1) / (GAMMA_1_4_DEC + (PI_DEC + EXP_PI_DEC) / GAMMA_1_4_DEC)
    return u0, t0, v0


def _forward_three_q(a: Decimal, b: Decimal, c: Decimal) -> tuple[Decimal, Decimal, Decimal]:
    if a <= 0 or b <= 0 or a * a + b * b >= c * c:
        raise ValueError("Cone requirement violated: need A, B > 0 and A^2 + B^2 < C^2")
    return (c * c - b * b).sqrt() - a, (c * c - a * a).sqrt() - b, c - (a * a + b * b).sqrt()


def _inverse_three_q(
    q1: Decimal, q2: Decimal, q3: Decimal, target_c_hint: Decimal
) -> tuple[Decimal, Decimal, Decimal]:
    if q1 == 0 or q2 == 0:
        raise ValueError("inverse elimination is singular when q1 or q2 is zero")
    s1, s2 = q1 * q1 + q3 * q3, q2 * q2 + q3 * q3
    p0 = q2 * q2 * (q1 * q1 - q3 * q3) ** 2 + q1 * q1 * (q2 * q2 + q3 * q3) ** 2
    a2 = Decimal(4) * (q2 * q2 * q3 * q3 + q1 * q1 * q3 * q3 - q1 * q1 * q2 * q2)
    a1 = Decimal(4) * q3 * (Decimal(2) * q1 * q1 * q2 * q2 - q2 * q2 * s1 - q1 * q1 * s2)
    if abs(a2) < Decimal("1e-60"):
        if a1 == 0:
            raise ValueError("inverse elimination is degenerate")
        roots_c = [-p0 / a1]
    else:
        disc = a1 * a1 - Decimal(4) * a2 * p0
        if disc < 0:
            raise ValueError("inverse elimination produced a negative discriminant")
        root_disc = disc.sqrt()
        roots_c = [(-a1 + root_disc) / (Decimal(2) * a2), (-a1 - root_disc) / (Decimal(2) * a2)]
    candidates = [
        (
            (Decimal(2) * q3 * c - s1) / (Decimal(2) * q1),
            (Decimal(2) * q3 * c - s2) / (Decimal(2) * q2),
            c,
        )
        for c in roots_c
    ]
    return min(candidates, key=lambda triple: abs(triple[2] - target_c_hint))


def _lll_integer_relation(
    values: Sequence[Decimal],
    labels: Sequence[str],
    scale_exp: int = 38,
    max_coeff: int = 10**5,
) -> dict[str, Any]:
    """Finite-decimal LLL search; a small residual is only a candidate, not proof."""
    m = len(values)
    scale = Decimal(10) ** scale_exp
    basis = [
        [1 if j == i else 0 for j in range(m)] + [int((values[i] * scale).to_integral_value())]
        for i in range(m)
    ]
    ncols = m + 1

    def dot(u: Sequence[Any], v: Sequence[Any]) -> Fraction:
        return sum((Fraction(u[k]) * Fraction(v[k]) for k in range(ncols)), Fraction(0))

    def gram_schmidt():
        stars: list[list[Fraction]] = []
        mu = [[Fraction(0)] * m for _ in range(m)]
        norms: list[Fraction] = []
        for i in range(m):
            vector = [Fraction(x) for x in basis[i]]
            for j in range(i):
                mu[i][j] = dot(basis[i], stars[j]) / norms[j] if norms[j] else Fraction(0)
                for k in range(ncols):
                    vector[k] -= mu[i][j] * stars[j][k]
            stars.append(vector)
            norms.append(dot(vector, vector))
        return mu, norms

    mu, norms = gram_schmidt()
    k = 1
    while k < m:
        for j in range(k - 1, -1, -1):
            quotient = (mu[k][j].numerator * 2 + mu[k][j].denominator) // (
                2 * mu[k][j].denominator
            )
            if quotient:
                for col in range(ncols):
                    basis[k][col] -= quotient * basis[j][col]
                mu, norms = gram_schmidt()
        if norms[k] >= (Fraction(3, 4) - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            basis[k], basis[k - 1] = basis[k - 1], basis[k]
            mu, norms = gram_schmidt()
            k = max(k - 1, 1)

    row = min(basis, key=lambda candidate: sum(x * x for x in candidate))
    coefficients = row[:m]
    max_norm = max(abs(value) for value in coefficients)
    residual = abs(sum((Decimal(c) * value for c, value in zip(coefficients, values)), Decimal(0)))
    found = (
        any(coefficients)
        and max_norm <= max_coeff
        and residual < Decimal(10) ** (-(scale_exp - 10))
    )
    relation = " + ".join(
        f"({coefficient})*{label}"
        for coefficient, label in zip(coefficients, labels)
        if coefficient
    ) + " == 0"
    return {
        "relation_candidate_detected": bool(found),
        "max_coefficient": max_norm,
        "finite_decimal_residual": f"{residual:.3e}",
        "candidate_relation": relation if found else None,
        "is_proof": False,
    }


def _probe_three_variables(x1: Decimal, x2: Decimal, x3: Decimal, max_degree: int) -> dict[str, Any]:
    base = (Decimal(30), Decimal(40), Decimal(130))
    q_values = _forward_three_q(base[0] + x1, base[1] + x2, base[2] + x3)
    recovered = _inverse_three_q(*q_values, target_c_hint=base[2] + x3)
    recovered_x = tuple(recovered[i] - base[i] for i in range(3))

    monomials: list[Decimal] = []
    labels: list[str] = []
    for exponents in itertools.product(range(max_degree + 1), repeat=3):
        if sum(exponents) <= max_degree:
            monomials.append(
                recovered_x[0] ** exponents[0]
                * recovered_x[1] ** exponents[1]
                * recovered_x[2] ** exponents[2]
            )
            labels.append(
                "*".join(f"X{i + 1}^{power}" for i, power in enumerate(exponents) if power) or "1"
            )
    rational_frame = _lll_integer_relation(monomials, labels)

    u0, t0, v0 = _board36_frame()
    anchor_resonances = {
        f"X{index}": _lll_integer_relation(
            [Decimal(1), value, u0, t0, v0], ["1", f"X{index}", "U0", "T0", "V0"]
        )["candidate_relation"]
        for index, value in enumerate((x1, x2, x3), start=1)
    }
    return {
        "rational_frame_Q_values": [str(value) for value in q_values],
        "inverse_recovery_error": [str(recovered_x[i] - (x1, x2, x3)[i]) for i in range(3)],
        "bounded_relation_search_over_Q": rational_frame,
        "board36_anchor_candidate_resonances": anchor_resonances,
    }


def run_three_q_probe(x_values: Sequence[str], max_degree: int = 2) -> dict[str, Any]:
    """Run the uploaded probe on three decimal-string inputs at 75-digit precision."""
    if len(x_values) != 3:
        raise ValueError("x_values must contain exactly three decimal strings")
    if isinstance(max_degree, bool) or not isinstance(max_degree, int) or not 1 <= max_degree <= 3:
        raise ValueError("max_degree must be an integer from 1 through 3")
    try:
        parsed = [Decimal(value) for value in x_values]
    except Exception as exc:
        raise ValueError("x_values must be finite decimal strings") from exc
    if not all(value.is_finite() for value in parsed):
        raise ValueError("x_values must be finite decimal strings")

    with localcontext() as context:
        context.prec = 75
        report = _probe_three_variables(*parsed, max_degree)
        report.update(
            {
                "max_degree_searched": max_degree,
                "classification": "undetermined",
                "algebraicity_or_transcendence_certified": False,
                "algebraic_independence_certified": False,
                "hodge_consequence": (
                    "None established: no Hodge class, variety, or algebraic cycle is an input "
                    "to this arithmetic probe."
                ),
                "limitations": [
                    "Input constants and frame anchors are finite decimal approximations.",
                    "A bounded LLL relation search can suggest relations but cannot certify them.",
                    "Failure to find a relation up to the selected degree proves no independence.",
                    "The Pythagorean transform and Argon neural activations do not establish Hodge algebraicity.",
                ],
            }
        )
        return report
