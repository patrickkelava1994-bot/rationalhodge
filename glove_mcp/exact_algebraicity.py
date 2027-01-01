"""Exact finite-degree polynomial-relation certificates over rational data."""

from __future__ import annotations

import re
from fractions import Fraction
from math import comb
from typing import Any, Sequence


def _fraction(value: Any) -> Fraction:
    if isinstance(value, bool):
        raise ValueError("boolean coordinates are not rational inputs")
    try:
        return Fraction(str(value))
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"invalid rational coordinate {value!r}") from exc


def _compositions(total: int, n_vars: int):
    if n_vars == 1:
        yield (total,)
        return
    for first in range(total, -1, -1):
        for rest in _compositions(total - first, n_vars - 1):
            yield (first, *rest)


def _monomial_exponents(n_vars: int, degree: int, homogeneous: bool) -> list[tuple[int, ...]]:
    degrees = (degree,) if homogeneous else range(degree + 1)
    return [
        exponent
        for total in degrees
        for exponent in _compositions(total, n_vars)
    ]


def _fraction_text(value: Fraction) -> str:
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator}/{value.denominator}"


def _polynomial_text(coefficients: Sequence[Fraction], exponents: Sequence[tuple[int, ...]], names: Sequence[str]) -> str:
    terms: list[str] = []
    for coefficient, powers in zip(coefficients, exponents):
        if not coefficient:
            continue
        factors = [
            name if power == 1 else f"{name}^{power}"
            for name, power in zip(names, powers)
            if power
        ]
        magnitude = abs(coefficient)
        if factors:
            coeff_text = "" if magnitude == 1 else f"{_fraction_text(magnitude)}*"
            term = coeff_text + "*".join(factors)
        else:
            term = _fraction_text(magnitude)
        if not terms:
            terms.append(("-" if coefficient < 0 else "") + term)
        else:
            terms.append((" - " if coefficient < 0 else " + ") + term)
    return "".join(terms) or "0"


def _rref_and_kernel(matrix: list[list[Fraction]], n_cols: int) -> tuple[list[list[Fraction]], list[int], list[list[Fraction]]]:
    reduced = [row[:] for row in matrix]
    pivot_cols: list[int] = []
    pivot_row = 0
    for col in range(n_cols):
        found = next((r for r in range(pivot_row, len(reduced)) if reduced[r][col]), None)
        if found is None:
            continue
        reduced[pivot_row], reduced[found] = reduced[found], reduced[pivot_row]
        pivot = reduced[pivot_row][col]
        reduced[pivot_row] = [value / pivot for value in reduced[pivot_row]]
        for r in range(len(reduced)):
            if r != pivot_row and reduced[r][col]:
                factor = reduced[r][col]
                reduced[r] = [
                    value - factor * pivot_value
                    for value, pivot_value in zip(reduced[r], reduced[pivot_row])
                ]
        pivot_cols.append(col)
        pivot_row += 1
        if pivot_row == len(reduced):
            break

    free_cols = [col for col in range(n_cols) if col not in pivot_cols]
    kernel: list[list[Fraction]] = []
    for free_col in free_cols:
        vector = [Fraction(0) for _ in range(n_cols)]
        vector[free_col] = Fraction(1)
        for r, pivot_col in enumerate(pivot_cols):
            vector[pivot_col] = -reduced[r][free_col]
        kernel.append(vector)
    return reduced, pivot_cols, kernel


def _determinant(matrix: list[list[Fraction]]) -> Fraction:
    n = len(matrix)
    work = [row[:] for row in matrix]
    det = Fraction(1)
    for col in range(n):
        pivot_row = next((r for r in range(col, n) if work[r][col]), None)
        if pivot_row is None:
            return Fraction(0)
        if pivot_row != col:
            work[col], work[pivot_row] = work[pivot_row], work[col]
            det = -det
        pivot = work[col][col]
        det *= pivot
        for r in range(col + 1, n):
            factor = work[r][col] / pivot
            for c in range(col + 1, n):
                work[r][c] -= factor * work[col][c]
            work[r][col] = Fraction(0)
    return det


def exact_polynomial_matrix(
    points: Sequence[Sequence[Any]],
    degree: int,
    homogeneous: bool = True,
    variable_names: Sequence[str] | None = None,
    include_matrix: bool = True,
) -> dict[str, Any]:
    """Compute an exact evaluation matrix and its polynomial-relation kernel."""
    if isinstance(degree, bool) or not isinstance(degree, int) or not 0 <= degree <= 12:
        raise ValueError("degree must be an integer from 0 through 12")
    if not isinstance(homogeneous, bool):
        raise ValueError("homogeneous must be a boolean")
    if not points or len(points) > 256:
        raise ValueError("provide between 1 and 256 exact rational points")
    n_vars = len(points[0])
    if not 1 <= n_vars <= 8 or any(len(point) != n_vars for point in points):
        raise ValueError("points must have a consistent coordinate count from 1 through 8")
    names = list(variable_names if variable_names is not None else [f"x{i}" for i in range(n_vars)])
    if len(names) != n_vars or any(not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) for name in names):
        raise ValueError("variable_names must contain one simple identifier per coordinate")

    exponents = _monomial_exponents(n_vars, degree, homogeneous)
    if len(exponents) > 512:
        raise ValueError("polynomial basis exceeds the 512-monomial safety limit")
    if len(points) * len(exponents) > 100_000:
        raise ValueError("evaluation matrix exceeds the 100,000-entry safety limit")
    rational_points = [[_fraction(value) for value in point] for point in points]
    matrix = [
        [
            _product(value**power for value, power in zip(point, exponent))
            for exponent in exponents
        ]
        for point in rational_points
    ]
    _reduced, pivots, kernel = _rref_and_kernel(matrix, len(exponents))
    det = _determinant(matrix) if len(matrix) == len(exponents) else None
    relations = [
        {
            "polynomial": _polynomial_text(vector, exponents, names) + " = 0",
            "coefficients": [_fraction_text(value) for value in vector],
        }
        for vector in kernel
    ]
    result: dict[str, Any] = {
        "n_points": len(points),
        "n_variables": n_vars,
        "degree": degree,
        "homogeneous": homogeneous,
        "basis_exponents": [list(exponent) for exponent in exponents],
        "rank_over_Q": len(pivots),
        "kernel_dimension_over_Q": len(kernel),
        "full_column_rank": len(pivots) == len(exponents),
        "determinant": _fraction_text(det) if det is not None else None,
        "relations": relations,
        "interpretation": (
            "No nonzero polynomial in the selected degree space vanishes on every supplied point."
            if len(pivots) == len(exponents)
            else "The listed kernel polynomials vanish on every supplied point."
        ),
    }
    if include_matrix:
        result["evaluation_matrix"] = [
            [_fraction_text(value) for value in row]
            for row in matrix
        ]
    return result


def _product(values) -> Fraction:
    result = Fraction(1)
    for value in values:
        result *= value
    return result


def diagonal_lattice_certificate(degree: int) -> dict[str, Any]:
    """Verify the finite Newton-basis triangular matrix for a degree bound."""
    if isinstance(degree, bool) or not isinstance(degree, int) or not 0 <= degree <= 50:
        raise ValueError("degree must be an integer from 0 through 50")
    pairs = [
        (i, total - i)
        for total in range(degree + 1)
        for i in range(total + 1)
    ]
    size = len(pairs)
    for row_index, (i, j) in enumerate(pairs):
        for col_index, (a, b) in enumerate(pairs):
            value = (comb(i, a) if a <= i else 0) * (comb(j, b) if b <= j else 0)
            if col_index > row_index and value != 0:
                raise AssertionError("Newton evaluation matrix was not lower triangular")
            if col_index == row_index and value != 1:
                raise AssertionError("Newton evaluation matrix diagonal was not all ones")
    return {
        "degree_bound": degree,
        "matrix_dimension": size,
        "lower_triangular": True,
        "diagonal": "all ones",
        "determinant": "1",
        "basis": "binom(X,a) * binom(Y,b), a+b <= degree_bound",
        "point_order": "(i,j) by increasing i+j, then increasing i",
        "finite_degree_conclusion": (
            "Every nonzero rational polynomial in X,Y of total degree at most "
            f"{degree} is nonzero at at least one listed lattice point."
        ),
        "not_a_transcendence_certificate": (
            "This proves finite-degree polynomial separation on the integer lattice; "
            "it does not classify an arbitrary supplied real number as transcendental."
        ),
    }
