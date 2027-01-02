"""Exact sparse coefficient problems, with optional period-relation proposals."""

from __future__ import annotations

import re
from fractions import Fraction
from typing import Any

# v3: 64-bit pivot mask, 512 i32 RHS cells before the next memory region.
MAX_ROWS = 512
MAX_COLS = 64


def rational(value: Any) -> Fraction:
    if type(value) in (int, Fraction):
        return Fraction(value)
    if isinstance(value, str) and re.fullmatch(r"[+-]?\d+(?:/[1-9]\d*)?", value):
        return Fraction(value)
    raise ValueError("Use exact integers or rational strings 'n/d' for coefficients")


def matrix(task):
    a = task["A_q"]
    if not 1 <= len(a) <= MAX_ROWS or not 1 <= len(a[0]) <= MAX_COLS:
        raise ValueError("v3 linear tasks require 1..512 rows and 1..64 columns")
    if any(len(row) != len(a[0]) for row in a):
        raise ValueError("Ragged matrix")
    b = task.get("b_q", [0] * len(a))
    if len(b) != len(a):
        raise ValueError("Wrong RHS length")
    return [[rational(v) for v in row] for row in a], list(map(rational, b))


def _polynomial(terms, dimension):
    out = {}
    for coefficient, powers in terms:
        if len(powers) != dimension or any(type(e) is not int or e < 0 for e in powers):
            raise ValueError("Every monomial needs a nonnegative integer power per variable")
        key = tuple(powers)
        out[key] = out.get(key, Fraction()) + rational(coefficient)
    return {key: v for key, v in out.items() if v}


def coefficient_task(problem):
    """Linearize sum c_i B_i = T over the entire union of sparse supports."""
    if set(problem) != {"variables", "basis", "target"}:
        raise ValueError("A polynomial task consists of variables, basis and target")
    names = problem["variables"]
    if not isinstance(names, list) or not isinstance(problem["basis"], list):
        raise ValueError("Expected lists for variables and basis")
    if not names or any(type(k) is not str or not k for k in names) or len(set(names)) != len(names):
        raise ValueError("Use distinct variable names")
    basis = [_polynomial(b, len(names)) for b in problem["basis"]]
    target = _polynomial(problem["target"], len(names))
    if not target or not basis or any(not b for b in basis):
        raise ValueError("Require nonzero target and basis polynomials")
    support = sorted(set(target).union(*basis))
    degree = max(map(sum, support))
    task = {"mode": "solve", "A_q": [[b.get(m, 0) for b in basis] for m in support],
            "b_q": [target.get(m, 0) for m in support]}
    return task, degree, support


def exact_replay(problem, w):
    """Re-expand independently, then differentiate ||sum w_i B_i - T||² over Q."""
    residual = {}
    for k, poly in zip(w + [Fraction(-1)], [*problem["basis"], problem["target"]]):
        for value, powers in poly:
            key = tuple(powers)
            residual[key] = residual.get(key, 0) + k * rational(value)
    gradient = [2 * sum(rational(v)*residual[tuple(e)] for v, e in poly)
                for poly in problem["basis"]]
    return {"nonzero_terms": [[str(v), key] for key, v in sorted(residual.items()) if v],
            "gradient_exact_Q": list(map(str, gradient))}


def fermat114_problem():
    """Example on the Fermat fourfold. Euler's identity with exact partials."""
    exps = [[114 * int(j == i) for j in range(6)] for i in range(6)]
    return {"variables": [f"x{i}" for i in range(6)],
            "basis": [[[114, e]] for e in exps], "target": [[1, e] for e in exps]}


def period_proposal(periods, digits=64):
    """LLL on rows (e_i, round(10^digits * period_i)). Never an exact proof."""
    from argon10_manifold import ExactQHodgeLatticeLLLPeeler

    if type(digits) is not int or not 32 <= digits <= 512 or not 2 <= len(periods) <= 8:
        raise ValueError("Use 2..8 period strings and 32..512 decimal places")
    if any(not isinstance(x, str) or not re.fullmatch(r"[+-]?\d+\.\d+", x)
           or len(x.split(".")[1]) < digits for x in periods):
        raise ValueError("Period decimal strings must include the requested precision")
    values = list(map(Fraction, periods))
    scaled = [round(x * 10**digits) for x in values]
    gram = [[int(i == j) + x * y for j, y in enumerate(scaled)] for i, x in enumerate(scaled)]
    result = ExactQHodgeLatticeLLLPeeler().lll_reduce_gram(gram)
    if not result["congruence_exact"] or not result["is_unimodular"] or result["steps"] >= 20000:
        raise ValueError("LLL reduction incomplete")
    row = min(range(len(values)), key=lambda i: result["gram_reduced"][i][i])
    rel = result["u_gl_z"][row]
    return {"proposal_only": True, "digits": digits, "coefficients": rel,
            "decimal_input_residual": str(sum(x * k for x, k in zip(values, rel)))}
