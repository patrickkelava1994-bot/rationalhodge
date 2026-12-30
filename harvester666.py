#!/usr/bin/env python3
r"""
hodge_boolean_gate_harvester.py

Exact Q-arithmetic implementation of:
  1. Boolean Algebra of Commuting Rational Correspondence Projectors
     (NOT, AND, OR, NOR, XOR) with idempotence & B-self-adjointness verification,
     certifying E_m == NOR(A_{p_1}, ..., A_{p_r}).
  2. Interval-Certified Series Crossing & Divergence-Avoidance Gate Harvester
     (CONV_GATE AND CROSS_GATE AND DETECT_GATE) over rational parameter boxes.

Zero external dependencies (Python 3.10+ standard library only, zero floats).
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Sequence

from hodge_prime_fourier_residual import (
    Matrix,
    Vector,
    bilin,
    build_and_certify_fourier_system,
    decompose_residual,
    eye,
    mat_add,
    mat_from,
    mat_mul,
    mat_rank,
    mat_scale,
    mat_sub,
    mat_transpose,
    mat_vec,
    q,
    q_str,
    vec_from,
    zeros,
)


# =============================================================================
# 1. Exact Boolean Logic Gates on Commuting Rational Projectors
# =============================================================================


def gate_not(P: Matrix) -> Matrix:
    """NOT(P) = I - P."""
    return mat_sub(eye(len(P)), P)


def gate_and(P: Matrix, Q: Matrix) -> Matrix:
    """AND(P, Q) = P * Q."""
    return mat_mul(P, Q)


def gate_or(P: Matrix, Q: Matrix) -> Matrix:
    """OR(P, Q) = P + Q - P * Q."""
    return mat_sub(mat_add(P, Q), mat_mul(P, Q))


def gate_nor(ops: Sequence[Matrix], dim: int) -> Matrix:
    """Multi-input NOR(P_1, ..., P_r) = prod_{i=1}^r (I - P_i)."""
    res = eye(dim)
    I_n = eye(dim)
    for P in ops:
        res = mat_mul(res, mat_sub(I_n, P))
    return res


def gate_xor(P: Matrix, Q: Matrix) -> Matrix:
    """XOR(P, Q) = P + Q - 2 * P * Q (exact symmetric-difference projector)."""
    return mat_sub(mat_add(P, Q), mat_scale(Fraction(2), mat_mul(P, Q)))


def certify_projector_gate(name: str, G: Matrix, B: Matrix) -> dict[str, Any]:
    idem = mat_mul(G, G) == G
    self_adj = mat_mul(mat_transpose(G), B) == mat_mul(B, G)
    if not idem or not self_adj:
        raise AssertionError(f"Gate {name} failed projector/self-adjointness check")
    return {
        "gate": name,
        "idempotent": idem,
        "B_self_adjoint": self_adj,
        "rank": mat_rank(G),
    }


# =============================================================================
# 2. Rational Interval Arithmetic & Certified Series Crossing Harvester
# =============================================================================


@dataclass(frozen=True)
class QInterval:
    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise ValueError(f"Invalid QInterval [{self.lo}, {self.hi}]")

    def contains_zero(self) -> bool:
        return self.lo <= 0 <= self.hi

    def strictly_positive(self) -> bool:
        return self.lo > 0

    def strictly_negative(self) -> bool:
        return self.hi < 0

    def __add__(self, other: QInterval) -> QInterval:
        return QInterval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: QInterval) -> QInterval:
        return QInterval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other: QInterval) -> QInterval:
        prods = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return QInterval(min(prods), max(prods))

    def abs_max(self) -> Fraction:
        return max(abs(self.lo), abs(self.hi))


def q_pow_interval(iv: QInterval, k: int) -> QInterval:
    res = QInterval(Fraction(1), Fraction(1))
    for _ in range(k):
        res = res * iv
    return res


@dataclass
class GeometricBoundedSeries:
    """
    Power series S(t) = sum_{k>=0} c_k (t / R)^k with certified tail bound
    |c_k| <= M for all k > N and radius of convergence R > 0 (divergent pole at |t| >= R).
    """

    coeffs: list[Fraction]  # c_0 .. c_N (already scaled so series is sum c_k (t/R)^k)
    radius_R: Fraction
    tail_bound_M: Fraction

    def eval_certified(self, t_iv: QInterval) -> tuple[bool, QInterval | None]:
        """
        CONV gate + exact remainder enclosure on t_iv:
          Returns (is_convergent, enclosure_interval).
        """
        rho = t_iv.abs_max() / self.radius_R
        if rho >= 1:
            return False, None  # Divergent / touches discriminant pole boundary

        acc = QInterval(Fraction(0), Fraction(0))
        scaled_t = QInterval(t_iv.lo / self.radius_R, t_iv.hi / self.radius_R)
        for k, ck in enumerate(self.coeffs):
            term = QInterval(ck, ck) * q_pow_interval(scaled_t, k)
            acc = acc + term

        n_next = len(self.coeffs)
        rem = self.tail_bound_M * (rho ** n_next) / (Fraction(1) - rho)
        return True, acc + QInterval(-rem, rem)


def harvest_crossing_boxes(
    series_a: GeometricBoundedSeries,
    series_b: GeometricBoundedSeries,
    B: Matrix,
    Pi_gate: Matrix,
    residual_r: Vector,
    seed_family: tuple[Vector, Vector],  # z0(t) = z_base + t * z_slope
    grid_lo: Fraction,
    grid_hi: Fraction,
    num_cells: int,
    bisection_depth: int = 6,
) -> list[dict[str, Any]]:
    """
    Boolean Gate Harvester over parameter boxes I = [t_lo, t_hi]:
      - CONV_GATE   = NOR(div_A, div_B)
      - CROSS_GATE  = strict endpoint sign-flip of F(t) = S_A(t) - S_B(t)
      - DETECT_GATE = 0 not in B(r, Pi_gate z0(I))
      - HARVEST     = CONV_GATE AND CROSS_GATE AND DETECT_GATE
    Refines each harvested cell by exact rational bisection.
    """
    z_base, z_slope = seed_family
    pz_base = mat_vec(Pi_gate, z_base)
    pz_slope = mat_vec(Pi_gate, z_slope)
    pair_const = bilin(B, residual_r, pz_base)
    pair_slope = bilin(B, residual_r, pz_slope)

    def eval_diff_at_point(pt: Fraction) -> tuple[bool, QInterval | None]:
        pt_iv = QInterval(pt, pt)
        ok_a, va = series_a.eval_certified(pt_iv)
        ok_b, vb = series_b.eval_certified(pt_iv)
        if not (ok_a and ok_b and va is not None and vb is not None):
            return False, None
        return True, va - vb

    def opposite_strict_signs(d_lo: QInterval, d_hi: QInterval) -> bool:
        return (d_lo.strictly_negative() and d_hi.strictly_positive()) or (
            d_lo.strictly_positive() and d_hi.strictly_negative()
        )

    step = (grid_hi - grid_lo) / num_cells
    harvested: list[dict[str, Any]] = []

    for idx in range(num_cells):
        lo = grid_lo + idx * step
        hi = lo + step
        cell = QInterval(lo, hi)

        # Gate 1: CONV = NOR(divergent_A, divergent_B) on full interval
        conv_a, _ = series_a.eval_certified(cell)
        conv_b, _ = series_b.eval_certified(cell)
        conv_gate = conv_a and conv_b
        if not conv_gate:
            continue

        # Gate 2: CROSS = certified strict sign-change between endpoints
        ok_lo, d_lo = eval_diff_at_point(lo)
        ok_hi, d_hi = eval_diff_at_point(hi)
        if not (ok_lo and ok_hi and d_lo is not None and d_hi is not None):
            continue
        cross_gate = opposite_strict_signs(d_lo, d_hi)
        if not cross_gate:
            continue

        # Exact rational bisection refinement while preserving crossing certificate
        cur_lo, cur_hi = lo, hi
        cur_d_lo, cur_d_hi = d_lo, d_hi
        for _ in range(bisection_depth):
            mid = (cur_lo + cur_hi) / 2
            ok_m, d_mid = eval_diff_at_point(mid)
            if not ok_m or d_mid is None or d_mid.contains_zero():
                break
            if opposite_strict_signs(cur_d_lo, d_mid):
                cur_hi, cur_d_hi = mid, d_mid
            elif opposite_strict_signs(d_mid, cur_d_hi):
                cur_lo, cur_d_lo = mid, d_mid
            else:
                break

        refined = QInterval(cur_lo, cur_hi)
        # Gate 3: DETECT = nonzero Hodge-Riemann pairing across the entire refined box
        pair_iv = QInterval(pair_const, pair_const) + (
            QInterval(pair_slope, pair_slope) * refined
        )
        detect_gate = not pair_iv.contains_zero()

        if conv_gate and cross_gate and detect_gate:
            snap_t = (cur_lo + cur_hi) / 2
            harvested.append(
                {
                    "cell_index": idx,
                    "certified_bracket": [q_str(cur_lo), q_str(cur_hi)],
                    "snapped_rational_witness_t": q_str(snap_t),
                    "gates": {
                        "CONV_NOR_divergence": True,
                        "CROSS_XOR_endpoint_sign": True,
                        "DETECT_nonzero_residual_pairing": True,
                    },
                    "endpoint_diff_lo_enclosure": [q_str(cur_d_lo.lo), q_str(cur_d_lo.hi)],
                    "endpoint_diff_hi_enclosure": [q_str(cur_d_hi.lo), q_str(cur_d_hi.hi)],
                    "residual_pairing_enclosure": [q_str(pair_iv.lo), q_str(pair_iv.hi)],
                }
            )

    return harvested


# =============================================================================
# 3. Self-Test Audit
# =============================================================================


def run_self_test() -> dict[str, Any]:
    # 1. Build m = 6 (primes 2, 3) cyclic system on Q^6 with circulant SPD pairing
    n = 6
    T = [[q(1) if i == (j + 1) % n else q(0) for j in range(n)] for i in range(n)]
    B = mat_from(
        [[3 if i == j else (1 if (i - j) % n in (1, n - 1) else 0) for j in range(n)] for i in range(n)]
    )
    sys6 = build_and_certify_fourier_system(B, T, m=6)
    A2, A3 = sys6.A_p[2], sys6.A_p[3]

    # Verify Boolean Gate Algebra on A_2, A_3
    g_not2 = gate_not(A2)
    g_and = gate_and(A2, A3)  # invariant (order-1) projector
    g_or = gate_or(A2, A3)    # all imprimitive modes (order 1, 2, or 3)
    g_nor = gate_nor([A2, A3], n)
    g_xor = gate_xor(A2, A3)  # order-2 XOR order-3 (excludes order-1 overlap!)

    assert g_nor == sys6.E_m, "NOR(A_2, A_3) must equal primitive projector E_6 identically"
    assert gate_and(g_nor, g_or) == zeros(n, n), "NOR and OR must be orthogonal complements"

    gate_certs = [
        certify_projector_gate("NOT(A_2)", g_not2, B),
        certify_projector_gate("AND(A_2, A_3)", g_and, B),
        certify_projector_gate("OR(A_2, A_3)", g_or, B),
        certify_projector_gate("NOR(A_2, A_3) == E_6", g_nor, B),
        certify_projector_gate("XOR(A_2, A_3)", g_xor, B),
    ]

    # 2. Certified Series Crossing Harvester:
    # Series A: geometric series 1 / (1 - t/2) = sum_{k>=0} (t/2)^k  (divergent pole at |t| >= 2)
    # Series B: 3/2 - (t/3) - (t/3)^2 / 2 ...                        (divergent pole at |t| >= 3)
    # True crossing occurs near t* in (1/2, 1), safely inside CONV disk |t| < 2;
    # cells with |t| >= 2 are automatically rejected by CONV = NOR(div_A, div_B).
    series_a = GeometricBoundedSeries(
        coeffs=[Fraction(1)] * 10,
        radius_R=Fraction(2),
        tail_bound_M=Fraction(1),
    )
    series_b = GeometricBoundedSeries(
        coeffs=[Fraction(3, 2), Fraction(-1), Fraction(-1, 2)] + [Fraction(0)] * 7,
        radius_R=Fraction(3),
        tail_bound_M=Fraction(0),
    )

    u1 = vec_from([1, 0, -1, -1, 0, 1])
    u2 = vec_from([0, 1, 1, 0, -1, -1])
    target_c = [a + b for a, b in zip(u1, u2)]
    res_state = decompose_residual(B, [u1], target_c)

    z_base = vec_from([1, 2, 3, 0, 0, 0])
    z_slope = vec_from([0, 1, 1, 0, 0, 0])

    harvest = harvest_crossing_boxes(
        series_a=series_a,
        series_b=series_b,
        B=B,
        Pi_gate=g_nor,
        residual_r=res_state.residual_r,
        seed_family=(z_base, z_slope),
        grid_lo=Fraction(0),
        grid_hi=Fraction(5, 2),  # spans across the divergence boundary R = 2!
        num_cells=10,
        bisection_depth=8,
    )
    assert len(harvest) == 1, f"Expected 1 certified crossing inside convergence disk, got {len(harvest)}"

    return {
        "status": "VERIFIED",
        "nor_equals_primitive_projector_E6": True,
        "boolean_projector_gates": gate_certs,
        "certified_crossing_harvest": harvest,
    }


if __name__ == "__main__":
    print(json.dumps(run_self_test(), indent=2))
