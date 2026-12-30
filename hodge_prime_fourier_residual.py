#!/usr/bin/env python3
"""
hodge_prime_fourier_residual.py

Exact Q-arithmetic implementation of:
  1. Rational Hodge-Riemann positive-definite pairing verification (exact LDL^T)
  2. Exact B-orthogonal residual decomposition c = a + r, a in S, r in S^{perp_B}
  3. Prime-factor Fourier averaging A_p, primitive projector E_m = prod_{p|m}(I - A_p),
     character-kernel projector P_K, and rational Galois-orbit projector Pi = E_m P_K
  4. Evolution Laplacian L_m = sum_{p|m} A_p, exact energy identity, damped flow,
     and finite-step exact spectral sweep prod_{k=1}^{omega(m)} (I - L_m / k) = E_m
  5. Rank-increasing residual detection B(r, Pi z_0) = B(r, z_0) != 0 and
     exact reconstruction of c once r = 0.

Matches every algebraic theorem proved in PrimeFourierProjector.lean.
Zero external dependencies (Python 3.10+ standard library only).
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Sequence

Matrix = list[list[Fraction]]
Vector = list[Fraction]


# =============================================================================
# 1. Exact Q-Linear Algebra Primitives
# =============================================================================


def q(x: int | str | Fraction) -> Fraction:
    return x if isinstance(x, Fraction) else Fraction(x)


def q_str(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def vec_from(xs: Sequence[int | str | Fraction]) -> Vector:
    return [q(x) for x in xs]


def mat_from(rows: Sequence[Sequence[int | str | Fraction]]) -> Matrix:
    m = [[q(x) for x in r] for r in rows]
    if m and any(len(r) != len(m[0]) for r in m):
        raise ValueError("Ragged matrix")
    return m


def eye(n: int) -> Matrix:
    return [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def zeros(rows: int, cols: int) -> Matrix:
    return [[Fraction(0) for _ in range(cols)] for _ in range(rows)]


def vec_zero(n: int) -> Vector:
    return [Fraction(0) for _ in range(n)]


def vec_add(u: Vector, v: Vector) -> Vector:
    return [a + b for a, b in zip(u, v, strict=True)]


def vec_sub(u: Vector, v: Vector) -> Vector:
    return [a - b for a, b in zip(u, v, strict=True)]


def vec_scale(c: Fraction, u: Vector) -> Vector:
    return [c * a for a in u]


def mat_add(A: Matrix, B: Matrix) -> Matrix:
    return [[a + b for a, b in zip(ra, rb, strict=True)] for ra, rb in zip(A, B, strict=True)]


def mat_sub(A: Matrix, B: Matrix) -> Matrix:
    return [[a - b for a, b in zip(ra, rb, strict=True)] for ra, rb in zip(A, B, strict=True)]


def mat_scale(c: Fraction, A: Matrix) -> Matrix:
    return [[c * x for x in r] for r in A]


def mat_transpose(A: Matrix) -> Matrix:
    if not A:
        return []
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_vec(A: Matrix, v: Vector) -> Vector:
    return [sum((a * x for a, x in zip(row, v, strict=True)), Fraction(0)) for row in A]


def mat_mul(A: Matrix, B: Matrix) -> Matrix:
    if not A or not B:
        return zeros(len(A), len(B[0]) if B else 0)
    Bt = mat_transpose(B)
    return [
        [sum((a * b for a, b in zip(ra, cb, strict=True)), Fraction(0)) for cb in Bt]
        for ra in A
    ]


def mat_pow(A: Matrix, exp: int) -> Matrix:
    if exp < 0:
        raise ValueError("Exponent must be nonnegative")
    n = len(A)
    res = eye(n)
    base = [row[:] for row in A]
    e = exp
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def bilin(B: Matrix, x: Vector, y: Vector) -> Fraction:
    By = mat_vec(B, y)
    return sum((xi * byi for xi, byi in zip(x, By, strict=True)), Fraction(0))


def rref(A: Matrix) -> tuple[Matrix, list[int]]:
    """Exact Gauss-Jordan RREF over Q; returns (reduced_matrix, pivot_columns)."""
    if not A:
        return [], []
    m, n = len(A), len(A[0])
    M = [row[:] for row in A]
    pivots: list[int] = []
    row = 0
    for col in range(n):
        if row >= m:
            break
        piv = None
        for r in range(row, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        scale = M[row][col]
        M[row] = [x / scale for x in M[row]]
        for r in range(m):
            if r != row and M[r][col] != 0:
                factor = M[r][col]
                M[r] = [M[r][c] - factor * M[row][c] for c in range(n)]
        pivots.append(col)
        row += 1
    return M, pivots


def mat_rank(A: Matrix) -> int:
    _, pivots = rref(A)
    return len(pivots)


def solve_square(A: Matrix, b: Vector) -> Vector:
    """Solve Ax = b for nonsingular square A over Q."""
    n = len(A)
    if n == 0:
        return []
    aug = [A[i][:] + [b[i]] for i in range(n)]
    R, pivots = rref(aug)
    if pivots != list(range(n)):
        raise ValueError("Singular linear system")
    return [R[i][n] for i in range(n)]


def independent_basis(vecs: Sequence[Vector], dim: int) -> list[Vector]:
    """Extract a linearly independent subset of vecs preserving order."""
    if not vecs:
        return []
    col_mat = [[v[i] for v in vecs] for i in range(dim)]
    _, pivots = rref(col_mat)
    return [vecs[j][:] for j in pivots]


# =============================================================================
# 2. Exact Positive-Definite Pairing Validation (LDL^T)
# =============================================================================


def verify_spd_ldlt(B: Matrix) -> tuple[Matrix, Vector]:
    """
    Certify B is symmetric positive definite over Q via exact LDL^T factorization.
    Returns (L, D) with unit lower-triangular L and strictly positive diagonal D.
    Raises ValueError on non-square, non-symmetric, singular, or indefinite B.
    """
    n = len(B)
    if n == 0 or any(len(row) != n for row in B):
        raise ValueError("Pairing matrix B must be non-empty and square")
    for i in range(n):
        for j in range(i + 1, n):
            if B[i][j] != B[j][i]:
                raise ValueError(f"Pairing matrix B is not symmetric at ({i}, {j})")

    L = eye(n)
    D = vec_zero(n)
    for i in range(n):
        s = sum((L[i][k] * L[i][k] * D[k] for k in range(i)), Fraction(0))
        d_i = B[i][i] - s
        if d_i <= 0:
            raise ValueError(
                f"Pairing matrix B is not positive definite (pivot D[{i}] = {q_str(d_i)} <= 0)"
            )
        D[i] = d_i
        for j in range(i + 1, n):
            s_ji = sum((L[j][k] * L[i][k] * D[k] for k in range(i)), Fraction(0))
            L[j][i] = (B[j][i] - s_ji) / d_i

    # Independent reconstruction check L * diag(D) * L^T == B
    D_mat = [[D[i] if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    recon = mat_mul(mat_mul(L, D_mat), mat_transpose(L))
    if recon != B:
        raise AssertionError("LDL^T reconstruction mismatch")
    return L, D


# =============================================================================
# 3. Prime-Factor Fourier Projector, Kernel Averaging, and Evolution Laplacian
# =============================================================================


def distinct_prime_factors(m: int) -> list[int]:
    if m <= 0:
        raise ValueError("Order m must be a positive integer")
    factors: list[int] = []
    n = m
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors.append(n)
    return factors


def avg_op(T: Matrix, m: int, p: int) -> Matrix:
    """A_p = (1/p) sum_{j=0}^{p-1} T^{j * (m // p)}."""
    if m % p != 0 or p <= 0:
        raise ValueError(f"p={p} must be a positive divisor of m={m}")
    n = len(T)
    S = mat_pow(T, m // p)
    acc = zeros(n, n)
    cur = eye(n)
    for _ in range(p):
        acc = mat_add(acc, cur)
        cur = mat_mul(cur, S)
    return mat_scale(Fraction(1, p), acc)


def prim_proj(T: Matrix, m: int) -> tuple[Matrix, dict[int, Matrix]]:
    """E_m = prod_{p | m} (I - A_p); returns (E_m, {p: A_p})."""
    n = len(T)
    I_n = eye(n)
    ap_map: dict[int, Matrix] = {}
    E = eye(n)
    for p in distinct_prime_factors(m):
        A_p = avg_op(T, m, p)
        ap_map[p] = A_p
        E = mat_mul(E, mat_sub(I_n, A_p))
    return E, ap_map


def kernel_avg_op(rho_list: Sequence[Matrix], dim: int) -> Matrix:
    """P_K = (1/|K|) sum_{g in K} rho(g). Empty list defaults to trivial group {I}."""
    if not rho_list:
        return eye(dim)
    acc = zeros(dim, dim)
    for R in rho_list:
        acc = mat_add(acc, R)
    return mat_scale(Fraction(1, len(rho_list)), acc)


def prime_laplacian(ap_map: dict[int, Matrix], dim: int) -> Matrix:
    """L_m = sum_{p | m} A_p."""
    acc = zeros(dim, dim)
    for A_p in ap_map.values():
        acc = mat_add(acc, A_p)
    return acc


@dataclass
class PrimeFourierSystem:
    B: Matrix
    T: Matrix
    m: int
    K_ops: list[Matrix]
    A_p: dict[int, Matrix]
    E_m: Matrix
    P_K: Matrix
    Pi: Matrix
    L_m: Matrix
    primes: list[int]
    certificates: dict[str, Any]


def build_and_certify_fourier_system(
    B: Matrix,
    T: Matrix,
    m: int,
    K_ops: Sequence[Matrix] | None = None,
) -> PrimeFourierSystem:
    """
    Construct A_p, E_m, P_K, Pi = E_m P_K, L_m and certify every theorem from
    PrimeFourierProjector.lean over exact Q.
    """
    n = len(B)
    verify_spd_ldlt(B)
    if len(T) != n or any(len(r) != n for r in T):
        raise ValueError("Operator T must match dimension of B")

    I_n = eye(n)
    K_list = [eye(n)] if not K_ops else [ [x[:] for x in R] for R in K_ops ]

    # 1. Verify T^m = I and B-isometry T^T B T = B
    if mat_pow(T, m) != I_n:
        raise ValueError(f"T^{m} != I")
    if mat_mul(mat_mul(mat_transpose(T), B), T) != B:
        raise ValueError("T is not a B-isometry (T^T B T != B)")

    # 2. Verify K_ops form a group of commuting B-isometries
    for idx, R in enumerate(K_list):
        if mat_mul(mat_mul(mat_transpose(R), B), R) != B:
            raise ValueError(f"K_ops[{idx}] is not a B-isometry")
        if mat_mul(T, R) != mat_mul(R, T):
            raise ValueError(f"T does not commute with K_ops[{idx}]")

    primes = distinct_prime_factors(m)
    E_m, A_p = prim_proj(T, m)
    P_K = kernel_avg_op(K_list, n)
    Pi = mat_mul(E_m, P_K)
    L_m = prime_laplacian(A_p, n)

    # 3. Verify all algebraic certificates
    ap_idempotent = all(mat_mul(op, op) == op for op in A_p.values())
    ap_kills_em = all(mat_mul(op, E_m) == zeros(n, n) for op in A_p.values())
    em_idempotent = mat_mul(E_m, E_m) == E_m
    pk_idempotent = mat_mul(P_K, P_K) == P_K
    pi_idempotent = mat_mul(Pi, Pi) == Pi

    em_self_adj = mat_mul(mat_transpose(E_m), B) == mat_mul(B, E_m)
    pk_self_adj = mat_mul(mat_transpose(P_K), B) == mat_mul(B, P_K)
    pi_self_adj = mat_mul(mat_transpose(Pi), B) == mat_mul(B, Pi)
    lm_self_adj = mat_mul(mat_transpose(L_m), B) == mat_mul(B, L_m)

    # ker(L_m) = range(E_m): since L_m E_m = 0 and range(E_m) <= ker(L_m),
    # equality holds iff rank(L_m) + rank(E_m) == n.
    lm_kills_em = mat_mul(L_m, E_m) == zeros(n, n)
    rank_E = mat_rank(E_m)
    rank_L = mat_rank(L_m)
    ker_lm_eq_range_em = lm_kills_em and (rank_L + rank_E == n)

    # Exact finite-step spectral sweep: prod_{k=1}^{omega(m)} (I - L_m / k) == E_m
    sweep = eye(n)
    for k in range(1, len(primes) + 1):
        sweep = mat_mul(sweep, mat_sub(I_n, mat_scale(Fraction(1, k), L_m)))
    spectral_sweep_exact = sweep == E_m

    certs = {
        "order_m": m,
        "prime_factors": primes,
        "A_p_idempotent": ap_idempotent,
        "A_p_mul_E_m_zero": ap_kills_em,
        "E_m_idempotent": em_idempotent,
        "P_K_idempotent": pk_idempotent,
        "Pi_idempotent": pi_idempotent,
        "E_m_B_self_adjoint": em_self_adj,
        "P_K_B_self_adjoint": pk_self_adj,
        "Pi_B_self_adjoint": pi_self_adj,
        "L_m_B_self_adjoint": lm_self_adj,
        "rank_E_m": rank_E,
        "rank_L_m": rank_L,
        "rank_Pi": mat_rank(Pi),
        "ker_L_m_eq_range_E_m": ker_lm_eq_range_em,
        "finite_step_spectral_sweep_eq_E_m": spectral_sweep_exact,
    }
    for key, val in certs.items():
        if isinstance(val, bool) and not val:
            raise AssertionError(f"Algebraic certificate failed: {key}")

    return PrimeFourierSystem(
        B=B,
        T=T,
        m=m,
        K_ops=K_list,
        A_p=A_p,
        E_m=E_m,
        P_K=P_K,
        Pi=Pi,
        L_m=L_m,
        primes=primes,
        certificates=certs,
    )


def laplacian_energy(sys: PrimeFourierSystem, u: Vector) -> dict[str, Any]:
    """Verify exact energy identity B(L_m u, u) = sum_{p|m} B(A_p u, A_p u) >= 0."""
    lhs = bilin(sys.B, mat_vec(sys.L_m, u), u)
    terms = {p: bilin(sys.B, mat_vec(A_p, u), mat_vec(A_p, u)) for p, A_p in sys.A_p.items()}
    rhs = sum(terms.values(), Fraction(0))
    if lhs != rhs or lhs < 0:
        raise AssertionError("Laplacian energy identity or PSD property failed")
    return {
        "energy_B_Lu_u": q_str(lhs),
        "prime_terms": {str(p): q_str(val) for p, val in terms.items()},
        "exact_identity_verified": True,
    }


def laplacian_damped_flow(
    sys: PrimeFourierSystem,
    u0: Vector,
    steps: int = 4,
    step_size: Fraction | None = None,
) -> dict[str, Any]:
    """
    Run exact rational dissipative flow u_{k+1} = (I - eta L_m) u_k
    and compare against exact finite-step spectral sweep to E_m u0.
    """
    omega = len(sys.primes)
    eta = step_size if step_size is not None else (Fraction(1, max(omega, 1)) if omega <= 1 else Fraction(1, omega))
    n = len(sys.B)
    step_mat = mat_sub(eye(n), mat_scale(eta, sys.L_m))

    u = u0[:]
    energies: list[Fraction] = []
    for _ in range(steps + 1):
        e = bilin(sys.B, mat_vec(sys.L_m, u), u)
        energies.append(e)
        u = mat_vec(step_mat, u)

    monotone = all(energies[k + 1] <= energies[k] for k in range(len(energies) - 1))

    # Exact finite-step sweep u_exact = prod_{k=1}^{omega} (I - L_m / k) u0 == E_m u0
    u_sweep = u0[:]
    for k in range(1, omega + 1):
        u_sweep = vec_sub(u_sweep, vec_scale(Fraction(1, k), mat_vec(sys.L_m, u_sweep)))
    em_u0 = mat_vec(sys.E_m, u0)
    if u_sweep != em_u0:
        raise AssertionError("Finite-step spectral sweep did not equal E_m u0")

    return {
        "step_size_eta": q_str(eta),
        "damped_energies": [q_str(e) for e in energies],
        "monotone_nonincreasing": monotone,
        "exact_sweep_steps": omega,
        "exact_sweep_matches_E_m_u0": True,
        "final_sweep_energy": q_str(bilin(sys.B, mat_vec(sys.L_m, u_sweep), u_sweep)),
    }


# =============================================================================
# 4. Exact Rational Hodge-Riemann Residual Checker + Projected Detection
# =============================================================================


@dataclass
class ResidualState:
    basis: list[Vector]
    rank: int
    coeffs: Vector
    projection_a: Vector
    residual_r: Vector
    residual_norm_sq: Fraction
    pairing_r_c: Fraction


def decompose_residual(B: Matrix, S_vecs: Sequence[Vector], target_c: Vector) -> ResidualState:
    """
    Compute exact B-orthogonal decomposition c = a + r with a in span(S_vecs), r in S^{perp_B}.
    """
    n = len(B)
    basis = independent_basis(S_vecs, n)
    k = len(basis)
    if k == 0:
        a = vec_zero(n)
        r = target_c[:]
        coeffs: Vector = []
    else:
        gram = [[bilin(B, basis[i], basis[j]) for j in range(k)] for i in range(k)]
        rhs = [bilin(B, basis[i], target_c) for i in range(k)]
        coeffs = solve_square(gram, rhs)
        a = vec_zero(n)
        for lam, v in zip(coeffs, basis, strict=True):
            a = vec_add(a, vec_scale(lam, v))
        r = vec_sub(target_c, a)

    # Exact orthogonality & positive residual certificates
    for v in basis:
        if bilin(B, v, r) != 0:
            raise AssertionError("Orthogonality check B(v, r) == 0 failed")
    norm_sq = bilin(B, r, r)
    pairing_rc = bilin(B, r, target_c)
    if norm_sq != pairing_rc:
        raise AssertionError("Residual identity B(r, c) == B(r, r) failed")
    if norm_sq < 0 or (any(x != 0 for x in r) and norm_sq == 0):
        raise AssertionError("Positive-definiteness violated on residual")

    return ResidualState(
        basis=basis,
        rank=k,
        coeffs=coeffs,
        projection_a=a,
        residual_r=r,
        residual_norm_sq=norm_sq,
        pairing_r_c=pairing_rc,
    )


def project_and_augment_residual(
    sys: PrimeFourierSystem,
    S_vecs: Sequence[Vector],
    target_c: Vector,
    seed_z0: Vector,
) -> dict[str, Any]:
    """
    Given initial span S_vecs, target c, and candidate algebraic seed z_0:
      1. Decompose c = a + r over S
      2. Project z = Pi z_0 (algebraic, free of imprimitive / non-K-invariant modes)
      3. Check B(r, z) == B(r, z_0) when Pi r == r
      4. If B(r, z) != 0, append z to S, verify strict rank increase and reduced residual norm.
    """
    before = decompose_residual(sys.B, S_vecs, target_c)
    r = before.residual_r
    r_in_orbit = mat_vec(sys.Pi, r) == r

    z_proj = mat_vec(sys.Pi, seed_z0)
    pair_raw = bilin(sys.B, r, seed_z0)
    pair_proj = bilin(sys.B, r, z_proj)

    if r_in_orbit and pair_proj != pair_raw:
        raise AssertionError("Self-adjointness identity B(r, Pi z0) == B(r, z0) failed")

    detected = pair_proj != 0
    new_S = list(S_vecs) + ([z_proj] if detected else [])
    after = decompose_residual(sys.B, new_S, target_c)

    if detected:
        if after.rank != before.rank + 1:
            raise AssertionError("Expected strict rank increase after nonzero residual pairing")
        if not (after.residual_norm_sq < before.residual_norm_sq):
            raise AssertionError("Expected strict residual norm drop after nonzero pairing")

    return {
        "initial_rank": before.rank,
        "initial_residual_norm_sq": q_str(before.residual_norm_sq),
        "initial_residual_r": [q_str(x) for x in before.residual_r],
        "residual_in_primitive_galois_orbit": r_in_orbit,
        "seed_z0": [q_str(x) for x in seed_z0],
        "projected_cycle_z": [q_str(x) for x in z_proj],
        "pairing_B_r_z0": q_str(pair_raw),
        "pairing_B_r_z": q_str(pair_proj),
        "pairing_preserved_exactly": (pair_proj == pair_raw) if r_in_orbit else None,
        "detected_nonzero": detected,
        "final_rank": after.rank,
        "final_residual_norm_sq": q_str(after.residual_norm_sq),
        "target_reconstructed": after.residual_norm_sq == 0,
        "reconstruction_coeffs_on_basis": [q_str(x) for x in after.coeffs]
        if after.residual_norm_sq == 0
        else None,
        "seed_laplacian_energy": laplacian_energy(sys, seed_z0),
        "projected_laplacian_energy": laplacian_energy(sys, z_proj),
        "damped_flow_audit": laplacian_damped_flow(sys, seed_z0, steps=4),
    }


# =============================================================================
# 5. Self-Test Suite & JSON CLI
# =============================================================================


def run_self_test() -> dict[str, Any]:
    # --- Control 1: Invalid pairing matrices rejected (3 distinct failure modes) ---
    invalid_cases = {
        "non_symmetric": mat_from([[2, 1], [0, 2]]),
        "singular_semidefinite": mat_from([[1, 1], [1, 1]]),
        "indefinite": mat_from([[1, 0], [0, -1]]),
    }
    rejected = 0
    rejection_reasons: dict[str, str] = {}
    for name, mat in invalid_cases.items():
        try:
            verify_spd_ldlt(mat)
        except ValueError as exc:
            rejected += 1
            rejection_reasons[name] = str(exc)
    assert rejected == 3

    # --- Control 2: Synthetic residual checkpoint (rank 2 -> 3, norm^2 = 4/3 -> 0) ---
    B_ctrl = eye(3)
    S_ctrl = [vec_from([1, -1, 0]), vec_from([1, 1, 2])]
    c_ctrl = vec_from([1, 1, 0])
    before_ctrl = decompose_residual(B_ctrl, S_ctrl, c_ctrl)
    assert before_ctrl.rank == 2
    assert before_ctrl.residual_norm_sq == Fraction(4, 3)
    detector_ctrl = vec_from([1, 0, -1])
    assert bilin(B_ctrl, before_ctrl.residual_r, detector_ctrl) != 0
    after_ctrl = decompose_residual(B_ctrl, S_ctrl + [detector_ctrl], c_ctrl)
    assert after_ctrl.rank == 3
    assert after_ctrl.residual_norm_sq == 0

    # --- Control 3: Composite m = 6 (primes 2, 3) + kernel K = Z/2Z on Q^8 ---
    # Block 1 (coords 0..5): 6-cycle shift T_6, trivial K action, invariant circulant pairing
    #   B_1 = 3 I_6 + T_6 + T_6^{-1} (strictly SPD, non-identity).
    # Block 2 (coords 6..7): 2-cycle swap (T^6 = I), sign K action (-I_2), pairing 2 I_2.
    n = 8
    T = zeros(n, n)
    for i in range(6):
        T[(i + 1) % 6][i] = Fraction(1)
    T[6][7] = Fraction(1)
    T[7][6] = Fraction(1)

    K_gen = eye(n)
    K_gen[6][6] = Fraction(-1)
    K_gen[7][7] = Fraction(-1)
    K_ops = [eye(n), K_gen]

    B = zeros(n, n)
    for i in range(6):
        B[i][i] = Fraction(3)
        B[i][(i + 1) % 6] = Fraction(1)
        B[i][(i - 1) % 6] = Fraction(1)
    B[6][6] = Fraction(2)
    B[7][7] = Fraction(2)

    sys6 = build_and_certify_fourier_system(B, T, m=6, K_ops=K_ops)
    assert sys6.certificates["rank_Pi"] == 2  # phi(6) = 2 primitive Galois orbit

    # Primitive order-6 basis vectors in block 1
    u1 = vec_from([1, 0, -1, -1, 0, 1, 0, 0])
    u2 = vec_from([0, 1, 1, 0, -1, -1, 0, 0])
    assert mat_vec(sys6.Pi, u1) == u1
    assert mat_vec(sys6.Pi, u2) == u2

    # Target c in primitive orbit; initial S has 1 primitive vector + 1 imprimitive vector
    target_c = vec_add(u1, u2)
    S_init = [u1, vec_from([1, 1, 1, 1, 1, 1, 0, 0])]

    # Contaminated algebraic seed z0 (carries order-1, order-2, order-3, and non-K-invariant noise)
    seed_z0 = vec_from([1, 2, 3, 0, 0, 0, 5, -7])

    fourier_result = project_and_augment_residual(sys6, S_init, target_c, seed_z0)
    assert fourier_result["residual_in_primitive_galois_orbit"] is True
    assert fourier_result["pairing_preserved_exactly"] is True
    assert fourier_result["detected_nonzero"] is True
    assert fourier_result["initial_rank"] == 2
    assert fourier_result["final_rank"] == 3
    assert fourier_result["target_reconstructed"] is True
    assert fourier_result["projected_laplacian_energy"]["energy_B_Lu_u"] == "0"

    return {
        "status": "PASSED",
        "invalid_pairings_rejected": rejected,
        "rejection_reasons": rejection_reasons,
        "synthetic_control": {
            "initial_rank": before_ctrl.rank,
            "residual_norm_sq": q_str(before_ctrl.residual_norm_sq),
            "final_rank": after_ctrl.rank,
            "final_residual_norm_sq": q_str(after_ctrl.residual_norm_sq),
        },
        "prime_fourier_m6_kernel_Z2": {
            "algebraic_certificates": sys6.certificates,
            "residual_projection_result": fourier_result,
        },
    }


def run_json_case(payload: dict[str, Any]) -> dict[str, Any]:
    B = mat_from(payload["B"])
    T = mat_from(payload["T"])
    m = int(payload["m"])
    K_ops = [mat_from(R) for R in payload.get("K_ops", [])]
    S_vecs = [vec_from(v) for v in payload.get("S", [])]
    target_c = vec_from(payload["target_c"])
    seed_z0 = vec_from(payload["seed_z0"])

    sys = build_and_certify_fourier_system(B, T, m=m, K_ops=K_ops)
    result = project_and_augment_residual(sys, S_vecs, target_c, seed_z0)
    return {
        "status": "VERIFIED",
        "algebraic_certificates": sys.certificates,
        "residual_projection_result": result,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Exact Q prime-factor Fourier projector, Laplacian, and Hodge residual checker"
    )
    parser.add_argument("--self-test", action="store_true", help="Run built-in exact arithmetic tests")
    parser.add_argument("--input", type=str, help="Path to JSON problem specification")
    parser.add_argument("--output", type=str, help="Optional path to write JSON certificate report")
    args = parser.parse_args()

    if args.self_test or not args.input:
        report = run_self_test()
    else:
        with open(args.input, "r", encoding="utf-8") as fh:
            payload = json.load(fh)
        report = run_json_case(payload)

    text = json.dumps(report, indent=2)
    if args.output:
        with open(args.output, "w", encoding="utf-8") as fh:
            fh.write(text + "\n")
    print(text)


if __name__ == "__main__":
    main()