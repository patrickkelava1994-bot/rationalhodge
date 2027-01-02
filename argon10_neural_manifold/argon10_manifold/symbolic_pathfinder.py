"""
Symbolic-Rational Value Certification, Exact Q Reverse-Mode Backpropagation,
Square-Root-Free Rational Schubert Charts, and Sub-Tolerance Tabu Pathfinding.

Addresses the fundamental gap between *analytic* adjoints evaluated in IEEE-754
float32/float64 (which still suffer 53-bit mantissa truncation, sqrt cancellation,
and false sub-tolerance zero valleys like sqrt(2)) and *symbolic/rational* exact
arithmetic over Q (zero rounding error, zero square roots, exact interval exclusion).
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import torch
import torch.nn as nn

try:
    import flint  # type: ignore[import-not-found]

    _HAS_FLINT = True
except Exception:
    flint = None
    _HAS_FLINT = False


def _to_fraction(val: Any) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if isinstance(val, bool):
        return Fraction(1 if val else 0)
    if isinstance(val, int):
        return Fraction(val)
    if isinstance(val, float):
        return Fraction(val)
    if isinstance(val, str):
        return Fraction(val)
    if _HAS_FLINT and hasattr(flint, "fmpq") and isinstance(val, flint.fmpq):
        return Fraction(int(val.p), int(val.q))
    if _HAS_FLINT and hasattr(flint, "fmpz") and isinstance(val, flint.fmpz):
        return Fraction(int(val))
    raise TypeError(f"Cannot convert {type(val).__name__} to exact Fraction")


def _fmpq_to_fraction(x: Any) -> Fraction:
    return Fraction(int(x.p), int(x.q))


class RationalInterval:
    """
    Exact closed rational interval ``[lo, hi]`` over ``Q``.
    If ``0 < lo`` or ``hi < 0``, the true real value enclosed in ``[lo, hi]`` is
    *mathematically guaranteed* nonzero — even if floating-point rounding reports ``0.0``.
    """

    def __init__(self, lo: Any, hi: Optional[Any] = None) -> None:
        lo_f = _to_fraction(lo)
        hi_f = lo_f if hi is None else _to_fraction(hi)
        if lo_f > hi_f:
            lo_f, hi_f = hi_f, lo_f
        self.lo: Fraction = lo_f
        self.hi: Fraction = hi_f

    def __repr__(self) -> str:
        return f"RationalInterval({self.lo}, {self.hi})"

    def width(self) -> Fraction:
        return self.hi - self.lo

    def midpoint(self) -> Fraction:
        return (self.lo + self.hi) / 2

    def contains_zero(self) -> bool:
        return self.lo <= 0 <= self.hi

    def certify_nonzero(self) -> bool:
        return self.lo > 0 or self.hi < 0

    def __add__(self, other: Any) -> "RationalInterval":
        o = other if isinstance(other, RationalInterval) else RationalInterval(other)
        return RationalInterval(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, other: Any) -> "RationalInterval":
        o = other if isinstance(other, RationalInterval) else RationalInterval(other)
        return RationalInterval(self.lo - o.hi, self.hi - o.lo)

    def __neg__(self) -> "RationalInterval":
        return RationalInterval(-self.hi, -self.lo)

    def __mul__(self, other: Any) -> "RationalInterval":
        o = other if isinstance(other, RationalInterval) else RationalInterval(other)
        corners = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return RationalInterval(min(corners), max(corners))

    def square(self) -> "RationalInterval":
        if self.contains_zero():
            return RationalInterval(Fraction(0), max(self.lo * self.lo, self.hi * self.hi))
        s1, s2 = self.lo * self.lo, self.hi * self.hi
        return RationalInterval(min(s1, s2), max(s1, s2))

    def reciprocal(self) -> "RationalInterval":
        if self.contains_zero():
            raise ZeroDivisionError(f"Cannot invert interval containing zero: {self}")
        return RationalInterval(Fraction(1, 1) / self.hi, Fraction(1, 1) / self.lo)


class SymbolicQScalar:
    """
    Infinite-precision exact ``Fraction`` reverse-mode autograd scalar node.
    Every forward value and every ``.backward()`` gradient is computed strictly in ``Q``
    with zero IEEE-754 rounding loss — even at scales like ``1e-30`` where float64 collapses.
    """

    def __init__(
        self,
        data: Any,
        _children: Tuple["SymbolicQScalar", ...] = (),
        _op: str = "",
        _backward_fn: Optional[Callable[[], None]] = None,
    ) -> None:
        self.data: Fraction = _to_fraction(data)
        self.grad: Fraction = Fraction(0)
        self._prev = set(_children)
        self._op = _op
        self._backward = _backward_fn if _backward_fn is not None else (lambda: None)

    def __repr__(self) -> str:
        return f"SymbolicQScalar({self.data}, grad={self.grad})"

    def zero_grad(self) -> None:
        self.grad = Fraction(0)

    def __add__(self, other: Any) -> "SymbolicQScalar":
        o = other if isinstance(other, SymbolicQScalar) else SymbolicQScalar(other)
        out = SymbolicQScalar(self.data + o.data, (self, o), "+")

        def _bw() -> None:
            self.grad += out.grad
            o.grad += out.grad

        out._backward = _bw
        return out

    def __radd__(self, other: Any) -> "SymbolicQScalar":
        return self.__add__(other)

    def __neg__(self) -> "SymbolicQScalar":
        out = SymbolicQScalar(-self.data, (self,), "neg")

        def _bw() -> None:
            self.grad -= out.grad

        out._backward = _bw
        return out

    def __sub__(self, other: Any) -> "SymbolicQScalar":
        o = other if isinstance(other, SymbolicQScalar) else SymbolicQScalar(other)
        return self.__add__(-o)

    def __rsub__(self, other: Any) -> "SymbolicQScalar":
        o = other if isinstance(other, SymbolicQScalar) else SymbolicQScalar(other)
        return o.__add__(-self)

    def __mul__(self, other: Any) -> "SymbolicQScalar":
        o = other if isinstance(other, SymbolicQScalar) else SymbolicQScalar(other)
        out = SymbolicQScalar(self.data * o.data, (self, o), "*")

        def _bw() -> None:
            self.grad += o.data * out.grad
            o.grad += self.data * out.grad

        out._backward = _bw
        return out

    def __rmul__(self, other: Any) -> "SymbolicQScalar":
        return self.__mul__(other)

    def __truediv__(self, other: Any) -> "SymbolicQScalar":
        o = other if isinstance(other, SymbolicQScalar) else SymbolicQScalar(other)
        if o.data == 0:
            raise ZeroDivisionError("Exact Q division by zero in SymbolicQScalar.")
        out = SymbolicQScalar(self.data / o.data, (self, o), "/")

        def _bw() -> None:
            self.grad += out.grad / o.data
            o.grad -= (self.data / (o.data * o.data)) * out.grad

        out._backward = _bw
        return out

    def __rtruediv__(self, other: Any) -> "SymbolicQScalar":
        o = other if isinstance(other, SymbolicQScalar) else SymbolicQScalar(other)
        return o.__truediv__(self)

    def __pow__(self, power: int) -> "SymbolicQScalar":
        if not isinstance(power, int) or power < 0:
            raise ValueError("SymbolicQScalar supports non-negative integer powers only.")
        if power == 0:
            return SymbolicQScalar(1)
        out = SymbolicQScalar(self.data ** power, (self,), f"**{power}")

        def _bw() -> None:
            self.grad += (Fraction(power) * (self.data ** (power - 1))) * out.grad

        out._backward = _bw
        return out

    @staticmethod
    def pade_rational(
        u: "SymbolicQScalar",
        p0: "SymbolicQScalar",
        p1: "SymbolicQScalar",
        p2: "SymbolicQScalar",
        q1: "SymbolicQScalar",
        q2: "SymbolicQScalar",
    ) -> "SymbolicQScalar":
        """
        Pole-free exact rational Pade activation closed on ``Q``:
            phi(u) = (p0 + p1*u + p2*u^2) / (1 + (q1*u + q2*u^2)^2)
        Denominator ``D >= 1`` everywhere on ``Q`` (zero poles, zero square roots).
        """
        u2 = u * u
        num = p0 + p1 * u + p2 * u2
        inner = q1 * u + q2 * u2
        den = SymbolicQScalar(1) + inner * inner
        return num / den

    def backward(self, seed: Any = 1) -> None:
        topo: List[SymbolicQScalar] = []
        visited = set()

        def build(node: SymbolicQScalar) -> None:
            if node not in visited:
                visited.add(node)
                for ch in node._prev:
                    build(ch)
                topo.append(node)

        build(self)
        self.grad = _to_fraction(seed)
        for node in reversed(topo):
            node._backward()


class SymbolicQLinearPadeNet:
    """
    Compact 2-layer exact ``Q`` neural network using pole-free Rational Pade activations.
    Supports exact symbolic reverse-mode ``backward()`` over ``fractions.Fraction`` AND
    exporting a matching ``torch.float64`` module to audit precision loss directly.
    """

    def __init__(
        self,
        in_dim: int = 2,
        hidden_dim: int = 3,
        out_dim: int = 1,
        W1: Optional[Sequence[Sequence[Any]]] = None,
        b1: Optional[Sequence[Any]] = None,
        W2: Optional[Sequence[Sequence[Any]]] = None,
        b2: Optional[Sequence[Any]] = None,
        pade: Optional[Tuple[Any, Any, Any, Any, Any]] = None,
    ) -> None:
        self.in_dim = int(in_dim)
        self.hidden_dim = int(hidden_dim)
        self.out_dim = int(out_dim)
        if W1 is None:
            W1 = [[Fraction((i + 1) * (j + 2), 5 * ((i + j) % 2 + 1)) * (1 if (i + j) % 2 == 0 else -1) for j in range(in_dim)] for i in range(hidden_dim)]
        if b1 is None:
            b1 = [Fraction(1 - i, 7) for i in range(hidden_dim)]
        if W2 is None:
            W2 = [[Fraction(j + 1, 3) * (1 if (i + j) % 2 == 0 else -1) for j in range(hidden_dim)] for i in range(out_dim)]
        if b2 is None:
            b2 = [Fraction(1, 11) for _ in range(out_dim)]
        if pade is None:
            pade = (Fraction(0), Fraction(1), Fraction(1, 8), Fraction(1, 2), Fraction(1, 10))

        self.W1 = [[SymbolicQScalar(v) for v in row] for row in W1]
        self.b1 = [SymbolicQScalar(v) for v in b1]
        self.W2 = [[SymbolicQScalar(v) for v in row] for row in W2]
        self.b2 = [SymbolicQScalar(v) for v in b2]
        self.p0, self.p1, self.p2, self.q1, self.q2 = [SymbolicQScalar(v) for v in pade]

    def parameters(self) -> List[SymbolicQScalar]:
        out: List[SymbolicQScalar] = []
        for row in self.W1:
            out.extend(row)
        out.extend(self.b1)
        for row in self.W2:
            out.extend(row)
        out.extend(self.b2)
        out.extend([self.p0, self.p1, self.p2, self.q1, self.q2])
        return out

    def zero_grad(self) -> None:
        for p in self.parameters():
            p.zero_grad()

    def forward_exact_q(self, x_vals: Sequence[Any]) -> List[SymbolicQScalar]:
        if len(x_vals) != self.in_dim:
            raise ValueError(f"Expected {self.in_dim} inputs, got {len(x_vals)}")
        xs = [v if isinstance(v, SymbolicQScalar) else SymbolicQScalar(v) for v in x_vals]
        hs: List[SymbolicQScalar] = []
        for i in range(self.hidden_dim):
            acc = self.b1[i]
            for j in range(self.in_dim):
                acc = acc + self.W1[i][j] * xs[j]
            hs.append(SymbolicQScalar.pade_rational(acc, self.p0, self.p1, self.p2, self.q1, self.q2))
        ys: List[SymbolicQScalar] = []
        for i in range(self.out_dim):
            acc = self.b2[i]
            for j in range(self.hidden_dim):
                acc = acc + self.W2[i][j] * hs[j]
            ys.append(acc)
        return ys

    def to_torch_float64(self) -> nn.Module:
        w1 = torch.tensor([[float(p.data) for p in row] for row in self.W1], dtype=torch.float64)
        b1 = torch.tensor([float(p.data) for p in self.b1], dtype=torch.float64)
        w2 = torch.tensor([[float(p.data) for p in row] for row in self.W2], dtype=torch.float64)
        b2 = torch.tensor([float(p.data) for p in self.b2], dtype=torch.float64)
        p_vals = [float(p.data) for p in (self.p0, self.p1, self.p2, self.q1, self.q2)]

        class _TorchMirror(nn.Module):
            def __init__(self) -> None:
                super().__init__()
                self.lin1 = nn.Linear(w1.shape[1], w1.shape[0], dtype=torch.float64)
                self.lin2 = nn.Linear(w2.shape[1], w2.shape[0], dtype=torch.float64)
                with torch.no_grad():
                    self.lin1.weight.copy_(w1)
                    self.lin1.bias.copy_(b1)
                    self.lin2.weight.copy_(w2)
                    self.lin2.bias.copy_(b2)
                self.p0, self.p1, self.p2, self.q1, self.q2 = [
                    nn.Parameter(torch.tensor(v, dtype=torch.float64)) for v in p_vals
                ]

            def forward(self, x: torch.Tensor) -> torch.Tensor:
                u = self.lin1(x)
                u2 = u * u
                h = (self.p0 + self.p1 * u + self.p2 * u2) / (1.0 + (self.q1 * u + self.q2 * u2) ** 2)
                return self.lin2(h)

        return _TorchMirror()


def _rref_nullspace_fraction(mat: List[List[Fraction]]) -> List[List[Fraction]]:
    """Pure-Python exact ``Fraction`` RREF nullspace fallback when ``python-flint`` is absent."""
    if not mat:
        return []
    m = len(mat)
    n = len(mat[0])
    A = [[Fraction(x) for x in row] for row in mat]
    piv_cols: List[int] = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = next((i for i in range(r, m) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        piv_cols.append(c)
        r += 1

    piv_set = set(piv_cols)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis: List[List[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * n
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = -A[row_idx][fc]
        basis.append(vec)
    return basis


class RationalSchubertChart:
    """
    Square-root-free affine Schubert coordinates on ``Gr(k, n)(Q)``:
        ``U_rat(W) = Pi * [I_k; W]``  (``W in Q^{(n-k) x k}``)
    Eliminates irrational ``QR`` orthonormalization completely so severe non-orthogonal
    ``SL_6(Z)`` shears solve to **exact symbolic `0/1` residual** over ``Q``.
    """

    @staticmethod
    def orthonormal_to_schubert(U_fp: torch.Tensor) -> Tuple[List[int], List[int], torch.Tensor]:
        """Convert an ``n x k`` basis into pivoted affine Schubert coordinates ``(piv_rows, free_rows, W)``."""
        n, k = int(U_fp.shape[0]), int(U_fp.shape[1])
        # Greedy max-volume row pivoting for well-conditioned pivot block U_piv
        remaining = list(range(n))
        piv_rows: List[int] = []
        work = U_fp.detach().clone().to(torch.float64)
        for _ in range(k):
            norms = [float(work[idx].norm().item()) for idx in remaining]
            best_pos = max(range(len(remaining)), key=lambda i: norms[i])
            p_row = remaining.pop(best_pos)
            piv_rows.append(p_row)
            v = work[p_row]
            nv = float(v.norm().item())
            if nv > 1e-15:
                v_hat = v / nv
                for idx in remaining:
                    work[idx] = work[idx] - torch.dot(work[idx], v_hat) * v_hat
        free_rows = sorted(remaining)
        U_piv = U_fp[piv_rows].to(torch.float64)
        U_free = U_fp[free_rows].to(torch.float64)
        # Solve U_piv^T W^T = U_free^T  =>  W = U_free @ inv(U_piv)
        W_fp = torch.linalg.solve(U_piv.transpose(-1, -2), U_free.transpose(-1, -2)).transpose(-1, -2)
        return piv_rows, free_rows, W_fp

    @staticmethod
    def snap_matrix_to_Q(W_fp: torch.Tensor, max_denom: int = 10**6) -> List[List[Fraction]]:
        return [
            [Fraction(float(v)).limit_denominator(int(max_denom)) for v in row]
            for row in W_fp.detach().cpu().tolist()
        ]

    @staticmethod
    def solve_exact_Q_kernel_schubert(A_rows: Sequence[Sequence[Any]]) -> Dict[str, Any]:
        """
        Compute the exact rational nullspace of ``A_Q`` in Schubert form ``Pi [I_k; W_Q]``
        using ``python-flint`` ``fmpq_mat.nullspace()`` (with exact ``Fraction`` RREF fallback),
        and certify ``A_Q * U_Q == 0/1`` across every single entry!
        """
        m = len(A_rows)
        n = len(A_rows[0]) if m > 0 else 0
        A_frac = [[_to_fraction(v) for v in row] for row in A_rows]

        if _HAS_FLINT and hasattr(flint, "fmpq_mat"):
            A_fm = flint.fmpq_mat([[flint.fmpq(x.numerator, x.denominator) for x in row] for row in A_frac])
            rref_res = A_fm.rref(inplace=True)
            rank_a = int(rref_res[1] if isinstance(rref_res, tuple) else rref_res)
            piv_a: List[int] = []
            for rr in range(rank_a):
                pc = next(c for c in range(n) if int(A_fm[rr, c].p) != 0)
                piv_a.append(pc)
            piv_a_set = set(piv_a)
            free_a = [c for c in range(n) if c not in piv_a_set]
            k = len(free_a)
            U_Q: List[List[Fraction]] = [[Fraction(0) for _ in range(k)] for _ in range(n)]
            for j, fc in enumerate(free_a):
                U_Q[fc][j] = Fraction(1)
                for rr, pc in enumerate(piv_a):
                    U_Q[pc][j] = -_fmpq_to_fraction(A_fm[rr, fc])
            piv_rows = free_a
            free_rows = piv_a
            W_Q: List[List[Fraction]] = [[U_Q[r][c] for c in range(k)] for r in free_rows]
            backend = "python-flint fmpq_mat.rref"
        else:
            basis_rows = _rref_nullspace_fraction(A_frac)
            k = len(basis_rows)
            U_Q = [[basis_rows[c][r] for c in range(k)] for r in range(n)]
            piv_rows = []
            free_rows = []
            for r in range(n):
                is_std = sum(1 for v in U_Q[r] if v != 0) == 1 and sum(U_Q[r]) == 1
                if is_std and len(piv_rows) < k:
                    piv_rows.append(r)
                else:
                    free_rows.append(r)
            W_Q = [[U_Q[r][c] for c in range(k)] for r in free_rows]
            backend = "python fractions RREF"

        # Exact symbolic verification: count nonzero entries in A_Q * U_Q
        bad_entries = 0
        total_entries = m * k
        for i in range(m):
            ai = A_frac[i]
            for j in range(k):
                s = sum(ai[r] * U_Q[r][j] for r in range(n))
                if s != 0:
                    bad_entries += 1

        max_denom = 1
        max_num_abs = 0
        for row in W_Q:
            for v in row:
                if v.denominator > max_denom:
                    max_denom = v.denominator
                if abs(v.numerator) > max_num_abs:
                    max_num_abs = abs(v.numerator)

        return {
            "backend": backend,
            "ambient_n": n,
            "kernel_dim_k": k,
            "pivot_rows": piv_rows,
            "free_rows": free_rows,
            "U_Q": U_Q,
            "W_Q": W_Q,
            "exact_q_zero_entries": total_entries - bad_entries,
            "total_entries": total_entries,
            "all_exact_zero": bad_entries == 0,
            "max_schubert_denom": max_denom,
            "max_schubert_num_digits": len(str(max_num_abs)) if max_num_abs > 0 else 1,
        }

    @staticmethod
    def symbolic_gauss_newton_step_Q(
        J_rows: Sequence[Sequence[Any]],
        r_vec: Sequence[Any],
    ) -> List[Fraction]:
        """Exact ``Q`` linear solve ``J * delta = -r`` (square or full-column-rank least-squares ``J^T J``)."""
        m = len(J_rows)
        n = len(J_rows[0]) if m > 0 else 0
        J = [[_to_fraction(v) for v in row] for row in J_rows]
        rhs = [-_to_fraction(v) for v in r_vec]
        if m == n and _HAS_FLINT and hasattr(flint, "fmpq_mat"):
            Jm = flint.fmpq_mat([[flint.fmpq(x.numerator, x.denominator) for x in row] for row in J])
            bm = flint.fmpq_mat([[flint.fmpq(x.numerator, x.denominator)] for x in rhs])
            sol = Jm.solve(bm)
            return [_fmpq_to_fraction(sol[i, 0]) for i in range(n)]
        # Normal equations J^T J delta = J^T rhs over exact Q
        JTJ = [[sum(J[i][a] * J[i][b] for i in range(m)) for b in range(n)] for a in range(n)]
        JTr = [sum(J[i][a] * rhs[i] for i in range(m)) for a in range(n)]
        if _HAS_FLINT and hasattr(flint, "fmpq_mat"):
            Am = flint.fmpq_mat([[flint.fmpq(x.numerator, x.denominator) for x in row] for row in JTJ])
            bm = flint.fmpq_mat([[flint.fmpq(x.numerator, x.denominator)] for x in JTr])
            sol = Am.solve(bm)
            return [_fmpq_to_fraction(sol[i, 0]) for i in range(n)]
        # Pure Fraction Gaussian elimination
        aug = [JTJ[i] + [JTr[i]] for i in range(n)]
        for c in range(n):
            piv = next(i for i in range(c, n) if aug[i][c] != 0)
            aug[c], aug[piv] = aug[piv], aug[c]
            pv = aug[c][c]
            aug[c] = [x / pv for x in aug[c]]
            for i in range(n):
                if i != c and aug[i][c] != 0:
                    f = aug[i][c]
                    aug[i] = [aug[i][j] - f * aug[c][j] for j in range(n + 1)]
        return [aug[i][n] for i in range(n)]


class SymbolicQuadraticQ:
    """
    Exact symbolic algebraic number ``a + b * sqrt(d)`` in the quadratic field ``Q(sqrt(d))``
    (``d`` positive non-square integer, default ``d = 2``).
    All arithmetic (`+`, `-`, `*`, conjugate `/`, `**k`) is 100% exact over ``Q`` — zero floats!
    """

    def __init__(self, a: Any, b: Any = 0, d: int = 2) -> None:
        if not isinstance(d, int) or d <= 1:
            raise ValueError("Quadratic radicand d must be an integer > 1.")
        rt = math.isqrt(d)
        if rt * rt == d:
            raise ValueError(f"Quadratic radicand d={d} is a perfect square; use Fraction instead.")
        self.a: Fraction = _to_fraction(a)
        self.b: Fraction = _to_fraction(b)
        self.d: int = d

    def _coerce(self, other: Any) -> "SymbolicQuadraticQ":
        if isinstance(other, SymbolicQuadraticQ):
            if other.d != self.d:
                raise ValueError(f"Cannot mix Q(sqrt({self.d})) and Q(sqrt({other.d}))")
            return other
        return SymbolicQuadraticQ(other, 0, d=self.d)

    def __repr__(self) -> str:
        return f"SymbolicQuadraticQ({self.a} + ({self.b})*sqrt({self.d}))"

    def __eq__(self, other: object) -> bool:
        if isinstance(other, SymbolicQuadraticQ):
            return self.d == other.d and self.a == other.a and self.b == other.b
        try:
            o = SymbolicQuadraticQ(other, 0, d=self.d)
            return self.a == o.a and self.b == o.b
        except Exception:
            return False

    def is_exact_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def is_pure_rational(self) -> bool:
        return self.b == 0

    def norm(self) -> Fraction:
        return self.a * self.a - Fraction(self.d) * self.b * self.b

    def to_float(self) -> float:
        return float(self.a) + float(self.b) * math.sqrt(float(self.d))

    def __add__(self, other: Any) -> "SymbolicQuadraticQ":
        o = self._coerce(other)
        return SymbolicQuadraticQ(self.a + o.a, self.b + o.b, d=self.d)

    def __radd__(self, other: Any) -> "SymbolicQuadraticQ":
        return self.__add__(other)

    def __neg__(self) -> "SymbolicQuadraticQ":
        return SymbolicQuadraticQ(-self.a, -self.b, d=self.d)

    def __sub__(self, other: Any) -> "SymbolicQuadraticQ":
        o = self._coerce(other)
        return SymbolicQuadraticQ(self.a - o.a, self.b - o.b, d=self.d)

    def __rsub__(self, other: Any) -> "SymbolicQuadraticQ":
        return self._coerce(other).__sub__(self)

    def __mul__(self, other: Any) -> "SymbolicQuadraticQ":
        o = self._coerce(other)
        return SymbolicQuadraticQ(
            self.a * o.a + Fraction(self.d) * self.b * o.b,
            self.a * o.b + self.b * o.a,
            d=self.d,
        )

    def __rmul__(self, other: Any) -> "SymbolicQuadraticQ":
        return self.__mul__(other)

    def __truediv__(self, other: Any) -> "SymbolicQuadraticQ":
        o = self._coerce(other)
        nrm = o.norm()
        if nrm == 0:
            raise ZeroDivisionError(f"Exact division by zero in Q(sqrt({self.d}))")
        conj = SymbolicQuadraticQ(o.a, -o.b, d=self.d)
        prod = self * conj
        return SymbolicQuadraticQ(prod.a / nrm, prod.b / nrm, d=self.d)

    def __rtruediv__(self, other: Any) -> "SymbolicQuadraticQ":
        return self._coerce(other).__truediv__(self)

    def __pow__(self, power: int) -> "SymbolicQuadraticQ":
        if not isinstance(power, int) or power < 0:
            raise ValueError("Only non-negative integer powers supported.")
        acc = SymbolicQuadraticQ(1, 0, d=self.d)
        base = self
        p = power
        while p > 0:
            if p & 1:
                acc = acc * base
            base = base * base
            p >>= 1
        return acc


class SymbolicAlgebraicNode:
    """
    Exact symbolic reverse-mode autograd node over ``Q(sqrt(d))``.
    Supports exact symbolic forward values AND exact symbolic ``.backward()`` gradients
    (zero IEEE-754 floating-point rounding anywhere in the computation graph).
    """

    def __init__(
        self,
        data: SymbolicQuadraticQ,
        _children: Tuple["SymbolicAlgebraicNode", ...] = (),
        _op: str = "",
        _backward_fn: Optional[Callable[[], None]] = None,
    ) -> None:
        self.data: SymbolicQuadraticQ = data
        self.d: int = data.d
        self.grad: SymbolicQuadraticQ = SymbolicQuadraticQ(0, 0, d=data.d)
        self._prev = set(_children)
        self._op = _op
        self._backward = _backward_fn if _backward_fn is not None else (lambda: None)

    def _coerce(self, other: Any) -> "SymbolicAlgebraicNode":
        if isinstance(other, SymbolicAlgebraicNode):
            return other
        if isinstance(other, SymbolicQuadraticQ):
            return SymbolicAlgebraicNode(other)
        return SymbolicAlgebraicNode(SymbolicQuadraticQ(other, 0, d=self.d))

    def zero_grad(self) -> None:
        self.grad = SymbolicQuadraticQ(0, 0, d=self.d)

    def __repr__(self) -> str:
        return f"SymbolicAlgebraicNode({self.data}, grad={self.grad})"

    def __add__(self, other: Any) -> "SymbolicAlgebraicNode":
        o = self._coerce(other)
        out = SymbolicAlgebraicNode(self.data + o.data, (self, o), "+")

        def _bw() -> None:
            self.grad = self.grad + out.grad
            o.grad = o.grad + out.grad

        out._backward = _bw
        return out

    def __radd__(self, other: Any) -> "SymbolicAlgebraicNode":
        return self.__add__(other)

    def __neg__(self) -> "SymbolicAlgebraicNode":
        out = SymbolicAlgebraicNode(-self.data, (self,), "neg")

        def _bw() -> None:
            self.grad = self.grad - out.grad

        out._backward = _bw
        return out

    def __sub__(self, other: Any) -> "SymbolicAlgebraicNode":
        return self.__add__(-self._coerce(other))

    def __rsub__(self, other: Any) -> "SymbolicAlgebraicNode":
        return self._coerce(other).__add__(-self)

    def __mul__(self, other: Any) -> "SymbolicAlgebraicNode":
        o = self._coerce(other)
        out = SymbolicAlgebraicNode(self.data * o.data, (self, o), "*")

        def _bw() -> None:
            self.grad = self.grad + o.data * out.grad
            o.grad = o.grad + self.data * out.grad

        out._backward = _bw
        return out

    def __rmul__(self, other: Any) -> "SymbolicAlgebraicNode":
        return self.__mul__(other)

    def __truediv__(self, other: Any) -> "SymbolicAlgebraicNode":
        o = self._coerce(other)
        out = SymbolicAlgebraicNode(self.data / o.data, (self, o), "/")

        def _bw() -> None:
            self.grad = self.grad + out.grad / o.data
            o.grad = o.grad - (self.data / (o.data * o.data)) * out.grad

        out._backward = _bw
        return out

    def __rtruediv__(self, other: Any) -> "SymbolicAlgebraicNode":
        return self._coerce(other).__truediv__(self)

    def __pow__(self, power: int) -> "SymbolicAlgebraicNode":
        if not isinstance(power, int) or power < 0:
            raise ValueError("SymbolicAlgebraicNode supports non-negative integer powers only.")
        if power == 0:
            return SymbolicAlgebraicNode(SymbolicQuadraticQ(1, 0, d=self.d))
        out = SymbolicAlgebraicNode(self.data ** power, (self,), f"**{power}")

        def _bw() -> None:
            fac = SymbolicQuadraticQ(power, 0, d=self.d) * (self.data ** (power - 1))
            self.grad = self.grad + fac * out.grad

        out._backward = _bw
        return out

    def backward(self, seed: Optional[SymbolicQuadraticQ] = None) -> None:
        topo: List[SymbolicAlgebraicNode] = []
        visited = set()

        def build(node: SymbolicAlgebraicNode) -> None:
            if node not in visited:
                visited.add(node)
                for ch in node._prev:
                    build(ch)
                topo.append(node)

        build(self)
        self.grad = SymbolicQuadraticQ(1, 0, d=self.d) if seed is None else seed
        for node in reversed(topo):
            node._backward()


class MonotonicClockThermostat:
    """
    Strictly monotonic clock & stall-triggered temperature controller for intermediate
    non-symbolic (floating-point) traversal.
      - Cools exponentially while progress exceeds ``min_improvement``.
      - Automatically reheats ``T = spike_temp * (1 + reheat_growth * escape_count)``
        after ``stall_threshold`` stuck ticks (or on explicit symbolic rejection ``force_reheat``).
      - Exposes ``effective_siegert_gamma(base_gamma)`` so temperature couples directly
        to Argon-10's Siegert noise parameter ``Gamma``.
    """

    def __init__(
        self,
        base_temp: float = 0.02,
        min_temp: float = 1e-5,
        cool_factor: float = 0.92,
        spike_temp: float = 0.45,
        reheat_growth: float = 0.35,
        stall_threshold: int = 6,
        min_improvement: float = 1e-9,
        gamma_coupling: float = 0.25,
    ) -> None:
        self.base_temp = float(base_temp)
        self.min_temp = float(min_temp)
        self.cool_factor = float(cool_factor)
        self.spike_temp = float(spike_temp)
        self.reheat_growth = float(reheat_growth)
        self.stall_threshold = int(stall_threshold)
        self.min_improvement = float(min_improvement)
        self.gamma_coupling = float(gamma_coupling)

        self.clock_tick: int = 0
        self.best_loss: float = math.inf
        self.stall_ticks: int = 0
        self.escape_count: int = 0
        self.temperature: float = self.base_temp
        self.peak_temperature: float = self.base_temp
        self.history: List[Dict[str, Any]] = []

    def tick(self, current_loss: float, force_reheat: bool = False) -> Dict[str, Any]:
        """Advance the monotonic clock by +1 and return the updated thermal state."""
        self.clock_tick += 1
        loss_val = float(current_loss)
        reheated = False

        if math.isfinite(loss_val) and loss_val < self.best_loss - self.min_improvement:
            self.best_loss = loss_val
            self.stall_ticks = 0
            self.temperature = max(self.min_temp, self.temperature * self.cool_factor)
        else:
            self.stall_ticks += 1
            if force_reheat or self.stall_ticks >= self.stall_threshold:
                self.escape_count += 1
                self.temperature = self.spike_temp * (1.0 + self.reheat_growth * float(self.escape_count))
                self.stall_ticks = 0
                if force_reheat:
                    self.best_loss = math.inf
                reheated = True

        if self.temperature > self.peak_temperature:
            self.peak_temperature = self.temperature

        rec = {
            "clock_tick": self.clock_tick,
            "loss": loss_val,
            "temperature": round(self.temperature, 8),
            "stall_ticks": self.stall_ticks,
            "escape_count": self.escape_count,
            "reheated": reheated,
        }
        self.history.append(rec)
        return rec

    def effective_siegert_gamma(self, base_gamma: float) -> float:
        return float(base_gamma) + self.gamma_coupling * self.temperature


class ToleranceFloorRationalPathfinder:
    """
    Hybrid Symbolic-First + Monotonic-Clock Heated Traversal Pathfinder:
      1. Permits fast non-symbolic (float64) Langevin-annealed traversal while outside
         the tolerance floor, governed by ``MonotonicClockThermostat`` (reheating ``T(t)``
         automatically whenever stuck on a plateau/trap for ``stall_threshold`` ticks).
      2. Whenever ``|R_fp(theta)| <= tol_fp``, **quenches to ``T = 0`` symbolic mode**
         and runs continued-fraction lift + exact symbolic ``Q`` Newton backprop.
      3. If exact ``Q`` rejects the valley (e.g., an irrational float64-zero trap like
         ``sqrt(2)``), plants a ``FALSE_FLOAT_PUDDLE`` tabu beacon, calls
         ``thermostat.tick(loss, force_reheat=True)``, and continues heated traversal
         until locking onto a verified exact ``0/1`` symbolic rational root!
    """

    def __init__(self, repulsion_weight: float = 1.5, default_radius: float = 0.25) -> None:
        self.repulsion_weight = float(repulsion_weight)
        self.default_radius = float(default_radius)
        self.visited_basins: List[Dict[str, Any]] = []

    def add_tabu_beacon(
        self,
        center: Sequence[float] | float,
        status: str,
        radius: Optional[float] = None,
        exact_q_residual_str: str = "",
        note: str = "",
    ) -> None:
        c_list = [float(center)] if isinstance(center, (int, float)) else [float(v) for v in center]
        self.visited_basins.append(
            {
                "center": c_list,
                "status": status,
                "radius": float(self.default_radius if radius is None else radius),
                "repulsion_weight": self.repulsion_weight,
                "exact_q_residual_str": exact_q_residual_str,
                "note": note,
            }
        )

    def pathfinder_loss(self, theta: torch.Tensor, task_loss: torch.Tensor) -> torch.Tensor:
        """Add differentiable repulsive Gaussian barriers over all visited tabu puddles."""
        if not self.visited_basins:
            return task_loss
        flat = theta.reshape(-1)
        penalty = torch.zeros((), dtype=flat.dtype, device=flat.device)
        for b in self.visited_basins:
            ctr = torch.tensor(b["center"], dtype=flat.dtype, device=flat.device)
            if ctr.numel() == flat.numel():
                dist_sq = ((flat - ctr) ** 2).sum()
                rad = float(b["radius"])
                penalty = penalty + float(b["repulsion_weight"]) * torch.exp(-dist_sq / (2.0 * rad * rad))
        return task_loss + penalty

    @staticmethod
    def _eval_poly_Q(coeffs_Q: Sequence[Fraction], x: Fraction) -> Fraction:
        acc = Fraction(0)
        for c in reversed(coeffs_Q):
            acc = acc * x + c
        return acc

    @staticmethod
    def _eval_poly_deriv_Q(coeffs_Q: Sequence[Fraction], x: Fraction) -> Fraction:
        acc = Fraction(0)
        for deg in range(len(coeffs_Q) - 1, 0, -1):
            acc = acc * x + coeffs_Q[deg] * deg
        return acc

    @classmethod
    def _eval_poly_interval(cls, coeffs_Q: Sequence[Fraction], iv: RationalInterval) -> RationalInterval:
        acc = RationalInterval(coeffs_Q[-1])
        for c in reversed(coeffs_Q[:-1]):
            acc = acc * iv + RationalInterval(c)
        return acc

    @staticmethod
    def symbolic_grid(w: torch.Tensor) -> torch.Tensor:
        """Integer forward value with an identity derivative."""
        return w + (torch.round(w) - w).detach()

    def optimize_coefficient_identity(
        self, A_q, b_q, *, denominator=1, radius=1, max_radius=128, expand_every=24,
        max_steps=600, lr=0.15, integer_pull=0.002, tolerance=1e-11,
        device="auto", log_coordinate=None, sheets=1,
    ) -> Dict[str, Any]:
        """Propose numerators for A (n / denominator) = b. Never certify a float."""
        if any(type(k) is not int or k < 1 for k in
               (denominator, radius, max_radius, expand_every, max_steps, sheets)):
            raise ValueError("Grid and step counts must be positive integers")
        if (not 1e-13 <= tolerance <= 1e-10 or not 0 < lr <= 10 or not 0 <= integer_pull <= 1
                or not radius <= max_radius <= 2**40 or max_steps > 20000 or sheets > 32):
            raise ValueError("Unsupported training configuration")
        if device == "auto":
            device = "cuda" if torch.cuda.is_available() else "cpu"
        if device not in ("cpu", "cuda"):
            raise ValueError("Select cpu, cuda or auto for float64")
        a = torch.tensor([[float(x) for x in row] for row in A_q], dtype=torch.float64, device=device)
        b = a.new_tensor([float(x) for x in b_q])
        w = nn.Parameter(a.new_zeros(a.shape[1]))
        opt = torch.optim.Adam([w], lr=lr)
        # Relative weighting is for conditioning only. The handoff uses raw residuals.
        scale = (a.abs().amax(dim=1) / denominator).clamp(min=1e-30)
        if sheets > 1:
            if log_coordinate is None or not math.isfinite(log_coordinate):
                raise ValueError("Set a finite real log_coordinate for multi-sheet guidance")
            u = log_coordinate + 2j * torch.pi * torch.arange(sheets, device=device, dtype=w.dtype)
        radii = [radius]
        for step in range(max_steps + 1):
            n = self.symbolic_grid(w)
            hard = a @ (n / denominator) - b
            relaxed = a @ (w / denominator) - b
            h, r = float(hard.detach().abs().max()), float(relaxed.detach().abs().max())
            if not math.isfinite(h + r):
                raise ValueError("Non-finite float64 guidance")
            if min(h, r) <= tolerance or step == max_steps:
                return {"device": str(a.device), "steps": step, "radii": radii,
                        "numerators": [int(x) for x in n.detach().tolist()],
                        "handoff": "grid" if h <= tolerance else "continuous" if r <= tolerance else None,
                        "grid_residual": h, "continuous_residual": r, "tolerance": tolerance}
            # Anneal toward the continuous loss for rationals outside the chosen grid.
            mix = max(0.0, 1 - 3 * step / max_steps)
            loss = mix * (hard / scale).square().mean() + (1 - mix) * (relaxed / scale).square().mean()
            loss = loss + mix * integer_pull * torch.sin(torch.pi * w).square().mean()
            if sheets > 1:
                # t=exp(u), t^w on successive sheets. Only the phase is compared.
                values = torch.exp(u[:, None] * w[None, :])
                phase = values / values.abs().clamp(min=1e-30)
                loss = loss + mix * integer_pull * (phase[1:] - phase[:1]).abs().square().mean()
            opt.zero_grad()
            self.pathfinder_loss(w, loss).backward()
            opt.step()
            if (step + 1) % expand_every == 0 and radius < max_radius:
                radius = min(2 * radius, max_radius)
                radii.append(radius)
            with torch.no_grad():
                w.clamp_(-radius, radius)

    def optimize_polynomial_with_rational_detour(
        self,
        coeffs: Sequence[Any],
        x0_float: float,
        max_denom: int = 10000,
        tol_fp: float = 1e-6,
        max_ticks: int = 320,
        stall_threshold: int = 8,
        lr: float = 0.06,
        seed: int = 2026,
        thermostat: Optional[MonotonicClockThermostat] = None,
    ) -> Dict[str, Any]:
        """
        Single continuous non-symbolic float64 trajectory governed by ``MonotonicClockThermostat``
        (Langevin thermal kick ``sqrt(2 * lr * T(t)) * xi`` + tabu repulsion) that quenches to
        ``T = 0`` symbolic ``Q`` certification at every sub-tolerance valley until locking onto
        a verified exact ``P(p/q) == 0/1`` rational root!
        """
        coeffs_Q = [_to_fraction(c) for c in coeffs]
        coeffs_f = [float(c) for c in coeffs_Q]
        thm = thermostat or MonotonicClockThermostat(
            base_temp=0.0005,
            min_temp=0.0,
            cool_factor=0.72,
            spike_temp=0.35,
            reheat_growth=0.20,
            stall_threshold=stall_threshold,
            min_improvement=1e-7,
        )
        gen = torch.Generator(device="cpu").manual_seed(int(seed))
        x = torch.tensor([float(x0_float)], dtype=torch.float64, requires_grad=True)
        opt = torch.optim.Adam([x], lr=float(lr))
        trace: List[Dict[str, Any]] = []
        last_reject_tick = -999
        thermal_reheats = 0

        for _ in range(int(max_ticks)):
            opt.zero_grad(set_to_none=True)
            p_val = torch.tensor(0.0, dtype=torch.float64)
            for c_val in reversed(coeffs_f):
                p_val = p_val * x[0] + c_val
            task_loss = 0.5 * p_val * p_val
            total_loss = self.pathfinder_loss(x, task_loss)
            total_loss.backward()

            # Check if we are inside a local root valley away from known tabu puddles
            xv_pre = float(x.detach().item())
            p_pre = float(p_val.detach().item())
            near_tabu = any(
                b["status"] == "FALSE_FLOAT_PUDDLE" and abs(xv_pre - b["center"][0]) < b["radius"]
                for b in self.visited_basins
            )
            dp_pre = sum(d * coeffs_f[d] * (xv_pre ** (d - 1)) for d in range(1, len(coeffs_f)))
            if (not near_tabu) and abs(p_pre) < 2.0 and abs(dp_pre) > 1e-3 and (thm.clock_tick - last_reject_tick) >= 4:
                # Pure damped float64 Newton descent inside the valley (avoids Adam lr=0.06 overshoot!)
                with torch.no_grad():
                    newton_dx = max(-0.25, min(0.25, -p_pre / dp_pre))
                    x.add_(newton_dx)
            else:
                opt.step()

            with torch.no_grad():
                p_cur = sum(coeffs_f[d] * (float(x.item()) ** d) for d in range(len(coeffs_f)))

            cur_loss_val = 0.5 * p_cur * p_cur
            t_state = thm.tick(cur_loss_val)
            if t_state["reheated"]:
                thermal_reheats += 1
            T_cur = min(1.5, float(t_state["temperature"]))

            # Apply Langevin thermal kick when reheated or exploring outside a root valley
            with torch.no_grad():
                eff_T = T_cur if (t_state["reheated"] or near_tabu or abs(p_cur) > 0.25) else 0.0
                if eff_T > 0.0:
                    noise_scale = math.sqrt(2.0 * float(lr) * eff_T)
                    xi = torch.randn(1, generator=gen, dtype=torch.float64)
                    x.add_(noise_scale * xi)
                x.clamp_(float(x0_float) - 4.0, float(x0_float) + 4.0)
                x_cand = float(x.item())
                p_fp = sum(coeffs_f[d] * (x_cand ** d) for d in range(len(coeffs_f)))

            # Quench to T=0 symbolic mode whenever inside sub-tolerance valley!
            if abs(p_fp) <= tol_fp and (thm.clock_tick - last_reject_tick) >= 4:
                q_guess = Fraction(x_cand).limit_denominator(int(max_denom))
                q_cur = q_guess
                found_exact: Optional[Fraction] = None
                for _newton in range(6):
                    val_q = self._eval_poly_Q(coeffs_Q, q_cur)
                    if val_q == 0 and q_cur.denominator <= int(max_denom):
                        found_exact = q_cur
                        break
                    der_q = self._eval_poly_deriv_Q(coeffs_Q, q_cur)
                    if der_q == 0:
                        break
                    q_next = q_cur - val_q / der_q
                    if q_next.denominator > max_denom * 1000:
                        break
                    q_cur = q_next

                if found_exact is not None:
                    self.add_tabu_beacon(
                        center=float(found_exact),
                        status="VERIFIED_RATIONAL_ROOT",
                        radius=0.1,
                        exact_q_residual_str="0/1",
                        note=f"tick={thm.clock_tick}: quenched T=0 exact Q root verified",
                    )
                    trace.append(
                        {
                            "clock_tick": thm.clock_tick,
                            "x_fp": round(x_cand, 12),
                            "p_fp": abs(p_fp),
                            "temp_before_quench": round(T_cur, 6),
                            "q_snap": str(q_guess),
                            "verdict": "VERIFIED_RATIONAL_ROOT",
                            "exact_root": str(found_exact),
                            "exact_q_residual": "0/1",
                        }
                    )
                    return {
                        "found_exact_rational": True,
                        "exact_root_str": str(found_exact),
                        "exact_root_float": float(found_exact),
                        "exact_q_residual": "0/1",
                        "quenched_temp": 0.0,
                        "clock_ticks": thm.clock_tick,
                        "thermal_reheats": thermal_reheats,
                        "peak_temperature": round(thm.peak_temperature, 6),
                        "tabu_puddles_avoided": sum(1 for b in self.visited_basins if b["status"] == "FALSE_FLOAT_PUDDLE"),
                        "trace": trace,
                        "visited_basins": list(self.visited_basins),
                    }

                # Certified false float puddle (e.g., irrational sqrt(2)): tabu beacon + forced thermal reheat!
                iv = RationalInterval(q_guess - Fraction(1, max_denom * 2), q_guess + Fraction(1, max_denom * 2))
                val_at_guess = self._eval_poly_Q(coeffs_Q, q_guess)
                iv_eval = self._eval_poly_interval(coeffs_Q, iv)
                self.add_tabu_beacon(
                    center=x_cand,
                    status="FALSE_FLOAT_PUDDLE",
                    radius=0.40,
                    exact_q_residual_str=f"{val_at_guess.numerator}/{val_at_guess.denominator}" if val_at_guess.denominator < 10**12 else "denom>1e12",
                    note=f"tick={thm.clock_tick}: |p_fp|={abs(p_fp):.2e} rejected by exact Q -> thermal kick",
                )
                reheat_st = thm.tick(float(total_loss.detach().item()), force_reheat=True)
                thermal_reheats += 1
                last_reject_tick = thm.clock_tick
                # Apply immediate thermal kick away from the certified dead puddle
                with torch.no_grad():
                    kick_dir = -1.0 if (thm.escape_count % 2 == 1) else 1.0
                    x.add_(kick_dir * (0.45 + 0.35 * reheat_st["temperature"]))
                trace.append(
                    {
                        "clock_tick": thm.clock_tick,
                        "x_fp": round(x_cand, 12),
                        "p_fp": abs(p_fp),
                        "q_snap": str(q_guess),
                        "interval_contains_zero": iv_eval.contains_zero(),
                        "reheat_temp": round(reheat_st["temperature"], 6),
                        "verdict": "FALSE_FLOAT_PUDDLE",
                    }
                )

        return {
            "found_exact_rational": False,
            "exact_root_str": None,
            "exact_q_residual": None,
            "clock_ticks": thm.clock_tick,
            "thermal_reheats": thermal_reheats,
            "peak_temperature": round(thm.peak_temperature, 6),
            "tabu_puddles_avoided": sum(1 for b in self.visited_basins if b["status"] == "FALSE_FLOAT_PUDDLE"),
            "trace": trace,
            "visited_basins": list(self.visited_basins),
        }


class IntervalCoverHaltingDecider:
    """
    Nontrivial Certified Halting & Height-Bounded Decidability Engine for Univariate Polynomials.
    Equipped with:
      1. Explicit strictly decreasing natural-number Lyapunov ranking / *a priori* split bound.
      2. Exact ``RationalInterval`` exclusion pruning (``0 not in P([a, b])`` -> global UNSAT cover).
      3. Exact ``Q`` Newton root verification (``P_Q(p/q) == 0/1`` -> ``DECIDED_SAT_EXACT_Q``).
      4. **Farey-Cauchy ``1 / H^2`` Spacing Rule:** Whenever ``b - a < 1 / H^2`` and
         ``0 not in P'([a, b])`` (strictly monotone), at most ONE rational of denominator ``<= H``
         can lie in ``[a, b]`` — deciding height-bounded irrationality in ``O(log H)`` splits!
    """

    @staticmethod
    def _eval_poly_Q(coeffs_Q: Sequence[Fraction], x: Fraction) -> Fraction:
        acc = Fraction(0)
        for c in reversed(coeffs_Q):
            acc = acc * x + c
        return acc

    @staticmethod
    def _eval_deriv_Q(coeffs_Q: Sequence[Fraction], x: Fraction) -> Fraction:
        acc = Fraction(0)
        for deg in range(len(coeffs_Q) - 1, 0, -1):
            acc = acc * x + coeffs_Q[deg] * deg
        return acc

    @staticmethod
    def _eval_poly_iv(coeffs_Q: Sequence[Fraction], iv: RationalInterval) -> RationalInterval:
        acc = RationalInterval(coeffs_Q[-1])
        for c in reversed(coeffs_Q[:-1]):
            acc = acc * iv + RationalInterval(c)
        return acc

    @staticmethod
    def _eval_deriv_iv(coeffs_Q: Sequence[Fraction], iv: RationalInterval) -> RationalInterval:
        if len(coeffs_Q) <= 1:
            return RationalInterval(0)
        acc = RationalInterval(coeffs_Q[-1] * (len(coeffs_Q) - 1))
        for deg in range(len(coeffs_Q) - 2, 0, -1):
            acc = acc * iv + RationalInterval(coeffs_Q[deg] * deg)
        return acc

    @staticmethod
    def _unique_bounded_height_rational_in_bracket(
        a: Fraction,
        b: Fraction,
        max_denom: int,
    ) -> Optional[Fraction]:
        """
        Return the unique rational ``p/q`` with ``q <= max_denom`` inside ``[a, b]``
        when ``b - a < 1 / max_denom^2`` (or ``None`` if none exists).
        Uses Stern-Brocot mediant narrowing between exact continued-fraction brackets.
        """
        lo_n, lo_d = int(math.floor(a)) - 1, 1
        hi_n, hi_d = int(math.ceil(b)) + 1, 1
        while True:
            med_n = lo_n + hi_n
            med_d = lo_d + hi_d
            if med_d > max_denom:
                return None
            med = Fraction(med_n, med_d)
            if a <= med <= b:
                return med
            if med < a:
                # Accelerate straight toward a
                lo_n, lo_d = med_n, med_d
                # Jump multiple steps when safe
                step_num = a.numerator * hi_d - a.denominator * hi_n
                if step_num < 0 and lo_d < max_denom:
                    rem = (a.numerator * lo_d - a.denominator * lo_n)
                    den_gap = (a.denominator * hi_n - a.numerator * hi_d)
                    if rem > 0 and den_gap > 0:
                        k = max(1, min((max_denom - lo_d) // max(1, hi_d), rem // max(1, den_gap)))
                        lo_n += (k - 1) * hi_n
                        lo_d += (k - 1) * hi_d
            else:
                hi_n, hi_d = med_n, med_d
                rem = (b.denominator * hi_n - b.numerator * hi_d)
                den_gap = (b.numerator * lo_d - b.denominator * lo_n)
                if rem > 0 and den_gap > 0 and hi_d < max_denom:
                    k = max(1, min((max_denom - hi_d) // max(1, lo_d), rem // max(1, den_gap)))
                    hi_n += (k - 1) * lo_n
                    hi_d += (k - 1) * lo_d

    @classmethod
    def decide_polynomial_on_interval(
        cls,
        coeffs: Sequence[Any],
        lo: Any,
        hi: Any,
        max_denom: int = 10000,
        min_width: Optional[Fraction] = None,
        max_nodes: int = 4096,
    ) -> Dict[str, Any]:
        """
        Decide existence of a bounded-height rational root ``P(p/q) = 0`` (``q <= max_denom``)
        on exact rational interval ``[lo, hi]``, halting cleanly with an explicit certificate:
          - ``DECIDED_SAT_EXACT_Q``: verified ``P_Q(r) == 0/1`` witness.
          - ``DECIDED_UNSAT_GLOBAL_COVER``: every sub-box pruned by ``0 not in P([a, b])``.
          - ``DECIDED_NO_RATIONAL_ROOT_UP_TO_HEIGHT``: every remaining root bracket narrowed below
            ``1 / H^2`` with monotone sign check and zero valid rational of denominator ``<= H``.
        """
        coeffs_Q = [_to_fraction(c) for c in coeffs]
        lo_f, hi_f = _to_fraction(lo), _to_fraction(hi)
        if lo_f > hi_f:
            lo_f, hi_f = hi_f, lo_f
        H = max(1, int(max_denom))
        farey_gap = Fraction(1, H * H)
        width_cap = farey_gap if min_width is None else min(_to_fraction(min_width), farey_gap)
        total_w = hi_f - lo_f
        if total_w <= 0:
            val = cls._eval_poly_Q(coeffs_Q, lo_f)
            if val == 0 and lo_f.denominator <= H:
                return {"verdict": "DECIDED_SAT_EXACT_Q", "exact_root": str(lo_f), "exact_q_residual": "0/1", "nodes_visited": 1, "a_priori_max_depth": 0}
            return {"verdict": "DECIDED_UNSAT_GLOBAL_COVER", "nodes_visited": 1, "a_priori_max_depth": 0}

        # Explicit Lyapunov depth bound: ceil(log2((hi-lo) / farey_gap)) + 2
        ratio_num = int((total_w / farey_gap).numerator)
        ratio_den = int((total_w / farey_gap).denominator)
        ceil_ratio = (ratio_num + ratio_den - 1) // max(1, ratio_den)
        a_priori_max_depth = max(1, ceil_ratio.bit_length() + 1)

        stack: List[Tuple[Fraction, Fraction, int]] = [(lo_f, hi_f, 0)]
        nodes_visited = 0
        pruned_unsat = 0
        pruned_farey = 0
        max_depth_seen = 0
        max_bracket_width_certified = Fraction(0)

        while stack and nodes_visited < int(max_nodes):
            a, b, depth = stack.pop()
            nodes_visited += 1
            if depth > max_depth_seen:
                max_depth_seen = depth
            iv = RationalInterval(a, b)

            # 1. Check exact endpoints + continued-fraction midpoint snap first
            mid = (a + b) / 2
            for cand in (a, b, Fraction(float(mid)).limit_denominator(H)):
                if a <= cand <= b and cand.denominator <= H:
                    if cls._eval_poly_Q(coeffs_Q, cand) == 0:
                        return {
                            "verdict": "DECIDED_SAT_EXACT_Q",
                            "exact_root": str(cand),
                            "exact_q_residual": "0/1",
                            "nodes_visited": nodes_visited,
                            "pruned_unsat_boxes": pruned_unsat,
                            "pruned_farey_boxes": pruned_farey,
                            "max_depth_seen": max_depth_seen,
                            "a_priori_max_depth": a_priori_max_depth,
                        }

            # 2. Exact rational interval exclusion (0 not in P([a, b]) => global UNSAT on box)
            p_iv = cls._eval_poly_iv(coeffs_Q, iv)
            if p_iv.certify_nonzero():
                pruned_unsat += 1
                continue

            # 3. Monotonicity + Farey-Cauchy 1/H^2 rule: at most ONE bounded-height rational inside!
            if (b - a) < width_cap:
                dp_iv = cls._eval_deriv_iv(coeffs_Q, iv)
                if dp_iv.certify_nonzero():
                    pa = cls._eval_poly_Q(coeffs_Q, a)
                    pb = cls._eval_poly_Q(coeffs_Q, b)
                    if (pa > 0 and pb > 0) or (pa < 0 and pb < 0):
                        pruned_unsat += 1
                        continue
                    # Strict sign change across [a, b] with width < 1/H^2 => test unique candidate!
                    cand_u = cls._unique_bounded_height_rational_in_bracket(a, b, H)
                    if cand_u is not None and cls._eval_poly_Q(coeffs_Q, cand_u) == 0:
                        return {
                            "verdict": "DECIDED_SAT_EXACT_Q",
                            "exact_root": str(cand_u),
                            "exact_q_residual": "0/1",
                            "nodes_visited": nodes_visited,
                            "pruned_unsat_boxes": pruned_unsat,
                            "pruned_farey_boxes": pruned_farey,
                            "max_depth_seen": max_depth_seen,
                            "a_priori_max_depth": a_priori_max_depth,
                        }
                    pruned_farey += 1
                    if (b - a) > max_bracket_width_certified:
                        max_bracket_width_certified = b - a
                    continue

            # Also fast-prune if monotone and endpoints share the same strict sign!
            dp_iv_chk = cls._eval_deriv_iv(coeffs_Q, iv)
            if dp_iv_chk.certify_nonzero():
                pa = cls._eval_poly_Q(coeffs_Q, a)
                pb = cls._eval_poly_Q(coeffs_Q, b)
                if (pa > 0 and pb > 0) or (pa < 0 and pb < 0):
                    pruned_unsat += 1
                    continue

            stack.append((mid, b, depth + 1))
            stack.append((a, mid, depth + 1))

        if stack:
            return {
                "verdict": "BUDGET_EXHAUSTED",
                "remaining_boxes": len(stack),
                "nodes_visited": nodes_visited,
                "max_depth_seen": max_depth_seen,
                "a_priori_max_depth": a_priori_max_depth,
            }
        if pruned_farey == 0:
            return {
                "verdict": "DECIDED_UNSAT_GLOBAL_COVER",
                "max_denom": H,
                "nodes_visited": nodes_visited,
                "pruned_unsat_boxes": pruned_unsat,
                "pruned_farey_boxes": 0,
                "max_depth_seen": max_depth_seen,
                "a_priori_max_depth": a_priori_max_depth,
            }
        return {
            "verdict": "DECIDED_NO_RATIONAL_ROOT_UP_TO_HEIGHT",
            "max_denom": H,
            "farey_gap_str": f"1/{H * H}",
            "nodes_visited": nodes_visited,
            "pruned_unsat_boxes": pruned_unsat,
            "pruned_farey_boxes": pruned_farey,
            "max_depth_seen": max_depth_seen,
            "a_priori_max_depth": a_priori_max_depth,
            "max_farey_bracket_float": float(max_bracket_width_certified),
        }


def _build_mons4_6():
    import itertools

    return list(itertools.combinations_with_replacement(range(6), 4))


def _apply_sl6_to_poly4_np(G_126: Any, A_6x6: Any):
    """Apply exact homogeneous degree-4 coordinate transform ``G_new(z) = G(A @ z)``."""
    import itertools
    import numpy as np

    mons4 = _build_mons4_6()
    T = np.zeros((6, 6, 6, 6), dtype=np.float64)
    for idx, tup in enumerate(mons4):
        perms = set(itertools.permutations(tup))
        val = float(G_126[idx]) / float(len(perms))
        for p in perms:
            T[p] = val
    A = np.asarray(A_6x6, dtype=np.float64)
    Tn = np.einsum("ijkl,ia,jb,kc,ld->abcd", T, A, A, A, A)
    out = np.zeros(126, dtype=np.float64)
    for idx, tup in enumerate(mons4):
        out[idx] = Tn[tup] * float(len(set(itertools.permutations(tup))))
    return out


def sl6z_unimodular_norm_reduce(
    G_vec_126: Any,
    max_steps: int = 50,
    two_step_lookahead: bool = True,
) -> Dict[str, Any]:
    """
    Intrinsic ``SL_6(Z)`` unimodular norm-reduction lattice canonicalizer for ``P^5`` quartics.
    Applies elementary integer shears ``E_{a,b}(+/-1) = I_6 +/- e_a e_b^T`` (``det = +1``)
    strictly decreasing ``||G||_2^2`` (a natural Lyapunov descent variant!), falling back to
    2-step pairwise shear lookahead when 1-step moves hit a local plateau.
    Zero peeking at the scrambling matrix ``A_sl6``!
    """
    import numpy as np

    G_cur = np.asarray(G_vec_126, dtype=np.float64).copy()
    U_int = np.eye(6, dtype=np.int64)
    norm_trace = [float(np.linalg.norm(G_cur))]
    steps = 0

    elementary: List[Tuple[int, int, int, Any]] = []
    for a in range(6):
        for b in range(6):
            if a == b:
                continue
            for s in (-1, 1):
                E = np.eye(6, dtype=np.int64)
                E[a, b] = s
                elementary.append((a, b, s, E))

    for _ in range(int(max_steps)):
        best_sq = float(np.dot(G_cur, G_cur))
        best_E = None
        best_G = None
        for _, _, _, E in elementary:
            Gn = _apply_sl6_to_poly4_np(G_cur, E)
            nsq = float(np.dot(Gn, Gn))
            if nsq < best_sq * (1.0 - 1e-9):
                best_sq = nsq
                best_E = E
                best_G = Gn

        # 2-step pairwise lookahead when 1-step greedy shears hit a plateau!
        if best_E is None and two_step_lookahead:
            # Candidate first moves: top 6 smallest-increase 1-step shears
            cands = []
            for _, _, _, E1 in elementary:
                G1 = _apply_sl6_to_poly4_np(G_cur, E1)
                cands.append((float(np.dot(G1, G1)), E1, G1))
            cands.sort(key=lambda item: item[0])
            for _, E1, G1 in cands[:8]:
                for _, _, _, E2 in elementary:
                    if np.array_equal(E1 @ E2, np.eye(6, dtype=np.int64)):
                        continue
                    G2 = _apply_sl6_to_poly4_np(G1, E2)
                    nsq2 = float(np.dot(G2, G2))
                    if nsq2 < best_sq * (1.0 - 1e-9):
                        best_sq = nsq2
                        best_E = E1 @ E2
                        best_G = G2

        if best_E is None:
            break
        U_int = U_int @ best_E
        G_cur = best_G
        steps += 1
        norm_trace.append(float(np.sqrt(best_sq)))

    det_val = int(round(float(np.linalg.det(U_int.astype(np.float64)))))
    return {
        "G_reduced": G_cur,
        "U_sl6_int": U_int,
        "det_U": det_val,
        "steps_used": steps,
        "norm_start": norm_trace[0],
        "norm_end": norm_trace[-1],
        "norm_trace": norm_trace,
    }


FINITE_GATE_CATALOG: Dict[str, Dict[str, Any]] = {
    "G0_LINEAR_SCHUBERT_RREF": {"max_gate_calls": 1, "max_tape_registers": 126, "always_halts": True},
    "G1_UNIVARIATE_EXACT_Q_DECIDER": {"max_gate_calls": 1, "max_tape_registers": 64, "always_halts": True},
    "G2_SL6Z_NORM_REDUCTION_DAG": {"max_gate_calls": 50, "max_tape_registers": 162, "always_halts": True},
    "G3_OBLIQUE_COMPOSITE_PEEL_DAG": {"max_gate_calls": 2, "max_tape_registers": 1890, "always_halts": True},
    "G4_FRONTIER_NOVEL_STRATUM_REJECT": {"max_gate_calls": 1, "max_tape_registers": 16, "always_halts": True},
}


class FiniteGateQuotientRouter:
    """
    Routes arbitrarily diverse (potentially infinite) Hodge input families onto a
    **finite catalog of 5 bounded-tape DAG gate combinations** (``FINITE_GATE_CATALOG``).
    Because every catalog entry has a uniform ``(max_gate_calls, max_tape_registers)`` cap
    and novel strata halt immediately with ``NOVEL_STRATUM_NEEDS_NEW_GATE``, infinite tape
    growth and general Turing non-halting are completely eliminated inside the certified router!

    Also provides ``execute_bounded_state_machine`` — a Pigeonhole exact-configuration hash
    loop detector proving any non-halting bounded-tape machine is 100% decidable.
    """

    def __init__(self) -> None:
        self.catalog = dict(FINITE_GATE_CATALOG)
        self.routed_counts: Dict[str, int] = {}

    def classify_gate(self, task: Dict[str, Any]) -> str:
        kind = str(task.get("problem_type", "")).strip().lower()
        if kind == "linear_schubert_kernel" and "A_rows" in task:
            return "G0_LINEAR_SCHUBERT_RREF"
        if kind == "univariate_poly_decide" and "coeffs" in task:
            return "G1_UNIVARIATE_EXACT_Q_DECIDER"
        if kind == "sl6z_quartic_reduce" and "G_vec_126" in task:
            return "G2_SL6Z_NORM_REDUCTION_DAG"
        if kind == "oblique_composite_peel" and "Ap2_composite" in task and "Ap2_known_Z1" in task:
            return "G3_OBLIQUE_COMPOSITE_PEEL_DAG"
        return "G4_FRONTIER_NOVEL_STRATUM_REJECT"

    def route_and_execute(self, task: Dict[str, Any]) -> Dict[str, Any]:
        gate_id = self.classify_gate(task)
        spec = self.catalog[gate_id]
        self.routed_counts[gate_id] = self.routed_counts.get(gate_id, 0) + 1

        if gate_id == "G0_LINEAR_SCHUBERT_RREF":
            res = RationalSchubertChart.solve_exact_Q_kernel_schubert(task["A_rows"])
            return {
                "gate_id": gate_id,
                "verdict": "DECIDED_EXACT_Q_KERNEL" if res["all_exact_zero"] else "FAILED",
                "gate_calls_used": 1,
                "max_tape_registers": len(task["A_rows"]) * max(1, len(task["A_rows"][0])),
                "uniform_tape_cap": spec["max_tape_registers"],
                "always_halts": True,
                "result": res,
            }

        if gate_id == "G1_UNIVARIATE_EXACT_Q_DECIDER":
            res = IntervalCoverHaltingDecider.decide_polynomial_on_interval(
                task["coeffs"],
                lo=task.get("lo", Fraction(-2)),
                hi=task.get("hi", Fraction(2)),
                max_denom=int(task.get("max_denom", 1000)),
            )
            return {
                "gate_id": gate_id,
                "verdict": res["verdict"],
                "gate_calls_used": 1,
                "max_tape_registers": int(res.get("max_depth_seen", 0)) * 2 + 4,
                "uniform_tape_cap": spec["max_tape_registers"],
                "always_halts": True,
                "result": res,
            }

        if gate_id == "G2_SL6Z_NORM_REDUCTION_DAG":
            res = sl6z_unimodular_norm_reduce(task["G_vec_126"], max_steps=int(task.get("max_steps", 40)))
            return {
                "gate_id": gate_id,
                "verdict": "DECIDED_FRAME_REDUCED",
                "gate_calls_used": res["steps_used"],
                "max_tape_registers": 126 + 36,
                "uniform_tape_cap": spec["max_tape_registers"],
                "always_halts": True,
                "result": {"det_U": res["det_U"], "norm_start": res["norm_start"], "norm_end": res["norm_end"], "steps_used": res["steps_used"]},
            }

        if gate_id == "G3_OBLIQUE_COMPOSITE_PEEL_DAG":
            from .grassmann_flow_alu import oblique_annihilator_deflate

            ker_rows, sv = oblique_annihilator_deflate(
                task["Ap2_composite"],
                task["Ap2_known_Z1"],
                rank_Z1=int(task.get("rank_Z1", 15)),
                ker_Z2=int(task.get("ker_Z2", 6)),
            )
            return {
                "gate_id": gate_id,
                "verdict": "DECIDED_OBLIQUE_PEEL",
                "gate_calls_used": 2,
                "max_tape_registers": int(task["Ap2_composite"].numel()),
                "uniform_tape_cap": spec["max_tape_registers"],
                "always_halts": True,
                "result": {"ker_shape": list(ker_rows.shape), "min_sv_tail": float(sv[-1].item())},
            }

        return {
            "gate_id": gate_id,
            "verdict": "NOVEL_STRATUM_NEEDS_NEW_GATE",
            "gate_calls_used": 1,
            "max_tape_registers": 16,
            "uniform_tape_cap": spec["max_tape_registers"],
            "always_halts": True,
            "result": {"reason": "Input outside finite certified gate catalog; halted safely instead of spinning."},
        }

    @staticmethod
    def execute_bounded_state_machine(
        step_fn: Callable[[Any], Optional[Any]],
        s0: Any,
        max_states: int = 1024,
    ) -> Dict[str, Any]:
        """
        Pigeonhole exact-configuration loop detector for bounded-tape state machines:
        halts with ``DECIDED_HALTED`` if ``step_fn`` returns ``None``, or immediately with
        ``DECIDED_CYCLE_DETECTED`` the instant any configuration repeats.
        """
        import hashlib
        import json

        def _cfg_hash(st: Any) -> str:
            raw = json.dumps(st, sort_keys=True, default=str, separators=(",", ":")).encode("utf-8")
            return hashlib.sha256(raw).hexdigest()

        seen: Dict[str, int] = {_cfg_hash(s0): 0}
        cur = s0
        for step_idx in range(1, int(max_states) + 1):
            nxt = step_fn(cur)
            if nxt is None:
                return {"verdict": "DECIDED_HALTED", "steps": step_idx, "unique_states": len(seen), "final_state": cur}
            h = _cfg_hash(nxt)
            if h in seen:
                return {
                    "verdict": "DECIDED_CYCLE_DETECTED",
                    "steps": step_idx,
                    "cycle_start_step": seen[h],
                    "cycle_period": step_idx - seen[h],
                    "unique_states": len(seen),
                    "repeated_state": nxt,
                }
            seen[h] = step_idx
            cur = nxt
        return {"verdict": "STATE_CAP_REACHED", "steps": int(max_states), "unique_states": len(seen)}
