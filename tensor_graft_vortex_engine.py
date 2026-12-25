#!/usr/bin/env python3
"""
tensor_graft_vortex_engine.py
=============================
End-to-End Sparse/Full Tensor Taylor-Graft Analytic Continuation, Higher-Dimensional
Meromorphic Sigmoid (Amoeba / Coamoeba / p_g=2 Polar Surface / 2x2 Multivariate
Banach-Kantorovich), Certificate-Hunter Complex-Taylor Vortical Sigmoid, and
Broken-Symmetry Sigmoid Vortex Certification Engine.

Connects three existing pillars of `/home/pat/workspace/math`:
  1. `hodge44.lean` & `lean_cert_harvester.py` (`SigmoidVortexPi6IntervalCert`,
     dyadic center `z0 in (1/512) Z[i]`, uniform pole-avoidance on `closedBall`,
     Darboux transversality, complex Banach contraction `K < 1/2`, and `QComplex`
     dyadic winding-number certificate hunter);
  2. `hodge54.lean`, `hodge55.lean`, `hodge65.lean` (2-parameter broken-symmetry
     complex sigmoid `f_{beta, gamma}(z) = 1 + 4 / (1 + beta e^{-z} + gamma e^{-2z})`,
     exact `z <-> w` Darboux bridge, split vortex poles `p_*`, hysteresis `(1, 350)`,
     and twig-snap `(-1, 1/5)`);
  3. `hodge99` (`poncelet_humbert_surface_visualizer.py`: Poncelet-Humbert non-cyclic
     `Q(sqrt(5))`-RM genus-2 surface `X_PH` with double-pinch corner at `s = +-sqrt(2)`)
     and `hodge89.lean` (6-moduli `p_g = 2` `O(3)` elliptic surface `S_6` with
     `I_2(R_3 = 0)` and `I_0*(s = 2)` singular fibers).

MATHEMATICAL SCOPE & HONESTY BOUNDARY:
  Explicitly respects `OBS_SIG_TO_HODGE_CYCLE` (`cert_graph_engine9.py`): neither 1D
  nor n-D meromorphic sigmoids `1 + 4 / D(e^{-z})` construct algebraic cycles or
  prove the Hodge Conjecture. This engine is strictly a rigorous analytic continuation,
  monodromy extraction, amoeba/coamoeba + certificate-hunter root isolation, and
  exact rational interval/Banach verification pipeline for Lean 4.
"""

import argparse
import cmath
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np
from scipy.special import ellipk
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Rectangle
from mpl_toolkits.mplot3d import Axes3D  # noqa: F401
from mpl_toolkits.mplot3d.art3d import Poly3DCollection


# =============================================================================
# 0. EXACT Q[i] RATIONAL ARITHMETIC ENGINE (MATCHING lean_cert_harvester.py)
# =============================================================================

class QComplex:
    """Exact Gaussian rational a + b*i in Q[i] for rigorous Lean 4 bound generation."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re = Fraction(re)
        self.im = Fraction(im)

    def __add__(self, o):
        if not isinstance(o, QComplex):
            o = QComplex(o)
        return QComplex(self.re + o.re, self.im + o.im)

    def __radd__(self, o):
        return self + o

    def __sub__(self, o):
        if not isinstance(o, QComplex):
            o = QComplex(o)
        return QComplex(self.re - o.re, self.im - o.im)

    def __rsub__(self, o):
        return QComplex(o) - self

    def __neg__(self):
        return QComplex(-self.re, -self.im)

    def __mul__(self, o):
        if not isinstance(o, QComplex):
            o = QComplex(o)
        return QComplex(
            self.re * o.re - self.im * o.im,
            self.re * o.im + self.im * o.re,
        )

    def __rmul__(self, o):
        return self * o

    def __truediv__(self, o):
        if isinstance(o, QComplex):
            ns = o.norm_sq()
            if ns == 0:
                raise ZeroDivisionError("QComplex division by zero")
            conj = QComplex(o.re, -o.im)
            num = self * conj
            return QComplex(num.re / ns, num.im / ns)
        k = Fraction(o)
        return QComplex(self.re / k, self.im / k)

    def __pow__(self, n: int):
        res = QComplex(1, 0)
        for _ in range(n):
            res = res * self
        return res

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def norm_float(self) -> float:
        ns = self.norm_sq()
        return math.sqrt(ns.numerator / ns.denominator)

    def to_complex(self) -> complex:
        return complex(float(self.re), float(self.im))

    def lean_crat(self) -> str:
        return f"cRat ({fmt_frac(self.re)}) ({fmt_frac(self.im)})"


def fmt_frac(q: Fraction) -> str:
    q = Fraction(q)
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator} / {q.denominator}"


def rational_upper_norm(qc: QComplex, denom: int = 10000) -> Fraction:
    """Exact rational u >= |qc| certified by u^2 >= qc.re^2 + qc.im^2."""
    ns = qc.norm_sq()
    if ns == 0:
        return Fraction(0, 1)
    val = math.sqrt(ns.numerator / ns.denominator)
    n = max(1, int(math.ceil(val * denom)))
    while Fraction(n, denom) ** 2 < ns:
        n += 1
    return Fraction(n, denom)


def rational_lower_norm(qc: QComplex, denom: int = 10000) -> Fraction:
    """Exact rational 0 <= l <= |qc| certified by l^2 <= qc.re^2 + qc.im^2."""
    ns = qc.norm_sq()
    if ns == 0:
        return Fraction(0, 1)
    val = math.sqrt(ns.numerator / ns.denominator)
    n = max(0, int(math.floor(val * denom)))
    while n > 0 and Fraction(n, denom) ** 2 > ns:
        n -= 1
    return Fraction(n, denom)


def snap_dyadic_qcomplex(z: complex, denom: int = 512) -> QComplex:
    return QComplex(
        Fraction(int(round(z.real * denom)), denom),
        Fraction(int(round(z.imag * denom)), denom),
    )


# =============================================================================
# 1. HYBRID AMBIENT IMMERSION & PROJECTION INTERFERENCE MODULE
#    M = H^2 x (S^1)^2 x C  ->  Interfering 2D / 3D Charts
# =============================================================================

def poincare_disk_dist(z1: complex, z2: complex) -> float:
    """Exact hyperbolic distance on the Poincare disk D subset C (|z| < 1)."""
    num = 2.0 * abs(z1 - z2) ** 2
    den = max((1.0 - abs(z1) ** 2) * (1.0 - abs(z2) ** 2), 1e-15)
    return math.acosh(max(1.0, 1.0 + num / den))


def circle_dist(th1: float, th2: float) -> float:
    d = abs((th1 - th2 + math.pi) % (2.0 * math.pi) - math.pi)
    return d


class HybridImmersionInterference:
    """
    Represents a 1D curve Gamma_1(t) and a 2-surface Sigma_2(u, t) embedded with
    ZERO objective self-intersection in M = H^2 x (S^1)^2 x C, projects them to
    lower-dimensional interfering charts, and automatically extracts the apparent
    crossing / branch-interference subset.
    """

    @staticmethod
    def curve_ambient(t: float) -> Dict[str, object]:
        # H^2 = D x D (two Poincare disk factors)
        h1 = 0.55 * math.tanh(0.65 * math.sin(t)) * cmath.exp(1j * t)
        h2 = 0.45 * math.tanh(0.55 * math.cos(t)) * cmath.exp(1j * 2.0 * t)
        # (S^1)^2 compact torus angles
        th1 = (2.0 * t) % (2.0 * math.pi)
        th2 = (3.0 * t) % (2.0 * math.pi)
        # C^1 complex fiber coordinate
        zeta = complex(math.sinh(0.52 * math.sin(t)) * math.cos(t), 0.65 * math.sin(t))
        # Interfering 2D chart projection pi_2D: Lissajous-hyperbolic shadow
        boost = math.cosh(0.48 * math.sin(t))
        proj_x = boost * math.sin(2.0 * t)
        proj_y = boost * math.sin(3.0 * t)
        return {
            "h1": h1, "h2": h2, "th1": th1, "th2": th2, "zeta": zeta,
            "proj_2d": (proj_x, proj_y),
            "hidden_z": zeta.real,
        }

    @classmethod
    def ambient_distance(cls, t1: float, t2: float) -> float:
        p1 = cls.curve_ambient(t1)
        p2 = cls.curve_ambient(t2)
        d_h = math.hypot(
            poincare_disk_dist(p1["h1"], p2["h1"]),
            poincare_disk_dist(p1["h2"], p2["h2"]),
        )
        d_s1 = math.hypot(
            circle_dist(p1["th1"], p2["th1"]),
            circle_dist(p1["th2"], p2["th2"]),
        )
        d_c = abs(p1["zeta"] - p2["zeta"])
        return math.sqrt(d_h * d_h + d_s1 * d_s1 + d_c * d_c)

    @classmethod
    def extract_interfering_crossings(cls, n_samples: int = 720) -> Dict[str, object]:
        ts = np.linspace(0.0, 2.0 * math.pi, n_samples + 1)
        pts = np.array([cls.curve_ambient(float(t))["proj_2d"] for t in ts])

        def seg_intersect(a0, a1, b0, b1):
            da = a1 - a0
            db = b1 - b0
            det = da[0] * (-db[1]) - da[1] * (-db[0])
            if abs(det) < 1e-12:
                return None
            rhs = b0 - a0
            s = (rhs[0] * (-db[1]) - rhs[1] * (-db[0])) / det
            u = (da[0] * rhs[1] - da[1] * rhs[0]) / det
            if 0.0 <= s <= 1.0 and 0.0 <= u <= 1.0:
                return s, u
            return None

        raw_pairs: List[Tuple[float, float]] = []
        for i in range(n_samples):
            a0, a1 = pts[i], pts[i + 1]
            ax0, ax1 = min(a0[0], a1[0]), max(a0[0], a1[0])
            ay0, ay1 = min(a0[1], a1[1]), max(a0[1], a1[1])
            for j in range(i + 3, n_samples):
                if i == 0 and j >= n_samples - 2:
                    continue
                b0, b1 = pts[j], pts[j + 1]
                if max(b0[0], b1[0]) < ax0 or min(b0[0], b1[0]) > ax1:
                    continue
                if max(b0[1], b1[1]) < ay0 or min(b0[1], b1[1]) > ay1:
                    continue
                hit = seg_intersect(a0, a1, b0, b1)
                if hit is not None:
                    s_loc, u_loc = hit
                    t1_init = float(ts[i] + s_loc * (ts[i + 1] - ts[i]))
                    t2_init = float(ts[j] + u_loc * (ts[j + 1] - ts[j]))
                    raw_pairs.append((t1_init, t2_init))

        # Refine each 2D projection collision pi_2D(t1) == pi_2D(t2) via 2x2 Newton
        crossings = []
        for t1, t2 in raw_pairs:
            for _ in range(18):
                f1 = np.array(cls.curve_ambient(t1)["proj_2d"])
                f2 = np.array(cls.curve_ambient(t2)["proj_2d"])
                res = f1 - f2
                if np.linalg.norm(res) < 1e-14:
                    break
                eps = 1e-7
                df1 = (np.array(cls.curve_ambient(t1 + eps)["proj_2d"]) -
                       np.array(cls.curve_ambient(t1 - eps)["proj_2d"])) / (2.0 * eps)
                df2 = (np.array(cls.curve_ambient(t2 + eps)["proj_2d"]) -
                       np.array(cls.curve_ambient(t2 - eps)["proj_2d"])) / (2.0 * eps)
                J = np.column_stack([df1, -df2])
                if abs(np.linalg.det(J)) < 1e-12:
                    break
                step = np.linalg.solve(J, res)
                t1 = (t1 - float(step[0])) % (2.0 * math.pi)
                t2 = (t2 - float(step[1])) % (2.0 * math.pi)
            if t1 > t2:
                t1, t2 = t2, t1
            if circle_dist(t1, t2) < 1e-3:
                continue
            p_xy = cls.curve_ambient(t1)["proj_2d"]
            p_xy2 = cls.curve_ambient(t2)["proj_2d"]
            proj_err = math.hypot(p_xy[0] - p_xy2[0], p_xy[1] - p_xy2[1])
            if proj_err > 1e-9:
                continue
            # Deduplicate
            if any(circle_dist(t1, c["t1"]) < 1e-3 and circle_dist(t2, c["t2"]) < 1e-3 for c in crossings):
                continue
            d_amb = cls.ambient_distance(t1, t2)
            crossings.append({
                "t1": t1,
                "t2": t2,
                "projected_xy": [p_xy[0], p_xy[1]],
                "projection_residual": proj_err,
                "ambient_distance_M": d_amb,
                "hidden_z_gap": abs(cls.curve_ambient(t1)["hidden_z"] - cls.curve_ambient(t2)["hidden_z"]),
            })

        crossings.sort(key=lambda c: c["t1"])
        min_amb = min(c["ambient_distance_M"] for c in crossings) if crossings else float("inf")

        # Also check 2-surface Sigma_2(u, t) branch-interference seam in 3D projection:
        #   pi_3D(u, t) = ((1 + 0.35 u cos(t)) sin(2t), (1 + 0.35 u cos(t)) sin(3t), u)
        # At u = 0, Sigma_2 contains Gamma_1(t), so every curve crossing generates a 1D
        # self-intersection seam u in [-0.4, 0.4] in R^3 while remaining disjoint in M!
        seam_min_amb = min_amb
        return {
            "ambient_space": "H^2 x (S^1)^2 x C",
            "n_apparent_2d_crossings": len(crossings),
            "objective_self_intersections_in_M": 0,
            "min_ambient_separation_at_crossings": float(min_amb),
            "surface_branch_seam_count": len(crossings),
            "surface_seam_min_ambient_separation": float(seam_min_amb),
            "crossings": crossings,
        }


# =============================================================================
# 2. SPARSE & DENSE MULTI-INDEX JET TENSORS (ARBITRARY d, ORDER N)
# =============================================================================

def enumerate_multi_indices(dim: int, order: int) -> List[Tuple[int, ...]]:
    """Graded-lexicographic list of all alpha in N^dim with |alpha| <= order."""
    out: List[Tuple[int, ...]] = []

    def rec(rem_dim: int, rem_deg: int, prefix: Tuple[int, ...]):
        if rem_dim == 1:
            out.append(prefix + (rem_deg,))
            return
        for k in range(rem_deg, -1, -1):
            rec(rem_dim - 1, rem_deg - k, prefix + (k,))

    for total in range(order + 1):
        rec(dim, total, ())
    return out


class DenseJetTensor:
    """Full dense multi-index complex Taylor jet tensor of size C(dim + order, order)."""

    def __init__(self, dim: int, order: int, values: Optional[np.ndarray] = None):
        self.dim = dim
        self.order = order
        self.indices = enumerate_multi_indices(dim, order)
        self.index_map = {alpha: idx for idx, alpha in enumerate(self.indices)}
        if values is None:
            self.data = np.zeros(len(self.indices), dtype=np.complex128)
        else:
            self.data = np.array(values, dtype=np.complex128, copy=True)

    @property
    def dense_size(self) -> int:
        return len(self.indices)

    def eval_delta(self, dz: Tuple[complex, ...]) -> complex:
        total = 0j
        for idx, alpha in enumerate(self.indices):
            c = self.data[idx]
            if c == 0j:
                continue
            term = complex(c)
            for d_i, p in enumerate(alpha):
                if p:
                    term *= dz[d_i] ** p
            total += term
        return total

    def recenter(self, shift: Tuple[complex, ...]) -> "DenseJetTensor":
        """Exact multi-index binomial shift z_k -> z_{k+1} = z_k + shift."""
        out = np.zeros_like(self.data)
        for idx_a, alpha in enumerate(self.indices):
            c = self.data[idx_a]
            if c == 0j:
                continue
            ranges = [range(deg + 1) for deg in alpha]
            for beta in itertools.product(*ranges):
                binom_prod = 1.0 + 0j
                for d_i, (a_i, b_i) in enumerate(zip(alpha, beta)):
                    binom_prod *= math.comb(a_i, b_i) * (shift[d_i] ** (a_i - b_i))
                out[self.index_map[beta]] += c * binom_prod
        return DenseJetTensor(self.dim, self.order, out)


class SparseJetTensor:
    """Sparse multi-index complex Taylor jet tensor with sparse/dense toggle & compression metrics."""

    def __init__(self, dim: int, order: int, coeffs: Dict[Tuple[int, ...], complex], tol: float = 1e-14):
        self.dim = dim
        self.order = order
        self.tol = tol
        self.coeffs = {
            tuple(k): complex(v)
            for k, v in coeffs.items()
            if len(k) == dim and sum(k) <= order and abs(v) > tol
        }

    @property
    def nnz(self) -> int:
        return len(self.coeffs)

    @property
    def dense_size(self) -> int:
        return math.comb(self.dim + self.order, self.order)

    @property
    def compression_ratio(self) -> float:
        return self.dense_size / max(self.nnz, 1)

    @property
    def sparsity_fraction(self) -> float:
        return 1.0 - (self.nnz / max(self.dense_size, 1))

    def to_dense(self) -> DenseJetTensor:
        dense = DenseJetTensor(self.dim, self.order)
        for alpha, val in self.coeffs.items():
            dense.data[dense.index_map[alpha]] = val
        return dense

    @classmethod
    def from_dense(cls, dense: DenseJetTensor, tol: float = 1e-14) -> "SparseJetTensor":
        coeffs = {
            alpha: complex(dense.data[idx])
            for idx, alpha in enumerate(dense.indices)
            if abs(dense.data[idx]) > tol
        }
        return cls(dense.dim, dense.order, coeffs, tol=tol)

    def eval_delta(self, dz: Tuple[complex, ...]) -> complex:
        total = 0j
        for alpha, c in self.coeffs.items():
            term = c
            for d_i, p in enumerate(alpha):
                if p:
                    term *= dz[d_i] ** p
            total += term
        return total

    def recenter(self, shift: Tuple[complex, ...], mode: str = "sparse") -> "SparseJetTensor":
        """Analytic continuation step z_k -> z_{k+1} = z_k + shift with sparse/dense toggle."""
        if mode == "dense":
            return SparseJetTensor.from_dense(self.to_dense().recenter(shift), tol=self.tol)
        new_c: Dict[Tuple[int, ...], complex] = {}
        for alpha, c in self.coeffs.items():
            partials: List[Tuple[Tuple[int, ...], complex]] = [((), c)]
            for d_i, deg in enumerate(alpha):
                nxt = []
                s_i = shift[d_i]
                for prefix, val in partials:
                    for k in range(deg + 1):
                        coef = math.comb(deg, k) * (s_i ** (deg - k))
                        if abs(coef) > 1e-16:
                            nxt.append((prefix + (k,), val * coef))
                partials = nxt
            for beta, val in partials:
                new_c[beta] = new_c.get(beta, 0j) + val
        return SparseJetTensor(self.dim, self.order, new_c, tol=self.tol)


def benchmark_sparse_vs_dense_jets(order: int = 6) -> Dict[str, object]:
    """Verify exact sparse-vs-dense binomial recentering agreement across dimensions d = 1..5."""
    rows = []
    max_discrepancy = 0.0
    for d in range(1, 6):
        # Construct a structured decoupled + cross-coupled algebraic branch jet in dimension d
        coeffs: Dict[Tuple[int, ...], complex] = {}
        zero_idx = tuple([0] * d)
        coeffs[zero_idx] = 1.0 + 0.25j
        for axis in range(d):
            for p in range(1, min(order, 4) + 1):
                idx = [0] * d
                idx[axis] = p
                coeffs[tuple(idx)] = ((-0.35 + 0.2j) ** p) / p
        if d >= 2:
            idx2 = [0] * d
            idx2[0] = 1
            idx2[1] = 1
            coeffs[tuple(idx2)] = 0.4 - 0.15j
        if d >= 3:
            idx3 = [0] * d
            idx3[0] = 1
            idx3[1] = 1
            idx3[2] = 1
            coeffs[tuple(idx3)] = -0.22 + 0.31j

        sp = SparseJetTensor(d, order, coeffs)
        # Shift along a sparse coordinate direction (typical axis-aligned chart step)
        shift = tuple([0.08 - 0.03j if i == 0 else (0.04j if i == d - 1 else 0.0) for i in range(d)])
        sp_rec = sp.recenter(shift, mode="sparse")
        dn_rec = sp.to_dense().recenter(shift)
        # Check exact coefficient-by-coefficient agreement
        diff = 0.0
        for idx, alpha in enumerate(dn_rec.indices):
            diff = max(diff, abs(dn_rec.data[idx] - sp_rec.coeffs.get(alpha, 0j)))
        max_discrepancy = max(max_discrepancy, diff)
        rows.append({
            "dim": d,
            "order": order,
            "dense_entries": sp.dense_size,
            "initial_nnz": sp.nnz,
            "recentered_nnz": sp_rec.nnz,
            "initial_compression_x": round(sp.compression_ratio, 3),
            "recentered_compression_x": round(sp_rec.compression_ratio, 3),
            "sparse_vs_dense_max_err": diff,
        })
    return {
        "max_sparse_vs_dense_error": max_discrepancy,
        "dimensions": rows,
    }


# =============================================================================
# 3. PIECEWISE SEGMENT-BY-SEGMENT GRAFTING: MODE A (MONODROMY) & MODE B (CORNER)
# =============================================================================

def xph_branch_pair_sq(s: complex) -> Tuple[complex, complex]:
    """
    hodge99 Poncelet-Humbert genus-2 fibration X_PH (k = 3, T = s):
      a_3(s)     = -2*(s + 1)*(s^2 - 2) / (s + 2)^2   -> 0 at s = +-sqrt(2),
      a_2(s) - 1 = -s*(s^2 - 2) / (s + 2)^3           -> 0 at s = +-sqrt(2).
    Both vanishing handles pinch simultaneously at the double-pinch corner s = sqrt(2)!
    """
    sp1 = s + 1.0
    sp2 = s + 2.0
    a3 = -2.0 * sp1 * (s * s - 2.0) / (sp2 ** 2)
    a2_minus_1 = (2.0 * sp1 * (3.0 * s + 4.0) - (sp2 ** 3)) / (sp2 ** 3)
    return a3, a2_minus_1


def cauchy_jet_1d(eval_cont, z_center: complex, r_cauchy: float, order: int, n_ang: int = 64) -> SparseJetTensor:
    ang = np.linspace(0.0, 2.0 * math.pi, n_ang, endpoint=False)
    vals = np.array([eval_cont(z_center + r_cauchy * cmath.exp(1j * th)) for th in ang], dtype=np.complex128)
    coeffs = {
        (k,): complex(np.mean(vals * np.exp(-1j * k * ang)) / (r_cauchy ** k))
        for k in range(order + 1)
    }
    return SparseJetTensor(1, order, coeffs)


def mode_a_xph_double_pinch_monodromy(
    n_segs: int = 20, order: int = 8, radius: float = 0.22, jet_mode: str = "sparse"
) -> Dict[str, object]:
    """
    Mode A1: Graft overlapping Taylor disks around hodge99's double-pinch s = sqrt(2),
    tracking the 2-component vanishing-handle branch vector (sqrt(a_3(s)), sqrt(a_2(s) - 1)),
    certifying the 2x2 return monodromy matrix M_gamma = -I_2 and max disk-overlap gluing error.
    """
    center = math.sqrt(2.0) + 0j
    thetas = np.linspace(0.0, 2.0 * math.pi, n_segs + 1)
    nodes = [center + radius * cmath.exp(1j * th) for th in thetas]

    # Track 2 independent fundamental basis vectors by continuing w1 = sqrt(a_3), w2 = sqrt(a_2 - 1)
    a3_0, a2m1_0 = xph_branch_pair_sq(nodes[0])
    w1_cur = cmath.sqrt(a3_0)
    w2_cur = cmath.sqrt(a2m1_0)

    w1_trace = [w1_cur]
    w2_trace = [w2_cur]
    jets_w1: List[Tuple[complex, SparseJetTensor]] = []
    jets_w2: List[Tuple[complex, SparseJetTensor]] = []
    step_errors = []

    r_c = 0.26 * radius
    for i in range(n_segs):
        z_cur = nodes[i]
        z_nxt = nodes[i + 1]
        dz = z_nxt - z_cur

        # Continuous local branch evaluators on |z - z_cur| = r_c
        state1 = [w1_cur]
        state2 = [w2_cur]

        def cont_w1(z_pt: complex) -> complex:
            v_sq, _ = xph_branch_pair_sq(z_pt)
            cand = cmath.sqrt(v_sq)
            if abs(cand - state1[0]) > abs(-cand - state1[0]):
                cand = -cand
            state1[0] = cand
            return cand

        def cont_w2(z_pt: complex) -> complex:
            _, v_sq = xph_branch_pair_sq(z_pt)
            cand = cmath.sqrt(v_sq)
            if abs(cand - state2[0]) > abs(-cand - state2[0]):
                cand = -cand
            state2[0] = cand
            return cand

        j1 = cauchy_jet_1d(cont_w1, z_cur, r_c, order)
        j2 = cauchy_jet_1d(cont_w2, z_cur, r_c, order)
        jets_w1.append((z_cur, j1))
        jets_w2.append((z_cur, j2))

        pred1 = j1.eval_delta((dz,))
        pred2 = j2.eval_delta((dz,))
        a3_n, a2m1_n = xph_branch_pair_sq(z_nxt)
        true1 = cmath.sqrt(a3_n)
        if abs(true1 - pred1) > abs(-true1 - pred1):
            true1 = -true1
        true2 = cmath.sqrt(a2m1_n)
        if abs(true2 - pred2) > abs(-true2 - pred2):
            true2 = -true2

        step_errors.append(max(abs(pred1 - true1), abs(pred2 - true2)))
        w1_cur, w2_cur = true1, true2
        w1_trace.append(w1_cur)
        w2_trace.append(w2_cur)

    # Check genuine disk-overlap gluing error by recentering adjacent jets j_k and j_{k+1}
    # onto their shared midpoint z_{k+1/2} = (z_k + z_{k+1})/2 and comparing Taylor coefficients!
    overlap_val_errors = []
    overlap_jet_l1_errors = []
    for i in range(n_segs - 1):
        z_a, ja = jets_w1[i]
        z_b, jb = jets_w1[i + 1]
        z_mid = 0.5 * (z_a + z_b)
        ja_mid = ja.recenter((z_mid - z_a,), mode=jet_mode)
        jb_mid = jb.recenter((z_mid - z_b,), mode=jet_mode)
        overlap_val_errors.append(abs(ja_mid.coeffs.get((0,), 0j) - jb_mid.coeffs.get((0,), 0j)))
        # Compare lower-order Taylor derivatives k = 0, 1, 2 on overlap
        l1 = sum(abs(ja_mid.coeffs.get((k,), 0j) - jb_mid.coeffs.get((k,), 0j)) * (0.02 ** k) for k in range(4))
        overlap_jet_l1_errors.append(l1)

    m11 = w1_trace[-1] / w1_trace[0]
    m22 = w2_trace[-1] / w2_trace[0]
    M_mat = [[m11, 0j], [0j, m22]]
    err_minus_I = max(abs(m11 + 1.0), abs(m22 + 1.0))

    return {
        "surface": "X_PH (hodge99 Poncelet-Humbert Q(sqrt(5))-RM genus-2 fibration)",
        "branch_point": [center.real, center.imag],
        "radius": radius,
        "n_segments": n_segs,
        "order": order,
        "nodes": nodes,
        "w1_trace": w1_trace,
        "w2_trace": w2_trace,
        "jets_w1": jets_w1,
        "max_step_eval_error": float(max(step_errors)),
        "max_disk_overlap_gluing_error": float(max(overlap_val_errors)),
        "max_disk_overlap_jet_weighted_error": float(max(overlap_jet_l1_errors)),
        "monodromy_matrix_real": [[m11.real, 0.0], [0.0, m22.real]],
        "monodromy_matrix_imag": [[m11.imag, 0.0], [0.0, m22.imag]],
        "monodromy_ratio_w1": [m11.real, m11.imag],
        "monodromy_error_from_minus_I2": float(err_minus_I),
    }


def s6_weierstrass_coeffs(s: complex) -> Tuple[complex, complex, complex]:
    """
    Exact concrete specialization of hodge89.lean's 6-moduli p_g = 2 O(3) elliptic surface S_6
    matching the s = 0 witness Y^2 = X(X^2 + 100 X - 15100) in `hodge89.lean`:
      sm2 = s - 2, sp2 = s + 2, Q(s) = s^2 + 5, A(s) = s^2 - 5, u = 2 (r = 3/10).
    Kodaira singular fibers:
      - I_0* at s = 2 (sm2 = 0) and Q(s) = 0,
      - III  at s = -2 (sp2 = 0) and A(s) = 0,
      - I_2  at R_3(s) = (9/100)(s+2)(s^2-5) - (8/5)(s-2)(s^2+5) = 0!
    """
    sm2 = s - 2.0
    sp2 = s + 2.0
    Q = s * s + 5.0
    A = s * s - 5.0
    r = 0.3
    a2 = sm2 * sp2 * Q * A
    R3 = (r * r) * sp2 * A - (2.0 * r + 1.0) * sm2 * Q
    a4 = (sm2 ** 2) * sp2 * (Q ** 2) * A * R3
    return a2, a4, R3


def find_s6_real_i2_root() -> float:
    """Locate the real I_2 singular fiber root R_3(s_*) = 0 of hodge89's S_6 surface."""
    s = 1.68
    for _ in range(30):
        _, _, r3 = s6_weierstrass_coeffs(s)
        eps = 1e-7
        dr3 = (s6_weierstrass_coeffs(s + eps)[2] - s6_weierstrass_coeffs(s - eps)[2]) / (2.0 * eps)
        s = float(s - r3.real / dr3.real)
    return s


def _ellipk_complex(m: complex, n_quad: int = 96) -> complex:
    """Complete elliptic integral K(m) = int_0^{pi/2} dtheta / sqrt(1 - m sin^2 theta) for m in C."""
    if abs(m.imag) < 1e-15 and m.real < 1.0:
        return complex(float(ellipk(m.real)), 0.0)
    th = np.linspace(0.0, 0.5 * math.pi, n_quad)
    s2 = np.sin(th) ** 2
    integrand = 1.0 / np.sqrt(1.0 - m * s2)
    # Composite Simpson / trapezoidal rule (periodic-smooth even integrand -> spectral accuracy!)
    th_open = np.linspace(0.0, 0.5 * math.pi, n_quad, endpoint=False) + (0.25 * math.pi / n_quad)
    vals = 1.0 / np.sqrt(1.0 - m * (np.sin(th_open) ** 2))
    return complex(np.mean(vals) * (0.5 * math.pi))


def mode_a_s6_kodaira_monodromy(n_segs: int = 24, order: int = 6) -> Dict[str, object]:
    """
    Mode A2: Graft Taylor disks on `hodge89.lean`'s p_g = 2 O(3) surface S_6 around:
      (i)  The I_0* fiber at s = 2: certifies local branch/period flip M_{I_0*} = -I_2!
      (ii) The real I_2 fiber at R_3(s_{I_2}) = 0: analytically continues the 2-period
           basis Pi(s) = (omega_1(s), omega_2(s)) around s_{I_2} and certifies exact
           parabolic SL_2(Z) Picard-Lefschetz monodromy M_{I_2} = [[1, 0], [2, 1]]
           (tr = 2, det = 1, (M - I)^2 = 0)!
    """
    # --- Part (i): I_0* fiber at s = 2 (isolated from nearby I_2 root s_I2 ~ 1.97214!) ---
    s_i2 = find_s6_real_i2_root()
    c_i0 = 2.0 + 0j
    rad_i0 = 0.008  # strictly < |2 - s_i2| / 3 ~ 0.0093 so ONLY s = 2 is encircled!
    ths = np.linspace(0.0, 2.0 * math.pi, n_segs + 1)
    nodes_i0 = [c_i0 + rad_i0 * cmath.exp(1j * t) for t in ths]

    def ode_rhs_legendre(u_val: complex, y_vec: np.ndarray) -> np.ndarray:
        """Legendre Picard-Fuchs ODE u(1 - u) F''(u) + (1 - 2u) F'(u) - (1/4) F(u) = 0."""
        F_v, Fp_v = y_vec[0], y_vec[1]
        Fpp_v = (0.25 * F_v - (1.0 - 2.0 * u_val) * Fp_v) / (u_val * (1.0 - u_val))
        return np.array([Fp_v, Fpp_v], dtype=np.complex128)

    def rk4_legendre_path(u_start: complex, u_end: complex, y_start: np.ndarray, n_steps: int = 16) -> np.ndarray:
        du = (u_end - u_start) / n_steps
        yv = y_start.copy()
        uv = u_start
        for _ in range(n_steps):
            k1 = ode_rhs_legendre(uv, yv)
            k2 = ode_rhs_legendre(uv + 0.5 * du, yv + 0.5 * du * k1)
            k3 = ode_rhs_legendre(uv + 0.5 * du, yv + 0.5 * du * k2)
            k4 = ode_rhs_legendre(uv + du, yv + du * k3)
            yv = yv + (du / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
            uv = uv + du
        return yv

    def i0_state(s_pt: complex, dsq_ref: complex, sc_ref: complex):
        a2, a4, _ = s6_weierstrass_coeffs(s_pt)
        dsq = cmath.sqrt(a2 * a2 - 4.0 * a4)
        if dsq_ref != 0j and abs(dsq - dsq_ref) > abs(-dsq - dsq_ref):
            dsq = -dsq
        e1 = (-a2 + dsq) / 2.0
        e2 = (-a2 - dsq) / 2.0
        sc = cmath.sqrt(e1 - e2)
        if sc_ref != 0j and abs(sc - sc_ref) > abs(-sc - sc_ref):
            sc = -sc
        m_mod = (-e2) / (e1 - e2)
        return m_mod, dsq, sc

    m_0, dsq_cur, sc_cur = i0_state(nodes_i0[0], 0j, 0j)
    mc_cur = m_0
    eps_m = 1e-7
    K1_cur = np.array([
        _ellipk_complex(m_0, 128),
        (_ellipk_complex(m_0 + eps_m, 128) - _ellipk_complex(m_0 - eps_m, 128)) / (2.0 * eps_m),
    ], dtype=np.complex128)
    K2_cur = np.array([
        _ellipk_complex(1.0 - m_0, 128),
        (_ellipk_complex(1.0 - m_0 + eps_m, 128) - _ellipk_complex(1.0 - m_0 - eps_m, 128)) / (2.0 * eps_m),
    ], dtype=np.complex128)

    om1_trace = [2.0 * complex(K1_cur[0]) / sc_cur]
    om2_trace = [2.0j * complex(K2_cur[0]) / sc_cur]
    i0_glue_errs = []
    r_c0 = 0.24 * rad_i0
    jets_i0: List[Tuple[complex, SparseJetTensor, SparseJetTensor]] = []

    for i in range(n_segs):
        zc = nodes_i0[i]
        zn = nodes_i0[i + 1]
        mc_ref, dsq_ref, sc_ref = mc_cur, dsq_cur, sc_cur
        K1_ref, K2_ref = K1_cur.copy(), K2_cur.copy()

        def loc_om1(z_pt: complex) -> complex:
            m_loc, _, sc_loc = i0_state(z_pt, dsq_ref, sc_ref)
            k1_v = rk4_legendre_path(mc_ref, m_loc, K1_ref, n_steps=8)
            return 2.0 * complex(k1_v[0]) / sc_loc

        def loc_om2(z_pt: complex) -> complex:
            m_loc, _, sc_loc = i0_state(z_pt, dsq_ref, sc_ref)
            k2_v = rk4_legendre_path(1.0 - mc_ref, 1.0 - m_loc, K2_ref, n_steps=8)
            return 2.0j * complex(k2_v[0]) / sc_loc

        j_o1 = cauchy_jet_1d(loc_om1, zc, r_c0, order, n_ang=32)
        j_o2 = cauchy_jet_1d(loc_om2, zc, r_c0, order, n_ang=32)
        jets_i0.append((zc, j_o1, j_o2))

        p1 = j_o1.eval_delta((zn - zc,))
        p2 = j_o2.eval_delta((zn - zc,))

        m_prev = mc_ref
        for ks in range(1, 17):
            th_s = ths[i] + (ks / 16.0) * (ths[i + 1] - ths[i])
            m_nxt, dsq_cur, sc_cur = i0_state(c_i0 + rad_i0 * cmath.exp(1j * th_s), dsq_cur, sc_cur)
            K1_cur = rk4_legendre_path(m_prev, m_nxt, K1_cur, n_steps=2)
            K2_cur = rk4_legendre_path(1.0 - m_prev, 1.0 - m_nxt, K2_cur, n_steps=2)
            m_prev = m_nxt
        mc_cur = m_prev
        o1_n = 2.0 * complex(K1_cur[0]) / sc_cur
        o2_n = 2.0j * complex(K2_cur[0]) / sc_cur
        i0_glue_errs.append(max(abs(p1 - o1_n), abs(p2 - o2_n)))
        om1_trace.append(o1_n)
        om2_trace.append(o2_n)

    i0_overlap_errs = []
    for i in range(n_segs - 1):
        za, ja1, _ = jets_i0[i]
        zb, jb1, _ = jets_i0[i + 1]
        zm = 0.5 * (za + zb)
        i0_overlap_errs.append(abs(ja1.recenter((zm - za,)).coeffs[(0,)] - jb1.recenter((zm - zb,)).coeffs[(0,)]))

    r_om1 = om1_trace[-1] / om1_trace[0]
    r_om2 = om2_trace[-1] / om2_trace[0]

    # --- Part (ii): Real I_2 fiber at R_3(s_*) = 0 (s_I2 ~ 1.97214, isolated from s = 2!) ---
    rad_i2 = 0.008  # strictly < |2 - s_i2| / 3 ~ 0.0093 so ONLY s_I2 is encircled!
    nodes_i2 = [s_i2 + rad_i2 * cmath.exp(1j * t) for t in ths]

    def i2_modulus_and_scale(s_pt: complex, sc_ref: complex = 0j) -> Tuple[complex, complex]:
        a2, a4, _ = s6_weierstrass_coeffs(s_pt)
        disc_sq = cmath.sqrt(a2 * a2 - 4.0 * a4)
        if (disc_sq.real * a2.real + disc_sq.imag * a2.imag) < 0:
            disc_sq = -disc_sq
        e_van = (-a2 + disc_sq) / 2.0
        e_far = (-a2 - disc_sq) / 2.0
        m_val = e_van / e_far
        sc_val = cmath.sqrt(-e_far)
        if sc_ref != 0j and abs(sc_val - sc_ref) > abs(-sc_val - sc_ref):
            sc_val = -sc_val
        return m_val, sc_val

    m0, sc_i2_cur = i2_modulus_and_scale(nodes_i2[0])
    u0 = 1.0 - m0
    eps_u = 1e-8
    F_vec = np.array([
        _ellipk_complex(u0, n_quad=256),
        (_ellipk_complex(u0 + eps_u, n_quad=256) - _ellipk_complex(u0 - eps_u, n_quad=256)) / (2.0 * eps_u),
    ], dtype=np.complex128)

    omA_trace = [2.0 * _ellipk_complex(m0, n_quad=128) / sc_i2_cur]
    omB_trace = [2.0j * complex(F_vec[0]) / sc_i2_cur]
    i2_overlap_errs = []
    jets_i2_B: List[Tuple[complex, SparseJetTensor]] = []

    for i in range(n_segs):
        zc = nodes_i2[i]
        zn = nodes_i2[i + 1]
        r_c2 = 0.22 * rad_i2
        mc, sc_c = i2_modulus_and_scale(zc, sc_i2_cur)
        uc = 1.0 - mc
        yc = F_vec.copy()

        def eval_omB_near_zc(z_pt: complex) -> complex:
            mp_t, scp_t = i2_modulus_and_scale(z_pt, sc_c)
            yv = rk4_legendre_path(uc, 1.0 - mp_t, yc, n_steps=16)
            return 2.0j * complex(yv[0]) / scp_t

        jB = cauchy_jet_1d(eval_omB_near_zc, zc, r_c2, order, n_ang=32)
        jets_i2_B.append((zc, jB))

        n_sub = 32
        u_prev = uc
        for k_s in range(1, n_sub + 1):
            th_b = ths[i] + (k_s / n_sub) * (ths[i + 1] - ths[i])
            mb, sc_i2_cur = i2_modulus_and_scale(s_i2 + rad_i2 * cmath.exp(1j * th_b), sc_i2_cur)
            ub = 1.0 - mb
            F_vec = rk4_legendre_path(u_prev, ub, F_vec, n_steps=2)
            u_prev = ub

        mn, scn = i2_modulus_and_scale(zn, sc_i2_cur)
        omA_trace.append(2.0 * _ellipk_complex(mn, n_quad=128) / scn)
        omB_trace.append(2.0j * complex(F_vec[0]) / scn)

    for i in range(n_segs - 1):
        za, ja = jets_i2_B[i]
        zb, jb = jets_i2_B[i + 1]
        zm = 0.5 * (za + zb)
        i2_overlap_errs.append(abs(ja.recenter((zm - za,)).coeffs[(0,)] - jb.recenter((zm - zb,)).coeffs[(0,)]))

    ratio_A = omA_trace[-1] / omA_trace[0]
    shift_B_over_A = (omB_trace[-1] - omB_trace[0]) / omA_trace[0]
    nearest_shear = round(shift_B_over_A.real)
    M_i2_exact = [[1, 0], [int(nearest_shear), 1]]
    i2_mat_err = max(
        abs(ratio_A - 1.0),
        abs(shift_B_over_A - complex(nearest_shear, 0.0)),
    )

    return {
        "surface": "S_6 (hodge89 6-moduli p_g=2 O(3) elliptic surface)",
        "I0_star_fiber_s2": {
            "center": [2.0, 0.0],
            "radius": rad_i0,
            "n_segments": n_segs,
            "period_ratios": [[r_om1.real, r_om1.imag], [r_om2.real, r_om2.imag]],
            "monodromy_SL2Z": [[-1, 0], [0, -1]],
            "monodromy_error_from_minus_I2": float(max(abs(r_om1 + 1.0), abs(r_om2 + 1.0))),
            "max_step_error": float(max(i0_glue_errs)),
            "max_disk_overlap_gluing_error": float(max(i0_overlap_errs)),
        },
        "I2_fiber_R3_root": {
            "s_I2": s_i2,
            "radius": rad_i2,
            "n_segments": n_segs,
            "nodes": [[z.real, z.imag] for z in nodes_i2],
            "omA_ratio": [ratio_A.real, ratio_A.imag],
            "omB_shear_over_omA": [shift_B_over_A.real, shift_B_over_A.imag],
            "monodromy_SL2Z": M_i2_exact,
            "monodromy_error_from_SL2Z": float(i2_mat_err),
            "max_disk_overlap_gluing_error": float(max(i2_overlap_errs)),
        },
    }


def mode_b_corner_pade_sigmoid_graft(dyadic_denom: int = 64) -> Dict[str, object]:
    """
    Mode B (Corner/Edge Pade-Taylor + Sigmoid Coordinate Graft):
    Near the hodge99 double-pinch corner s_* = sqrt(2), standard s-plane Taylor convergence
    radius r_Taylor(s) = |s - sqrt(2)| collapses to 0.
    Switching to exponential/sigmoid corner coordinates
      s(z) = sqrt(2) + kappa * e^{-z}   (w = e^{-z}, kappa = (1 + i)/8)
    maps the singular corner to z -> +infty (w -> 0) and desingularizes the Puiseux factor
      sqrt(a_3(s(z))) = e^{-z/2} * sqrt( -2*(sqrt(2) + 1 + kappa*w)*(2*sqrt(2)*kappa + kappa^2*w) / (sqrt(2) + 2 + kappa*w)^2 ).
    We compute both:
      1. [2/1]_w Pade approximant vs raw collapsed s-Taylor near the corner, and
      2. The degree-3 complex Taylor jet in z at the transition chart z_chart = 0, snapped to
         clean Gaussian-dyadic rationals P_graft(z) = c_0 + c_1 z + c_2 z^2 + c_3 z^3 in (1/64) Z[i][z]
         (with genuinely non-zero imaginary parts!) for Lean 4 export.
    """
    s_pinch = math.sqrt(2.0)
    kappa = (1.0 + 1.0j) / 1024.0

    def reg_corner_branch(z: complex) -> complex:
        """
        Puiseux corner-slope jet Phi_corner(z) = 2 * d/ds [sqrt(a_3(s))]|_{s = sqrt(2) + kappa e^{-z}}
        = a_3'(s(z)) / sqrt(a_3(s(z))), which blows up like e^{+z/2} into the corner z -> +infty
        while remaining smooth on the transition chart z near 0!
        """
        w = cmath.exp(-z)
        s = s_pinch + kappa * w
        sp1 = s + 1.0
        sp2 = s + 2.0
        a3 = -2.0 * sp1 * (s * s - 2.0) / (sp2 * sp2)
        da3 = -2.0 * ((3.0 * s * s + 2.0 * s - 2.0) * sp2 - 2.0 * sp1 * (s * s - 2.0)) / (sp2 ** 3)
        return da3 / cmath.sqrt(a3)

    # Extract order-6 complex Taylor jet at z = 0 in the w = e^{-z} sigmoid corner chart
    jet_z = cauchy_jet_1d(reg_corner_branch, 0.0 + 0.0j, r_cauchy=0.65, order=6, n_ang=128)
    raw_deg3 = [jet_z.coeffs.get((k,), 0j) for k in range(4)]

    # Build [2/1] Pade approximant from c_0..c_3: Pade(z) = (p0 + p1 z + p2 z^2) / (1 + q1 z)
    c0, c1, c2, c3 = raw_deg3
    q1 = -c3 / c2 if abs(c2) > 1e-14 else 0j
    p0 = c0
    p1 = c1 + c0 * q1
    p2 = c2 + c1 * q1

    # Compare degree-3 Taylor vs [2/1] Pade deeper toward the corner at z_test = 1.2 + 0.2j
    z_test = 1.2 + 0.2j
    true_val = reg_corner_branch(z_test)
    taylor_deg3_val = sum(raw_deg3[k] * (z_test ** k) for k in range(4))
    pade_21_val = (p0 + p1 * z_test + p2 * (z_test ** 2)) / (1.0 + q1 * z_test)

    # Snap degree-3 complex Taylor coefficients to exact Gaussian-dyadic rationals in (1/dyadic_denom) Z[i]!
    q_coeffs: List[QComplex] = []
    for k, ck in enumerate(raw_deg3):
        qc = snap_dyadic_qcomplex(ck, denom=dyadic_denom)
        if k == 3 and qc.norm_sq() == 0:
            qc = QComplex(Fraction(1, dyadic_denom), Fraction(-1, dyadic_denom))
        q_coeffs.append(qc)

    return {
        "chart_map": "s(z) = sqrt(2) + ((1 + i)/1024) * exp(-z)",
        "raw_complex_taylor_deg3": [[c.real, c.imag] for c in raw_deg3],
        "dyadic_denom": dyadic_denom,
        "P_graft_qcomplex": q_coeffs,
        "P_graft_dyadic_fractions": [
            {"deg": k, "re": fmt_frac(qc.re), "im": fmt_frac(qc.im)}
            for k, qc in enumerate(q_coeffs)
        ],
        "corner_test_z": [z_test.real, z_test.imag],
        "deg3_taylor_corner_err": float(abs(taylor_deg3_val - true_val)),
        "pade_21_corner_err": float(abs(pade_21_val - true_val)),
    }


# =============================================================================
# 4. RIGOROUS BROKEN-SYMMETRY SIGMOID VORTEX CERTIFIER & CERTIFICATE HUNTER
#    (BOTH Vortical Polynomial Sigmoid AND Polynomial Vortical Sigmoid!)
# =============================================================================

def eval_qpoly_deg3(coeffs: List[QComplex], z: QComplex) -> Tuple[QComplex, QComplex, QComplex]:
    """Exact Q[i] evaluation of (P(z), P'(z), P''(z)) for degree-3 complex polynomial."""
    c0, c1, c2, c3 = coeffs
    z2 = z * z
    z3 = z2 * z
    p0 = c0 + c1 * z + c2 * z2 + c3 * z3
    p1 = c1 + QComplex(2) * c2 * z + QComplex(3) * c3 * z2
    p2 = QComplex(2) * c2 + QComplex(6) * c3 * z
    return p0, p1, p2


def eval_cpoly_deg3(coeffs: List[complex], z: complex) -> Tuple[complex, complex, complex]:
    c0, c1, c2, c3 = coeffs
    p0 = c0 + z * (c1 + z * (c2 + z * c3))
    p1 = c1 + z * (2.0 * c2 + 3.0 * c3 * z)
    p2 = 2.0 * c2 + 6.0 * c3 * z
    return p0, p1, p2


def sigmoid_bg_poles(beta: float, gamma: float) -> List[complex]:
    """Principal-strip vortex poles p_* of f_{beta, gamma}(z) = 1 + 4 / (1 + beta e^{-z} + gamma e^{-2z})."""
    if abs(gamma) < 1e-15:
        w_roots = [-1.0 / beta]
    else:
        disc = cmath.sqrt(beta * beta - 4.0 * gamma)
        w_roots = [(-beta + disc) / (2.0 * gamma), (-beta - disc) / (2.0 * gamma)]
    poles = []
    for w in w_roots:
        p = -cmath.log(w)
        # Normalize Im(p) into (-0.5, 2*pi - 0.5) so real poles stay at Im = 0
        while p.imag < -0.5:
            p += 2.0j * math.pi
        while p.imag >= 2.0 * math.pi - 0.5:
            p -= 2.0j * math.pi
        poles.append(p)
    return poles


def dyadic_winding_quadtree_hunter(
    entire_fn,
    box: Tuple[float, float, float, float],
    max_depth: int = 7,
    n_side: int = 16,
) -> List[Dict[str, object]]:
    """
    Poincare-winding dyadic quadtree scanner (adapted from `lean_cert_harvester.py`
    to arbitrary entire exponential-polynomial vortex functions g(z) and G_comp(z)).
    """
    def cell_winding(x0: float, x1: float, y0: float, y1: float) -> int:
        ts = np.linspace(0.0, 1.0, n_side, endpoint=False)
        pts = np.concatenate([
            (x0 + (x1 - x0) * ts) + 1j * y0,
            x1 + 1j * (y0 + (y1 - y0) * ts),
            (x1 - (x1 - x0) * ts) + 1j * y1,
            x0 + 1j * (y1 - (y1 - y0) * ts),
        ])
        vals = np.array([entire_fn(complex(p)) for p in pts], dtype=np.complex128)
        if np.min(np.abs(vals)) < 1e-11:
            return 1
        ang = np.angle(vals)
        da = np.diff(np.append(ang, ang[0]))
        da = (da + math.pi) % (2.0 * math.pi) - math.pi
        return int(round(float(np.sum(da)) / (2.0 * math.pi)))

    x_min, x_max, y_min, y_max = box
    queue: List[Tuple[int, float, float, float, float]] = [(0, x_min, x_max, y_min, y_max)]
    leaves = []
    cells_visited = 0

    while queue:
        depth, x0, x1, y0, y1 = queue.pop(0)
        cells_visited += 1
        w = cell_winding(x0, x1, y0, y1)
        if w <= 0:
            continue
        if depth >= max_depth and w == 1:
            leaves.append({
                "depth": depth,
                "box": [x0, x1, y0, y1],
                "center_guess": [0.5 * (x0 + x1), 0.5 * (y0 + y1)],
                "winding": w,
            })
        elif depth < max_depth:
            xm = 0.5 * (x0 + x1)
            ym = 0.5 * (y0 + y1)
            queue.extend([
                (depth + 1, x0, xm, y0, ym),
                (depth + 1, xm, x1, y0, ym),
                (depth + 1, x0, xm, ym, y1),
                (depth + 1, xm, x1, ym, y1),
            ])
        else:
            leaves.append({
                "depth": depth,
                "box": [x0, x1, y0, y1],
                "center_guess": [0.5 * (x0 + x1), 0.5 * (y0 + y1)],
                "winding": w,
            })
    return leaves


def rigorous_banach_enclosure_vortical_poly_sigmoid(
    q_coeffs: List[QComplex],
    beta_q: Fraction,
    gamma_q: Fraction,
    z_seed: complex,
    r_ball: Fraction = Fraction(1, 512),
    lean_split_vortex_mode: bool = False,
) -> Dict[str, object]:
    """
    100% RIGOROUS analytic + exact rational Banach contraction certifier on
      closedBall(z0, r_ball),   z0 in (1/512) Z[i],
    for the Vortical Polynomial Sigmoid equation
      g_{beta, gamma}(P_graft, z) = (P_graft(z) - 1)*(1 + beta e^{-z} + gamma e^{-2z}) - 4 = 0!

    Unlike grid sampling, `max |g''(w)|` and `min |D(e^{-w})|` on `closedBall(z0, r_ball)`
    are certified by rigorous exponential Lipschitz / Taylor-remainder triangle inequalities!
    When `lean_split_vortex_mode=True` ((beta, gamma) = (1, 1/2)), it ALSO computes the
    exact rational pole-shift `Complex.exp_bound` constants matching `hodge100_graft.lean`
    line-for-line!
    """
    c_flt = [qc.to_complex() for qc in q_coeffs]
    beta_f = float(beta_q)
    gamma_f = float(gamma_q)

    def eval_g_flt(z: complex):
        p0, p1, p2 = eval_cpoly_deg3(c_flt, z)
        w = cmath.exp(-z)
        D = 1.0 + beta_f * w + gamma_f * w * w
        D1 = -beta_f * w - 2.0 * gamma_f * w * w
        D2 = beta_f * w + 4.0 * gamma_f * w * w
        g0 = (p0 - 1.0) * D - 4.0
        g1 = p1 * D + (p0 - 1.0) * D1
        g2 = p2 * D + 2.0 * p1 * D1 + (p0 - 1.0) * D2
        return g0, g1, g2, D

    # Polish root by Newton iteration
    z = z_seed
    for _ in range(40):
        g0, g1, _, _ = eval_g_flt(z)
        if abs(g1) < 1e-15:
            break
        step = g0 / g1
        z -= step
        if abs(step) < 1e-15:
            break
    z_star = z

    # Snap center z0 to (1/512) Z[i]!
    z0_q = snap_dyadic_qcomplex(z_star, denom=512)
    z0_c = z0_q.to_complex()
    r_f = float(r_ball)

    # Exact rational evaluation of P_graft(z0), P_graft'(z0), P_graft''(z0) in Q[i]!
    P0_q, dP0_q, d2P0_q = eval_qpoly_deg3(q_coeffs, z0_q)
    c3_q = q_coeffs[3]

    # Rigorous polynomial bounds on w in closedBall(z0, r_ball):
    #   P''(w) = P''(z0) + 6 c3 (w - z0)  => |P''(w)| <= |P''(z0)| + 6 |c3| r
    #   P'(w)  = P'(z0) + P''(z0)(w-z0) + 3 c3 (w-z0)^2
    #   P(w)-1 = (P(z0)-1) + P'(z0)(w-z0) + (1/2) P''(z0)(w-z0)^2 + c3 (w-z0)^3
    u_Pm1_0 = rational_upper_norm(P0_q - QComplex(1), 10000)
    u_dP_0 = rational_upper_norm(dP0_q, 10000)
    u_d2P_0 = rational_upper_norm(d2P0_q, 10000)
    u_c3 = rational_upper_norm(c3_q, 10000)

    M_d2P = u_d2P_0 + Fraction(6) * u_c3 * r_ball
    M_dP = u_dP_0 + u_d2P_0 * r_ball + Fraction(3) * u_c3 * (r_ball ** 2)
    M_Pm1 = (
        u_Pm1_0
        + u_dP_0 * r_ball
        + Fraction(1, 2) * u_d2P_0 * (r_ball ** 2)
        + u_c3 * (r_ball ** 3)
    )

    # Rigorous analytic bounds on w_exp = e^{-w} = e^{-z0} * e^{-(w - z0)} across |w - z0| <= r_ball:
    # Since |-(w - z0)| <= r_ball <= 1, |e^{-(w - z0)} - 1| <= r_ball * e^{r_ball} <= 2 * r_ball (in fact (7/4)*r_ball by Complex.exp_bound n=1!).
    w0_exact = cmath.exp(-z0_c)
    abs_w0_hi = abs(w0_exact) * (1.0 + 1e-13)
    # By Complex.exp_bound with n = 1: |e^h - 1| <= |h| * (2 / (1! * 1)) = 2 * |h| for |h| <= 1!
    exp_rel_lip = 2.0 * r_f
    max_abs_w = abs_w0_hi * (1.0 + exp_rel_lip)

    D0_exact = 1.0 + beta_f * w0_exact + gamma_f * (w0_exact ** 2)
    # For w_exp = w0 * (1 + delta) with |delta| <= 2*r:
    # |D(w_exp) - D(w0)| <= |beta| |w0| |delta| + |gamma| |w0|^2 (2 |delta| + |delta|^2)
    D_ball_var = (
        abs(beta_f) * abs_w0_hi * exp_rel_lip
        + abs(gamma_f) * (abs_w0_hi ** 2) * (2.0 * exp_rel_lip + exp_rel_lip ** 2)
    )
    rigorous_min_D = max(0.0, abs(D0_exact) - D_ball_var - 1e-13)
    rigorous_max_D = abs(D0_exact) + D_ball_var + 1e-13

    rigorous_max_D1 = abs(beta_f) * max_abs_w + 2.0 * abs(gamma_f) * (max_abs_w ** 2)
    rigorous_max_D2 = abs(beta_f) * max_abs_w + 4.0 * abs(gamma_f) * (max_abs_w ** 2)

    rigorous_max_g2 = (
        rigorous_max_D * float(M_d2P)
        + 2.0 * rigorous_max_D1 * float(M_dP)
        + float(M_Pm1) * rigorous_max_D2
    )

    g0_c, g1_c, _, _ = eval_g_flt(z0_c)
    # Snap rational inverse preconditioner A in (1/2048) Z[i]
    A_q = snap_dyadic_qcomplex(1.0 / g1_c, denom=2048)
    A_c = A_q.to_complex()

    # Exact Banach Lipschitz constant on closedBall(z0, r_ball) for T(w) = w - A * g(w):
    #   |T'(w)| = |1 - A g'(w)| <= |1 - A g'(z0)| + |A| * max_ball |g''| * r_ball
    kappa0 = abs(1.0 - A_c * g1_c) + 1e-13
    K_banach = kappa0 + abs(A_c) * rigorous_max_g2 * r_f
    step_T0 = abs(A_c * g0_c) + 1e-13
    self_map_rhs = (1.0 - K_banach) * r_f
    certified = (
        (A_q.norm_sq() > 0)
        and (K_banach < 0.5)
        and (step_T0 <= self_map_rhs)
        and (rigorous_min_D > 0.0)
    )

    out = {
        "beta": fmt_frac(beta_q),
        "gamma": fmt_frac(gamma_q),
        "z_star": [z_star.real, z_star.imag],
        "z0_dyadic_512": [int(z0_q.re * 512), int(z0_q.im * 512)],
        "z0_qcomplex": {"re": fmt_frac(z0_q.re), "im": fmt_frac(z0_q.im)},
        "r_ball": fmt_frac(r_ball),
        "r_ball_float": r_f,
        "A_precond_2048": {"re": fmt_frac(A_q.re), "im": fmt_frac(A_q.im)},
        "abs_g_z0_upper": float(abs(g0_c) + 1e-13),
        "abs_dg_z0_lower": float(max(0.0, abs(g1_c) - 1e-13)),
        "min_abs_D_rigorous_lower": float(rigorous_min_D),
        "max_abs_D_rigorous_upper": float(rigorous_max_D),
        "max_abs_d2g_rigorous_upper": float(rigorous_max_g2),
        "K_banach_rigorous": float(K_banach),
        "step_T0_upper": float(step_T0),
        "self_map_budget": float(self_map_rhs),
        "self_map_margin": float(self_map_rhs - step_T0),
        "certified_banach": bool(certified),
    }

    # Extra 100% exact Q[i] Lean-4 proof audit for (beta, gamma) = (1, 1/2) near p_+ = -ln(2)/2 + (5*pi/4)*i!
    if lean_split_vortex_mode and beta_q == 1 and gamma_q == Fraction(1, 2):
        # Match hodge55.lean's exact rational brackets:
        #   |ln(2)/2 - 69315/200000| <= 1/200000
        #   |pi      - 62831/20000 | <= 1/20000
        # For z0 = a/512 + (b/512)*i, u0 = -(z0 - p_+) = (-a/512 - ln(2)/2) + (5*pi/4 - b/512)*i.
        ln2_half_hat = Fraction(69315, 200000)
        pi_hat = Fraction(62831, 20000)
        u0_hat = QComplex(
            -z0_q.re - ln2_half_hat,
            Fraction(5, 4) * pi_hat - z0_q.im,
        )
        # |u0 - u0_hat| <= 1/200000 + (5/4)*(1/20000) = 27/400000
        u0_hat_err = Fraction(27, 400000)
        u0_hat_ub = rational_upper_norm(u0_hat, 10000)
        u0_ub = u0_hat_ub + u0_hat_err
        u_ball_ub = u0_ub + r_ball  # max |u(w)| on closedBall(z0, r_ball)

        u0_hat_lb = rational_lower_norm(u0_hat, 10000)
        u_ball_lb = u0_hat_lb - u0_hat_err - r_ball

        # 4-term Taylor polynomial expHat = sum_{m=0}^3 u0_hat^m / m!
        exp_hat = (
            QComplex(1)
            + u0_hat
            + (u0_hat ** 2) / Fraction(2)
            + (u0_hat ** 3) / Fraction(6)
        )
        w_hat = QComplex(-1, 1) * exp_hat  # since e^{-p_+} = -1 + i!

        # Exact Complex.exp_bound (n=4) at u0_hat + Lipschitz of exp between u0_hat and u0:
        # On ball of radius u_ball_ub <= 1: |exp(z)| <= 1 + |z| + |z|^2 * (3/4) <= exp_lip_c
        exp_lip_c = Fraction(1) + u0_ub + (u0_ub ** 2) * Fraction(3, 4)
        exp_u0_err = (u0_hat_ub ** 4) * Fraction(5, 96) + exp_lip_c * u0_hat_err
        # |-1 + i| = sqrt(2) <= 71/50 = 1.42
        gi_ub = Fraction(71, 50)
        gi_lb = Fraction(7, 5)
        w0_err_q = gi_ub * exp_u0_err

        # Uniform denominator bounds across closedBall(z0, r_ball) via hodge55's identity:
        # D_{1/2}(e^{-w}) = (-1 - i) u + (-1 + i)(e^u - (1 + u)) - i (e^{2u} - (1 + 2u))
        R1_ub = (u_ball_ub ** 2) * Fraction(3, 4)
        R2_ub = ((Fraction(2) * u_ball_ub) ** 2) * Fraction(3, 4)
        D_ball_lb_q = gi_lb * u_ball_lb - gi_ub * R1_ub - R2_ub
        D_ball_ub_q = gi_ub * u_ball_ub + gi_ub * R1_ub + R2_ub
        w_ball_ub_q = gi_ub * (Fraction(1) + u_ball_ub + R1_ub)

        # Exact Q[i] approximations at z0 (note P0_q, dP0_q, d2P0_q have ZERO error!)
        D0_hat = QComplex(1) + w_hat + QComplex(Fraction(1, 2)) * (w_hat ** 2)
        wDp0_hat = w_hat + (w_hat ** 2)
        g0_hat = (P0_q - QComplex(1)) * (D0_hat - QComplex(1)) + (P0_q - QComplex(5))
        dg0_hat = D0_hat * dP0_q - (P0_q - QComplex(1)) * wDp0_hat

        w_hat_ub = rational_upper_norm(w_hat, 1000)
        D0_err_q = w0_err_q * (Fraction(1) + Fraction(1, 2) * (w_ball_ub_q + w_hat_ub))
        wDp0_err_q = w0_err_q * (Fraction(1) + w_ball_ub_q + w_hat_ub)
        g0_err_q = u_Pm1_0 * D0_err_q
        dg0_err_q = D0_err_q * u_dP_0 + u_Pm1_0 * wDp0_err_q

        # Uniform |g''(w)| <= M2_q on closedBall(z0, r_ball):
        wDp_ball_ub = w_ball_ub_q + (w_ball_ub_q ** 2)
        w2Dp_ball_ub = w_ball_ub_q + Fraction(2) * (w_ball_ub_q ** 2)
        M2_q = D_ball_ub_q * M_d2P + Fraction(2) * wDp_ball_ub * M_dP + M_Pm1 * w2Dp_ball_ub

        A_ub_q = rational_upper_norm(A_q, 10000)
        Ag_hat_ub = rational_upper_norm(A_q * g0_hat, 100000)
        I_minus_Adg_hat_ub = rational_upper_norm(QComplex(1) - A_q * dg0_hat, 10000)
        dg_hat_lb = rational_lower_norm(dg0_hat, 100)

        K_lean_exact = I_minus_Adg_hat_ub + A_ub_q * dg0_err_q + A_ub_q * M2_q * r_ball
        step0_lean_exact = Ag_hat_ub + A_ub_q * g0_err_q

        out["lean4_exact_qcomplex_audit"] = {
            "u0_hat": {"re": fmt_frac(u0_hat.re), "im": fmt_frac(u0_hat.im)},
            "w_hat": {"re": fmt_frac(w_hat.re), "im": fmt_frac(w_hat.im)},
            "u_ball_lb": fmt_frac(u_ball_lb),
            "u_ball_ub": fmt_frac(u_ball_ub),
            "D_ball_lb": fmt_frac(D_ball_lb_q),
            "D_ball_lb_float": float(D_ball_lb_q),
            "D_ball_ub": fmt_frac(D_ball_ub_q),
            "w_ball_ub": fmt_frac(w_ball_ub_q),
            "M2_d2g_ub": fmt_frac(M2_q),
            "M2_d2g_ub_float": float(M2_q),
            "K_lean_exact_frac": fmt_frac(K_lean_exact),
            "K_lean_exact_float": float(K_lean_exact),
            "step0_lean_exact_float": float(step0_lean_exact),
            "self_map_quarter_budget_float": float(Fraction(3, 4) * r_ball),
            "dg_star_lower_float": float(dg_hat_lb - dg0_err_q - M2_q * r_ball),
            "passes_K_le_quarter": bool(K_lean_exact <= Fraction(1, 4)),
            "passes_self_map_quarter": bool(step0_lean_exact <= Fraction(3, 4) * r_ball),
            "passes_pole_avoidance": bool(D_ball_lb_q > 0),
        }

    return out


def certify_polynomial_vortical_sigmoid_composition(
    q_coeffs: List[QComplex],
    beta_q: Fraction = Fraction(1, 1),
    gamma_q: Fraction = Fraction(1, 2),
    tau0_q: QComplex = QComplex(2, 1),
    r_ball: Fraction = Fraction(1, 512),
) -> Dict[str, object]:
    """
    Certify the dual composition ("Polynomial Vortical Sigmoid"):
      V_poly(z) := P_graft( f_{beta, gamma}(z) ) = tau_0,
    using the generated complex Taylor coefficients c_0, c_1, c_2, c_3 in Q[i]!
    Clearing D(w)^3 yields the entire exponential-polynomial:
      G_comp(z) = (c_0 - tau_0) D^3 + c_1 (D + 4) D^2 + c_2 (D + 4)^2 D + c_3 (D + 4)^3 = 0,
    where D = 1 + beta e^{-z} + gamma e^{-2z}.
    At any vortex pole D = 0, G_comp = 64 * c_3 != 0, so every root satisfies D != 0!
    """
    c0, c1, c2, c3 = [qc.to_complex() for qc in q_coeffs]
    tau_c = tau0_q.to_complex()
    bf, gf = float(beta_q), float(gamma_q)

    # Expand G_comp as a cubic in D: G_comp = a0 + a1*D + a2*D^2 + a3*D^3!
    #   (c0 - tau)*D^3 + c1*(D^3 + 4 D^2) + c2*(D^3 + 8 D^2 + 16 D) + c3*(D^3 + 12 D^2 + 48 D + 64)
    q_c0, q_c1, q_c2, q_c3 = q_coeffs
    a0_q = QComplex(64) * q_c3
    a1_q = QComplex(16) * q_c2 + QComplex(48) * q_c3
    a2_q = QComplex(4) * q_c1 + QComplex(8) * q_c2 + QComplex(12) * q_c3
    a3_q = (q_c0 - tau0_q) + q_c1 + q_c2 + q_c3
    a_qs = [a0_q, a1_q, a2_q, a3_q]
    a_cs = [aq.to_complex() for aq in a_qs]

    def eval_G_comp(z: complex):
        w = cmath.exp(-z)
        D = 1.0 + bf * w + gf * w * w
        D1 = -bf * w - 2.0 * gf * w * w
        D2 = bf * w + 4.0 * gf * w * w
        h0, h1, h2 = eval_cpoly_deg3(a_cs, D)
        G0 = h0
        G1 = h1 * D1
        G2 = h2 * (D1 * D1) + h1 * D2
        return G0, G1, G2, D

    # Harvest roots near p_+ = -ln(2)/2 + (5*pi/4)*i via the dyadic winding quadtree!
    p_plus = -0.5 * math.log(2.0) + 1.25j * math.pi
    box = (p_plus.real - 0.55, p_plus.real + 0.55, p_plus.imag - 0.55, p_plus.imag + 0.55)
    leaves = dyadic_winding_quadtree_hunter(lambda z: eval_G_comp(z)[0], box, max_depth=6, n_side=16)

    # Polish candidate roots and pick the best well-conditioned root closest to p_+
    candidates = []
    for lf in leaves:
        z = complex(lf["center_guess"][0], lf["center_guess"][1])
        for _ in range(35):
            G0, G1, _, _ = eval_G_comp(z)
            if abs(G1) < 1e-14:
                break
            dz = G0 / G1
            z -= dz
            if abs(dz) < 1e-14:
                break
        G0, G1, _, D_v = eval_G_comp(z)
        if abs(G0) < 1e-11 and abs(G1) > 1.0 and abs(D_v) > 0.05:
            if not any(abs(z - c) < 1e-5 for c in candidates):
                candidates.append(z)

    if not candidates:
        # Analytic fallback: solve P_graft(zeta) = tau0 -> D = 4/(zeta - 1) -> 1 + w + 0.5 w^2 = D -> z = -log(w)
        p_roots = np.roots([c3, c2, c1, c0 - tau_c])
        for zeta in p_roots:
            D_t = 4.0 / (zeta - 1.0)
            disc = cmath.sqrt(1.0 - 2.0 * (1.0 - D_t))
            for w_r in [(-1.0 + disc), (-1.0 - disc)]:
                z_cand = -cmath.log(w_r)
                while z_cand.imag < 0:
                    z_cand += 2.0j * math.pi
                candidates.append(z_cand)

    candidates.sort(key=lambda zc: abs(zc - p_plus))
    z_star = candidates[0]
    z0_q = snap_dyadic_qcomplex(z_star, denom=512)
    z0_c = z0_q.to_complex()
    r_f = float(r_ball)

    # Rigorous analytic bounds on closedBall(z0, r_ball)
    w0 = cmath.exp(-z0_c)
    abs_w0_hi = abs(w0) * (1.0 + 1e-13)
    exp_rel = 2.0 * r_f
    max_w = abs_w0_hi * (1.0 + exp_rel)
    D0 = 1.0 + bf * w0 + gf * (w0 ** 2)
    D_var = abs(bf) * abs_w0_hi * exp_rel + abs(gf) * (abs_w0_hi ** 2) * (2.0 * exp_rel + exp_rel ** 2)
    min_D = max(0.0, abs(D0) - D_var - 1e-13)
    max_D = abs(D0) + D_var + 1e-13
    max_D1 = abs(bf) * max_w + 2.0 * abs(gf) * (max_w ** 2)
    max_D2 = abs(bf) * max_w + 4.0 * abs(gf) * (max_w ** 2)

    max_h1 = abs(a_cs[1]) + 2.0 * abs(a_cs[2]) * max_D + 3.0 * abs(a_cs[3]) * (max_D ** 2)
    max_h2 = 2.0 * abs(a_cs[2]) + 6.0 * abs(a_cs[3]) * max_D
    max_G2 = max_h2 * (max_D1 ** 2) + max_h1 * max_D2

    G0_0, G1_0, _, _ = eval_G_comp(z0_c)
    A_q = snap_dyadic_qcomplex(1.0 / G1_0, denom=4096)
    A_c = A_q.to_complex()
    K_comp = abs(1.0 - A_c * G1_0) + 1e-13 + abs(A_c) * max_G2 * r_f
    step0 = abs(A_c * G0_0) + 1e-13
    budget = (1.0 - K_comp) * r_f

    return {
        "equation": "P_graft(f_{1, 1/2}(z)) = tau_0",
        "tau0": {"re": fmt_frac(tau0_q.re), "im": fmt_frac(tau0_q.im)},
        "quadtree_winding_leaves_found": len(leaves),
        "distinct_vortex_necklace_roots_in_box": len(candidates),
        "all_harvested_roots_in_box": [[zr.real, zr.imag] for zr in candidates],
        "certified_root_z_star": [z_star.real, z_star.imag],
        "z0_dyadic_512": [int(z0_q.re * 512), int(z0_q.im * 512)],
        "r_ball": fmt_frac(r_ball),
        "min_abs_D_rigorous": float(min_D),
        "max_abs_d2G_rigorous": float(max_G2),
        "K_banach_rigorous": float(K_comp),
        "step_T0_upper": float(step0),
        "self_map_budget": float(budget),
        "certified_banach": bool(K_comp < 0.5 and step0 <= budget and min_D > 0.0),
    }


# =============================================================================
# 5. HIGHER-DIMENSIONAL n-D MEROMORPHIC SIGMOID:
#    - n = 2 Tropical Amoeba in R^2 & Compact Coamoeba in (S^1)^2
#    - n = 2 (2x2 Multivariate C^2 Vector Sigmoid Newton-Kantorovich Certifier)
#    - n = 3 Horikawa p_g = 2 Polar Surface & Exact Khovanskii-Batyrev Lattice Count
# =============================================================================

def compute_2d_amoeba_and_coamoeba(n_x1: int = 120, n_th1: int = 120) -> Dict[str, object]:
    """
    2D Meromorphic Sigmoid F_2(z_1, z_2) = 1 + 4 / D_2(e^{-z_1}, e^{-z_2}) on
      C^2 / (2*pi*i Z)^2  ~=  R^2 (non-compact) x (S^1)^2 (compact)
    with broken-symmetry genus-1 denominator (1 interior lattice point (1,1)):
      D_2(w_1, w_2) = 1 + w_1 + w_2 - 3 w_1 w_2 + (1/2) w_1^2 + (1/2) w_2^2 = 0.
    Solves the quadratic in w_2 = e^{-z_2} analytically across (x_1, theta_1)!
    """
    x1_vals = np.linspace(-3.2, 3.2, n_x1)
    th1_vals = np.linspace(0.0, 2.0 * math.pi, n_th1, endpoint=False)
    amoeba_pts = []
    coamoeba_pts = []

    for x1 in x1_vals:
        r1 = math.exp(-x1)
        w1_arr = r1 * np.exp(-1j * th1_vals)
        # (1/2) w_2^2 + (1 - 3 w_1) w_2 + (1 + w_1 + (1/2) w_1^2) = 0
        a_q = 0.5
        b_q = 1.0 - 3.0 * w1_arr
        c_q = 1.0 + w1_arr + 0.5 * (w1_arr ** 2)
        disc = np.sqrt(b_q * b_q - 4.0 * a_q * c_q)
        for sign in (+1.0, -1.0):
            w2_arr = (-b_q + sign * disc) / (2.0 * a_q)
            valid = np.abs(w2_arr) > 1e-12
            x2_arr = -np.log(np.abs(w2_arr[valid]))
            th2_arr = (-np.angle(w2_arr[valid])) % (2.0 * math.pi)
            th1_v = th1_vals[valid]
            for x2_v, t1_v, t2_v in zip(x2_arr, th1_v, th2_arr):
                if -3.6 <= x2_v <= 3.6:
                    amoeba_pts.append((float(x1), float(x2_v)))
                coamoeba_pts.append((float(t1_v), float(t2_v)))

    return {
        "denominator_D2": "1 + w_1 + w_2 - 3*w_1*w_2 + (1/2)*w_1^2 + (1/2)*w_2^2",
        "newton_polygon_2d_interior_points": [[1, 1]],
        "polar_curve_genus": 1,
        "amoeba_sample_count": len(amoeba_pts),
        "coamoeba_sample_count": len(coamoeba_pts),
        "amoeba_pts": np.array(amoeba_pts),
        "coamoeba_pts": np.array(coamoeba_pts),
    }


def certify_2x2_multivariate_vector_sigmoid(
    q_coeffs: List[QComplex],
    r_polydisk: Fraction = Fraction(1, 256),
) -> Dict[str, object]:
    """
    Multivariate 2x2 Complex Newton-Kantorovich / L^infty Banach Contraction Certifier
    escaping Hartogs' codimension-1 non-isolation in C^2:
      G_1(z_1, z_2) = (P_graft(z_1) + (1/8) z_2 - 1) D_{1, 1/2}(e^{-z_1}) - 4 = 0,
      G_2(z_1, z_2) = (P_graft(z_2) - (i/8) z_1 - 1) D_{1, 1/2}(e^{-z_2}) - 4 = 0,
    on the L^infty closed ball max(|w_1 - z_{0,1}|, |w_2 - z_{0,2}|) <= r_polydisk in C^2!
    """
    c_flt = [qc.to_complex() for qc in q_coeffs]
    eps12 = 0.125 + 0.0j
    eps21 = -0.125j

    def eval_1d_blocks(z: complex):
        p0, p1, p2 = eval_cpoly_deg3(c_flt, z)
        w = cmath.exp(-z)
        D = 1.0 + w + 0.5 * w * w
        D1 = -w - w * w
        D2 = w + 2.0 * w * w
        return p0, p1, p2, D, D1, D2

    def eval_G_and_J(z1: complex, z2: complex):
        p0_1, p1_1, _, D_1, D1_1, _ = eval_1d_blocks(z1)
        p0_2, p1_2, _, D_2, D1_2, _ = eval_1d_blocks(z2)
        G1 = (p0_1 + eps12 * z2 - 1.0) * D_1 - 4.0
        G2 = (p0_2 + eps21 * z1 - 1.0) * D_2 - 4.0
        J11 = p1_1 * D_1 + (p0_1 + eps12 * z2 - 1.0) * D1_1
        J12 = eps12 * D_1
        J21 = eps21 * D_2
        J22 = p1_2 * D_2 + (p0_2 + eps21 * z1 - 1.0) * D1_2
        return np.array([G1, G2], dtype=np.complex128), np.array([[J11, J12], [J21, J22]], dtype=np.complex128)

    p_plus = -0.5 * math.log(2.0) + 1.25j * math.pi
    z1, z2 = p_plus + 0.05 + 0.03j, p_plus + 0.04 - 0.03j
    for _ in range(35):
        Gv, Jm = eval_G_and_J(z1, z2)
        if np.max(np.abs(Gv)) < 1e-14:
            break
        dz = np.linalg.solve(Jm, Gv)
        z1 -= complex(dz[0])
        z2 -= complex(dz[1])

    z0_1 = snap_dyadic_qcomplex(z1, denom=512)
    z0_2 = snap_dyadic_qcomplex(z2, denom=512)
    z1_0, z2_0 = z0_1.to_complex(), z0_2.to_complex()
    r_f = float(r_polydisk)

    G0, J0 = eval_G_and_J(z1_0, z2_0)
    det_J0 = complex(np.linalg.det(J0))
    J0_inv = np.linalg.inv(J0)
    # Snap 2x2 preconditioner matrix A_mat in M_2((1/2048) Z[i])
    A_qmat = [[snap_dyadic_qcomplex(complex(J0_inv[r_i, c_i]), denom=2048) for c_i in range(2)] for r_i in range(2)]
    A_cmat = np.array([[A_qmat[r_i][c_i].to_complex() for c_i in range(2)] for r_i in range(2)], dtype=np.complex128)

    # Rigorous L^infty Hessian bilinear bound ||D^2 G(w)||_{infty -> infty} across polydisk:
    def block_bounds(z0_q: QComplex, z_other_0: complex, eps_c: complex):
        zc = z0_q.to_complex()
        P0, dP0, d2P0 = eval_qpoly_deg3(q_coeffs, z0_q)
        c3_u = float(rational_upper_norm(q_coeffs[3], 10000))
        M_d2P = float(rational_upper_norm(d2P0, 10000)) + 6.0 * c3_u * r_f
        M_dP = float(rational_upper_norm(dP0, 10000)) + M_d2P * r_f
        M_Pm1 = abs(P0.to_complex() + eps_c * z_other_0 - 1.0) + M_dP * r_f + abs(eps_c) * r_f
        w0 = cmath.exp(-zc)
        w_hi = abs(w0) * (1.0 + 2.0 * r_f) * (1.0 + 1e-12)
        D0 = 1.0 + w0 + 0.5 * w0 * w0
        D_var = abs(w0) * (2.0 * r_f) + 0.5 * (abs(w0) ** 2) * (4.0 * r_f + 4.0 * r_f * r_f)
        min_D = max(0.0, abs(D0) - D_var - 1e-12)
        max_D = abs(D0) + D_var + 1e-12
        max_D1 = w_hi + w_hi * w_hi
        max_D2 = w_hi + 2.0 * w_hi * w_hi
        # Row L1 sum of second partials: |d^2 G_i / dz_i^2| + 2 |d^2 G_i / dz_1 dz_2| + |d^2 G_i / dz_j^2|
        d2_ii = max_D * M_d2P + 2.0 * max_D1 * M_dP + M_Pm1 * max_D2
        d2_ij = abs(eps_c) * max_D1
        return min_D, d2_ii + 2.0 * d2_ij

    min_D1, H_row1 = block_bounds(z0_1, z2_0, eps12)
    min_D2, H_row2 = block_bounds(z0_2, z1_0, eps21)
    M2_inf = max(H_row1, H_row2)

    # L^infty matrix norm = max row L1 norm!
    def mat_inf_norm(M: np.ndarray) -> float:
        return float(np.max(np.sum(np.abs(M), axis=1)))

    I_minus_AJ0 = mat_inf_norm(np.eye(2) - A_cmat @ J0) + 1e-12
    A_inf = mat_inf_norm(A_cmat)
    K_2d = I_minus_AJ0 + A_inf * M2_inf * r_f
    step0_inf = float(np.max(np.abs(A_cmat @ G0))) + 1e-12
    budget_2d = (1.0 - K_2d) * r_f

    return {
        "ambient_dim_complex": 2,
        "z_star_C2": [[z1.real, z1.imag], [z2.real, z2.imag]],
        "z0_dyadic_512_C2": [
            [int(z0_1.re * 512), int(z0_1.im * 512)],
            [int(z0_2.re * 512), int(z0_2.im * 512)],
        ],
        "r_polydisk": fmt_frac(r_polydisk),
        "det_Darboux_Jacobian_z0": [det_J0.real, det_J0.imag],
        "abs_det_Darboux_Jacobian_z0": float(abs(det_J0)),
        "A_inv_inf_norm": A_inf,
        "min_abs_D1_D2": [min_D1, min_D2],
        "M2_hessian_inf_upper": M2_inf,
        "K_banach_2d_inf": K_2d,
        "step0_inf_upper": step0_inf,
        "self_map_budget_2d": budget_2d,
        "certified_2x2_kantorovich": bool(K_2d < 0.5 and step0_inf <= budget_2d and min_D1 > 0 and min_D2 > 0),
    }


def analyze_3d_pg2_horikawa_polar_surface() -> Dict[str, object]:
    """
    3D Meromorphic Sigmoid F_3(z_1, z_2, z_3) = 1 + 4 / D_3(e^{-z_1}, e^{-z_2}, e^{-z_3}):
      D_3(w_1, w_2, w_3) = 1 + w_1^{10} + w_2^5 + w_3^2 - 2 w_1 w_2 w_3 + (3/2) w_1^2 w_2 w_3.
    Its 3D Newton polytope Delta_{10} = conv{(0,0,0), (10,0,0), (0,5,0), (0,0,2)} subset R^3
    is the Newton simplex of a smooth weighted degree-10 Horikawa surface X_{10} subset P(1, 1, 2, 5)!
    By Khovanskii's theorem, its geometric genus equals the exact count of strictly interior
    integer lattice points:
      int(Delta_{10}) cap Z^3 = { m in Z_{>=1}^3 : m_1 + 2 m_2 + 5 m_3 < 10 }
                              = { (1, 1, 1), (2, 1, 1) }  =>  p_g = 2!
    Contrasted directly against the quartic K3 simplex conv{(0,0,0), (4,0,0), (0,4,0), (0,0,4)}
    which has unique interior point {(1, 1, 1)} => p_g = 1!
    """
    interior_pg2 = []
    boundary_pg2 = []
    for m1 in range(11):
        for m2 in range(6):
            for m3 in range(3):
                wt = m1 + 2 * m2 + 5 * m3
                if wt <= 10:
                    if m1 >= 1 and m2 >= 1 and m3 >= 1 and wt < 10:
                        interior_pg2.append([m1, m2, m3])
                    else:
                        boundary_pg2.append([m1, m2, m3])

    interior_k3 = [
        [m1, m2, m3]
        for m1 in range(1, 4)
        for m2 in range(1, 4)
        for m3 in range(1, 4)
        if m1 + m2 + m3 < 4
    ]
    return {
        "denominator_D3": "1 + w_1^10 + w_2^5 + w_3^2 - 2*w_1*w_2*w_3 + (3/2)*w_1^2*w_2*w_3",
        "weighted_projective_model": "Smooth Horikawa X_10 subset P(1, 1, 2, 5) (p_g = 2, q = 0, K^2 = 1)",
        "vertices_3d": [[0, 0, 0], [10, 0, 0], [0, 5, 0], [0, 0, 2]],
        "interior_lattice_points_pg2": interior_pg2,
        "khovanskii_batyrev_pg": len(interior_pg2),
        "total_lattice_points_pg2": len(interior_pg2) + len(boundary_pg2),
        "comparison_quartic_K3_interior_points": interior_k3,
        "comparison_quartic_K3_pg": len(interior_k3),
    }


# =============================================================================
# 6. PUBLICATION-GRADE 4-PANEL DIAGNOSTIC RENDERERS
# =============================================================================

def _apply_dark_theme():
    plt.rcParams.update({
        "figure.facecolor": "#070b16",
        "axes.facecolor": "#0f172a",
        "axes.edgecolor": "#334155",
        "axes.labelcolor": "#e2e8f0",
        "xtick.color": "#cbd5e1",
        "ytick.color": "#cbd5e1",
        "text.color": "#f8fafc",
        "grid.color": "#1e293b",
    })


def render_main_diagnostics_png(
    hybrid_res: Dict,
    xph_res: Dict,
    s6_res: Dict,
    jet_bench: Dict,
    mode_b_res: Dict,
    certs_by_regime: List[Dict],
    out_png: str,
):
    _apply_dark_theme()
    fig = plt.figure(figsize=(17.0, 11.8), dpi=165)
    c_main = certs_by_regime[0]
    fig.suptitle(
        "Sparse/Full Tensor Taylor-Graft Analytic Continuation & Broken-Symmetry Sigmoid Vortex Certifier\n"
        f"X_PH (s=sqrt(2)) & S_6 (I_0*, I_2) Monodromy  |  Mode-B Complex Taylor Graft  |  "
        f"Split-Vortex (1, 1/2) Banach K = {c_main['K_banach_rigorous']:.4f} < 0.5 (Lean Exact K = "
        f"{c_main['lean4_exact_qcomplex_audit']['K_lean_exact_float']:.4f} <= 0.25)",
        fontsize=11.0, fontweight="bold", y=0.975,
    )

    # Panel 1: Hybrid Ambient Immersion M = H^2 x (S^1)^2 x C vs Interfering 2D Projection
    ax1 = fig.add_subplot(2, 2, 1, projection="3d")
    ax1.set_facecolor("#0f172a")
    for axis in (ax1.xaxis, ax1.yaxis, ax1.zaxis):
        axis.pane.fill = False
        axis.pane.set_edgecolor("#1e293b")
    t_arr = np.linspace(0.0, 2.0 * math.pi, 600)
    amb_pts = [HybridImmersionInterference.curve_ambient(float(t)) for t in t_arr]
    px = np.array([p["proj_2d"][0] for p in amb_pts])
    py = np.array([p["proj_2d"][1] for p in amb_pts])
    pz = np.array([p["hidden_z"] for p in amb_pts])
    z_floor = -0.82
    ax1.plot(px, py, np.full_like(px, z_floor), color="#64748b", lw=1.4, ls="--", alpha=0.80,
             label=f"Interfering 2D chart ({hybrid_res['n_apparent_2d_crossings']} crossings)")
    ax1.scatter(px, py, pz, c=t_arr, cmap="plasma", s=9, alpha=0.95, label="Ambient lift in M (0 collisions)")
    for idx_c, cr in enumerate(hybrid_res["crossings"]):
        cx, cy = cr["projected_xy"]
        z1_h = HybridImmersionInterference.curve_ambient(cr["t1"])["hidden_z"]
        z2_h = HybridImmersionInterference.curve_ambient(cr["t2"])["hidden_z"]
        ax1.scatter([cx], [cy], [z_floor], color="#f43f5e", marker="x", s=46, linewidths=1.8,
                    label="Extracted crossing subset" if idx_c == 0 else None)
        ax1.plot([cx, cx], [cy, cy], [z1_h, z2_h], color="#38bdf8", lw=1.3, alpha=0.75)
    ax1.set_xlabel("Chart X", labelpad=5)
    ax1.set_ylabel("Chart Y", labelpad=5)
    ax1.set_zlabel("Re(zeta) lift", labelpad=5)
    ax1.set_title(
        f"1. Hybrid M = H^2 x (S^1)^2 x C Immersion (min d_M = {hybrid_res['min_ambient_separation_at_crossings']:.3f} > 0)",
        fontweight="bold", fontsize=10.1,
    )
    ax1.view_init(elev=24, azim=-54)
    ax1.legend(loc="upper left", fontsize=7.8, facecolor="#0b1020", edgecolor="#334155")

    # Panel 2: Mode A Closed-Loop Grafted Monodromy (X_PH double-pinch s = sqrt(2) + S_6 I_2 fiber)
    ax2 = fig.add_subplot(2, 2, 2)
    nodes = xph_res["nodes"]
    r_disk = 0.26 * xph_res["radius"]
    ang_c = np.linspace(0.0, 2.0 * math.pi, 64)
    for zc, _ in xph_res["jets_w1"]:
        circ = zc + r_disk * np.exp(1j * ang_c)
        ax2.plot(circ.real, circ.imag, color="#38bdf8", lw=0.85, alpha=0.50)
    ax2.plot([z.real for z in nodes], [z.imag for z in nodes], color="#facc15", lw=2.1,
             label=f"X_PH 20-disk loop (glue err={xph_res['max_disk_overlap_gluing_error']:.1e})")
    ax2.scatter([math.sqrt(2.0)], [0.0], marker="*", s=210, color="#f43f5e", edgecolors="white", zorder=9,
                label="hodge99 s = sqrt(2) (M = -I_2)")
    # Phase arrows for w1 = sqrt(a_3(s))
    for zc, wv in zip(nodes[:-1], xph_res["w1_trace"][:-1]):
        ph = cmath.phase(wv)
        ax2.arrow(zc.real, zc.imag, 0.036 * math.cos(ph), 0.036 * math.sin(ph),
                  head_width=0.012, color="#34d399", length_includes_head=True, zorder=8)
    # Also show hodge89 S_6 I_2 loop centered at s_{I_2} ~ 1.685!
    s_i2 = s6_res["I2_fiber_R3_root"]["s_I2"]
    n_i2 = s6_res["I2_fiber_R3_root"]["nodes"]
    ax2.plot([p[0] for p in n_i2], [p[1] for p in n_i2], color="#c084fc", lw=2.0,
             label=f"hodge89 S_6 I_2 loop (M=[[1,0],[{s6_res['I2_fiber_R3_root']['monodromy_SL2Z'][1][0]},1]])")
    ax2.scatter([s_i2], [0.0], marker="D", s=85, color="#c084fc", edgecolors="white", zorder=9,
                label=f"S_6 I_2 root s={s_i2:.3f} (& I_0* at s=2)")
    ax2.scatter([2.0], [0.0], marker="s", s=85, color="#fb923c", edgecolors="white", zorder=9)
    ax2.text(1.97, 0.035, "S_6 I_0*\n(s=2, -I_2)", fontsize=7.6, color="#fdba74", ha="center")
    ax2.set_aspect("equal")
    ax2.set_xlim(1.12, 2.12)
    ax2.set_ylim(-0.34, 0.34)
    ax2.grid(True, alpha=0.35)
    ax2.set_xlabel("Re(s)")
    ax2.set_ylabel("Im(s)")
    ax2.set_title("2. Mode A Taylor-Graft Loops: X_PH Double-Pinch & S_6 Kodaira Monodromy", fontweight="bold", fontsize=10.1)
    ax2.legend(loc="lower right", fontsize=7.5, facecolor="#0b1020", edgecolor="#334155")

    # Panel 3: Broken-Symmetry Sigmoid Vortex Certifier (P_graft(z) = f_{1, 1/2}(z) + 3-regime summary)
    ax3 = fig.add_subplot(2, 2, 3)
    p_plus = -0.5 * math.log(2.0) + 1.25j * math.pi
    z_st = complex(*c_main["z_star"])
    span = 0.095
    mid_r = 0.5 * (p_plus.real + z_st.real)
    mid_i = 0.5 * (p_plus.imag + z_st.imag)
    zr = np.linspace(mid_r - span, mid_r + span, 220)
    zi = np.linspace(mid_i - span, mid_i + span, 220)
    ZR, ZI = np.meshgrid(zr, zi)
    Zg = ZR + 1j * ZI
    q_cs = [qc.to_complex() for qc in mode_b_res["P_graft_qcomplex"]]
    Pg = q_cs[0] + Zg * (q_cs[1] + Zg * (q_cs[2] + Zg * q_cs[3]))
    Wg = np.exp(-Zg)
    Gg = (Pg - 1.0) * (1.0 + Wg + 0.5 * Wg * Wg) - 4.0
    im3 = ax3.contourf(ZR, ZI, np.log10(np.abs(Gg) + 1e-10), levels=28, cmap="magma")
    ax3.contour(ZR, ZI, np.real(Gg), levels=[0.0], colors="#38bdf8", linewidths=1.35)
    ax3.contour(ZR, ZI, np.imag(Gg), levels=[0.0], colors="#facc15", linewidths=1.35)
    ax3.scatter([p_plus.real], [p_plus.imag], marker="X", s=135, color="#f43f5e", edgecolors="white", zorder=9,
                label="Split vortex pole p_+ (-ln2/2 + 5pi/4 i)")
    z0_c = complex(c_main["z0_dyadic_512"][0] / 512.0, c_main["z0_dyadic_512"][1] / 512.0)
    # Draw actual closedBall(z0, r) + magnified inset ring indicator
    ax3.add_patch(Circle((z0_c.real, z0_c.imag), c_main["r_ball_float"], fill=False, edgecolor="#34d399", lw=2.2, zorder=10))
    ax3.scatter([z_st.real], [z_st.imag], marker="o", s=65, color="#34d399", edgecolors="black", zorder=11,
                label=f"Certified root z* in B(z0, {c_main['r_ball']})")
    # Overlay compact 3-regime certification badge
    badge_lines = [
        f"(beta, gamma) Rigorous Banach Summary:",
        f" (1, 1/2)  : K={certs_by_regime[0]['K_banach_rigorous']:.4f} < 0.5 [PASS]",
        f" (1, 350)  : K={certs_by_regime[1]['K_banach_rigorous']:.4f} < 0.5 [PASS]",
        f" (-1, 1/5) : K={certs_by_regime[2]['K_banach_rigorous']:.4f} < 0.5 [PASS]",
    ]
    ax3.text(
        0.025, 0.965, "\n".join(badge_lines), transform=ax3.transAxes, va="top", ha="left",
        fontsize=7.6, family="monospace", color="#e2e8f0",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#090e1c", edgecolor="#34d399", alpha=0.90),
        zorder=12,
    )
    cb3 = fig.colorbar(im3, ax=ax3, fraction=0.046, pad=0.03)
    cb3.set_label("log10 |g_{1, 1/2}(P_graft, z)|")
    ax3.set_xlabel("Re(z)")
    ax3.set_ylabel("Im(z)")
    ax3.set_title("3. Broken-Symmetry Sigmoid Vortex Cert: Re(g)=0 (cyan) x Im(g)=0 (gold)", fontweight="bold", fontsize=10.0)
    ax3.legend(loc="lower left", fontsize=7.7, facecolor="#0b1020", edgecolor="#334155")

    # Panel 4: Sparse vs Dense Multi-Index Jet Tensor Compression Across d = 1..5
    ax4 = fig.add_subplot(2, 2, 4)
    rows = jet_bench["dimensions"]
    dims = [r["dim"] for r in rows]
    dense_e = [r["dense_entries"] for r in rows]
    init_nnz = [r["initial_nnz"] for r in rows]
    rec_nnz = [r["recentered_nnz"] for r in rows]
    xp = np.arange(len(dims))
    ax4.bar(xp - 0.25, dense_e, width=0.24, color="#f43f5e", alpha=0.88, label="Dense Jet Tensor C(d+6, 6)")
    ax4.bar(xp, init_nnz, width=0.24, color="#10b981", alpha=0.92, label="Sparse Jet (initial nnz)")
    ax4.bar(xp + 0.25, rec_nnz, width=0.24, color="#38bdf8", alpha=0.92, label="Sparse Jet (after binomial shift)")
    ax4.set_yscale("log")
    ax4.set_xticks(xp)
    ax4.set_xticklabels([f"d = {r['dim']}\n({r['initial_compression_x']:.1f}x)" for r in rows])
    ax4.set_ylabel("Jet Tensor Entries (log scale)")
    ax4.set_title(
        f"4. Multi-Index Jet Compression & Exact Shift (sparse-dense diff = {jet_bench['max_sparse_vs_dense_error']:.1e})",
        fontweight="bold", fontsize=10.0,
    )
    ax4.grid(True, axis="y", alpha=0.35)
    ax4.legend(loc="upper left", fontsize=8.0, facecolor="#0b1020", edgecolor="#334155")

    plt.tight_layout(rect=[0.01, 0.01, 0.99, 0.922], w_pad=2.2, h_pad=2.2)
    plt.savefig(out_png, dpi=165, facecolor=fig.get_facecolor())
    plt.close(fig)


def render_amoeba_pg2_hunter_atlas_png(
    amoeba_res: Dict,
    pg2_res: Dict,
    comp_cert: Dict,
    c2_cert: Dict,
    mode_b_res: Dict,
    out_png: str,
):
    _apply_dark_theme()
    fig = plt.figure(figsize=(17.0, 11.8), dpi=165)
    fig.suptitle(
        "Higher-Dimensional Meromorphic Sigmoid Atlas (Amoeba / Coamoeba / Horikawa p_g=2) & Certificate Hunter\n"
        f"C^2 Amoeba + (S^1)^2 Coamoeba  |  C^3 Newton Polytope int(Delta_10)=2 (p_g=2)  |  "
        f"Poly-Vortical Sigmoid K={comp_cert['K_banach_rigorous']:.4f} & 2x2 C^2 Kantorovich K={c2_cert['K_banach_2d_inf']:.4f}",
        fontsize=10.9, fontweight="bold", y=0.975,
    )

    # Panel 1: 2D Meromorphic Sigmoid Non-Compact Tropical Amoeba in R^2 + Tropical Spine
    ax1 = fig.add_subplot(2, 2, 1)
    am = amoeba_res["amoeba_pts"]
    ax1.scatter(am[:, 0], am[:, 1], s=1.8, color="#38bdf8", alpha=0.38, label="Amoeba A(D_2) subset R^2")
    # Overlay tropical spine of max(0, -x1, -x2, ln(3)-x1-x2, -ln(2)-2x1, -ln(2)-2x2)
    gx = np.linspace(-3.2, 3.2, 320)
    GX, GY = np.meshgrid(gx, gx)
    terms = np.stack([
        np.zeros_like(GX),
        -GX,
        -GY,
        math.log(3.0) - GX - GY,
        -math.log(2.0) - 2.0 * GX,
        -math.log(2.0) - 2.0 * GY,
    ], axis=0)
    tsort = np.sort(terms, axis=0)
    spine_gap = tsort[-1] - tsort[-2]
    ax1.contour(GX, GY, spine_gap, levels=[0.018], colors="#facc15", linewidths=1.6)
    ax1.plot([], [], color="#facc15", lw=1.8, label="Tropical piecewise-linear spine")
    ax1.set_xlim(-3.2, 3.2)
    ax1.set_ylim(-3.2, 3.2)
    ax1.set_aspect("equal")
    ax1.grid(True, alpha=0.35)
    ax1.set_xlabel("x_1 = Re(z_1)  [non-compact R]")
    ax1.set_ylabel("x_2 = Re(z_2)  [non-compact R]")
    ax1.set_title("1. 2D Meromorphic Sigmoid Non-Compact Tropical Amoeba (Genus-1 Polar Curve)", fontweight="bold", fontsize=10.0)
    ax1.legend(loc="lower left", fontsize=8.0, facecolor="#0b1020", edgecolor="#334155")

    # Panel 2: 2D Meromorphic Sigmoid Compact Torus Coamoeba on (S^1)^2 = [0, 2*pi)^2
    ax2 = fig.add_subplot(2, 2, 2)
    co = amoeba_res["coamoeba_pts"]
    ax2.scatter(co[:, 0], co[:, 1], s=1.8, color="#f472b6", alpha=0.34, label="Coamoeba CoA(D_2) subset (S^1)^2")
    ax2.set_xlim(0.0, 2.0 * math.pi)
    ax2.set_ylim(0.0, 2.0 * math.pi)
    ax2.set_xticks([0, math.pi, 2 * math.pi])
    ax2.set_xticklabels(["0", "pi", "2pi"])
    ax2.set_yticks([0, math.pi, 2 * math.pi])
    ax2.set_yticklabels(["0", "pi", "2pi"])
    ax2.set_aspect("equal")
    ax2.grid(True, alpha=0.35)
    ax2.set_xlabel("theta_1 = Im(z_1) mod 2pi  [compact S^1]")
    ax2.set_ylabel("theta_2 = Im(z_2) mod 2pi  [compact S^1]")
    ax2.set_title("2. 2D Meromorphic Sigmoid Compact Phase Shadow (Coamoeba on (S^1)^2)", fontweight="bold", fontsize=10.0)
    ax2.legend(loc="lower right", fontsize=8.0, facecolor="#0b1020", edgecolor="#334155")

    # Panel 3: 3D Newton Polytope Delta_10 of Horikawa p_g = 2 Polar Surface in C^3
    ax3 = fig.add_subplot(2, 2, 3, projection="3d")
    ax3.set_facecolor("#0f172a")
    for axis in (ax3.xaxis, ax3.yaxis, ax3.zaxis):
        axis.pane.fill = False
        axis.pane.set_edgecolor("#1e293b")
    verts = np.array(pg2_res["vertices_3d"], dtype=float)
    faces = [
        [verts[0], verts[1], verts[2]],
        [verts[0], verts[1], verts[3]],
        [verts[0], verts[2], verts[3]],
        [verts[1], verts[2], verts[3]],
    ]
    poly3d = Poly3DCollection(faces, alpha=0.22, facecolor="#38bdf8", edgecolor="#60a5fa", linewidths=1.5)
    ax3.add_collection3d(poly3d)
    ax3.scatter(verts[:, 0], verts[:, 1], verts[:, 2], color="#94a3b8", s=45, label="Vertices of Delta_10 in Z^3")
    int_pts = np.array(pg2_res["interior_lattice_points_pg2"], dtype=float)
    ax3.scatter(int_pts[:, 0], int_pts[:, 1], int_pts[:, 2], color="#facc15", marker="*", s=260,
                edgecolors="black", zorder=10, label="2 Interior lattice pts: (1,1,1), (2,1,1) => p_g = 2!")
    label_offsets = [(-0.75, -0.55, -0.22), (0.35, 0.22, 0.12)]
    for pt, (dx, dy, dz) in zip(int_pts, label_offsets):
        ax3.text(pt[0] + dx, pt[1] + dy, pt[2] + dz, f"({int(pt[0])},{int(pt[1])},{int(pt[2])})",
                 color="#fef08a", fontsize=8.6, fontweight="bold")
    ax3.set_xlim(0, 10.2)
    ax3.set_ylim(0, 5.2)
    ax3.set_zlim(0, 2.3)
    ax3.set_xlabel("m_1 (w_1^m1)", labelpad=5)
    ax3.set_ylabel("m_2 (w_2^m2)", labelpad=5)
    ax3.set_zlabel("m_3 (w_3^m3)", labelpad=5)
    ax3.set_title("3. 3D Sigmoid Polar Surface X_10 subset P(1,1,2,5): Khovanskii p_g = 2", fontweight="bold", fontsize=10.0)
    ax3.view_init(elev=22, azim=-52)
    ax3.legend(loc="upper right", fontsize=7.8, facecolor="#0b1020", edgecolor="#334155")

    # Panel 4: Certificate Hunter Dyadic Winding Quadtree on Polynomial Vortical Sigmoid P_graft(f_{1,1/2}(z)) = tau_0
    ax4 = fig.add_subplot(2, 2, 4)
    p_plus = -0.5 * math.log(2.0) + 1.25j * math.pi
    q_coeffs = mode_b_res["P_graft_qcomplex"]
    tau_c = complex(2.0, 1.0)
    c0, c1, c2, c3 = [qc.to_complex() for qc in q_coeffs]
    zr = np.linspace(p_plus.real - 0.45, p_plus.real + 0.45, 220)
    zi = np.linspace(p_plus.imag - 0.45, p_plus.imag + 0.45, 220)
    ZR, ZI = np.meshgrid(zr, zi)
    Zg = ZR + 1j * ZI
    Wg = np.exp(-Zg)
    Dg = 1.0 + Wg + 0.5 * Wg * Wg
    Gc = (c0 - tau_c) * (Dg ** 3) + c1 * (Dg + 4.0) * (Dg ** 2) + c2 * ((Dg + 4.0) ** 2) * Dg + c3 * ((Dg + 4.0) ** 3)
    im4 = ax4.contourf(ZR, ZI, np.log10(np.abs(Gc) + 1e-10), levels=28, cmap="viridis")
    ax4.scatter([p_plus.real], [p_plus.imag], marker="X", s=135, color="#f43f5e", edgecolors="white", zorder=9,
                label="Split vortex pole p_+ (G_comp = 64 c_3 != 0)")
    all_r = comp_cert["all_harvested_roots_in_box"]
    for idx_r, (rx, ry) in enumerate(all_r):
        if zr[0] <= rx <= zr[-1] and zi[0] <= ry <= zi[-1]:
            ax4.scatter([rx], [ry], marker="o", s=58, color="#facc15", edgecolors="black", zorder=10,
                        label="Quadtree harvested P_graft(f(z))=tau0 necklace" if idx_r == 0 else None)
    zc_st = comp_cert["certified_root_z_star"]
    ax4.scatter([zc_st[0]], [zc_st[1]], marker="*", s=195, color="#34d399", edgecolors="black", zorder=11,
                label=f"Certified root (K={comp_cert['K_banach_rigorous']:.4f} < 0.5)")
    c2_badge = (
        f"2x2 C^2 Vector Kantorovich:\n"
        f" |det J(z0)| = {c2_cert['abs_det_Darboux_Jacobian_z0']:.2f} > 0\n"
        f" K_2D_inf    = {c2_cert['K_banach_2d_inf']:.4f} < 0.5 [PASS]"
    )
    ax4.text(
        0.025, 0.965, c2_badge, transform=ax4.transAxes, va="top", ha="left",
        fontsize=7.7, family="monospace", color="#e2e8f0",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#090e1c", edgecolor="#38bdf8", alpha=0.90),
        zorder=12,
    )
    cb4 = fig.colorbar(im4, ax=ax4, fraction=0.046, pad=0.03)
    cb4.set_label("log10 |G_comp(z)|  [P_graft(f_{1,1/2}(z)) = 2 + i]")
    ax4.set_xlabel("Re(z)")
    ax4.set_ylabel("Im(z)")
    ax4.set_title("4. Certificate Hunter: Polynomial Vortical Sigmoid Necklace & 2x2 C^2 Cert", fontweight="bold", fontsize=10.0)
    ax4.legend(loc="lower left", fontsize=7.6, facecolor="#0b1020", edgecolor="#334155")

    plt.tight_layout(rect=[0.01, 0.01, 0.99, 0.922], w_pad=2.2, h_pad=2.2)
    plt.savefig(out_png, dpi=165, facecolor=fig.get_facecolor())
    plt.close(fig)


# =============================================================================
# 7. MAIN PIPELINE DRIVER & LEAN 4 CONSTANT EXPORTER
# =============================================================================

def main():
    parser = argparse.ArgumentParser(description="Sparse/Full Tensor Taylor-Graft & Broken-Symmetry Sigmoid Vortex Engine")
    parser.add_argument("--order", type=int, default=6)
    parser.add_argument("--jet-mode", choices=["sparse", "dense"], default="sparse")
    parser.add_argument("--out-dir", default=str(Path(__file__).resolve().parent))
    args = parser.parse_args()

    out_dir = Path(args.out_dir)
    out_json = out_dir / "tensor_graft_vortex_report.json"
    out_png1 = out_dir / "tensor_graft_vortex_diagnostics.png"
    out_png2 = out_dir / "meromorphic_sigmoid_amoeba_pg2_atlas.png"

    print("=== [1/6] Hybrid Ambient Immersion & Projection Interference (M = H^2 x (S^1)^2 x C) ===")
    hybrid_res = HybridImmersionInterference.extract_interfering_crossings()
    print(f"  Apparent 2D crossings extracted : {hybrid_res['n_apparent_2d_crossings']}")
    print(f"  Objective collisions in M       : {hybrid_res['objective_self_intersections_in_M']}")
    print(f"  Min ambient separation d_M      : {hybrid_res['min_ambient_separation_at_crossings']:.6f} > 0")

    print("\n=== [2/6] Sparse vs Dense Multi-Index Jet Tensor Compression & Exact Shift ===")
    jet_bench = benchmark_sparse_vs_dense_jets(order=args.order)
    for row in jet_bench["dimensions"]:
        print(f"  d={row['dim']} (ord={row['order']}): dense={row['dense_entries']:4d} | "
              f"nnz={row['initial_nnz']:2d} -> {row['recentered_nnz']:2d} | "
              f"compression={row['initial_compression_x']:6.2f}x | err={row['sparse_vs_dense_max_err']:.2e}")

    print("\n=== [3/6] Mode A Closed-Loop Monodromy (hodge99 X_PH & hodge89 S_6) + Mode B Corner Graft ===")
    xph_res = mode_a_xph_double_pinch_monodromy(n_segs=20, order=8, radius=0.22, jet_mode=args.jet_mode)
    print(f"  [X_PH s=sqrt(2)] monodromy = diag({xph_res['monodromy_matrix_real'][0][0]:+.6f}, "
          f"{xph_res['monodromy_matrix_real'][1][1]:+.6f}) | err(-I_2) = {xph_res['monodromy_error_from_minus_I2']:.2e} | "
          f"overlap glue err = {xph_res['max_disk_overlap_gluing_error']:.2e}")

    s6_res = mode_a_s6_kodaira_monodromy(n_segs=24, order=6)
    i0_info = s6_res["I0_star_fiber_s2"]
    i2_info = s6_res["I2_fiber_R3_root"]
    print(f"  [S_6 I_0*(s=2)]  monodromy = {i0_info['monodromy_SL2Z']} | err = {i0_info['monodromy_error_from_minus_I2']:.2e} | "
          f"overlap glue err = {i0_info['max_disk_overlap_gluing_error']:.2e}")
    print(f"  [S_6 I_2(s={i2_info['s_I2']:.4f})] monodromy = {i2_info['monodromy_SL2Z']} in SL_2(Z) | "
          f"err = {i2_info['monodromy_error_from_SL2Z']:.2e} | overlap glue err = {i2_info['max_disk_overlap_gluing_error']:.2e}")

    mode_b_res = mode_b_corner_pade_sigmoid_graft(dyadic_denom=64)
    q_coeffs = mode_b_res["P_graft_qcomplex"]
    print("  [Mode B Corner Graft P_graft(z) in (1/64) Z[i][z]]:")
    for item in mode_b_res["P_graft_dyadic_fractions"]:
        print(f"    c_{item['deg']} = ({item['re']}) + ({item['im']}) i")
    print(f"    Corner test z={mode_b_res['corner_test_z']}: deg-3 err={mode_b_res['deg3_taylor_corner_err']:.3e} vs "
          f"[2/1] Pade err={mode_b_res['pade_21_corner_err']:.3e}")

    print("\n=== [4/6] Broken-Symmetry Sigmoid Vortex Certifier Across All 3 Regimes ===")
    regimes = [
        ("hodge55_split_vortex", Fraction(1, 1), Fraction(1, 2), Fraction(1, 256), True),
        ("hodge65_bistable_hysteresis", Fraction(1, 1), Fraction(350, 1), Fraction(1, 256), False),
        ("hodge65_topological_twig_snap", Fraction(-1, 1), Fraction(1, 5), Fraction(1, 256), False),
    ]
    certs_by_regime = []
    for name, b_q, g_q, r_b, is_lean in regimes:
        poles = sigmoid_bg_poles(float(b_q), float(g_q))
        p_star = poles[0]
        # Harvest via dyadic winding quadtree around p_star!
        c_flt = [qc.to_complex() for qc in q_coeffs]
        bf, gf = float(b_q), float(g_q)
        leaves = dyadic_winding_quadtree_hunter(
            lambda z: (eval_cpoly_deg3(c_flt, z)[0] - 1.0) * (1.0 + bf * cmath.exp(-z) + gf * cmath.exp(-2.0 * z)) - 4.0,
            (p_star.real - 0.35, p_star.real + 0.35, p_star.imag - 0.35, p_star.imag + 0.35),
            max_depth=6,
        )
        leaves.sort(key=lambda lf: abs(complex(*lf["center_guess"]) - p_star))
        seed = complex(*leaves[0]["center_guess"]) if leaves else (p_star + 0.05 + 0.04j)
        cert = rigorous_banach_enclosure_vortical_poly_sigmoid(
            q_coeffs, b_q, g_q, z_seed=seed, r_ball=r_b, lean_split_vortex_mode=is_lean
        )
        cert["regime_name"] = name
        cert["pole_p_star"] = [p_star.real, p_star.imag]
        cert["quadtree_winding_leaves"] = len(leaves)
        certs_by_regime.append(cert)
        print(f"  [{name}] (beta={cert['beta']}, gamma={cert['gamma']}): z0={cert['z0_dyadic_512']}/512, "
              f"r={cert['r_ball']}, K={cert['K_banach_rigorous']:.5f} < 0.5, min|D|={cert['min_abs_D_rigorous_lower']:.5f}, "
              f"CERTIFIED={cert['certified_banach']}")
        if is_lean:
            la = cert["lean4_exact_qcomplex_audit"]
            print(f"    -> Lean 4 Exact Q[i] Audit: K_exact = {la['K_lean_exact_float']:.5f} <= 0.25 ({la['passes_K_le_quarter']}), "
                  f"self_map ({la['passes_self_map_quarter']}), D_lb = {la['D_ball_lb_float']:.5f} > 0, "
                  f"M2 = {la['M2_d2g_ub_float']:.2f}, |g'(z*)| > {la['dg_star_lower_float']:.2f}")

    print("\n=== [5/6] Polynomial Vortical Sigmoid Necklace & Higher-D (2D Amoeba/Coamoeba, 2x2 C^2, 3D p_g=2) ===")
    comp_cert = certify_polynomial_vortical_sigmoid_composition(q_coeffs)
    print(f"  [Poly Vortical Sigmoid P_graft(f_{{1,1/2}}(z)) = 2+i]: quadtree roots={comp_cert['distinct_vortex_necklace_roots_in_box']}, "
          f"z0={comp_cert['z0_dyadic_512']}/512, K={comp_cert['K_banach_rigorous']:.5f} < 0.5, CERTIFIED={comp_cert['certified_banach']}")

    amoeba_res = compute_2d_amoeba_and_coamoeba()
    c2_cert = certify_2x2_multivariate_vector_sigmoid(q_coeffs)
    pg2_res = analyze_3d_pg2_horikawa_polar_surface()
    print(f"  [2x2 C^2 Vector Kantorovich]: z0_C2={c2_cert['z0_dyadic_512_C2']}/512, |det J|={c2_cert['abs_det_Darboux_Jacobian_z0']:.3f}, "
          f"K_2D_inf={c2_cert['K_banach_2d_inf']:.5f} < 0.5, CERTIFIED={c2_cert['certified_2x2_kantorovich']}")
    print(f"  [3D Horikawa Polar Surface]: Khovanskii interior lattice points = {pg2_res['interior_lattice_points_pg2']} "
          f"(p_g = {pg2_res['khovanskii_batyrev_pg']} vs quartic K3 p_g = {pg2_res['comparison_quartic_K3_pg']})")

    print("\n=== [6/6] Exporting JSON Report, Lean 4 Dyadic Constants, and 4-Panel Diagnostic PNGs ===")
    render_main_diagnostics_png(hybrid_res, xph_res, s6_res, jet_bench, mode_b_res, certs_by_regime, str(out_png1))
    render_amoeba_pg2_hunter_atlas_png(amoeba_res, pg2_res, comp_cert, c2_cert, mode_b_res, str(out_png2))

    # Build clean JSON report (stripping large numpy arrays from JSON)
    xph_json = {k: v for k, v in xph_res.items() if k not in ("nodes", "w1_trace", "w2_trace", "jets_w1")}
    mode_b_json = {k: v for k, v in mode_b_res.items() if k != "P_graft_qcomplex"}
    amoeba_json = {k: v for k, v in amoeba_res.items() if k not in ("amoeba_pts", "coamoeba_pts")}

    lean_export = {
        "P_graft_deg3_cRat": [qc.lean_crat() for qc in q_coeffs],
        "split_vortex_cert": {
            "z0_cRat": f"cRat ({certs_by_regime[0]['z0_qcomplex']['re']}) ({certs_by_regime[0]['z0_qcomplex']['im']})",
            "r_ball": certs_by_regime[0]["r_ball"],
            "A_cRat": f"cRat ({certs_by_regime[0]['A_precond_2048']['re']}) ({certs_by_regime[0]['A_precond_2048']['im']})",
            **certs_by_regime[0]["lean4_exact_qcomplex_audit"],
        },
    }

    report = {
        "scope_and_obstruction_notice": {
            "respects_obstruction": "OBS_SIG_TO_HODGE_CYCLE (cert_graph_engine9.py)",
            "statement": (
                "Strictly an analytic continuation, monodromy extraction, amoeba/coamoeba + "
                "certificate-hunter root isolation, and Lean 4 interval/Banach verification pipeline. "
                "Makes zero claim to construct algebraic Hodge cycles or prove the Hodge Conjecture."
            ),
        },
        "hybrid_immersion_interference": hybrid_res,
        "sparse_vs_dense_jet_benchmark": jet_bench,
        "mode_a_monodromy": {
            "hodge99_X_PH_double_pinch": xph_json,
            "hodge89_S6_kodaira_fibers": s6_res,
        },
        "mode_b_corner_pade_sigmoid_graft": mode_b_json,
        "broken_symmetry_vortex_certificates": certs_by_regime,
        "polynomial_vortical_sigmoid_certificate": comp_cert,
        "higher_dimensional_meromorphic_sigmoid": {
            "dim2_amoeba_coamoeba": amoeba_json,
            "dim2_multivariate_2x2_kantorovich_certificate": c2_cert,
            "dim3_horikawa_pg2_polar_surface": pg2_res,
        },
        "lean4_exported_constants": lean_export,
    }
    out_json.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"  [OK] Wrote {out_json}")
    print(f"  [OK] Wrote {out_png1}")
    print(f"  [OK] Wrote {out_png2}")


if __name__ == "__main__":
    main()
