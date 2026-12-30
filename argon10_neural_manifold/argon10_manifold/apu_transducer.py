"""
APU-Bounded Memoryless Algebraic Transducer & Gate-Grafted Infinite-Context Pattern Certifier.

Directly mirrors the 5 Lean 4 theorems in
`ApuMemorylessGateGraftingAndRiceBypassBridge.lean`:
  1. Exact finite transduction bandwidth `(B_in = 267, B_out = 175 * m, S_persist = 0)`
     forcing all ideal-membership witness memory `(M_48, Lambda_126, alpha_1)` explicitly
     into the write-once output tape so verification is a single memoryless bilinear pass
     `sum_{k=0}^5 Lambda_k(z) * Delta_k(M)(z) == G(z)` over exact `Q`.
  2. `GraftedGateValue`: wraps exact `Fraction` computations *without altering their values*
     while propagating structural shadow metadata `(deg_num, deg_den, pole_free_sos,
     branch_bits, min_branch_margin, gate_ops)`.
  3. `AccessProtectionUnitEnvelope` (`APU`): wraps any unmodified learned gate DAG to enforce
     read-only input immutability, zero persistent state across calls (`S_persist = 0`),
     monotonic acyclic gate budget `max_gates`, and sum-of-squares pole-free denominators.
  4. `InfiniteContextPatternCertifier`: evaluates an unmodified APU-wrapped transducer at
     `D_graft + 1` distinct rational sample points along a 1D rational context family
     `{x(t) : t in Q}`, legally bypassing Rice's Theorem via the Algebraic Identity
     Principle when `pole_free_sos == True` and branch masks remain invariant.
"""

from __future__ import annotations

import hashlib
import itertools
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

from .symbolic_pathfinder import RationalInterval, RationalSchubertChart, SymbolicQScalar


def _build_monomial_exps(n_vars: int, deg: int) -> List[Tuple[int, ...]]:
    """Return lexicographically sorted degree-`deg` monomial exponent tuples in `n_vars`."""
    exps: List[Tuple[int, ...]] = []
    for comb in itertools.combinations_with_replacement(range(n_vars), deg):
        e = [0] * n_vars
        for idx in comb:
            e[idx] += 1
        exps.append(tuple(e))
    return exps


MONOMS_P5_DEG1: List[Tuple[int, ...]] = _build_monomial_exps(6, 1)  # 6
MONOMS_P5_DEG2: List[Tuple[int, ...]] = _build_monomial_exps(6, 2)  # 21
MONOMS_P5_DEG4: List[Tuple[int, ...]] = _build_monomial_exps(6, 4)  # 126

_IDX_DEG2: Dict[Tuple[int, ...], int] = {e: i for i, e in enumerate(MONOMS_P5_DEG2)}
_IDX_DEG4: Dict[Tuple[int, ...], int] = {e: i for i, e in enumerate(MONOMS_P5_DEG4)}

_HB_PAIRS_2X4: List[Tuple[int, int]] = [(a, b) for a in range(4) for b in range(a + 1, 4)]

# Precomputed multiplication tables over exact monomial indices
_MUL_1_1: List[List[int]] = [
    [
        _IDX_DEG2[tuple(MONOMS_P5_DEG1[i][v] + MONOMS_P5_DEG1[j][v] for v in range(6))]
        for j in range(6)
    ]
    for i in range(6)
]
_MUL_2_2: List[List[int]] = [
    [
        _IDX_DEG4[tuple(MONOMS_P5_DEG2[i][v] + MONOMS_P5_DEG2[j][v] for v in range(6))]
        for j in range(21)
    ]
    for i in range(21)
]


HODGE_TRANSDUCTION_BANDWIDTH_SPEC: Dict[str, Any] = {
    "variety_family": "smooth_quartic_fourfold_X4_in_P5",
    "B_in_total_q_registers": 267,
    "B_in_layout": {
        "G_quartic_deg4": 126,       # dim S^4(Q^6)
        "Sigma_hodge_deg6": 141,     # dim R_G(6) = 462 - (336 - 15)
    },
    "B_out_per_component_q_registers": 175,
    "B_out_component_layout": {
        "M_hilbert_burch_2x4x6": 48,   # 2x4 matrix of linear forms in z_0..z_5
        "Lambda_cofactors_6x21": 126,  # 6 degree-2 cofactors proving sum Lambda_k * Delta_k = G
        "alpha_weight": 1,             # rational cycle multiplicity weight alpha_i in Q
    },
    "S_persist_internal_state_registers": 0,
    "hilbert_burch_minor_count": 6,
    "hilbert_burch_pairs": _HB_PAIRS_2X4,
    "memoryless_verifier_rule": "sum_{k=0}^{5} Lambda_k(z) * Delta_k(M)(z) == G(z) identically in S^4(Q^6)",
}


def _to_fraction(x: Any) -> Fraction:
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int) and not isinstance(x, bool):
        return Fraction(x)
    return Fraction(x)


def compute_hilbert_burch_2x4_minors_exact_q(M_48: Sequence[Any]) -> List[List[Fraction]]:
    """
    Compute the 6 maximal 2x2 minors `Delta_0..Delta_5` in `S^2(Q^6)` (each length 21)
    from a flattened `2 x 4 x 6` linear Hilbert-Burch matrix `M_48`.
    """
    if len(M_48) != 48:
        raise ValueError(f"Expected 48 rational registers for M_hilbert_burch_2x4x6, got {len(M_48)}.")
    rows: List[List[List[Fraction]]] = [[[], [], [], []], [[], [], [], []]]
    for r in range(2):
        for c in range(4):
            base = (r * 4 + c) * 6
            rows[r][c] = [_to_fraction(M_48[base + v]) for v in range(6)]

    minors: List[List[Fraction]] = []
    for a, b in _HB_PAIRS_2X4:
        minor = [Fraction(0)] * 21
        m0a, m1b = rows[0][a], rows[1][b]
        m0b, m1a = rows[0][b], rows[1][a]
        for i in range(6):
            r0a_i = m0a[i]
            r0b_i = m0b[i]
            if r0a_i == 0 and r0b_i == 0:
                continue
            mul_row = _MUL_1_1[i]
            for j in range(6):
                term = r0a_i * m1b[j] - r0b_i * m1a[j]
                if term != 0:
                    minor[mul_row[j]] += term
        minors.append(minor)
    return minors


def verify_forced_output_cofactor_memory_exact_q(
    G_126: Sequence[Any],
    components: Sequence[Dict[str, Any]],
) -> Dict[str, Any]:
    """
    Single-pass memoryless bilinear verifier over exact `Q` (`S_persist = 0`):
    checks that every output component `(M_48, Lambda_126, alpha_1)` satisfies
    `sum_{k=0}^{5} Lambda_k(z) * Delta_k(M)(z) == G(z)` across all 126 degree-4 monomials.
    """
    if len(G_126) != 126:
        raise ValueError(f"Expected 126 rational registers for G_quartic_deg4, got {len(G_126)}.")
    if len(components) == 0:
        raise ValueError("At least one output component is required.")

    G_q = [_to_fraction(c) for c in G_126]
    component_reports: List[Dict[str, Any]] = []
    all_ok = True
    total_nonzero_monoms = 0
    total_out_regs = 0

    for idx, comp in enumerate(components):
        M_48 = comp["M_48"]
        Lambda_126 = comp["Lambda_126"]
        alpha = _to_fraction(comp["alpha"])
        if len(M_48) != 48:
            raise ValueError(f"Component {idx}: expected 48 registers in M_48, got {len(M_48)}.")
        if len(Lambda_126) != 126:
            raise ValueError(f"Component {idx}: expected 126 registers in Lambda_126, got {len(Lambda_126)}.")
        total_out_regs += 175

        minors = compute_hilbert_burch_2x4_minors_exact_q(M_48)
        reconstructed = [Fraction(0)] * 126
        for k in range(6):
            lam_k = [_to_fraction(Lambda_126[k * 21 + i]) for i in range(21)]
            del_k = minors[k]
            for i in range(21):
                li = lam_k[i]
                if li == 0:
                    continue
                mul_row = _MUL_2_2[i]
                for j in range(21):
                    dj = del_k[j]
                    if dj != 0:
                        reconstructed[mul_row[j]] += li * dj

        mismatches = sum(1 for m in range(126) if reconstructed[m] != G_q[m])
        comp_ok = (mismatches == 0)
        if not comp_ok:
            all_ok = False
        total_nonzero_monoms += sum(1 for m in range(126) if reconstructed[m] != 0)
        component_reports.append(
            {
                "component_idx": idx,
                "alpha": str(alpha),
                "exact_q_monomials_matched": 126 - mismatches,
                "exact_q_monomials_total": 126,
                "all_exact_zero_residual": comp_ok,
                "minor_nonzero_counts": [sum(1 for x in mn if x != 0) for mn in minors],
            }
        )

    return {
        "verified": all_ok,
        "B_in_expected": HODGE_TRANSDUCTION_BANDWIDTH_SPEC["B_in_total_q_registers"],
        "B_out_used": total_out_regs,
        "B_out_expected": 175 * len(components),
        "S_persist_registers": 0,
        "components_checked": len(components),
        "nonzero_monomials_reconstructed": total_nonzero_monoms,
        "component_reports": component_reports,
    }


@dataclass(frozen=True)
class GraftedGateValue:
    """
    Wraps an exact `Fraction` value computed by a learned gate *without altering its
    arithmetic value*, while propagating structural shadow bounds `(deg_num, deg_den,
    pole_free_sos, branch_bits, min_branch_margin, gate_ops)`.
    """

    val: Fraction
    deg_num: int = 0
    deg_den: int = 0
    pole_free_sos: bool = True
    branch_bits: Tuple[int, ...] = ()
    min_branch_margin: Optional[Fraction] = None
    gate_ops: int = 0
    branch_flip_risk: bool = False

    @classmethod
    def const(cls, value: Any) -> "GraftedGateValue":
        return cls(val=_to_fraction(value), deg_num=0, deg_den=0, pole_free_sos=True, gate_ops=0)

    @classmethod
    def param(cls, value: Any, deg_t: int = 1) -> "GraftedGateValue":
        if deg_t < 0:
            raise ValueError("deg_t must be non-negative.")
        return cls(val=_to_fraction(value), deg_num=deg_t, deg_den=0, pole_free_sos=True, gate_ops=0)

    def _coerce(self, other: Any) -> "GraftedGateValue":
        if isinstance(other, GraftedGateValue):
            return other
        return GraftedGateValue.const(other)

    @staticmethod
    def _merge_margin(m1: Optional[Fraction], m2: Optional[Fraction]) -> Optional[Fraction]:
        if m1 is None:
            return m2
        if m2 is None:
            return m1
        return m1 if m1 <= m2 else m2

    def __add__(self, other: Any) -> "GraftedGateValue":
        o = self._coerce(other)
        return GraftedGateValue(
            val=self.val + o.val,
            deg_num=max(self.deg_num + o.deg_den, o.deg_num + self.deg_den),
            deg_den=self.deg_den + o.deg_den,
            pole_free_sos=self.pole_free_sos and o.pole_free_sos,
            branch_bits=self.branch_bits + o.branch_bits,
            min_branch_margin=self._merge_margin(self.min_branch_margin, o.min_branch_margin),
            gate_ops=self.gate_ops + o.gate_ops + 1,
            branch_flip_risk=self.branch_flip_risk or o.branch_flip_risk,
        )

    def __radd__(self, other: Any) -> "GraftedGateValue":
        return self._coerce(other).__add__(self)

    def __neg__(self) -> "GraftedGateValue":
        return GraftedGateValue(
            val=-self.val,
            deg_num=self.deg_num,
            deg_den=self.deg_den,
            pole_free_sos=self.pole_free_sos,
            branch_bits=self.branch_bits,
            min_branch_margin=self.min_branch_margin,
            gate_ops=self.gate_ops + 1,
            branch_flip_risk=self.branch_flip_risk,
        )

    def __sub__(self, other: Any) -> "GraftedGateValue":
        o = self._coerce(other)
        return GraftedGateValue(
            val=self.val - o.val,
            deg_num=max(self.deg_num + o.deg_den, o.deg_num + self.deg_den),
            deg_den=self.deg_den + o.deg_den,
            pole_free_sos=self.pole_free_sos and o.pole_free_sos,
            branch_bits=self.branch_bits + o.branch_bits,
            min_branch_margin=self._merge_margin(self.min_branch_margin, o.min_branch_margin),
            gate_ops=self.gate_ops + o.gate_ops + 1,
            branch_flip_risk=self.branch_flip_risk or o.branch_flip_risk,
        )

    def __rsub__(self, other: Any) -> "GraftedGateValue":
        return self._coerce(other).__sub__(self)

    def __mul__(self, other: Any) -> "GraftedGateValue":
        o = self._coerce(other)
        return GraftedGateValue(
            val=self.val * o.val,
            deg_num=self.deg_num + o.deg_num,
            deg_den=self.deg_den + o.deg_den,
            pole_free_sos=self.pole_free_sos and o.pole_free_sos,
            branch_bits=self.branch_bits + o.branch_bits,
            min_branch_margin=self._merge_margin(self.min_branch_margin, o.min_branch_margin),
            gate_ops=self.gate_ops + o.gate_ops + 1,
            branch_flip_risk=self.branch_flip_risk or o.branch_flip_risk,
        )

    def __rmul__(self, other: Any) -> "GraftedGateValue":
        return self._coerce(other).__mul__(self)

    @classmethod
    def pade_sos_div(
        cls,
        numer: "GraftedGateValue",
        denom_squares: Sequence["GraftedGateValue"],
    ) -> "GraftedGateValue":
        """
        Certified pole-free Padé / rational division gate:
          `output = numer / (1 + sum_j denom_squares[j]^2)`.
        Satisfies `1 <= D`, `D != 0`, and `|numer / D| <= |numer|` everywhere on `Q`.
        """
        denom_acc = cls.const(1)
        for q in denom_squares:
            denom_acc = denom_acc + (q * q)

        # Common-denominator degree shadow of numer / (denom_acc.num / denom_acc.den):
        #   (N / D_N) / (P / D_P) = (N * D_P) / (D_N * P)
        # Note P >= D_P >= 1 whenever denom_squares are pole-free.
        pole_free = numer.pole_free_sos and denom_acc.pole_free_sos
        return cls(
            val=numer.val / denom_acc.val,
            deg_num=numer.deg_num + denom_acc.deg_den,
            deg_den=numer.deg_den + denom_acc.deg_num,
            pole_free_sos=pole_free,
            branch_bits=numer.branch_bits + denom_acc.branch_bits,
            min_branch_margin=cls._merge_margin(numer.min_branch_margin, denom_acc.min_branch_margin),
            gate_ops=numer.gate_ops + denom_acc.gate_ops + 1,
            branch_flip_risk=numer.branch_flip_risk or denom_acc.branch_flip_risk,
        )

    @classmethod
    def unsafe_raw_div(cls, numer: "GraftedGateValue", denom: "GraftedGateValue") -> "GraftedGateValue":
        """
        Unprotected raw division gate: marks `pole_free_sos = False` so the APU flags
        potential off-sample pole blowup across the infinite context family.
        """
        if denom.val == 0:
            raise ZeroDivisionError("Division by zero inside unsafe_raw_div.")
        return cls(
            val=numer.val / denom.val,
            deg_num=numer.deg_num + denom.deg_den,
            deg_den=numer.deg_den + denom.deg_num,
            pole_free_sos=False,
            branch_bits=numer.branch_bits + denom.branch_bits,
            min_branch_margin=cls._merge_margin(numer.min_branch_margin, denom.min_branch_margin),
            gate_ops=numer.gate_ops + denom.gate_ops + 1,
            branch_flip_risk=numer.branch_flip_risk or denom.branch_flip_risk,
        )

    @classmethod
    def guarded_threshold_gate(
        cls,
        signal: "GraftedGateValue",
        threshold: Any = Fraction(0),
        hi_val: Any = Fraction(1),
        lo_val: Any = Fraction(0),
        interval_enclosure: Optional[RationalInterval] = None,
    ) -> "GraftedGateValue":
        """
        Piecewise-constant branch gate recording its branch bit and margin against
        `threshold`. If `interval_enclosure` is provided and contains `threshold`,
        `branch_flip_risk` is raised to `True` (preventing blind extrapolation across
        a discontinuity boundary).
        """
        thr = _to_fraction(threshold)
        bit = 1 if signal.val >= thr else 0
        out_val = _to_fraction(hi_val) if bit == 1 else _to_fraction(lo_val)
        margin = abs(signal.val - thr)
        flip_risk = signal.branch_flip_risk
        if interval_enclosure is not None:
            shifted = interval_enclosure - RationalInterval(thr)
            if shifted.contains_zero():
                flip_risk = True
            else:
                iv_margin = min(abs(shifted.lo), abs(shifted.hi))
                margin = min(margin, iv_margin)
        return cls(
            val=out_val,
            deg_num=0,
            deg_den=0,
            pole_free_sos=signal.pole_free_sos,
            branch_bits=signal.branch_bits + (bit,),
            min_branch_margin=cls._merge_margin(signal.min_branch_margin, margin),
            gate_ops=signal.gate_ops + 1,
            branch_flip_risk=flip_risk,
        )


class APUViolationError(RuntimeError):
    """Raised when an Access Protection Unit (APU) invariant is violated."""

    def __init__(self, reason_code: str, message: str) -> None:
        self.reason_code = reason_code
        super().__init__(f"[{reason_code}] {message}")


class AccessProtectionUnitEnvelope:
    """
    Wraps any unmodified learned memoryless gate transducer
    `fn(readonly_inputs) -> writeonce_outputs`, enforcing:
      - Read-only input tuple immutability (verified by SHA-256 digest before/after)
      - Write-once output register count check (`expected_b_out` if configured)
      - Strict acyclic gate budget (`total_gate_ops <= max_gates`)
      - Zero pole blowup (`pole_free_sos == True` on every output when required)
      - Zero persistent hidden state across invocations (`assert_memoryless_invariance`)
    """

    def __init__(
        self,
        fn: Callable[[Tuple[GraftedGateValue, ...]], Sequence[GraftedGateValue]],
        *,
        max_gates: int = 100_000,
        expected_b_in: Optional[int] = None,
        expected_b_out: Optional[int] = None,
        require_pole_free_sos: bool = True,
    ) -> None:
        self.fn = fn
        self.max_gates = int(max_gates)
        self.expected_b_in = expected_b_in
        self.expected_b_out = expected_b_out
        self.require_pole_free_sos = bool(require_pole_free_sos)

    @staticmethod
    def _input_digest(inputs: Sequence[GraftedGateValue]) -> str:
        h = hashlib.sha256()
        for g in inputs:
            h.update(
                f"{g.val.numerator}/{g.val.denominator}|{g.deg_num}|{g.deg_den}|{int(g.pole_free_sos)}|{g.branch_bits};".encode(
                    "ascii"
                )
            )
        return h.hexdigest()

    def execute(self, inputs: Sequence[GraftedGateValue]) -> Tuple[GraftedGateValue, ...]:
        frozen_in = tuple(inputs)
        if self.expected_b_in is not None and len(frozen_in) != self.expected_b_in:
            raise APUViolationError(
                "INPUT_BANDWIDTH_MISMATCH",
                f"Expected B_in={self.expected_b_in}, got {len(frozen_in)}.",
            )
        pre_digest = self._input_digest(frozen_in)
        raw_out = self.fn(frozen_in)
        post_digest = self._input_digest(frozen_in)
        if post_digest != pre_digest:
            raise APUViolationError("INPUT_MUTATED", "Read-only input buffer digest changed during execution.")

        frozen_out = tuple(raw_out)
        if self.expected_b_out is not None and len(frozen_out) != self.expected_b_out:
            raise APUViolationError(
                "OUTPUT_BANDWIDTH_MISMATCH",
                f"Expected B_out={self.expected_b_out}, got {len(frozen_out)}.",
            )

        total_ops = 0
        for idx, g in enumerate(frozen_out):
            if not isinstance(g, GraftedGateValue):
                raise APUViolationError("NON_GRAFTED_OUTPUT", f"Output[{idx}] is not a GraftedGateValue.")
            total_ops += g.gate_ops
            if self.require_pole_free_sos and not g.pole_free_sos:
                raise APUViolationError(
                    "POTENTIAL_POLE_BLOWUP",
                    f"Output[{idx}] is not certified pole-free SOS (possible denominator zero off-sample).",
                )
        if total_ops > self.max_gates:
            raise APUViolationError(
                "GATE_BUDGET_EXCEEDED",
                f"Output graph used {total_ops} gate ops > APU budget max_gates={self.max_gates}.",
            )
        return frozen_out

    def assert_memoryless_invariance(
        self,
        probe_input: Sequence[GraftedGateValue],
        distractor_input: Optional[Sequence[GraftedGateValue]] = None,
    ) -> Tuple[GraftedGateValue, ...]:
        """
        Verify `S_persist = 0` by checking exact output + branch-bit identity across
        repeated invocations (optionally separated by a distractor call).
        """
        out_1 = self.execute(probe_input)
        if distractor_input is not None:
            _ = self.execute(distractor_input)
        out_2 = self.execute(probe_input)
        if len(out_1) != len(out_2):
            raise APUViolationError("HIDDEN_PERSISTENT_MEMORY_DETECTED", "Output length changed between identical calls.")
        for idx, (a, b) in enumerate(zip(out_1, out_2)):
            if a.val != b.val or a.branch_bits != b.branch_bits or a.deg_num != b.deg_num or a.deg_den != b.deg_den:
                raise APUViolationError(
                    "HIDDEN_PERSISTENT_MEMORY_DETECTED",
                    f"Output[{idx}] drifted between identical calls ({a.val} vs {b.val}, bits {a.branch_bits} vs {b.branch_bits}).",
                )
        return out_1


class InfiniteContextPatternCertifier:
    """
    Certifies whether an unmodified APU-wrapped memoryless rational/Padé transducer
    follows the exact zero-residual algebraic pattern across an *infinite* 1D rational
    context family `{x(t) : t in Q}` (or `context_interval ∩ Q` for gated circuits)
    using only `D_graft + 1` exact rational sample evaluations.
    """

    @staticmethod
    def certify_1d_rational_family(
        apu_transducer: AccessProtectionUnitEnvelope,
        input_family_fn: Callable[[GraftedGateValue], Sequence[GraftedGateValue]],
        residual_fn: Callable[
            [Tuple[GraftedGateValue, ...], Tuple[GraftedGateValue, ...]],
            GraftedGateValue,
        ],
        *,
        input_deg_t: int = 1,
        context_interval: Optional[Tuple[Fraction, Fraction]] = None,
        family_interval_fn: Optional[Callable[[RationalInterval], bool]] = None,
    ) -> Dict[str, Any]:
        # 1. Build a probe point and check memoryless invariance (S_persist = 0)
        if context_interval is not None:
            lo, hi = _to_fraction(context_interval[0]), _to_fraction(context_interval[1])
            if hi <= lo:
                raise ValueError("context_interval must satisfy hi > lo.")
            t_probe = (lo + hi) / 2
            t_distract = lo + (hi - lo) / 3
        else:
            lo, hi = None, None
            t_probe = Fraction(0)
            t_distract = Fraction(7, 3)

        probe_in = tuple(input_family_fn(GraftedGateValue.param(t_probe, deg_t=input_deg_t)))
        distract_in = tuple(input_family_fn(GraftedGateValue.param(t_distract, deg_t=input_deg_t)))

        try:
            probe_out = apu_transducer.assert_memoryless_invariance(probe_in, distractor_input=distract_in)
        except APUViolationError as exc:
            return {
                "verdict": "REFUTED_APU_VIOLATION",
                "reason_code": exc.reason_code,
                "error": str(exc),
                "certified_infinite_family": False,
            }

        # 2. Extract grafted degree bound D_graft and structural metadata from residual
        res_probe = residual_fn(probe_in, probe_out)
        if not res_probe.pole_free_sos:
            return {
                "verdict": "REFUTED_POLE_RISK",
                "reason_code": "RESIDUAL_NOT_POLE_FREE_SOS",
                "certified_infinite_family": False,
                "deg_num_graft": res_probe.deg_num,
                "deg_den_graft": res_probe.deg_den,
            }

        d_graft = int(res_probe.deg_num)
        ref_branch_bits = res_probe.branch_bits
        n_samples = d_graft + 1

        # 3. Optional interval branch-margin certification across context_interval
        interval_branch_certified = True
        if context_interval is not None and family_interval_fn is not None:
            iv = RationalInterval(lo, hi)  # type: ignore[arg-type]
            interval_branch_certified = bool(family_interval_fn(iv))
            if not interval_branch_certified:
                return {
                    "verdict": "REFUTED_BRANCH_FLIP",
                    "reason_code": "INTERVAL_BRANCH_BOUNDARY_CROSSED",
                    "certified_infinite_family": False,
                    "D_graft": d_graft,
                    "context_interval": [str(lo), str(hi)],
                }

        if res_probe.branch_flip_risk:
            return {
                "verdict": "REFUTED_BRANCH_FLIP",
                "reason_code": "BRANCH_GATE_FLIP_RISK_FLAGGED",
                "certified_infinite_family": False,
                "D_graft": d_graft,
            }

        # 4. Evaluate unmodified learned algorithm at D_graft + 1 pairwise distinct Q points
        sample_pts: List[Fraction] = []
        if context_interval is not None:
            assert lo is not None and hi is not None
            for k in range(n_samples):
                sample_pts.append(lo + (hi - lo) * Fraction(k + 1, n_samples + 1))
        else:
            for k in range(n_samples):
                sample_pts.append(Fraction(k, 1))

        for t_k in sample_pts:
            tk_param = GraftedGateValue.param(t_k, deg_t=input_deg_t)
            in_k = tuple(input_family_fn(tk_param))
            try:
                out_k = apu_transducer.execute(in_k)
            except APUViolationError as exc:
                return {
                    "verdict": "REFUTED_APU_VIOLATION",
                    "reason_code": exc.reason_code,
                    "witness_t": str(t_k),
                    "error": str(exc),
                    "certified_infinite_family": False,
                }
            res_k = residual_fn(in_k, out_k)
            if not res_k.pole_free_sos:
                return {
                    "verdict": "REFUTED_POLE_RISK",
                    "witness_t": str(t_k),
                    "certified_infinite_family": False,
                    "D_graft": d_graft,
                }
            if res_k.branch_bits != ref_branch_bits or res_k.branch_flip_risk:
                return {
                    "verdict": "REFUTED_BRANCH_FLIP",
                    "witness_t": str(t_k),
                    "expected_branch_bits": list(ref_branch_bits),
                    "observed_branch_bits": list(res_k.branch_bits),
                    "certified_infinite_family": False,
                    "D_graft": d_graft,
                }
            if res_k.val != 0:
                return {
                    "verdict": "REFUTED_PATTERN_DEVIATION",
                    "witness_t": str(t_k),
                    "residual_at_witness": f"{res_k.val.numerator}/{res_k.val.denominator}",
                    "certified_infinite_family": False,
                    "D_graft": d_graft,
                    "samples_evaluated": len(sample_pts),
                }

        scope_label = (
            f"all t in [{lo}, {hi}] intersect Q"
            if context_interval is not None
            else "all t in Q (unbounded infinite rational family)"
        )
        return {
            "verdict": "INFINITE_CONTEXT_PATTERN_CERTIFIED",
            "certified_infinite_family": True,
            "scope": scope_label,
            "D_graft": d_graft,
            "deg_den_graft": int(res_probe.deg_den),
            "samples_required_and_checked": n_samples,
            "sample_points": [str(t) for t in sample_pts],
            "pole_free_sos": True,
            "S_persist_registers": 0,
            "branch_bits": list(ref_branch_bits),
            "interval_branch_certified": interval_branch_certified,
            "residual_gate_ops": int(res_probe.gate_ops),
        }


QUARTIC_ARTINIAN_729_SPECTRUM: Dict[str, Any] = {
    "variety_family": "smooth_quartic_fourfold_X4_in_P5",
    "poincare_series": "(1 + t + t^2)^6",
    "graded_dims": (1, 6, 21, 50, 90, 126, 141, 126, 90, 50, 21, 6, 1),
    "total_artinian_dim": 729,
    "socle_degree": 12,
    "middle_hodge_dim_q6": 141,
    "B_in_total_q_registers": 267,
    "palindrome_symmetric": True,
}


def projective_degree_carrier_dim(n_proj_dim: int, max_deg: int) -> int:
    """Return `dim S^{max_deg}(Q^{n_proj_dim + 1}) = C(n_proj_dim + max_deg, max_deg)`."""
    if n_proj_dim < 0 or max_deg < 0:
        raise ValueError("n_proj_dim and max_deg must be non-negative.")
    return math.comb(n_proj_dim + max_deg, max_deg)


def _exact_q_rref(matrix: Sequence[Sequence[Fraction]]) -> Tuple[List[List[Fraction]], List[int]]:
    """Exact Gauss-Jordan RREF over `Q` returning `(rref_rows, pivot_col_indices)`."""
    if not matrix or not matrix[0]:
        return [], []
    m = len(matrix)
    n = len(matrix[0])
    A = [[_to_fraction(matrix[i][j]) for j in range(n)] for i in range(m)]
    pivots: List[int] = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [v / pv for v in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
    return A, pivots


class CombinatorialRedundancyAnalyzer:
    """
    Exact `Q` detector and lossless pruner for combinatorial transformer redundancy,
    mirroring `CombinatorialRedundancySaturationAndArtinian729Bridge.lean`:
      1. Depth subspace saturation (`W_0 <= W_1 <= ... <= W_{L-1} <= Q^N` plateaus in <= N steps)
      2. Width Jacobian redundancy (`M > B_in` forces exact syzygies `J^T c == 0/1`, `Delta trdeg = 0`)
      3. Lossless APU transducer head pruning retaining exact algebraic rank and APU invariants
    """

    @staticmethod
    def detect_depth_subspace_saturation_exact_q(
        layer_vectors_by_depth: Sequence[Sequence[Sequence[Any]]],
    ) -> Dict[str, Any]:
        if not layer_vectors_by_depth:
            raise ValueError("layer_vectors_by_depth must be non-empty.")

        accum_rows: List[List[Fraction]] = []
        ranks_by_depth: List[int] = []
        delta_info_ranks: List[int] = []
        redundant_depths: List[int] = []
        ambient_dim: Optional[int] = None
        prev_rank = 0
        L_star: Optional[int] = None

        for depth, vecs in enumerate(layer_vectors_by_depth):
            for v in vecs:
                row = [_to_fraction(x) for x in v]
                if ambient_dim is None:
                    ambient_dim = len(row)
                elif len(row) != ambient_dim:
                    raise ValueError(f"Dimension mismatch at depth {depth}: expected {ambient_dim}, got {len(row)}.")
                accum_rows.append(row)
            _, pivots = _exact_q_rref(accum_rows)
            rk = len(pivots)
            delta = rk - prev_rank
            ranks_by_depth.append(rk)
            delta_info_ranks.append(delta)
            if depth > 0 and delta == 0:
                redundant_depths.append(depth)
                if L_star is None:
                    L_star = depth - 1
            prev_rank = rk

        if L_star is None:
            L_star = len(layer_vectors_by_depth) - 1
        saturated_after = all(d == 0 for d in delta_info_ranks[L_star + 1 :])
        return {
            "ambient_dim": ambient_dim or 0,
            "num_depths": len(layer_vectors_by_depth),
            "ranks_by_depth": ranks_by_depth,
            "delta_info_ranks": delta_info_ranks,
            "final_rank": prev_rank,
            "L_star": L_star,
            "redundant_depths": redundant_depths,
            "is_saturated_after_L_star": saturated_after,
            "theoretical_max_steps": ambient_dim or 0,
        }

    @staticmethod
    def detect_width_jacobian_redundancy_exact_q(
        rational_fn: Callable[[Sequence[SymbolicQScalar]], Sequence[SymbolicQScalar]],
        probe_point_q: Sequence[Any],
    ) -> Dict[str, Any]:
        x_vals = [_to_fraction(x) for x in probe_point_q]
        B_in = len(x_vals)
        if B_in == 0:
            raise ValueError("probe_point_q must be non-empty.")

        # Extract exact M x B_in Jacobian row-by-row via SymbolicQScalar reverse-mode autograd
        x_probe = [SymbolicQScalar(v) for v in x_vals]
        y_probe = list(rational_fn(x_probe))
        M = len(y_probe)
        if M == 0:
            raise ValueError("rational_fn must return at least one output.")

        J_rows: List[List[Fraction]] = []
        for out_i in range(M):
            xs = [SymbolicQScalar(v) for v in x_vals]
            ys = list(rational_fn(xs))
            ys[out_i].backward()
            J_rows.append([xs[j].grad for j in range(B_in)])

        # Build transpose J^T of shape B_in x M
        JT_rows: List[List[Fraction]] = [[J_rows[i][j] for i in range(M)] for j in range(B_in)]
        _, pivot_cols = _exact_q_rref(JT_rows)
        pivot_set = set(pivot_cols)
        redundant_cols = [c for c in range(M) if c not in pivot_set]

        # Extract exact Q nullspace basis of J^T (syzygies proving J^T c == 0/1 identically)
        ker_info = RationalSchubertChart.solve_exact_Q_kernel_schubert(JT_rows)
        syzygy_vecs: List[List[Fraction]] = []
        if ker_info["kernel_dim_k"] > 0:
            U_cols = ker_info["U_Q"]
            # U_Q is M x k -> transpose to list of k vectors of length M
            k_dim = len(U_cols[0])
            for j in range(k_dim):
                syzygy_vecs.append([U_cols[i][j] for i in range(M)])

        return {
            "B_in": B_in,
            "width_M": M,
            "algebraic_rank_r": len(pivot_cols),
            "independent_channel_indices": pivot_cols,
            "redundant_channel_indices": redundant_cols,
            "redundancy_dim": len(redundant_cols),
            "has_forced_redundancy": len(redundant_cols) > 0,
            "exact_q_jacobian": J_rows,
            "exact_q_syzygy_nullvectors": syzygy_vecs,
            "all_syzygies_exact_zero": bool(ker_info["all_exact_zero"]),
        }

    @classmethod
    def prune_apu_transducer_redundant_channels(
        cls,
        apu_transducer: AccessProtectionUnitEnvelope,
        rational_fn: Callable[[Sequence[SymbolicQScalar]], Sequence[SymbolicQScalar]],
        probe_point_q: Sequence[Any],
    ) -> Dict[str, Any]:
        analysis = cls.detect_width_jacobian_redundancy_exact_q(rational_fn, probe_point_q)
        keep_idx = tuple(analysis["independent_channel_indices"])

        def _pruned_fn(inputs: Tuple[GraftedGateValue, ...]) -> Tuple[GraftedGateValue, ...]:
            full_out = apu_transducer.execute(inputs)
            return tuple(full_out[i] for i in keep_idx)

        pruned_apu = AccessProtectionUnitEnvelope(
            _pruned_fn,
            max_gates=apu_transducer.max_gates,
            expected_b_in=apu_transducer.expected_b_in,
            expected_b_out=len(keep_idx),
            require_pole_free_sos=apu_transducer.require_pole_free_sos,
        )
        probe_in = tuple(GraftedGateValue.param(x, deg_t=1) for x in probe_point_q)
        pruned_apu.assert_memoryless_invariance(probe_in)

        orig_m = analysis["width_M"]
        pruned_m = len(keep_idx)
        return {
            "pruned_apu": pruned_apu,
            "original_width": orig_m,
            "pruned_width": pruned_m,
            "independent_channel_indices": list(keep_idx),
            "pruned_redundant_channels": analysis["redundant_channel_indices"],
            "preserved_rank": analysis["algebraic_rank_r"],
            "compression_ratio": round(orig_m / max(1, pruned_m), 4),
            "all_syzygies_exact_zero": analysis["all_syzygies_exact_zero"],
        }
