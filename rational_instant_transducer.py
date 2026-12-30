"""
Rational Split-Signature Instant Transducer (`RSSIT`), 4-Fold Rational (`Q`) Leverage,
Recursive Theory-of-Mind (`ToM`) Epistemic Masking, and Same-or-Switched Chart
Semantic Correctness Atlas.

Directly mirrors the 8 Lean 4 theorems in
`ImplicitSignatureTransductionAndRationalLeverageBridge.lean`:
  1. `PrimitiveZNorthcottNormalizer`   — Bijective projective clearing `P^{N-1}(Q) -> Z_prim^N`
     with exact Weil height `H`, placing bounded-height inputs in a finite `(2H+1)^N` box.
  2. `MultiPrimeHadamardSignatureOracle` — Fixed-word modular F_p Gaussian elimination over
     Hadamard-certified primes (`prod p_i > 2 * Hadamard`), computing exact `Q` rank &
     lexicographically earliest Schubert pivot basis with zero float64 threshold guesswork.
  3. `RecursiveToMEpistemicMask`       — Immutable K-bit epistemic witness token capturing
     sample time `tau` and recursive Theory-of-Mind refutation history (`S_persist = 0`).
  4. `RationalSplitSignatureInstantTransducer` — Split-channel instant-halt router:
     Channel 1 computes the finite witness signature + ToM live filter; Channel 2 runs the
     selected loop-free APU circuit on lossless raw exact `Q` coordinates.
  5. `SchubertChartSemanticAtlas`      — Same-or-alternate chart semantic retention:
     retains the exact same straight-line Cramer-Schubert algorithm whenever `det != 0`,
     and switches seamlessly to another chart in the family at singular boundaries.
  6. `certify_multivariate_rational_stratum_grid` — Per-coordinate grafted degree probing
     + Cartesian grid identity certification across all infinitely many points of `Q^d`.
"""

from __future__ import annotations

import hashlib
import itertools
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

from .apu_transducer import (
    APUViolationError,
    AccessProtectionUnitEnvelope,
    GraftedGateValue,
)
from .symbolic_pathfinder import RationalSchubertChart


def _to_fraction(x: Any) -> Fraction:
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int) and not isinstance(x, bool):
        return Fraction(x)
    return Fraction(x)


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Deterministic Miller-Rabin bases valid for all 64-bit integers (and strong beyond)
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _next_prime(start: int) -> int:
    cand = start + 1 if start % 2 == 0 else start + 2
    while not _is_prime(cand):
        cand += 2
    return cand


# Deterministic bank of verified ~30-bit primes (safe for fast Python pow(v, -1, p) and products).
DEFAULT_MODULAR_PRIMES: Tuple[int, ...] = (
    1_000_000_007,
    1_000_000_009,
    1_000_000_021,
    1_000_000_033,
    1_000_000_087,
    1_000_000_093,
    1_000_000_097,
    1_000_000_103,
    1_000_000_123,
    1_000_000_181,
    1_000_000_207,
    1_000_000_223,
    1_000_000_241,
    1_000_000_271,
    1_000_000_289,
    1_000_000_297,
)


class PrimitiveZNorthcottNormalizer:
    """
    Rational Leverage 1: Bijective clearing of denominators from projective rational space
    `P^{N-1}(Q)` to canonical primitive integer vectors `Z_prim^N` with first nonzero entry `> 0`.
    """

    @staticmethod
    def normalize_projective_q_vector(vec_q: Sequence[Any]) -> Dict[str, Any]:
        fq = [_to_fraction(x) for x in vec_q]
        if not fq:
            raise ValueError("vec_q must be non-empty.")
        if all(x == 0 for x in fq):
            return {
                "prim_int_vec": [0] * len(fq),
                "scale_factor_q": Fraction(0),
                "weil_height_H": 0,
                "log2_height": 0.0,
                "is_zero": True,
            }

        lcm_den = 1
        for x in fq:
            lcm_den = math.lcm(lcm_den, x.denominator)
        scaled = [x.numerator * (lcm_den // x.denominator) for x in fq]

        g = 0
        for v in scaled:
            g = math.gcd(g, abs(v))
        prim = [v // g for v in scaled]

        first_nz = next(v for v in prim if v != 0)
        sign_flip = -1 if first_nz < 0 else 1
        prim = [sign_flip * v for v in prim]
        scale_factor = Fraction(sign_flip * lcm_den, g)
        height_H = max(abs(v) for v in prim)
        return {
            "prim_int_vec": prim,
            "scale_factor_q": scale_factor,
            "weil_height_H": height_H,
            "log2_height": math.log2(height_H) if height_H > 0 else 0.0,
            "is_zero": False,
        }

    @classmethod
    def clear_matrix_rows_to_prim_z(
        cls,
        mat_q: Sequence[Sequence[Any]],
    ) -> Tuple[List[List[int]], int]:
        """Clear each row independently to minimal primitive integers preserving exact Q rowspace."""
        mat_z: List[List[int]] = []
        max_abs = 0
        for row in mat_q:
            norm = cls.normalize_projective_q_vector(row)
            r_int = norm["prim_int_vec"]
            mat_z.append(r_int)
            if norm["weil_height_H"] > max_abs:
                max_abs = norm["weil_height_H"]
        return mat_z, max_abs


class MultiPrimeHadamardSignatureOracle:
    """
    Rational Leverage 2: Fixed-word multi-prime F_p witness checksum computing exact Q rank
    and lexicographically earliest Schubert pivot columns under a certified Hadamard bound.
    """

    @staticmethod
    def compute_minimum_prime_budget(
        max_rank_r: int,
        max_abs_entry: int,
        prime_pool: Sequence[int] = DEFAULT_MODULAR_PRIMES,
    ) -> Tuple[List[int], int]:
        """
        Return `(primes_needed, hadamard_bound)` ensuring
        `prod(primes_needed) > 2 * hadamard_bound`.
        """
        if max_rank_r <= 0 or max_abs_entry <= 0:
            p0 = int(prime_pool[0]) if prime_pool else DEFAULT_MODULAR_PRIMES[0]
            return [p0], 1

        # Exact integer upper bound for |det(M_{r x r})| <= r^{r/2} * B^r
        # Squaring: det^2 <= r^r * B^{2r} => |det| <= isqrt(r^r * B^{2r}) + 1
        h_sq = (max_rank_r**max_rank_r) * (max_abs_entry ** (2 * max_rank_r))
        hadamard_bound = math.isqrt(h_sq) + 1
        target = 2 * hadamard_bound

        chosen: List[int] = []
        prod = 1
        idx = 0
        last_p = 1_000_000_000
        while prod <= target:
            if idx < len(prime_pool):
                p = int(prime_pool[idx])
                idx += 1
            else:
                p = _next_prime(last_p)
            last_p = p
            chosen.append(p)
            prod *= p
        return chosen, hadamard_bound

    @staticmethod
    def mod_p_rref_pivots(
        mat_z: Sequence[Sequence[int]],
        p: int,
    ) -> Tuple[int, Tuple[int, ...]]:
        """Exact Gaussian elimination over `F_p` returning `(rank_mod_p, pivot_cols_tuple)`."""
        if not mat_z or not mat_z[0]:
            return 0, ()
        m = len(mat_z)
        n = len(mat_z[0])
        A = [[x % p for x in row] for row in mat_z]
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
            inv_pv = pow(A[r][c], -1, p)
            row_r = A[r]
            for j in range(c, n):
                row_r[j] = (row_r[j] * inv_pv) % p
            for i in range(m):
                if i != r and A[i][c] != 0:
                    fac = A[i][c]
                    row_i = A[i]
                    for j in range(c, n):
                        row_i[j] = (row_i[j] - fac * row_r[j]) % p
            pivots.append(c)
            r += 1
        return r, tuple(pivots)

    @classmethod
    def extract_exact_q_signature(
        cls,
        mat_q: Sequence[Sequence[Any]],
        *,
        prime_pool: Sequence[int] = DEFAULT_MODULAR_PRIMES,
        max_primes_override: Optional[int] = None,
    ) -> Dict[str, Any]:
        """
        Compute the exact rational rank and lexicographically first independent pivot basis
        via multi-prime F_p reduction. When `prod(primes) > 2 * Hadamard`, the maximal-rank
        (ties broken by earliest lexicographic tuple) signature is guaranteed equal to exact Q.
        """
        if not mat_q or not mat_q[0]:
            return {
                "rank_q": 0,
                "pivot_cols": (),
                "free_cols": (),
                "primes_used": [],
                "num_primes": 0,
                "hadamard_bit_bound": 0,
                "hadamard_certified": True,
                "weil_row_height": 0,
            }

        m = len(mat_q)
        n = len(mat_q[0])
        mat_z, max_abs = PrimitiveZNorthcottNormalizer.clear_matrix_rows_to_prim_z(mat_q)
        max_r = min(m, n)
        primes_needed, hadamard_bound = cls.compute_minimum_prime_budget(max_r, max_abs, prime_pool=prime_pool)

        if max_primes_override is not None:
            if max_primes_override <= 0:
                raise ValueError("max_primes_override must be positive.")
            primes_used = primes_needed[:max_primes_override]
            if len(primes_used) < max_primes_override:
                last_p = primes_used[-1] if primes_used else 1_000_000_000
                while len(primes_used) < max_primes_override:
                    last_p = _next_prime(last_p)
                    primes_used.append(last_p)
            prod_used = math.prod(primes_used)
            hadamard_certified = prod_used > 2 * hadamard_bound
        else:
            primes_used = primes_needed
            hadamard_certified = True

        # Among primes, pick maximum rank; among max-rank primes, pick lexicographically earliest pivot tuple!
        best_rank = -1
        best_pivots: Tuple[int, ...] = ()
        for p in primes_used:
            rk_p, piv_p = cls.mod_p_rref_pivots(mat_z, p)
            if rk_p > best_rank or (rk_p == best_rank and piv_p < best_pivots):
                best_rank = rk_p
                best_pivots = piv_p

        piv_set = set(best_pivots)
        free_cols = tuple(c for c in range(n) if c not in piv_set)
        return {
            "rank_q": best_rank,
            "pivot_cols": best_pivots,
            "free_cols": free_cols,
            "primes_used": primes_used,
            "num_primes": len(primes_used),
            "hadamard_bit_bound": hadamard_bound.bit_length(),
            "hadamard_certified": hadamard_certified,
            "weil_row_height": max_abs,
        }


@dataclass(frozen=True)
class RecursiveToMEpistemicMask:
    """
    Immutable K-bit epistemic belief mask externalizing sample time `tau` and recursive
    Theory-of-Mind refutation history so the transducer itself stays strictly memoryless
    (`S_persist = 0`) and stabilizes in at most `K` refutation steps.
    """

    num_strata: int
    clock_tick: int
    live_bits: Tuple[int, ...]
    history_digest: str

    @classmethod
    def fresh(cls, num_strata: int) -> "RecursiveToMEpistemicMask":
        if num_strata <= 0:
            raise ValueError("num_strata must be positive.")
        init_digest = hashlib.sha256(f"fresh:{num_strata}".encode("ascii")).hexdigest()
        return cls(
            num_strata=num_strata,
            clock_tick=0,
            live_bits=(1,) * num_strata,
            history_digest=init_digest,
        )

    def live_strata(self) -> List[int]:
        return [i for i, b in enumerate(self.live_bits) if b == 1]

    def is_exhausted(self) -> bool:
        return all(b == 0 for b in self.live_bits)

    def refute_stratum(self, stratum_id: int, reason: str = "") -> "RecursiveToMEpistemicMask":
        if not (0 <= stratum_id < self.num_strata):
            raise IndexError(f"stratum_id {stratum_id} out of range [0, {self.num_strata}).")
        bits = list(self.live_bits)
        bits[stratum_id] = 0
        new_tick = self.clock_tick + 1
        new_digest = hashlib.sha256(
            f"{self.history_digest}|t={new_tick}|refute={stratum_id}|{reason}".encode("utf-8")
        ).hexdigest()
        return RecursiveToMEpistemicMask(
            num_strata=self.num_strata,
            clock_tick=new_tick,
            live_bits=tuple(bits),
            history_digest=new_digest,
        )


class RationalSplitSignatureInstantTransducer:
    """
    Split-Channel Instant-Halt Router (`RSSIT`):
      - Channel 1 (lossy finite discrete selector): primitive-Z Northcott normalization +
        multi-prime F_p Hadamard signature + immutable `RecursiveToMEpistemicMask`
      - Channel 2 (lossless exact Q executor): runs ONLY the selected loop-free APU circuit
        on raw exact rational inputs (`S_persist = 0`, instant bounded halt).
    """

    def __init__(
        self,
        strata_catalog: Sequence[Dict[str, Any]],
        neural_priority_fn: Optional[Callable[[Sequence[Fraction], RecursiveToMEpistemicMask], Sequence[float]]] = None,
    ) -> None:
        if not strata_catalog:
            raise ValueError("strata_catalog must be non-empty.")
        self.strata_catalog = list(strata_catalog)
        self.neural_priority_fn = neural_priority_fn

    def step_instant_halt(
        self,
        x_q: Sequence[Any],
        *,
        feature_matrix_q: Optional[Sequence[Sequence[Any]]] = None,
        tom_mask: Optional[RecursiveToMEpistemicMask] = None,
    ) -> Dict[str, Any]:
        xq = [_to_fraction(v) for v in x_q]
        mask = tom_mask if tom_mask is not None else RecursiveToMEpistemicMask.fresh(len(self.strata_catalog))
        norm = PrimitiveZNorthcottNormalizer.normalize_projective_q_vector(xq)
        sig_info = (
            MultiPrimeHadamardSignatureOracle.extract_exact_q_signature(feature_matrix_q)
            if feature_matrix_q is not None
            else None
        )

        live_ids = mask.live_strata()
        if not live_ids:
            return {
                "verdict": "EXHAUSTED_FINITE_CATALOG_NEEDS_HIGHER_DEGREE_RUNG",
                "clock_tick": mask.clock_tick,
                "weil_height_H": norm["weil_height_H"],
                "gate_ops": 0,
                "S_persist_registers": 0,
                "next_tom_mask": mask,
            }

        priorities: Sequence[float] = (
            self.neural_priority_fn(xq, mask)
            if self.neural_priority_fn is not None
            else [0.0] * len(self.strata_catalog)
        )

        def _score(sid: int) -> Tuple[int, float, int]:
            entry = self.strata_catalog[sid]
            exp_sig = entry.get("expected_signature")
            sig_match = 1 if (sig_info is not None and exp_sig is not None and sig_info["pivot_cols"] == tuple(exp_sig)) else 0
            return (sig_match, float(priorities[sid]), -sid)

        chosen_id = max(live_ids, key=_score)
        chosen = self.strata_catalog[chosen_id]
        apu: AccessProtectionUnitEnvelope = chosen["apu_circuit"]
        residual_fn = chosen["residual_fn"]

        raw_in = tuple(GraftedGateValue.param(v, deg_t=1) for v in xq)
        try:
            out_g = apu.execute(raw_in)
            res_g = residual_fn(raw_in, out_g)
        except APUViolationError as exc:
            next_mask = mask.refute_stratum(chosen_id, reason=exc.reason_code)
            return {
                "verdict": "STRATUM_REFUTED_TOM_UPDATED",
                "reason_code": exc.reason_code,
                "clock_tick": mask.clock_tick,
                "refuted_stratum": chosen_id,
                "refuted_stratum_name": chosen.get("name", f"stratum_{chosen_id}"),
                "weil_height_H": norm["weil_height_H"],
                "S_persist_registers": 0,
                "next_tom_mask": next_mask,
            }

        total_ops = sum(g.gate_ops for g in out_g) + res_g.gate_ops
        if res_g.val == 0:
            return {
                "verdict": "CERTIFIED_EXACT_Q_INSTANT_HALT",
                "clock_tick": mask.clock_tick,
                "selected_stratum": chosen_id,
                "selected_stratum_name": chosen.get("name", f"stratum_{chosen_id}"),
                "output_q": [str(g.val) for g in out_g],
                "exact_q_residual": "0/1",
                "gate_ops": total_ops,
                "weil_height_H": norm["weil_height_H"],
                "signature": sig_info["pivot_cols"] if sig_info is not None else None,
                "S_persist_registers": 0,
                "next_tom_mask": mask,
            }

        next_mask = mask.refute_stratum(chosen_id, reason=f"nonzero_residual:{res_g.val}")
        return {
            "verdict": "STRATUM_REFUTED_TOM_UPDATED",
            "clock_tick": mask.clock_tick,
            "refuted_stratum": chosen_id,
            "refuted_stratum_name": chosen.get("name", f"stratum_{chosen_id}"),
            "residual_at_refutation": f"{res_g.val.numerator}/{res_g.val.denominator}",
            "gate_ops": total_ops,
            "weil_height_H": norm["weil_height_H"],
            "S_persist_registers": 0,
            "next_tom_mask": next_mask,
        }


def _solve_square_exact_q(A: Sequence[Sequence[Fraction]], B: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    """Solve `A * X = B` exactly over `Q` where `A` is invertible `r x r` and `B` is `r x k`."""
    r = len(A)
    k = len(B[0]) if B else 0
    aug = [[A[i][j] for j in range(r)] + [B[i][j] for j in range(k)] for i in range(r)]
    for col in range(r):
        piv = next((i for i in range(col, r) if aug[i][col] != 0), None)
        if piv is None:
            raise ZeroDivisionError(f"Primary Schubert chart singular at pivot step {col}.")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [v / pv for v in aug[col]]
        for i in range(r):
            if i != col and aug[i][col] != 0:
                fac = aug[i][col]
                aug[i] = [aug[i][j] - fac * aug[col][j] for j in range(r + k)]
    return [[aug[i][r + j] for j in range(k)] for i in range(r)]


class SchubertChartSemanticAtlas:
    """
    Implements the Lean-proved **Same-or-Alternate Chart Semantic Correctness Dichotomy**:
    given a primary pivot chart `primary_pivots` (`sigma_0`), attempts to solve any new
    rational linear/apolarity system `A(x') * U = 0` using the **exact same** chart algorithm
    `Gamma_{sigma_0}`; if `A(x')` crosses a degeneracy where `det(A_{sigma_0}) == 0`,
    automatically selects another valid chart `sigma' != sigma_0` via the multi-prime
    Hadamard signature oracle and certifies `A(x') * U(x') == 0/1` across all entries.
    """

    def __init__(self, primary_pivots: Tuple[int, ...]) -> None:
        self.primary_pivots = tuple(primary_pivots)

    @staticmethod
    def _solve_fixed_chart(
        A_q: List[List[Fraction]],
        pivots: Tuple[int, ...],
    ) -> Tuple[List[List[Fraction]], bool]:
        m = len(A_q)
        n = len(A_q[0])
        r = len(pivots)
        piv_set = set(pivots)
        free_cols = [c for c in range(n) if c not in piv_set]
        k = len(free_cols)

        # Pick r linearly independent rows of A[:, pivots] via Hadamard signature on transpose
        sub_cols = [[A_q[i][p_col] for p_col in pivots] for i in range(m)]
        # Select r pivot rows of sub_cols (transpose cols -> rows)
        sub_t = [[sub_cols[i][j] for i in range(m)] for j in range(r)]
        row_sig = MultiPrimeHadamardSignatureOracle.extract_exact_q_signature(sub_t)
        if row_sig["rank_q"] < r:
            return [], False
        indep_rows = row_sig["pivot_cols"]

        A_piv = [[A_q[ri][pc] for pc in pivots] for ri in indep_rows]
        neg_A_free = [[-A_q[ri][fc] for fc in free_cols] for ri in indep_rows]
        try:
            W = _solve_square_exact_q(A_piv, neg_A_free)
        except ZeroDivisionError:
            return [], False

        U: List[List[Fraction]] = [[Fraction(0) for _ in range(k)] for _ in range(n)]
        for j, fc in enumerate(free_cols):
            U[fc][j] = Fraction(1)
            for rr, pc in enumerate(pivots):
                U[pc][j] = W[rr][j]

        # Exact semantic verification across ALL m rows and k kernel columns
        for i in range(m):
            ai = A_q[i]
            for j in range(k):
                if sum(ai[c] * U[c][j] for c in range(n)) != 0:
                    return [], False
        return U, True

    def solve_with_semantic_retention(self, A_rows: Sequence[Sequence[Any]]) -> Dict[str, Any]:
        A_q = [[_to_fraction(v) for v in row] for row in A_rows]
        if not A_q or not A_q[0]:
            raise ValueError("A_rows must be non-empty.")

        # 1. Determine true rank & certified backup chart via multi-prime Hadamard oracle
        full_sig = MultiPrimeHadamardSignatureOracle.extract_exact_q_signature(A_q)
        true_rank = full_sig["rank_q"]

        # 2. Try the EXACT SAME primary chart algorithm first if rank matches
        if len(self.primary_pivots) == true_rank and all(0 <= c < len(A_q[0]) for c in self.primary_pivots):
            U_prim, ok_prim = self._solve_fixed_chart(A_q, self.primary_pivots)
            if ok_prim:
                return {
                    "semantic_correctness_retained": True,
                    "same_algorithm_retained": True,
                    "switched_to_alternate_algorithm": False,
                    "chart_used": self.primary_pivots,
                    "primary_chart": self.primary_pivots,
                    "true_rank_q": true_rank,
                    "kernel_dim_k": len(U_prim[0]) if U_prim else 0,
                    "U_Q": U_prim,
                    "exact_q_residual_zero": True,
                }

        # 3. Primary chart became singular/invalid -> switch to alternate chart in same atlas!
        alt_pivots = full_sig["pivot_cols"]
        U_alt, ok_alt = self._solve_fixed_chart(A_q, alt_pivots)
        if not ok_alt:
            # Fallback to RationalSchubertChart if needed
            fb = RationalSchubertChart.solve_exact_Q_kernel_schubert(A_q)
            U_alt = fb["U_Q"]
            alt_pivots = tuple(fb["free_rows"])
            ok_alt = bool(fb["all_exact_zero"])

        return {
            "semantic_correctness_retained": ok_alt,
            "same_algorithm_retained": False,
            "switched_to_alternate_algorithm": True,
            "chart_used": alt_pivots,
            "primary_chart": self.primary_pivots,
            "true_rank_q": true_rank,
            "kernel_dim_k": len(U_alt[0]) if U_alt else 0,
            "U_Q": U_alt,
            "exact_q_residual_zero": ok_alt,
        }


def certify_multivariate_rational_stratum_grid(
    apu_transducer: AccessProtectionUnitEnvelope,
    n_vars: int,
    residual_fn: Callable[[Tuple[GraftedGateValue, ...], Tuple[GraftedGateValue, ...]], GraftedGateValue],
    *,
    input_deg_per_var: Sequence[int] | None = None,
) -> Dict[str, Any]:
    """
    Rational Leverage 3: Probes per-variable grafted numerator degrees `(D_0, ..., D_{d-1})`
    and evaluates an unmodified APU-wrapped pole-free rational transducer on the finite
    Cartesian grid `prod_i {0, ..., D_i} subset Q^d`, certifying `R(x_1, ..., x_d) == 0`
    for **all infinitely many** rational tuples `(x_1, ..., x_d) in Q^d`.
    """
    if n_vars <= 0:
        raise ValueError("n_vars must be positive.")
    in_degs = list(input_deg_per_var) if input_deg_per_var is not None else [1] * n_vars
    if len(in_degs) != n_vars:
        raise ValueError("input_deg_per_var length must equal n_vars.")

    # Extract per-coordinate grafted degree bound D_i while treating all other coordinates as const
    deg_bounds: List[int] = []
    for axis in range(n_vars):
        probe_in = tuple(
            GraftedGateValue.param(Fraction(axis + 1), deg_t=in_degs[axis])
            if j == axis
            else GraftedGateValue.const(Fraction(j + 2))
            for j in range(n_vars)
        )
        out_p = apu_transducer.assert_memoryless_invariance(probe_in)
        res_p = residual_fn(probe_in, out_p)
        if not res_p.pole_free_sos:
            return {
                "verdict": "REFUTED_POLE_RISK",
                "certified_all_qd": False,
                "axis": axis,
            }
        deg_bounds.append(int(res_p.deg_num))

    grid_axes = [[Fraction(k, 1) for k in range(d + 1)] for d in deg_bounds]
    grid_points_checked = 0
    ref_bits: Optional[Tuple[int, ...]] = None

    for pt in itertools.product(*grid_axes):
        in_pt = tuple(GraftedGateValue.param(pt[j], deg_t=in_degs[j]) for j in range(n_vars))
        out_pt = apu_transducer.execute(in_pt)
        res_pt = residual_fn(in_pt, out_pt)
        grid_points_checked += 1
        if not res_pt.pole_free_sos:
            return {
                "verdict": "REFUTED_POLE_RISK",
                "certified_all_qd": False,
                "witness_point": [str(x) for x in pt],
            }
        if ref_bits is None:
            ref_bits = res_pt.branch_bits
        elif res_pt.branch_bits != ref_bits:
            return {
                "verdict": "REFUTED_BRANCH_FLIP",
                "certified_all_qd": False,
                "witness_point": [str(x) for x in pt],
            }
        if res_pt.val != 0:
            return {
                "verdict": "REFUTED_PATTERN_DEVIATION",
                "certified_all_qd": False,
                "witness_point": [str(x) for x in pt],
                "residual_at_witness": f"{res_pt.val.numerator}/{res_pt.val.denominator}",
                "grid_points_checked": grid_points_checked,
            }

    return {
        "verdict": "INFINITE_QD_GRID_CERTIFIED",
        "certified_all_qd": True,
        "n_vars": n_vars,
        "per_var_D_graft": deg_bounds,
        "grid_points_checked": grid_points_checked,
        "pole_free_sos": True,
        "S_persist_registers": 0,
        "branch_bits": list(ref_bits or ()),
    }
