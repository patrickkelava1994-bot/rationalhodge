"""
argon10_triage_and_firewall.py
==============================
Immutable Exact-Q Multi-Prime CRT + Wang/Farey Rational Reconstruction Firewall
and Argon-10 16D Spiking Codebook 3-Way Intelligent Triage Engine.
"""
from __future__ import annotations

import math
import os
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Optional, Sequence

from .zero_residual import matrix, rational
from .lean_question_compiler import LeanObligationIR
from .wasm_binary_toolchain import PurePythonWasmVM


@dataclass
class TriageDecision:
    obligation_id: str
    status_code: int
    status_label: str
    margin_q16: int
    token_code: int
    base_cost: int
    estimated_fuel_saved: int
    feature_vector_16d: list[float]
    reason: str
    exact_q_certificate: Optional[dict[str, Any]] = None


class ExactQFirewall:
    """Multi-prime WASM RREF runner + CRT + Wang-Kornerup Farey rational lift over exact Q."""

    PRIMES = (1_000_000_007, 1_000_000_009, 1_000_000_021)

    @staticmethod
    def crt_combine(residues: Sequence[int], moduli: Sequence[int]) -> tuple[int, int]:
        if not moduli or len(residues) != len(moduli):
            raise ValueError("CRT input lengths differ or are empty")
        M = 1
        for m in moduli:
            M *= m
        acc = 0
        for r, m in zip(residues, moduli):
            Mi = M // m
            acc = (acc + (r % m) * Mi * pow(Mi, -1, m)) % M
        return acc, M

    @staticmethod
    def farey_reconstruct(u: int, M: int) -> Fraction:
        u %= M
        if u == 0:
            return Fraction(0)
        bound = math.isqrt(M // 2)
        r0, r1, t0, t1 = M, u, 0, 1
        while r1 > bound:
            q = r0 // r1
            r0, r1, t0, t1 = r1, r0 - q * r1, t1, t0 - q * t1
        if (t1 == 0 or math.gcd(r1, t1) != 1 or abs(t1) > bound
                or math.gcd(t1, M) != 1 or (r1 - u*t1) % M):
            raise ValueError(f"Farey rational reconstruction failed for u={u}, M={M}")
        return Fraction(-r1, -t1) if t1 < 0 else Fraction(r1, t1)

    def run_wasm_multiprime_linear_check(
        self,
        vm1: PurePythonWasmVM,
        vm2: PurePythonWasmVM,
        task: dict[str, Any],
        override_bp: int = 10000,
        fuel_budget: int = 512,
    ) -> dict[str, Any]:
        if type(fuel_budget) is not int or not 1 <= fuel_budget <= 512:
            raise ValueError("Use 1..512 VM opcodes per program")
        A_q, b_q = matrix(task)
        if task.get("mode", "nullspace") not in ("nullspace", "solve"):
            raise ValueError("Unknown linear mode")
        rows, cols = len(A_q), len(A_q[0])
        mode = 1 if task.get("mode") == "solve" else 0
        if not mode and any(b_q):
            raise ValueError("Nullspace requires zero RHS")
        fuel_used = []
        primes = [p for p in (*self.PRIMES, 1_000_000_033, 1_000_000_087)
                  if all(x.denominator % p for row in [*A_q, b_q] for x in row)][:3]
        if len(primes) < 3:
            return {"exact_Q_verified": False, "reason": "Too few good primes"}
        mod_vecs: list[list[int]] = []
        piv_masks: list[int] = []
        ranks: list[int] = []

        for p in primes:
            for r in range(rows):
                for c in range(cols):
                    val_m = (A_q[r][c].numerator * pow(A_q[r][c].denominator, -1, p)) % p
                    vm2.write_i32(0x010000 + 4 * (r * cols + c), val_m)
                b_m = (b_q[r].numerator * pow(b_q[r].denominator, -1, p)) % p
                vm2.write_i32(0x051000 + 4 * r, b_m)
            vm2.write_i32(0x0220, mode)
            vm1.call_export("init_quotient_router", 8, 32768, 24576, override_bp)
            vm1.call_export("emit_l2_program", 1, rows, cols, p)
            vm2.memory[0x000000:0x000200] = vm1.memory[0x4000:0x4200]
            fuel = vm2.call_export("run_vm", fuel_budget)
            if fuel is None or fuel < 0:
                return {"exact_Q_verified": False, "reason": "WASM fuel trap"}
            if vm2.read_i32(0x0204) != 1 or vm2.read_i32(0x0214) != 1 or vm2.read_i32(0x022C) != p:
                return {"exact_Q_verified": False, "reason": "WASM residual or halt check failed",
                        "failed_prime": p, "bad_rows": vm2.read_i32(0x020C)}
            fuel_used.append(fuel)
            ranks.append(vm2.read_i32(0x0208))
            piv_masks.append(vm2.read_u64(0x0218))
            mod_vecs.append([vm2.read_u32(0x050000 + 4 * c) for c in range(cols)])

        if len(set(piv_masks)) != 1 or len(set(ranks)) != 1:
            return {"exact_Q_verified": False, "reason": "Pivot mask instability across primes"}

        w_q = [
            self.farey_reconstruct(*self.crt_combine([mv[c] for mv in mod_vecs], primes))
            for c in range(cols)
        ]
        residuals = [
            sum(A_q[r][c] * w_q[c] for c in range(cols)) - (b_q[r] if mode == 1 else Fraction(0))
            for r in range(rows)
        ]
        ok = all(res == 0 for res in residuals) and (True if mode == 1 else any(x != 0 for x in w_q))
        return {
            "mode": "solve" if mode == 1 else "nullspace",
            "primes": primes, "fuel_used": fuel_used,
            "rref_rank": ranks[0],
            "ideal_piv_mask": piv_masks[0],
            "witness_exact_Q": [
                f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)
                for x in w_q
            ],
            "residuals_exact_Q": [
                f"{r.numerator}/{r.denominator}" if r.denominator != 1 else str(r.numerator)
                for r in residuals
            ],
            "exact_Q_verified": ok,
        }

    def symbolic_gradient(self, vm1, vm2, problem, *, training=None, candidate_q=None,
                          degree_rung=None, periods=None, period_digits=64,
                          unresolved_obligations=(), fuel=512):
        """Propose, reconstruct, then check every polynomial coefficient and prerequisite."""
        from .zero_residual import coefficient_task, exact_replay, period_proposal
        from .wasm_graph import verify_gate

        task, degree, support = coefficient_task(problem)
        if not isinstance(unresolved_obligations, (tuple, list)) or any(
            type(x) is not str or not x for x in unresolved_obligations
        ):
            raise ValueError("List unresolved obligations by name")
        pending = list(unresolved_obligations)
        report = {"status": "REJECTED", "exact_Q_verified": False, "degree": degree,
                  "support": support, "unresolved_obligations": pending}
        if periods is not None:
            report["period_lll"] = period_proposal(periods, period_digits)
            pending.append("transcendental period relation has no exact proof")
        if degree_rung is not None:
            if type(degree_rung) is not int or degree_rung < 0:
                raise ValueError("degree_rung must be a nonnegative integer")
            if degree_rung < degree:
                return {**report, "status": "NEEDS_HIGHER_DEGREE_RUNG",
                        "reason": "Full support exceeds rung; no terms were discarded"}
        a, b = matrix(task)
        if candidate_q is None:
            from argon10_manifold import ToleranceFloorRationalPathfinder

            options = {} if training is None else training
            guide = ToleranceFloorRationalPathfinder().optimize_coefficient_identity(a, b, **options)
            report["search"] = guide
            if guide["handoff"] is None:
                return {**report, "reason": "Search budget spent before handoff"}
            if guide["handoff"] == "grid":
                candidate_q = [Fraction(x, options.get("denominator", 1)) for x in guide["numerators"]]
        elif training is not None:
            raise ValueError("Choose a fixed candidate or a training run")

        # Pin a submitted or snapped candidate. Otherwise RREF could silently
        # substitute a different solution of a non-unique system.
        n = len(a[0])
        if candidate_q is not None:
            if not isinstance(candidate_q, (tuple, list)) or len(candidate_q) != n:
                raise ValueError("Expected one coefficient per basis polynomial")
            candidate_q = list(map(rational, candidate_q))
            report["candidate_q"] = list(map(str, candidate_q))
            report.update(exact_replay(problem, candidate_q))
            task = {"mode": "solve", "A_q": a + [[int(i == j) for i in range(n)] for j in range(n)],
                    "b_q": b + candidate_q}
        try:
            cert = self.run_wasm_multiprime_linear_check(vm1, vm2, task, fuel_budget=fuel)
            report["reconstruction"] = cert
            if not cert["exact_Q_verified"]:
                return {**report, "reason": cert.get("reason", "Nonzero exact residual")}
            w = list(map(rational, cert["witness_exact_Q"]))
            if candidate_q is not None and w != candidate_q:
                return {**report, "reason": "CRT lift differs from the submitted candidate"}
            report.update(exact_replay(problem, w))
            bad = report["nonzero_terms"]
            graph = verify_gate(vm1, vm2, not bad, pending, fuel)
            report["hypergraph"] = graph
            if pending or bad or not graph["cert_infinite_collapsed_to_finite"]:
                return {**report, "reason": "Coefficient identity or prerequisite remains open"}
        except (ValueError, RuntimeError, AssertionError) as exc:
            return {**report, "reason": str(exc)}
        return {**report, "status": "CERTIFIED_EXACT_ZERO", "exact_Q_verified": True,
                "witness_exact_Q": cert["witness_exact_Q"]}


class Argon10TriageEngine:
    """16D feature extractor & Argon-10 spiking codebook classifier (with live PyTorch hydration)."""

    def __init__(self, triv_thresh_q16: int = 24576) -> None:
        self.triv_thresh_q16 = triv_thresh_q16
        self.neural_mode = "deterministic_siegert_codebook"
        self._net = None
        self._torch = None
        try:
            import torch  # type: ignore
            from argon10_manifold import Argon10ManifoldNetwork  # type: ignore

            ckpt = Path(os.getenv("ARGON10_CHECKPOINT", "argon_neural_checkpoint.pt"))
            dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
            net = Argon10ManifoldNetwork(vocab_size=4096, dim=64, spiking_mode="proper_spiking").to(dev)
            if ckpt.is_file():
                net.load_legacy_checkpoint(ckpt)
            net.eval()
            self._net = net
            self._torch = torch
            self.neural_mode = "argon10_pytorch_hydrated"
        except ImportError:
            pass

    def extract_features_16d(
        self, ob: LeanObligationIR, lin_cert: Optional[dict[str, Any]]
    ) -> list[float]:
        qb = ob.quotient_bundle
        atoms = set(ob.semantic_atoms)
        n_fa = sum(len(q.variables) for q in ob.quantifiers if q.kind == "forall")
        n_ex = sum(len(q.variables) for q in ob.quantifiers if q.kind == "exists")
        inf_c = 1.0 if (qb and qb.represents_infinite_family) else 0.0
        fin_only = 1.0 if (qb and qb.finite_domain_verified) else 0.0
        vac = 1.0 if (qb and qb.vacuous_premise_witness) else 0.0
        cex = 1.0 if (qb and qb.counterexample_witness and qb.counterexample_witness.get("exact_q_verified")) else 0.0
        lin_ok = 1.0 if (lin_cert and lin_cert.get("exact_Q_verified")) else 0.0
        proved = 1.0 if ob.is_already_proved else 0.0
        kahler_d = (
            float(
                sum(
                    1
                    for k in ("SmoothProj", "OffDiagonalTest", "period", "AmbientForm")
                    if k in atoms or k in ob.raw_statement
                )
            )
            / 4.0
        )
        mill = (
            1.0
            if (
                ("SmallSupport" in atoms and "SmoothProj" in atoms and not ob.is_already_proved and not vac and not cex)
                or ("D_geom" in ob.raw_statement)
            )
            else 0.0
        )
        sym_orb = 1.0 if any(k in atoms for k in ("tateD", "residualCount", "ZMod")) else 0.0
        return [
            float(ob.alternation_depth), float(n_fa), float(n_ex), inf_c,
            fin_only, vac, cex, lin_ok,
            proved, kahler_d, mill, sym_orb,
            float(len(ob.let_bindings)), float(len(ob.premises)),
            float(len(ob.semantic_atoms)), min(1.0, len(ob.raw_statement) / 4000.0),
        ]

    def spiking_margin_q16(self, ob: LeanObligationIR, feats: list[float]) -> tuple[int, int]:
        raw = (
            28000.0
            + 18500.0 * (feats[4] + feats[5] + feats[7] + feats[8])
            + 6000.0 * feats[11]
            - 9500.0 * feats[10]
            - 4500.0 * feats[9]
            - 1200.0 * max(0.0, feats[0] - 1.0)
        )
        if self._net is not None and self._torch is not None:
            with self._torch.no_grad():
                nn_out = self._net(query_text=ob.obligation_id, context_texts=[ob.raw_statement[:256]])
            token_code = int(max(1, int(nn_out["binary_spikes"].sum().item())))
            raw += (token_code - 32) * 32.0
        else:
            spikes = [
                1 if ((int(max(1024, raw) * (i + 3) + feats[i % 16] * 4096) >> 11) & 1) else 0
                for i in range(64)
            ]
            token_code = max(1, sum(spikes))
        margin_q16 = max(1024, min(65535, int(round(raw))))
        return margin_q16, token_code

    def triage(
        self,
        ob: LeanObligationIR,
        vm1: PurePythonWasmVM,
        vm2: PurePythonWasmVM,
        firewall: ExactQFirewall,
        quotient_slot: int = 0,
    ) -> TriageDecision:
        qb = ob.quotient_bundle
        assert qb is not None
        lin_cert = (
            firewall.run_wasm_multiprime_linear_check(vm1, vm2, qb.modular_linear_task, 10000)
            if qb.modular_linear_task
            else None
        )
        feats = self.extract_features_16d(ob, lin_cert)
        margin_q16, token_code = self.spiking_margin_q16(ob, feats)

        for idx, word in enumerate(qb.control_stream_i32[:512]):
            vm1.write_i32(0x6000 + 4 * idx, word)
        vm1.call_export("fold_stream_chunk", min(512, len(qb.control_stream_i32)), 1)

        refute_obs = 1 if (qb.counterexample_witness and qb.counterexample_witness.get("exact_q_verified")) else 0
        shallow_ok = (
            1
            if (
                ob.is_already_proved
                or qb.vacuous_premise_witness is not None
                or (qb.finite_domain_verified and qb.finite_domain_verified.get("verified"))
                or (lin_cert and lin_cert.get("exact_Q_verified"))
            )
            else 0
        )
        est_fuel = 8192 if feats[10] > 0 else 2048
        wasm_status = vm1.call_export(
            "triage_quotient_fiber",
            quotient_slot & 63,
            1 if qb.represents_infinite_family else 0,
            refute_obs,
            shallow_ok,
            margin_q16,
            est_fuel,
        )
        assert wasm_status is not None
        base_cost = vm1.read_i32(0x6A00 + 4 * (quotient_slot & 63))

        if wasm_status == 2:
            assert qb.counterexample_witness is not None
            return TriageDecision(
                ob.obligation_id, 2, "TRIVIALLY_REFUTABLE", margin_q16, token_code,
                base_cost, 0, feats, qb.counterexample_witness["explanation"], qb.counterexample_witness,
            )
        if wasm_status == 1:
            if ob.is_already_proved:
                r, c = "Kernel-verified proof module present in corpus", {"kind": "existing_proof_module"}
            elif qb.vacuous_premise_witness:
                r, c = f"Vacuous premise cone: {qb.vacuous_premise_witness}", {"kind": "vacuous_cone", "cone": qb.vacuous_premise_witness}
            elif qb.finite_domain_verified:
                r, c = f"Exhaustively decided finite domain: {qb.finite_domain_verified['domain']}", {"kind": "finite_decidable", **qb.finite_domain_verified}
            else:
                assert lin_cert is not None
                r, c = f"Multi-prime WASM RREF + Exact-Q {lin_cert['mode']} certified (R_Q=0)", {"kind": "exact_q_linear", **lin_cert}
            return TriageDecision(
                ob.obligation_id, 1, "TRIVIALLY_DECIDABLE", margin_q16, token_code,
                base_cost, 0, feats, r, c,
            )
        r = (
            "Open Millennium algebraic-cycle existence core (skipped direct solver)"
            if feats[10] > 0
            else "Deep classical Kahler / smoothing obligation (skipped direct brute-force)"
        )
        return TriageDecision(
            ob.obligation_id, 3, "NON_TRIVIAL_SKIP", margin_q16, token_code,
            base_cost, est_fuel, feats, r, None,
        )
