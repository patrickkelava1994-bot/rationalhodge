"""
wasm_graph.py
======================
Bounded replay of the supplied v3 WASM CSR driver alongside WST.
"""
from __future__ import annotations

import heapq
from fractions import Fraction
from typing import Any, Optional

from .lean_question_compiler import BHyperarcSpec
from .b_hypergraph_engine import BHypergraphEngine
from .wasm_binary_toolchain import INF_DIST, PurePythonWasmVM


class _WasmGraph:
    def __init__(self, vm1: PurePythonWasmVM, vm2: PurePythonWasmVM) -> None:
        self.vm1 = vm1
        self.vm2 = vm2

    def solve_and_verify(
        self,
        nodes: list[dict[str, Any]],
        arcs: list[BHyperarcSpec],
        cost_model: int = 0, fuel: int = 512,
    ) -> dict[str, Any]:
        # Conservative limits for the original fixed v3 CSR memory layout.
        if len(nodes) > 64 or len(arcs) > 128 or sum(len(a.tails) for a in arcs) > 512:
            raise ValueError("Graph exceeds the bounded v3 replay envelope")
        if any(a.weight > 65535 for a in arcs):
            raise ValueError("Use WST for large weights")
        node_idx = {nd["id"]: i for i, nd in enumerate(nodes)}
        n = len(nodes)
        self.vm2.write_i32(0x100000, n)
        self.vm2.write_i32(0x100004, len(arcs))
        self.vm2.write_u64(0x100010, 0)
        self.vm2.write_u64(0x100018, 0)
        for i, nd in enumerate(nodes):
            self.vm2.write_i32(0x101000 + 4 * i, int(nd["status"]))
            self.vm2.write_i32(0x102000 + 4 * i, int(nd["base_cost"]))
            self.vm2.write_i32(0x106000 + 4 * i, 1 if nd.get("is_infinite", True) else 0)
            self.vm2.write_i32(0x107000 + 4 * i, 1 if nd.get("is_target", False) else 0)

        toff = 0
        idx_arcs: list[tuple[list[int], int, int]] = []
        for e_i, arc in enumerate(arcs):
            t_indices = [node_idx[t] for t in arc.tails]
            h_idx = node_idx[arc.head]
            idx_arcs.append((t_indices, h_idx, arc.weight))
            ea = 0x110000 + 16 * e_i
            self.vm2.write_i32(ea, toff)
            self.vm2.write_i32(ea + 4, len(t_indices))
            self.vm2.write_i32(ea + 8, h_idx)
            self.vm2.write_i32(ea + 12, max(1, arc.weight) & 0xFFFF)
            for ti in t_indices:
                self.vm2.write_i32(0x122000 + 4 * toff, ti)
                toff += 1

        self.vm1.call_export("init_quotient_router", min(64, max(1, n)), 32768, 24576, 10000)
        self.vm1.call_export("emit_l2_program", 0, 0, 0, cost_model)
        self.vm2.memory[0x000000:0x000200] = self.vm1.memory[0x4000:0x4200]
        fuel_used = self.vm2.call_export("run_vm", fuel)
        if fuel_used is None or fuel_used < 0 or self.vm2.read_i32(0x0204) != 1:
            raise RuntimeError("WASM hypergraph fuel or halt check failed")
        wasm_dist = [self.vm2.read_i32(0x103000 + 4 * i) for i in range(n)]
        wasm_parent = [self.vm2.read_i32(0x104000 + 4 * i) for i in range(n)]
        wasm_cert = self.vm2.read_i32(0x100038)
        wasm_max_cost = self.vm2.read_i32(0x100020)

        # Independent Exact-Q Reference SBT-Dijkstra Firewall
        dist_q: list[Optional[Fraction]] = [None] * n
        settled = [False] * n
        refuted = {i for i, nd in enumerate(nodes) if nd["status"] == 2}
        fs: list[list[int]] = [[] for _ in range(n)]
        rem = [len(ts) for ts, _, _ in idx_arcs]
        for e_i, (ts, _, _) in enumerate(idx_arcs):
            for ti in ts:
                fs[ti].append(e_i)

        pq: list[tuple[Fraction, int]] = []
        for i, nd in enumerate(nodes):
            if nd["status"] == 1 and nd["base_cost"] < INF_DIST:
                dist_q[i] = Fraction(nd["base_cost"])
                heapq.heappush(pq, (dist_q[i], i))

        while pq:
            _, u = heapq.heappop(pq)
            if settled[u]:
                continue
            settled[u] = True
            for e_i in fs[u]:
                ts, h_i, w_e = idx_arcs[e_i]
                if any(t in refuted for t in ts):
                    continue
                rem[e_i] -= 1
                if rem[e_i] == 0:
                    if h_i in refuted:
                        continue
                    t_vals = [dist_q[t] for t in ts if dist_q[t] is not None]
                    agg_q = max(t_vals, default=Fraction(0)) if cost_model == 1 else sum(t_vals, Fraction(0))
                    cand = Fraction(max(1, w_e)) + agg_q
                    if cand < Fraction(INF_DIST) and (dist_q[h_i] is None or cand < dist_q[h_i]):
                        dist_q[h_i] = cand
                        heapq.heappush(pq, (cand, h_i))

        ref_dist_int = [int(d) if d is not None else INF_DIST for d in dist_q]
        if wasm_dist != ref_dist_int:
            raise AssertionError(f"Exact-Q SBT-Dijkstra firewall mismatch: {wasm_dist} != {ref_dist_int}")

        return {
            "fuel_used": fuel_used,
            "cost_model": "max_bottleneck" if cost_model == 1 else "additive_sum",
            "dist": {nodes[i]["id"]: wasm_dist[i] for i in range(n)},
            "parent_arc": {
                nodes[i]["id"]: (
                    arcs[wasm_parent[i]].arc_id
                    if wasm_parent[i] >= 0
                    else ("BASE" if wasm_parent[i] == -1 else "UNREACHED")
                )
                for i in range(n)
            },
            "max_target_cost": wasm_max_cost,
            "cert_infinite_collapsed_to_finite": wasm_cert,
            "exact_Q_firewall_matched": True,
        }

def verify_gate(vm1, vm2, exact_terms, pending, fuel):
    """Replay the AND of three obligations. A skipped prerequisite stays open."""
    nodes = [
        {"id": name, "status": 1 if closed else 3, "base_cost": 1 if closed else INF_DIST,
         "is_target": name == "identity", "is_infinite": name == "identity"}
        for name, closed in (("crt", True), ("terms", exact_terms), ("prerequisites", not pending),
                             ("identity", False))
    ]
    arcs = [BHyperarcSpec("all", ["crt", "terms", "prerequisites"], "identity", 1, "exact_Q")]
    wst = BHypergraphEngine().solve_and_verify(nodes, arcs)
    replay = _WasmGraph(vm1, vm2).solve_and_verify(nodes, arcs, fuel=fuel)
    for key in ("dist", "max_target_cost", "cert_infinite_collapsed_to_finite"):
        if replay[key] != wst[key]:
            raise RuntimeError("WST / v3 graph mismatch on " + key)
    return {**replay, "wst_crosscheck": True}
