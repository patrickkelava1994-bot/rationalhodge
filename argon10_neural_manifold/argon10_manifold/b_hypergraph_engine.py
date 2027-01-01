"""
b_hypergraph_engine.py  (upgraded external reusable module)
============================================================
Drop-in replacement for the Layer-2 B-hypergraph engine of the
lean_to_wasm_hypergraph_suite (v3.1.0), plus a standalone reusable
module usable outside the suite.

What changed relative to the v3.1.0 engine
------------------------------------------
The v3.1.0 engine drove a fixed-memory-layout WASM program: per-node
field arrays spaced 4,096 bytes apart (room for roughly 1,024 nodes
before fields collide), an arc-record region with room for roughly
4,600 arcs before records overwrite the tail array, and arc weights
written through a 16-bit mask (`max(1, weight) & 0xFFFF`).  Beyond
those limits it failed silently by overwriting neighbouring fields,
and any weight above 65,535 silently diverged between the WASM run
and its own exact-rational cross-check.

This module packages the MIT-licensed WST upgrade for use by the
standalone Argon-10 package. It computes the same SBT-Dijkstra
(Gallo-Longo-Pallottino-Nguyen) semantics directly in exact rational
arithmetic, with dynamically sized structures:

* no node cap, no arc cap, no fixed memory layout;
* exact integer weights of arbitrary magnitude (no 16-bit mask);
* malformed input raises HypergraphInputError with the offending
  arc/node named, instead of corrupting neighbouring state;
* nodes and arcs may be supplied as finite iterables, including
  generators: the finite input is materialized, then the computation
  finds the finite closure reachable from seeded base nodes. This does
  not enumerate a genuinely infinite hypergraph.

What did NOT change
-------------------
The interface and the semantics are the suite's own:

* `BHypergraphEngine(vm1, vm2)` constructor signature (the VM
  arguments are accepted for drop-in compatibility and are not used;
  there is no WASM layer left to drive);
* `solve_and_verify(nodes, arcs, cost_model=0)` and
  `rank_open_frontier_bottlenecks(nodes, arcs, root_id)` signatures
  and result dictionaries (one additive key, `finite_closure`, is
  added to the solve result);
* node records `{"id", "status", "base_cost", "is_infinite",
  "is_target"}` with status 1 = closed/base, 2 = refuted, 3 = open;
* arc records with `tails`, `head`, `weight`, `arc_id`,
  `source_module` (BHyperarcSpec or any object/dict with those
  fields);
* the distance semantics of the v3.1.0 engine's own embedded exact-Q
  reference implementation, which the WASM run was required to match:
  base nodes seed at `base_cost`; an arc fires only when every tail
  has settled; a candidate is `max(1, weight)` plus the sum
  (cost_model 0) or the maximum (cost_model 1) of the tail distances;
  a candidate counts only if it is strictly below INF_DIST
  (2**30 - 1); arcs with a refuted tail never fire and refuted heads
  never receive a distance; an empty-tail arc never fires (it appears
  in no tail adjacency list -- this is the v3.1.0 behaviour, preserved
  deliberately);
* `solve_and_verify` still verifies: the label-setting Dijkstra
  result is cross-checked against an independent worklist fixpoint
  computation, and a disagreement raises AssertionError, exactly the
  failure surface the original firewall produced.

Result fields the original read out of WASM memory: `fuel_used` is
the number of elementary operations (heap pops plus arc firings)
instead of WASM fuel.  `max_target_cost` and
`cert_infinite_collapsed_to_finite` reproduce the v3.1.0 verifier
opcode's semantics exactly (decoded from `op_csr_verify_cert`):
`max_target_cost` is the maximum distance over reached target
nodes (0 when none is reached); the certificate is 1 exactly when
at least one target node exists and is flagged `is_infinite`, every
target node is reached, no target or node on a reached target's
parent chain is refuted, parent chains bottom out at base nodes,
and distances strictly decrease along every parent arc's tails.
(The original verifier also walked those chains on a 1,024-entry
stack that silently dropped deeper pushes; this module's chain
walk is dynamically sized like everything else.)

Provenance: interface and semantics after Patrick Kelava's
lean_to_wasm_hypergraph_suite v3.1.0; implementation from the
MIT-licensed WST upgrade bundle at
`labs/wst-lefttosolve-lab/distribution/argon10-hypergraph-upgrade-20261230`.
"""
from __future__ import annotations

import heapq
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Iterable, Optional

INF_DIST = 1073741823  # 2^30 - 1, retained for suite compatibility


@dataclass
class BHyperarcSpec:
    arc_id: str
    tails: list[str]
    head: str
    weight: int
    source_module: str


__all__ = ["BHypergraphEngine", "BHyperarcSpec", "HypergraphInputError", "INF_DIST"]


class HypergraphInputError(ValueError):
    """Raised when a node/arc description is malformed.

    The v3.1.0 engine's fixed layout silently overwrote neighbouring
    fields on oversized or inconsistent input; this module fails
    explicitly instead, naming the offending record.
    """


def _arc_field(arc: Any, name: str) -> Any:
    if isinstance(arc, dict):
        return arc[name]
    return getattr(arc, name)


def materialize_finite(
    nodes: Iterable[dict[str, Any]], arcs: Iterable[Any]
) -> tuple[list[dict[str, Any]], list[Any], dict[str, int]]:
    """Validate and materialize finite node and arc iterables.

    Lazy finite iterables are supported; a non-terminating iterable is
    not. Arc records are normalized so one-shot tail iterables remain
    usable during solving and frontier ranking.
    """
    node_list = list(nodes)
    input_arcs = list(arcs)
    seen: set[str] = set()
    for i, nd in enumerate(node_list):
        if not isinstance(nd, dict) or "id" not in nd or "status" not in nd:
            raise HypergraphInputError(
                f"node #{i} is not a node record with 'id' and 'status': {nd!r}"
            )
        nid = nd["id"]
        if not isinstance(nid, str) or not nid:
            raise HypergraphInputError(f"node #{i} has invalid id {nid!r}")
        if nid in seen:
            raise HypergraphInputError(f"duplicate node id: {nid!r}")
        seen.add(nid)
        if (
            not isinstance(nd["status"], int)
            or isinstance(nd["status"], bool)
            or nd["status"] not in (1, 2, 3)
        ):
            raise HypergraphInputError(
                f"node {nid!r} has status {nd['status']!r}; expected 1 (closed/base), "
                "2 (refuted) or 3 (open)"
            )
        bc = nd.get("base_cost", INF_DIST)
        if not isinstance(bc, int) or isinstance(bc, bool) or bc < 0:
            raise HypergraphInputError(
                f"node {nid!r} has base_cost {bc!r}; expected a non-negative int"
            )
    arc_list: list[dict[str, Any]] = []
    seen_arc_ids: set[str] = set()
    for e_i, arc in enumerate(input_arcs):
        try:
            arc_id = _arc_field(arc, "arc_id")
            tails = list(_arc_field(arc, "tails"))
            head = _arc_field(arc, "head")
            weight = _arc_field(arc, "weight")
            source_module = _arc_field(arc, "source_module")
        except Exception as exc:
            raise HypergraphInputError(f"arc #{e_i} is missing a required field: {exc}")
        if not isinstance(arc_id, str) or not arc_id:
            raise HypergraphInputError(f"arc #{e_i} has invalid arc_id {arc_id!r}")
        if arc_id in seen_arc_ids:
            raise HypergraphInputError(f"duplicate arc_id: {arc_id!r}")
        seen_arc_ids.add(arc_id)
        if not isinstance(source_module, str) or not source_module:
            raise HypergraphInputError(
                f"arc {arc_id!r} has source_module {source_module!r}; expected a non-empty string"
            )
        if not isinstance(head, str) or not head:
            raise HypergraphInputError(f"arc {arc_id!r} has invalid head {head!r}")
        if not isinstance(weight, int) or isinstance(weight, bool):
            raise HypergraphInputError(
                f"arc {arc_id!r} has weight {weight!r}; expected an int "
                "(arbitrary magnitude is fine; no truncation is applied)"
            )
        for t in tails:
            if not isinstance(t, str) or not t:
                raise HypergraphInputError(
                    f"arc {arc_id!r} has invalid tail {t!r}; expected a non-empty string"
                )
            if t not in seen:
                raise HypergraphInputError(
                    f"arc {arc_id!r} has tail {t!r} which is not a declared node"
                )
        if head not in seen:
            raise HypergraphInputError(
                f"arc {arc_id!r} has head {head!r} which is not a declared node"
            )
        arc_list.append(
            {
                "arc_id": arc_id,
                "tails": tails,
                "head": head,
                "weight": weight,
                "source_module": source_module,
            }
        )
    stats = {"nodes_materialized": len(node_list), "arcs_materialized": len(arc_list)}
    return node_list, arc_list, stats


class BHypergraphEngine:
    """Exact, uncapped B-hypergraph SBT-Dijkstra engine.

    Drop-in replacement for the v3.1.0 WASM-driving engine: same
    constructor shape (VM handles accepted and unused), same methods,
    same semantics, no fixed layout limits.
    """

    def __init__(self, vm1: Any = None, vm2: Any = None) -> None:
        self.vm1 = vm1
        self.vm2 = vm2
        self.last_closure_stats: dict[str, int] = {}

    # -- core ------------------------------------------------------------

    def _dijkstra(
        self,
        nodes: list[dict[str, Any]],
        idx_arcs: list[tuple[list[int], int, int]],
        cost_model: int,
    ) -> tuple[list[Optional[Fraction]], list[int], int]:
        """Label-setting SBT-Dijkstra, semantics-identical to the
        v3.1.0 engine's embedded exact-Q reference implementation."""
        n = len(nodes)
        dist: list[Optional[Fraction]] = [None] * n
        parent: list[int] = [-2] * n  # -1 base, >=0 arc index, -2 unreached
        settled = [False] * n
        refuted = {i for i, nd in enumerate(nodes) if nd["status"] == 2}
        # forward star: per tail-occurrence adjacency, as in the original
        fs: list[list[int]] = [[] for _ in range(n)]
        rem = [0] * len(idx_arcs)
        live: list[bool] = []
        for e_i, (ts, h_i, _w) in enumerate(idx_arcs):
            dead = h_i in refuted or any(t in refuted for t in ts)
            live.append(not dead)
            if dead:
                continue
            rem[e_i] = len(ts)
            for ti in ts:
                fs[ti].append(e_i)

        pq: list[tuple[Fraction, int]] = []
        for i, nd in enumerate(nodes):
            if nd["status"] == 1 and nd.get("base_cost", INF_DIST) < INF_DIST:
                dist[i] = Fraction(nd.get("base_cost", INF_DIST))
                parent[i] = -1
                heapq.heappush(pq, (dist[i], i))

        ops = 0
        while pq:
            _, u = heapq.heappop(pq)
            ops += 1
            if settled[u]:
                continue
            settled[u] = True
            for e_i in fs[u]:
                ts, h_i, w_e = idx_arcs[e_i]
                rem[e_i] -= 1
                if rem[e_i] == 0:
                    ops += 1
                    t_vals = [dist[t] for t in ts if dist[t] is not None]
                    agg = (
                        max(t_vals, default=Fraction(0))
                        if cost_model == 1
                        else sum(t_vals, Fraction(0))
                    )
                    cand = Fraction(max(1, w_e)) + agg
                    if cand < Fraction(INF_DIST) and (
                        dist[h_i] is None or cand < dist[h_i]
                    ):
                        dist[h_i] = cand
                        parent[h_i] = e_i
                        heapq.heappush(pq, (cand, h_i))
        return dist, parent, ops

    def _fixpoint(
        self,
        nodes: list[dict[str, Any]],
        idx_arcs: list[tuple[list[int], int, int]],
        cost_model: int,
    ) -> list[Optional[Fraction]]:
        """Independent worklist fixpoint over the same semantics; used
        only to cross-verify the label-setting pass."""
        n = len(nodes)
        dist: list[Optional[Fraction]] = [None] * n
        refuted = {i for i, nd in enumerate(nodes) if nd["status"] == 2}
        for i, nd in enumerate(nodes):
            if nd["status"] == 1 and nd.get("base_cost", INF_DIST) < INF_DIST:
                dist[i] = Fraction(nd.get("base_cost", INF_DIST))
        changed = True
        while changed:
            changed = False
            for ts, h_i, w_e in idx_arcs:
                if h_i in refuted or any(t in refuted for t in ts):
                    continue
                if any(dist[t] is None for t in ts):
                    continue
                agg = (
                    max((dist[t] for t in ts), default=Fraction(0))
                    if cost_model == 1
                    else sum((dist[t] for t in ts), Fraction(0))
                )
                cand = Fraction(max(1, w_e)) + agg
                if cand < Fraction(INF_DIST) and (
                    dist[h_i] is None or cand < dist[h_i]
                ):
                    dist[h_i] = cand
                    changed = True
        return dist

    # -- public interface (identical to v3.1.0) ---------------------------

    def solve_and_verify(
        self,
        nodes: Iterable[dict[str, Any]],
        arcs: Iterable[Any],
        cost_model: int = 0,
    ) -> dict[str, Any]:
        if isinstance(cost_model, bool) or cost_model not in (0, 1):
            raise HypergraphInputError(
                f"cost_model {cost_model!r}; expected 0 (additive_sum) or 1 (max_bottleneck)"
            )
        node_list, arc_list, stats = materialize_finite(nodes, arcs)
        node_idx = {nd["id"]: i for i, nd in enumerate(node_list)}
        idx_arcs: list[tuple[list[int], int, int]] = [
            (
                [node_idx[t] for t in _arc_field(a, "tails")],
                node_idx[_arc_field(a, "head")],
                _arc_field(a, "weight"),
            )
            for a in arc_list
        ]

        dist_q, parent, ops = self._dijkstra(node_list, idx_arcs, cost_model)
        check = self._fixpoint(node_list, idx_arcs, cost_model)
        if check != dist_q:
            raise AssertionError(
                "Exact-Q SBT-Dijkstra firewall mismatch: label-setting result "
                "disagrees with the independent fixpoint computation"
            )

        dist_int = [int(d) if d is not None else INF_DIST for d in dist_q]
        # Certificate and max-target-cost with the exact semantics of
        # the v3.1.0 verifier opcode (op_csr_verify_cert), decoded in
        # the module docstring.
        targets = [i for i, nd in enumerate(node_list) if nd.get("is_target", False)]
        reached_targets = [i for i in targets if dist_int[i] < INF_DIST]
        f_inf = any(node_list[i].get("is_infinite", True) for i in targets)
        f_fin = bool(targets) and len(reached_targets) == len(targets)
        ref_touch = any(node_list[i]["status"] == 2 for i in targets)
        skip_base = False
        order_bad = False
        visited: set[int] = set()
        stack = list(reached_targets)
        while stack:
            curr = stack.pop()
            if curr in visited:
                continue
            visited.add(curr)
            if node_list[curr]["status"] == 2:
                ref_touch = True
            pe = parent[curr]
            if pe == -1:
                if node_list[curr]["status"] != 1:
                    skip_base = True
            elif pe >= 0:
                for t in idx_arcs[pe][0]:
                    if dist_int[t] >= dist_int[curr]:
                        order_bad = True
                    if t not in visited:
                        stack.append(t)
            else:  # parent -2 on a reached node cannot occur; treat as the WASM does
                skip_base = True
        f_nonref = not ref_touch and not order_bad
        f_triv = not skip_base
        cert = 1 if (f_inf and f_nonref and f_triv and f_fin) else 0
        reached_target_costs = [dist_int[i] for i in reached_targets]
        stats["nodes_reached"] = sum(1 for d in dist_int if d < INF_DIST)
        self.last_closure_stats = dict(stats)
        return {
            "fuel_used": ops,
            "cost_model": "max_bottleneck" if cost_model == 1 else "additive_sum",
            "dist": {node_list[i]["id"]: dist_int[i] for i in range(len(node_list))},
            "parent_arc": {
                node_list[i]["id"]: (
                    _arc_field(arc_list[parent[i]], "arc_id")
                    if parent[i] >= 0
                    else ("BASE" if parent[i] == -1 else "UNREACHED")
                )
                for i in range(len(node_list))
            },
            "max_target_cost": max(reached_target_costs) if reached_target_costs else 0,
            "cert_infinite_collapsed_to_finite": cert,
            "exact_Q_firewall_matched": True,
            "finite_closure": stats,
        }

    def rank_open_frontier_bottlenecks(
        self, nodes: Iterable[dict[str, Any]], arcs: Iterable[Any], root_id: str
    ) -> dict[str, Any]:
        node_list, arc_list, _ = materialize_finite(nodes, arcs)
        if root_id not in {nd["id"] for nd in node_list}:
            raise HypergraphInputError(f"root_id {root_id!r} is not a declared node")
        heads = {_arc_field(a, "head") for a in arc_list}
        hyp_nodes = []
        for nd in node_list:
            st = nd["status"]
            if st == 1:
                hyp_nodes.append({**nd, "status": 1, "base_cost": 1})
            elif st == 3 and nd["id"] not in heads:
                hyp_nodes.append({**nd, "status": 1, "base_cost": 100})
            else:
                hyp_nodes.append(dict(nd))
        unit_arcs = [
            BHyperarcSpec(
                _arc_field(a, "arc_id"),
                list(_arc_field(a, "tails")),
                _arc_field(a, "head"),
                1,
                _arc_field(a, "source_module"),
            )
            for a in arc_list
        ]
        base_run = self.solve_and_verify(hyp_nodes, unit_arcs, cost_model=0)
        root_score = base_run["dist"][root_id]

        open_leaves = [
            nd["id"] for nd in node_list if nd["status"] == 3 and nd["id"] not in heads
        ]
        baseline_actual = self.solve_and_verify(node_list, arc_list, cost_model=0)["dist"]
        rankings = []
        for leaf_id in open_leaves:
            pert_nodes = [
                ({**nd, "status": 1, "base_cost": 5} if nd["id"] == leaf_id else dict(nd))
                for nd in node_list
            ]
            pert_dist = self.solve_and_verify(pert_nodes, arc_list, cost_model=0)["dist"]
            newly_closed = [
                k for k, d in pert_dist.items() if d < INF_DIST and baseline_actual[k] >= INF_DIST
            ]
            hyp_pert = [
                ({**nd, "base_cost": 1} if nd["id"] == leaf_id else dict(nd))
                for nd in hyp_nodes
            ]
            new_root_score = self.solve_and_verify(hyp_pert, unit_arcs, cost_model=0)["dist"][root_id]
            rankings.append(
                {
                    "open_leaf_id": leaf_id,
                    "nodes_unlocked_immediately": len(newly_closed),
                    "unlocked_targets": newly_closed,
                    "on_shortest_hyperpath_to_root": new_root_score < root_score,
                    "root_open_score_drop": root_score - new_root_score,
                }
            )
        rankings.sort(
            key=lambda r: (
                -int(r["on_shortest_hyperpath_to_root"]),
                -r["nodes_unlocked_immediately"],
                -r["root_open_score_drop"],
            )
        )
        return {
            "root_id": root_id,
            "min_open_leaf_hyperpath_score": root_score,
            "shortest_branch_parent_arc": base_run["parent_arc"][root_id],
            "ranked_open_leaves": rankings,
        }
