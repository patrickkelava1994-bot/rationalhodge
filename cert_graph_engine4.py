#!/usr/bin/env python3
"""
cert_graph_engine4.py
=====================
Standalone Upgraded Certificate Hypergraph Pathfinder, Missing-Certificate Reconstructor,
Automatic Picture Pivoter, and Dyadic Q-Box Conjunctive (Size + Shade) Engine covering
the full `hodge2`..`hodge68` Lean 4 + Mathlib4 archive.

Upgrades over v3:
  1. Integrates `hodge66.lean` (Universal all-k K3 pullback E_univ(tau), Velu 2/3-isogenies,
     conifold 1728/3125, order-4 4F3 PF), `hodge67.lean` (Q(sqrt(-2)) isogeny/cyclotomic
     obstructions, B_{5,inf} in R[C_5 x| C_8], g=5/6 type (1,1,1,5) complements, g=6 C_{lam,mu}),
     and `hodge68.lean` (Z/8Z Abel-Prym vanishing obstruction, 7-adic det=7/28, C_{lam,mu}
     exact det=28 complement, X_22^3 149/149 & X_24^3 383/383 Tier-5 closure, X_25^3 sole
     p_g=1 quartic/elliptic K3 wall E25(mu) with Nagell-Lutz rank >= 1).
  2. Isolates the TWO exact next mathematical barriers:
       - Track A (Exotic (p,p) HC): `OBS_H68_Z8_ABEL_PRYM_ZERO` prunes all Z/8Z-equivariant
         curve embeddings into Q(zeta_8) Weil 4-folds, isolating `F11_BREAK_Z8_CURVE_IN_P`.
       - Track B (Fermat GHC): `X_22^3` and `X_24^3` close 100% via Tier 5, `X_23^3` (16 orbits)
         cracks via Tiers 1-6 (`F12_X23_16_ORBITS_LEAN`), isolating the VERY FIRST p_g = 1
         K3-surface GHC wall in all of Fermat threefolds: `X_25^3` `[1, 1, 11, 16, 21]` (`F10`).

Usage:
  python3 cert_graph_engine4.py
  python3 cert_graph_engine4.py --target T_HODGE_PP_EXOTIC --max-jump 0
  python3 cert_graph_engine4.py --target T_FERMAT_GHC3_UNCOND --max-jump 0
"""
import argparse
import glob
import heapq
import json
import math
import re
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

import pandas as pd


def f_bg_sigmoid(x: float, beta: float = 1.0, gamma: float = 0.0) -> float:
    w = math.exp(-x)
    return 1.0 + 4.0 / (1.0 + beta * w + gamma * w * w)


@dataclass(frozen=True)
class DyadicQBox:
    name: str
    equation: str
    x_lo: Fraction
    x_hi: Fraction
    y_lo: Fraction
    y_hi: Fraction
    transversality_gap: float
    status: str
    beta: float = 1.0
    gamma: float = 0.0

    @property
    def size_nat(self) -> Fraction:
        return max(self.x_hi - self.x_lo, self.y_hi - self.y_lo)

    @property
    def size_shade_x(self) -> float:
        v0 = f_bg_sigmoid(float(self.x_lo), self.beta, self.gamma)
        v1 = f_bg_sigmoid(float(self.x_hi), self.beta, self.gamma)
        return abs(v1 - v0)


def min_poincare_dist(b1: DyadicQBox, b2: DyadicQBox) -> float:
    dx = max(0.0, float(b1.x_lo - b2.x_hi), float(b2.x_lo - b1.x_hi))
    dy = max(0.0, float(b1.y_lo - b2.y_hi), float(b2.y_lo - b1.y_hi))
    return math.hypot(dx, dy)


def conjunctive_compare(
    b1: DyadicQBox, b2: DyadicQBox, beta_lo: float = 0.01, beta_hi: float = 0.05,
    size_thresh: Fraction = Fraction(1, 8),
) -> Dict:
    d_min = min_poincare_dist(b1, b2)
    s1, s2 = b1.size_nat, b2.size_nat
    sharp_ok = (s1 <= size_thresh) and (s2 <= size_thresh)
    b1_in_b2 = (b2.x_lo <= b1.x_lo and b1.x_hi <= b2.x_hi and b2.y_lo <= b1.y_lo and b1.y_hi <= b2.y_hi)
    b2_in_b1 = (b1.x_lo <= b2.x_lo and b2.x_hi <= b1.x_hi and b1.y_lo <= b2.y_lo and b2.y_hi <= b1.y_hi)
    if d_min > beta_hi:
        verdict = "CERTIFIED_DISTINCT_SHARP" if sharp_ok else "CERTIFIED_DISTINCT_COARSE"
        bisect_steps = 0 if sharp_ok else math.ceil(math.log2(float(max(s1, s2) / size_thresh)))
    elif b1_in_b2 and s1 < s2:
        verdict, bisect_steps = "REFINEMENT_DOMINATES_LEFT", 0
    elif b2_in_b1 and s2 < s1:
        verdict, bisect_steps = "REFINEMENT_DOMINATES_RIGHT", 0
    else:
        verdict = "AMBIGUOUS_BISECT_REQUIRED"
        coarser = b1 if s1 >= s2 else b2
        bisect_steps = max(1, math.ceil(math.log2(max(float(coarser.size_nat) / max((beta_hi - beta_lo) / 2.0, 1e-6), 1.0))))
    return {
        "pair": (b1.name, b2.name), "verdict": verdict,
        "d_poincare_min": round(d_min, 5), "nat_widths": (str(s1), str(s2)),
        "bisect_steps": bisect_steps,
    }


@dataclass
class CertNode:
    cert_id: str
    domain: str
    status: str
    source: str
    invariant: str
    jump_degree: int = 0
    box_cost: float = 0.0


@dataclass
class HyperEdge:
    edge_id: str
    premises: Tuple[str, ...]
    conclusion: str
    picture: str
    mechanism: str
    jump_cost: int = 0
    residual_dim: int = 0
    effort_cost: float = 1.0
    obstructed: bool = False
    obstruction_reason: str = ""


CostTuple = Tuple[int, int, int, int, float]


class CertificateGraphEngine:
    def __init__(self):
        self.nodes: Dict[str, CertNode] = {}
        self.edges: List[HyperEdge] = []
        self.boxes: List[DyadicQBox] = [
            DyadicQBox("T_FP_REAL",     "z = f_0(z)",      Fraction(79, 16),  Fraction(5, 1),    Fraction(0, 1), Fraction(0, 1), 0.97,  "interval_verified (hodge32)", 1.0, 0.0),
            DyadicQBox("T_FP_G_QUART",  "z = f_{1/4}(z)",  Fraction(159, 32), Fraction(5, 1),    Fraction(0, 1), Fraction(0, 1), 0.969, "interval_verified (hodge54)", 1.0, 0.25),
            DyadicQBox("T_VORT_G_HALF", "P_pi6=f_{1/2}",   Fraction(-31,100), Fraction(-29,100), Fraction(79,20),Fraction(99,25), 680.0, "interval_verified (hodge55)", 1.0, 0.5),
            DyadicQBox("T_HYST_R1",     "z = f_350(z)",    Fraction(17, 16),  Fraction(9, 8),    Fraction(0, 1), Fraction(0, 1), 0.75,  "interval_verified (hodge65, STABLE)", 1.0, 350.0),
            DyadicQBox("T_HYST_R2",     "z = f_350(z)",    Fraction(23, 8),   Fraction(3, 1),    Fraction(0, 1), Fraction(0, 1), 0.25,  "interval_verified (hodge65, UNSTABLE)", 1.0, 350.0),
            DyadicQBox("T_HYST_R3",     "z = f_350(z)",    Fraction(39, 8),   Fraction(5, 1),    Fraction(0, 1), Fraction(0, 1), 0.80,  "interval_verified (hodge65, STABLE)", 1.0, 350.0),
            DyadicQBox("T_HYST_R3_REF", "z = f_350(z)",    Fraction(39, 8),   Fraction(79, 16),  Fraction(0, 1), Fraction(0, 1), 0.80,  "1-bisection refined upper root", 1.0, 350.0),
        ]

    def add_node(self, node: CertNode):
        self.nodes[node.cert_id] = node

    def add_edge(self, edge: HyperEdge):
        self.edges.append(edge)

    def scan_lean_files(self, pattern: str = "hodge*.lean") -> Dict[str, List[str]]:
        found: Dict[str, List[str]] = {}
        for p in sorted(glob.glob(pattern)):
            txt = Path(p).read_text(encoding="utf-8", errors="ignore")
            found[p] = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", txt, flags=re.M)
        return found

    def dijkstra_hypergraph(
        self, target: str, allowed_pictures: Optional[Set[str]] = None,
        assumed_oracles: Optional[Set[str]] = None, max_jump: int = 0,
    ) -> Dict:
        assumed = assumed_oracles or set()
        best_cost: Dict[str, CostTuple] = {}
        best_rule: Dict[str, Optional[HyperEdge]] = {}
        best_missing: Dict[str, Set[str]] = {}
        pq: List[Tuple[CostTuple, str]] = []

        for cid, node in self.nodes.items():
            if node.status == "verified" or cid in assumed:
                obs = 1 if node.jump_degree > max_jump else 0
                c: CostTuple = (obs, node.jump_degree, 0, 0, node.box_cost)
                best_cost[cid], best_rule[cid], best_missing[cid] = c, None, set()
                heapq.heappush(pq, (c, cid))
            elif node.status == "obstructed":
                c = (1, 99, 1, 0, 1e6)
                best_cost[cid], best_rule[cid], best_missing[cid] = c, None, {cid}
                heapq.heappush(pq, (c, cid))
            elif node.status == "missing_bridge" and cid != target:
                obs = 1 if node.jump_degree > max_jump else 0
                c = (obs, node.jump_degree, 1, 0, 10.0 + node.box_cost)
                best_cost[cid], best_rule[cid], best_missing[cid] = c, None, {cid}
                heapq.heappush(pq, (c, cid))

        prem_to_edges: Dict[str, List[HyperEdge]] = {}
        for e in self.edges:
            if allowed_pictures is not None and e.picture not in allowed_pictures:
                continue
            for p in e.premises:
                prem_to_edges.setdefault(p, []).append(e)

        while pq:
            cur_c, u = heapq.heappop(pq)
            if cur_c > best_cost[u]:
                continue
            for e in prem_to_edges.get(u, []):
                if any(p not in best_cost for p in e.premises):
                    continue
                if e.obstructed:
                    cand_cost, cand_miss = (1, 99, 99, 0, 1e6), {e.edge_id}
                else:
                    obs_flag = max(best_cost[p][0] for p in e.premises)
                    jump_deg = max([best_cost[p][1] for p in e.premises], default=0) + e.jump_cost
                    if jump_deg > max_jump:
                        obs_flag = 1
                    union_miss: Set[str] = set().union(*(best_missing[p] for p in e.premises))
                    res_dim = sum(best_cost[p][3] for p in e.premises) + e.residual_dim
                    eff_sum = sum(best_cost[p][4] for p in e.premises) + e.effort_cost
                    cand_cost = (obs_flag, jump_deg, len(union_miss), res_dim, round(eff_sum, 4))
                    cand_miss = union_miss

                v = e.conclusion
                if v not in best_cost or cand_cost < best_cost[v]:
                    best_cost[v], best_rule[v], best_missing[v] = cand_cost, e, cand_miss
                    heapq.heappush(pq, (cand_cost, v))

        if target not in best_cost:
            return {"target": target, "reachable": False, "obstructed": True, "cost": (1, 99, 99, 9999, 1e9)}

        steps: List[HyperEdge] = []
        visited: Set[str] = set()
        def unwind(nid: str):
            if nid in visited: return
            visited.add(nid)
            rule = best_rule.get(nid)
            if rule is not None:
                for p in rule.premises: unwind(p)
                steps.append(rule)
        unwind(target)
        return {
            "target": target, "reachable": True, "cost": best_cost[target],
            "obstructed": best_cost[target][0] == 1, "jump_degree": best_cost[target][1],
            "missing_frontier": sorted(best_missing[target]),
            "derivation_steps": [
                {"edge_id": s.edge_id, "picture": s.picture, "premises": list(s.premises),
                 "conclusion": s.conclusion, "mechanism": s.mechanism,
                 "obstructed": s.obstructed, "obstruction_reason": s.obstruction_reason}
                for s in steps
            ],
        }

    def pivot_across_pictures(self, target: str, pictures: List[str], max_jump: int = 0) -> List[Dict]:
        ranked = []
        for pic in pictures:
            res = self.dijkstra_hypergraph(target, allowed_pictures={pic, "Core"}, max_jump=max_jump)
            res["picture"] = pic
            ranked.append(res)
        ranked.sort(key=lambda r: r.get("cost", (1, 99, 99, 9999, 1e9)))
        return ranked


def build_hodge_hypergraph() -> CertificateGraphEngine:
    eng = CertificateGraphEngine()
    verified = [
        CertNode("C_H14_WEIL", "Wall3_HC", "verified", "hodge14.lean", "Weil 4-fold HR Gram + split/non-split norm obstruction"),
        CertNode("C_H16_WANNERER", "Wannerer", "verified", "hodge16.lean", "All-m U_{2,m}+B2 Sturm-Liouville T*S=I"),
        CertNode("C_H19_RAT_W4", "Wall3_HC", "verified", "hodge19.lean", "Q(sqrt(-3)) det=8 rational quotient + positive Abel-Prym"),
        CertNode("C_H21_REDCORE_PF", "Wall1_GHC", "verified", "hodge21.lean", "5D red-core PF + conifold + 2F1/5F4"),
        CertNode("C_H22_DARBOUX", "Conformal_Sigmoid", "verified", "hodge22.lean", "Sigmoid Darboux transversality bridge"),
        CertNode("C_H24_K3_RED", "Wall1_GHC", "verified", "hodge24.lean", "Elliptic K3 + Nagell-Lutz infinite order"),
        CertNode("C_H25_P4_DBL", "Wall1_GHC", "verified", "hodge25.lean", "Double cover of P^4 reduction of Y_{G_red}"),
        CertNode("C_H26_QI_PRYM", "Wall3_HC", "verified", "hodge26.lean", "Q(i) det=3 Prym rationality + B_{3,inf}"),
        CertNode("C_H27_BRIDGES", "Bridges", "verified", "hodge27.lean", "Abstract WeilPrymCohomologyBridge & Wall-1 GHC bridge"),
        CertNode("C_H28_H40_WANNERER", "Wannerer", "verified", "hodge28-40.lean", "3D Euclidean + Coxeter A4/D4 + All-Rank Spine HR positivity"),
        CertNode("C_H32_H55_SIGMOID", "Conformal_Sigmoid", "verified", "hodge32,43,44,54,55.lean", "Interval-verified real/vortex/double-pole/split-vortex certs"),
        CertNode("C_H35_H42_SHIODA_INOSE", "Wall1_GHC", "verified", "hodge35,42.lean", "Self-dual K3 Z_red + Shioda-Inose tower + rank-19/20 CM loci"),
        CertNode("C_H50_H53_FERMAT_HC4", "Fermat_HC", "verified", "hodge50-53.lean", "Fermat 4-fold Tier-5/7/8 (77/78 in [3,80]) + X_70^4/X_56^6/X_72^6 2-torsion"),
        CertNode("C_H56_H59_EXOTIC_PP", "Exotic_PP", "verified", "hodge56-59.lean", "Pohlmann/Weil CM exotic (p,p) + Q(sqrt(-2)) det=5 & Q(sqrt(-7)) det=3"),
        CertNode("C_H60_H64_FERMAT_GHC3", "Fermat_GHC3", "verified", "hodge60-64.lean", "6-Tier Fermat 3-fold GHC closure: all-odd-m + consecutive m in [3,22]"),
        CertNode("C_H65_SIG_HYST_SNAP", "Conformal_Sigmoid", "verified", "hodge65.lean", "2-param z<->w + 3-root hysteresis (gamma=350) + twig-snap (-1,1/5)"),
        CertNode("C_H66_ALLK_K3_4F3", "Fermat_GHC3", "verified", "hodge66.lean", "Universal all-k (m=6k+1) K3 pullback E_univ(tau) + Velu 2/3 + conifold 1728/3125 + 4F3 PF"),
        CertNode("C_H67_NONSPLIT_F40_PRYM", "Wall3_HC", "verified", "hodge67.lean", "Q(sqrt(-2)) isogeny/cyclotomic obs + B_{5,inf} in R[C_5 x| C_8] + g=5,6 type (1,1,1,5) + C_{lam,mu}"),
        CertNode("C_H68_BARRIERS_ATLAS", "Unified_Frontier", "verified", "hodge68.lean", "Z/8Z Abel-Prym vanishing + 7-adic det=7/28 + C_{lam,mu} det=28 + X_22/X_24 Tier-5 + X_25 K3 wall E25(mu)"),
    ]
    for n in verified: eng.add_node(n)

    obstructions = [
        CertNode("OBS_H14_NORM", "Wall3_HC", "obstructed", "hodge14.lean", "Norm obstruction det(H) not in N(K^x)"),
        CertNode("OBS_H53_2TORSION_ZZ", "Integral_ZZ", "obstructed", "hodge53.lean", "2-torsion denominator on X_70^4, X_56^6, X_72^6"),
        CertNode("OBS_H60_Z8_SPLIT", "Wall3_HC", "obstructed", "hodge60.lean", "Z/8Z superelliptic genus-4 Jacobian has det_K=4 (SPLIT)"),
        CertNode("OBS_H67_CYCLOTOMIC_ETALE", "Wall3_HC", "obstructed", "hodge67.lean", "No sigma-invariant cyclic deg-p etale Z/8Z cover for p==5,7 mod 8"),
        CertNode("OBS_H68_Z8_ABEL_PRYM_ZERO", "Wall3_HC", "obstructed", "hodge68.lean", "Any Z/8Z-equivariant curve map f: C -> P into Q(zeta_8) Weil 4-fold has <W_2(C), Omega_+> == 0"),
        CertNode("OBS_SIG_TO_HODGE_CYCLE", "Cross_Bridge", "obstructed", "Structural", "1D sigmoid f_{beta,gamma}(z) carries no cycle-class map to H^{2p}(X,Q)"),
    ]
    for n in obstructions: eng.add_node(n)

    missing = [
        CertNode("F1_COHOM_INST_PRYM", "Unified_Bridge", "missing_bridge", "OPEN", "Mathlib singular/Hodge cohomology instantiation of WeilPrymCohomologyBridge"),
        CertNode("F2_ZRED_TATE_CYCLE", "Wall1_GHC", "missing_bridge", "OPEN", "Algebraic 2-cycle on self-dual K3 fourfold Z_red (transcendental <= 4)"),
        CertNode("F8_INTEGRAL_TORSION_LIFT", "Integral_ZZ", "missing_bridge", "OPEN", "Integral Z-cycle lift / Brauer-Voisin test on X_70^4, X_56^6, X_72^6"),
        CertNode("F9_FERMAT3_DOMINANCE_COHOM", "Fermat_GHC3", "missing_bridge", "OPEN", "Lean Jacobian-rank-3 dominance + Mathlib cohomology stack for Fermat3FoldUnirationalGHCBridge"),
        CertNode("F10_X25_PG1_QUARTIC_K3_WALL", "General_GHC", "missing_bridge", "OPEN", "First genuine p_g=1 K3-surface GHC barrier: X_25^3 [1,1,11,16,21] (E25(mu), rank>=1)"),
        CertNode("F11_BREAK_Z8_CURVE_IN_P", "Wall3_HC", "missing_bridge", "OPEN", "Non-Z/8Z-invariant curve D -> P inside non-split Q(sqrt(-2)) Weil 4-fold (det=5 Type-III or det=28) with <W_2(D), Omega_+> != 0"),
        CertNode("F12_X23_16_ORBITS_LEAN", "Fermat_GHC3", "missing_bridge", "OPEN", "Lean formalization of the 16 cracked X_23^3 orbits (7 conics + 3 cubics + 6 DP2) -> consecutive [3,24]"),
    ]
    for n in missing: eng.add_node(n)

    targets = [
        CertNode("T_SIGMOID_ASYM_COMPLETE", "Conformal_Sigmoid", "open_target", "Target", "Complete certified z<->w sigmoid phase diagram"),
        CertNode("T_WANNERER_ALLRANK", "Wannerer", "open_target", "Target", "Unified all-rank Wannerer HR positivity"),
        CertNode("G_W1_CARRIER", "Wall1_GHC", "open_target", "Target", "Wall-1 CY4 red-core GHC algebraic cycle carrier"),
        CertNode("T_HODGE_PP_EXOTIC", "Exotic_PP", "open_target", "Target", "Algebraicity of genuinely open non-split Q(sqrt(-2)) exotic (2,2) Weil classes"),
        CertNode("T_HODGE_ZZ_INTEGRAL", "Integral_ZZ", "open_target", "Target", "Integral (Z,Z) Hodge cycle resolution & 2-torsion obstruction classification"),
        CertNode("T_FERMAT_GHC3_UNCOND", "Fermat_GHC3", "open_target", "Target", "Unconditional GHC on Fermat threefolds X_m^3 through m = 25 (past first p_g=1 K3 wall)"),
    ]
    for n in targets: eng.add_node(n)

    edges = [
        HyperEdge("E_SIG_FULL", ("C_H22_DARBOUX", "C_H32_H55_SIGMOID", "C_H65_SIG_HYST_SNAP"),
                  "T_SIGMOID_ASYM_COMPLETE", "Core", "Complete z<->w phase diagram (hodge22..65)"),
        HyperEdge("E_W_ALL", ("C_H16_WANNERER", "C_H28_H40_WANNERER"),
                  "T_WANNERER_ALLRANK", "Core", "All-rank Wannerer HR positivity (hodge16..40)"),
        HyperEdge("E_W1_K3", ("C_H21_REDCORE_PF", "C_H24_K3_RED", "C_H25_P4_DBL", "C_H35_H42_SHIODA_INOSE", "F2_ZRED_TATE_CYCLE"),
                  "G_W1_CARRIER", "Wall1_SelfDualK3_Picture", "Red-core PF + self-dual K3 Z_red + Shioda-Inose + 2-cycle F2", effort_cost=2.0),
        HyperEdge("E_PP_SIGMOID", ("T_SIGMOID_ASYM_COMPLETE", "OBS_SIG_TO_HODGE_CYCLE"),
                  "T_HODGE_PP_EXOTIC", "PP_Direct_Sigmoid_Picture", "Direct 1D sigmoid attempt",
                  obstructed=True, obstruction_reason="No cycle-class map from 1D sigmoid to H^{2p}(X,Q)"),
        HyperEdge("E_PP_Z8_G4", ("C_H56_H59_EXOTIC_PP", "OBS_H60_Z8_SPLIT"),
                  "T_HODGE_PP_EXOTIC", "PP_Z8_Genus4_Picture", "Genus-4 Z/8Z superelliptic Jacobian",
                  obstructed=True, obstruction_reason="hodge60: det_K(H) = 4 = 2^2 in N(K^x) (SPLIT)"),
        HyperEdge("E_PP_Z8_ETALE", ("C_H67_NONSPLIT_F40_PRYM", "OBS_H67_CYCLOTOMIC_ETALE"),
                  "T_HODGE_PP_EXOTIC", "PP_Z8_CyclicEtale_Picture", "Cyclic deg-5/7 etale Z/8Z cover",
                  obstructed=True, obstruction_reason="hodge67: T^4+1 & T^2+2 have zero roots mod p==5,7 (mod 8)"),
        HyperEdge("E_PP_Z8_EQUIV", ("C_H67_NONSPLIT_F40_PRYM", "C_H68_BARRIERS_ATLAS", "OBS_H68_Z8_ABEL_PRYM_ZERO"),
                  "T_HODGE_PP_EXOTIC", "PP_Z8_Equivariant_Prym_Picture", "Z/8Z-equivariant Abel-Prym surface W_2(C) in P = S_2^perp (det=28)",
                  obstructed=True, obstruction_reason="hodge68: <W_2(C), Omega_+> == 0 identically for every Z/8Z-equivariant f: C -> P"),
        HyperEdge("E_PP_BROKEN_Z8", ("C_H56_H59_EXOTIC_PP", "C_H67_NONSPLIT_F40_PRYM", "C_H68_BARRIERS_ATLAS", "C_H27_BRIDGES",
                                     "F11_BREAK_Z8_CURVE_IN_P", "F1_COHOM_INST_PRYM"),
                  "T_HODGE_PP_EXOTIC", "PP_BrokenZ8_NonSplit_Picture",
                  "Non-split Q(sqrt(-2)) Weil 4-fold (det=5 Type-III B_{5,inf} or det=28 S_2^perp) + non-Z/8Z-invariant curve F11 + cohom stack F1",
                  effort_cost=1.5),
        HyperEdge("E_ZZ_PURE", ("C_H50_H53_FERMAT_HC4", "OBS_H53_2TORSION_ZZ"),
                  "T_HODGE_ZZ_INTEGRAL", "ZZ_Pure_Rational_Picture", "Pure Q-linear Shioda transfers",
                  obstructed=True, obstruction_reason="hodge53: 2-torsion walls on X_70^4, X_56^6, X_72^6"),
        HyperEdge("E_ZZ_LIFT", ("C_H50_H53_FERMAT_HC4", "C_H60_H64_FERMAT_GHC3", "F8_INTEGRAL_TORSION_LIFT"),
                  "T_HODGE_ZZ_INTEGRAL", "ZZ_Integral_Torsion_Lift_Picture", "Explicit integral cycle / Brauer-Voisin test F8",
                  effort_cost=2.5),
        HyperEdge("E_GHC3_M25", ("C_H60_H64_FERMAT_GHC3", "C_H66_ALLK_K3_4F3", "C_H68_BARRIERS_ATLAS",
                                 "F12_X23_16_ORBITS_LEAN", "F10_X25_PG1_QUARTIC_K3_WALL", "F9_FERMAT3_DOMINANCE_COHOM"),
                  "T_FERMAT_GHC3_UNCOND", "Fermat3_M3To25_K3Wall_Picture",
                  "Consecutive m in [3,24] (hodge60-64 + X_22/X_24 Tier-5 + X_23 16 orbits F12) + X_25^3 sole p_g=1 K3 wall F10 + cohom stack F9",
                  effort_cost=2.0),
    ]
    for e in edges: eng.add_edge(e)
    return eng


def main():
    parser = argparse.ArgumentParser(description="Standalone hodge2..hodge68 Certificate Hypergraph Pathfinder")
    parser.add_argument("--target", default="T_HODGE_PP_EXOTIC")
    parser.add_argument("--assume", nargs="*", default=[])
    parser.add_argument("--max-jump", type=int, default=0)
    parser.add_argument("--export-json", default="cert_hypergraph_v4_report.json")
    args = parser.parse_args()

    eng = build_hodge_hypergraph()
    scanned = eng.scan_lean_files()
    print(f"[cert_graph_engine4] Loaded {len(eng.nodes)} nodes, {len(eng.edges)} hyperedges, "
          f"{len(eng.boxes)} dyadic Q-boxes, {len(scanned)} local hodge*.lean files.")

    pivots = {
        "T_SIGMOID_ASYM_COMPLETE": ["Core"],
        "T_WANNERER_ALLRANK": ["Core"],
        "G_W1_CARRIER": ["Wall1_SelfDualK3_Picture"],
        "T_HODGE_PP_EXOTIC": [
            "PP_Direct_Sigmoid_Picture",
            "PP_Z8_Genus4_Picture",
            "PP_Z8_CyclicEtale_Picture",
            "PP_Z8_Equivariant_Prym_Picture",
            "PP_BrokenZ8_NonSplit_Picture",
        ],
        "T_HODGE_ZZ_INTEGRAL": ["ZZ_Pure_Rational_Picture", "ZZ_Integral_Torsion_Lift_Picture"],
        "T_FERMAT_GHC3_UNCOND": ["Fermat3_M3To25_K3Wall_Picture"],
    }
    print(f"\n=== AUTOMATIC PICTURE PIVOTING (hodge2..hodge68, max_jump={args.max_jump}) ===")
    pivot_report = {}
    for tgt, pics in pivots.items():
        ranked = eng.pivot_across_pictures(tgt, pics, max_jump=args.max_jump)
        pivot_report[tgt] = ranked
        print(f"  Target: {tgt}")
        for r in ranked:
            tag = "PRUNED" if r["obstructed"] else "VIABLE"
            reason = ""
            if r["obstructed"] and r.get("derivation_steps"):
                reason = f" | reason: {r['derivation_steps'][-1].get('obstruction_reason', '')}"
            print(f"    [{tag:6s}] {r['picture']:32s} | missing={r.get('missing_frontier', [])}{reason}")

    base_res = eng.dijkstra_hypergraph(args.target, max_jump=args.max_jump)
    print(f"\n=== MINIMAL MISSING FRONTIER FOR `{args.target}` ===")
    print(f"  Missing Frontier: {base_res.get('missing_frontier', [])}")

    with open(args.export_json, "w", encoding="utf-8") as f:
        json.dump({"picture_pivots": pivot_report, "target_reconstruction": base_res}, f, indent=2)
    print(f"[OK] Exported {args.export_json}")


if __name__ == "__main__":
    main()
