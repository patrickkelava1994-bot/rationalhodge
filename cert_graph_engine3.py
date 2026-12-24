#!/usr/bin/env python3
"""
cert_graph_engine3.py
=====================
Standalone Upgraded Certificate Hypergraph Pathfinder, Missing-Certificate Reconstructor,
Automatic Picture Pivoter, and Dyadic Q-Box Conjunctive (Size + Shade) Engine covering
the full `hodge2`..`hodge65` Lean 4 + Mathlib4 archive.

Drop-in replacement for `cert_graph_engine2.py` (no external module dependency on v2;
optional auto-import of `ledger2.py` if present in the working directory).

Upgrades over v2:
  1. 2-Parameter Asymmetric Sigmoid `f_{beta,gamma}(x)` support in Dyadic Q-Box comparisons
     (covers hodge32 symmetric, hodge43/44, hodge54 double-pole, hodge55 split-vortex, and
     hodge65 3-root bistable hysteresis + topological twig-snap).
  2. Complete hodge2..hodge65 hypergraph including:
       - Wall-1 5D red-core Picard-Fuchs (`hodge21`), Shioda-Inose tower (`hodge42`);
       - Fermat fourfold/sixfold Tier-8 & positive 2-torsion walls (`hodge50`..`hodge53`,
         including `X_54^4` 3-step crack and `X_70^4`, `X_56^6`, `X_72^6` 2-torsion certs);
       - Exotic (p,p) Pohlmann & non-abelian Weil CM atlas (`hodge56`..`hodge59`);
       - 6-Tier Fermat threefold GHC closure `m in [3, 22]` (`hodge60`..`hodge64`);
       - Full z <-> w complex sigmoid continuation (`hodge65`).
  3. Automatic Picture Pivoting across 7 targets, including `(p,p)` exotic Hodge classes
     (`T_HODGE_PP_EXOTIC`), `(Z,Z)` integral torsion walls (`T_HODGE_ZZ_INTEGRAL`),
     Fermat threefold GHC (`T_FERMAT_GHC3_UNCOND`), and the complete sigmoid phase diagram
     (`T_SIGMOID_ASYM_COMPLETE`).

Usage:
  python3 cert_graph_engine3.py
  python3 cert_graph_engine3.py --target T_HODGE_PP_EXOTIC --max-jump 0
  python3 cert_graph_engine3.py --target T_HODGE_ZZ_INTEGRAL --assume F8_INTEGRAL_TORSION_LIFT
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

try:
    import ledger2
    HAS_LEDGER2 = True
except Exception:
    HAS_LEDGER2 = False


# ==============================================================================
# 1. DYADIC Q-BOX & 2-PARAMETER SIGMOID CONJUNCTIVE (SIZE + SHADE) ENGINE
# ==============================================================================

def f_bg_sigmoid(x: float, beta: float = 1.0, gamma: float = 0.0) -> float:
    w = math.exp(-x)
    return 1.0 + 4.0 / (1.0 + beta * w + gamma * w * w)


def f1_sigmoid(x: float) -> float:
    return f_bg_sigmoid(x, 1.0, 0.0)


def f1_inv(c: float) -> float:
    return math.log((c - 1.0) / (5.0 - c))


def parse_interval(s: str) -> Tuple[Fraction, Fraction]:
    s = s.strip().lstrip("[").rstrip("]")
    lo_s, hi_s = [p.strip() for p in s.split(",")]
    return Fraction(lo_s), Fraction(hi_s)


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
    def width_x(self) -> Fraction:
        return self.x_hi - self.x_lo

    @property
    def width_y(self) -> Fraction:
        return self.y_hi - self.y_lo

    @property
    def size_nat(self) -> Fraction:
        return max(self.width_x, self.width_y)

    @property
    def shade_interval_x(self) -> Tuple[float, float]:
        v0 = f_bg_sigmoid(float(self.x_lo), self.beta, self.gamma)
        v1 = f_bg_sigmoid(float(self.x_hi), self.beta, self.gamma)
        return (min(v0, v1), max(v0, v1))

    @property
    def size_shade_x(self) -> float:
        s0, s1 = self.shade_interval_x
        return s1 - s0

    def bisect_x(self) -> Tuple["DyadicQBox", "DyadicQBox"]:
        mid = (self.x_lo + self.x_hi) / 2
        left = DyadicQBox(
            f"{self.name}_L", self.equation, self.x_lo, mid, self.y_lo, self.y_hi,
            self.transversality_gap, self.status, self.beta, self.gamma,
        )
        right = DyadicQBox(
            f"{self.name}_R", self.equation, mid, self.x_hi, self.y_lo, self.y_hi,
            self.transversality_gap, self.status, self.beta, self.gamma,
        )
        return left, right


def min_poincare_dist(b1: DyadicQBox, b2: DyadicQBox) -> float:
    dx = max(0.0, float(b1.x_lo - b2.x_hi), float(b2.x_lo - b1.x_hi))
    dy = max(0.0, float(b1.y_lo - b2.y_hi), float(b2.y_lo - b1.y_hi))
    return math.hypot(dx, dy)


def max_poincare_dist(b1: DyadicQBox, b2: DyadicQBox) -> float:
    dx = max(abs(float(b1.x_hi - b2.x_lo)), abs(float(b2.x_hi - b1.x_lo)))
    dy = max(abs(float(b1.y_hi - b2.y_lo)), abs(float(b2.y_hi - b1.y_lo)))
    return math.hypot(dx, dy)


def conjunctive_compare(
    b1: DyadicQBox,
    b2: DyadicQBox,
    beta_lo: float = 0.01,
    beta_hi: float = 0.05,
    size_thresh: Fraction = Fraction(1, 8),
) -> Dict:
    """Compare two dyadic Q-boxes in BOTH natural-time separation
    (against fuzzy blur band [beta_lo, beta_hi]) AND box size (against size_thresh).
    Stays in Baire Class 0 (+0 Turing jump) whenever beta_hi > beta_lo.
    """
    d_min = min_poincare_dist(b1, b2)
    d_max = max_poincare_dist(b1, b2)
    s1, s2 = b1.size_nat, b2.size_nat
    sharp_ok = (s1 <= size_thresh) and (s2 <= size_thresh)

    b1_in_b2 = (b2.x_lo <= b1.x_lo and b1.x_hi <= b2.x_hi and
                b2.y_lo <= b1.y_lo and b1.y_hi <= b2.y_hi)
    b2_in_b1 = (b1.x_lo <= b2.x_lo and b2.x_hi <= b1.x_hi and
                b1.y_lo <= b2.y_lo and b2.y_hi <= b1.y_hi)

    if d_min > beta_hi:
        verdict = "CERTIFIED_DISTINCT_SHARP" if sharp_ok else "CERTIFIED_DISTINCT_COARSE"
        bisect_steps = 0 if sharp_ok else math.ceil(math.log2(float(max(s1, s2) / size_thresh)))
        bottleneck = None if sharp_ok else (b1.name if s1 >= s2 else b2.name)
    elif b1_in_b2 and s1 < s2:
        verdict, bisect_steps, bottleneck = "REFINEMENT_DOMINATES_LEFT", 0, b2.name
    elif b2_in_b1 and s2 < s1:
        verdict, bisect_steps, bottleneck = "REFINEMENT_DOMINATES_RIGHT", 0, b1.name
    else:
        verdict = "AMBIGUOUS_BISECT_REQUIRED"
        coarser = b1 if s1 >= s2 else b2
        w_blur = max(beta_hi - beta_lo, 1e-6)
        bisect_steps = max(1, math.ceil(math.log2(max(float(coarser.size_nat) / (w_blur / 2.0), 1.0))))
        bottleneck = coarser.name

    return {
        "pair": (b1.name, b2.name),
        "verdict": verdict,
        "d_poincare_min": round(d_min, 5),
        "d_poincare_max": round(d_max, 5),
        "nat_widths": (str(s1), str(s2)),
        "shade_widths": (f"{b1.size_shade_x:.2e}", f"{b2.size_shade_x:.2e}"),
        "shade_compression_ratio": round(b1.size_shade_x / max(b2.size_shade_x, 1e-12), 4),
        "bottleneck": bottleneck,
        "bisect_steps": bisect_steps,
    }


def load_dyadic_boxes(csv_path: str = "transversals.csv") -> List[DyadicQBox]:
    boxes: List[DyadicQBox] = []
    seen: Set[str] = set()
    if Path(csv_path).exists():
        df = pd.read_csv(csv_path)
        for _, row in df.iterrows():
            name = str(row["trans_id"]).strip()
            xl, xh = parse_interval(str(row["box_x"]))
            yl, yh = parse_interval(str(row["box_y"]))
            boxes.append(DyadicQBox(
                name=name,
                equation=str(row["equation"]).strip(),
                x_lo=xl, x_hi=xh, y_lo=yl, y_hi=yh,
                transversality_gap=float(row["transversality_gap"]),
                status=str(row["status"]).strip(),
            ))
            seen.add(name)

    builtin_boxes = [
        DyadicQBox("T_FP_REAL",     "z = f_0(z)",      Fraction(79, 16),  Fraction(5, 1),    Fraction(0, 1), Fraction(0, 1), 0.97,  "interval_verified (hodge32)", 1.0, 0.0),
        DyadicQBox("T_FP_G_QUART",  "z = f_{1/4}(z)",  Fraction(159, 32), Fraction(5, 1),    Fraction(0, 1), Fraction(0, 1), 0.969, "interval_verified (hodge54)", 1.0, 0.25),
        DyadicQBox("T_VORT_G_HALF", "P_pi6=f_{1/2}",   Fraction(-31,100), Fraction(-29,100), Fraction(79,20),Fraction(99,25), 680.0, "interval_verified (hodge55)", 1.0, 0.5),
        DyadicQBox("T_HYST_R1",     "z = f_350(z)",    Fraction(17, 16),  Fraction(9, 8),    Fraction(0, 1), Fraction(0, 1), 0.75,  "interval_verified (hodge65, STABLE)", 1.0, 350.0),
        DyadicQBox("T_HYST_R2",     "z = f_350(z)",    Fraction(23, 8),   Fraction(3, 1),    Fraction(0, 1), Fraction(0, 1), 0.25,  "interval_verified (hodge65, UNSTABLE)", 1.0, 350.0),
        DyadicQBox("T_HYST_R3",     "z = f_350(z)",    Fraction(39, 8),   Fraction(5, 1),    Fraction(0, 1), Fraction(0, 1), 0.80,  "interval_verified (hodge65, STABLE)", 1.0, 350.0),
        DyadicQBox("T_HYST_R3_REF", "z = f_350(z)",    Fraction(39, 8),   Fraction(79, 16),  Fraction(0, 1), Fraction(0, 1), 0.80,  "1-bisection refined upper root", 1.0, 350.0),
    ]
    for b in builtin_boxes:
        if b.name not in seen:
            boxes.append(b)
            seen.add(b.name)
    return boxes


# ==============================================================================
# 2. GENERALIZED AND/OR CERTIFICATE HYPERGRAPH, DIJKSTRA & PICTURE PIVOTER
# ==============================================================================

@dataclass
class CertNode:
    cert_id: str
    domain: str
    status: str           # "verified" | "missing_bridge" | "open_target" | "obstructed"
    source: str
    invariant: str
    jump_degree: int = 0  # 0 = computable/Baire 0; 1 = 0' cliff; 2 = 0'' Specker/Tot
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
        self.boxes: List[DyadicQBox] = []

    def add_node(self, node: CertNode, overwrite: bool = True):
        if overwrite or node.cert_id not in self.nodes:
            self.nodes[node.cert_id] = node

    def add_edge(self, edge: HyperEdge):
        self.edges.append(edge)

    def scan_lean_files(self, pattern: str = "hodge*.lean") -> Dict[str, List[str]]:
        found: Dict[str, List[str]] = {}
        for p in sorted(glob.glob(pattern)):
            txt = Path(p).read_text(encoding="utf-8", errors="ignore")
            found[p] = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", txt, flags=re.M)
        return found

    def load_from_ledger_or_csv(self, cert_csv: str = "certificates.csv", trans_csv: str = "transversals.csv"):
        if HAS_LEDGER2:
            certs, _, red_edges = ledger2.build_ledgers()
            for cid, c in certs.items():
                st = "verified" if c.status == "verified" else "open_target"
                self.add_node(CertNode(cid, c.domain, st, c.source, c.invariant))
            for idx, re_edge in enumerate(red_edges):
                for endpoint in (re_edge.src, re_edge.dst):
                    if endpoint not in self.nodes:
                        st = "verified" if endpoint == "START" else "open_target"
                        self.add_node(CertNode(endpoint, "Ledger2_Node", st, "ledger2.py", endpoint))
                prems = (re_edge.src, re_edge.cert_id) if re_edge.cert_id in self.nodes else (re_edge.src,)
                self.add_edge(HyperEdge(
                    edge_id=f"L2_{idx}_{re_edge.cert_id}",
                    premises=prems,
                    conclusion=re_edge.dst,
                    picture="Ledger2_Chain",
                    mechanism=re_edge.relation,
                    jump_cost=0,
                    residual_dim=re_edge.residual_dim,
                    effort_cost=re_edge.weight,
                    obstructed=False,
                ))
        elif Path(cert_csv).exists():
            df = pd.read_csv(cert_csv)
            for _, r in df.iterrows():
                st = "verified" if str(r["status"]).strip() == "verified" else "open_target"
                self.add_node(CertNode(
                    str(r["cert_id"]).strip(), str(r["domain"]).strip(), st,
                    str(r["source"]).strip(), str(r["invariant"]).strip(),
                ))
        self.boxes = load_dyadic_boxes(trans_csv)

    def dijkstra_hypergraph(
        self,
        target: str,
        allowed_pictures: Optional[Set[str]] = None,
        assumed_oracles: Optional[Set[str]] = None,
        max_jump: int = 0,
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
                best_cost[cid] = c
                best_rule[cid] = None
                best_missing[cid] = set()
                heapq.heappush(pq, (c, cid))
            elif node.status == "obstructed":
                c = (1, 99, 1, 0, 1e6)
                best_cost[cid] = c
                best_rule[cid] = None
                best_missing[cid] = {cid}
                heapq.heappush(pq, (c, cid))
            elif node.status == "missing_bridge" and cid != target:
                obs = 1 if node.jump_degree > max_jump else 0
                c = (obs, node.jump_degree, 1, 0, 10.0 + node.box_cost)
                best_cost[cid] = c
                best_rule[cid] = None
                best_missing[cid] = {cid}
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
                    cand_cost: CostTuple = (1, 99, 99, 0, 1e6)
                    cand_miss: Set[str] = {e.edge_id}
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
                    best_cost[v] = cand_cost
                    best_rule[v] = e
                    best_missing[v] = cand_miss
                    heapq.heappush(pq, (cand_cost, v))

        if target not in best_cost:
            return {"target": target, "reachable": False, "obstructed": True, "cost": (1, 99, 99, 9999, 1e9)}

        steps: List[HyperEdge] = []
        visited: Set[str] = set()

        def unwind(nid: str):
            if nid in visited:
                return
            visited.add(nid)
            rule = best_rule.get(nid)
            if rule is not None:
                for p in rule.premises:
                    unwind(p)
                steps.append(rule)

        unwind(target)
        return {
            "target": target,
            "reachable": True,
            "cost": best_cost[target],
            "obstructed": best_cost[target][0] == 1,
            "jump_degree": best_cost[target][1],
            "missing_frontier": sorted(best_missing[target]),
            "residual_dim": best_cost[target][3],
            "derivation_steps": [
                {
                    "edge_id": s.edge_id,
                    "picture": s.picture,
                    "premises": list(s.premises),
                    "conclusion": s.conclusion,
                    "mechanism": s.mechanism,
                    "jump_cost": s.jump_cost,
                    "obstructed": s.obstructed,
                    "obstruction_reason": s.obstruction_reason,
                }
                for s in steps
            ],
        }

    def pivot_across_pictures(
        self, target: str, pictures: List[str], max_jump: int = 0, assumed_oracles: Optional[Set[str]] = None
    ) -> List[Dict]:
        ranked = []
        for pic in pictures:
            res = self.dijkstra_hypergraph(
                target, allowed_pictures={pic, "Core"}, assumed_oracles=assumed_oracles, max_jump=max_jump
            )
            res["picture"] = pic
            ranked.append(res)
        ranked.sort(key=lambda r: r.get("cost", (1, 99, 99, 9999, 1e9)))
        return ranked


# ==============================================================================
# 3. FULL hodge2..hodge65 HYPERGRAPH BUILDER
# ==============================================================================

def build_hodge_hypergraph() -> CertificateGraphEngine:
    eng = CertificateGraphEngine()
    eng.load_from_ledger_or_csv("certificates.csv", "transversals.csv")

    verified_nodes = [
        CertNode("C_H14_WEIL", "Wall3_HC", "verified", "hodge14.lean",
                 "Weil fourfold Hodge-Riemann Gram matrix + split/non-split norm obstruction"),
        CertNode("C_H16_WANNERER", "Wannerer", "verified", "hodge16.lean",
                 "All-m U_{2,m}+B2 Sturm-Liouville T*S=I + Lorentzian Doob HR theorem"),
        CertNode("C_H19_RAT_W4", "Wall3_HC", "verified", "hodge19.lean",
                 "Q(sqrt(-3)) det=8 rational quotient fourfold + positive Abel-Prym pairing"),
        CertNode("C_H21_REDCORE_PF", "Wall1_GHC", "verified", "hodge21.lean",
                 "5D red-core motive (1,1,3,3,3): exact L_X/L_Y PF, conifold pullback, 2F1/5F4, (Z/5Z)^5 80-char decomp"),
        CertNode("C_H22_DARBOUX", "Conformal_Sigmoid", "verified", "hodge22.lean",
                 "Logistic sigmoid Darboux transversality bridge g'=(1+w)(dP-f')"),
        CertNode("C_H24_K3_RED", "Wall1_GHC", "verified", "hodge24.lean",
                 "Elliptic K3 fibration + I_8 infinity fiber + Nagell-Lutz infinite order"),
        CertNode("C_H25_P4_DBL", "Wall1_GHC", "verified", "hodge25.lean",
                 "Double cover of P^4 reduction of Y_{G_red}"),
        CertNode("C_H26_QI_PRYM", "Wall3_HC", "verified", "hodge26.lean",
                 "Q(i) det=3 Prym rationality (order-5184 quotient birational to P^4) + B_{3,inf}"),
        CertNode("C_H27_BRIDGES", "Bridges", "verified", "hodge27.lean",
                 "Abstract WeilPrymCohomologyBridge & Wall-1 GHC reduction bridge"),
        CertNode("C_H28_WANNERER3D", "Wannerer", "verified", "hodge28.lean",
                 "All-m zonotope-Hessian sine cancellation + U_{3,4}+B1 HR theorem"),
        CertNode("C_H29_WANNERER3D_U35", "Wannerer", "verified", "hodge29.lean",
                 "All Euclidean U_{3,5}+B1 via 5x5 Lorentzian (1,4) + Poly8 kernel (91+310 terms)"),
        CertNode("C_H30_WANNERER_IRRED", "Wannerer", "verified", "hodge30.lean",
                 "First infinite irreducible family M(k;2,2) for all k>=2"),
        CertNode("C_H32_TFP_INTERVAL", "Conformal_Sigmoid", "verified", "hodge32.lean",
                 "T_FP_REAL interval_verified in (79/16, 5) with Darboux gap > 97/100"),
        CertNode("C_H34_COXETER_CONE", "Wannerer", "verified", "hodge34.lean",
                 "2-param S2xS3 weight cone (a,b) in (0,inf)^2 on Coxeter A4=M(K5)"),
        CertNode("C_H35_ZRED_SELFDUAL_K3", "Wall1_GHC", "verified", "hodge35.lean",
                 "Z/2xZ/2 self-dual double elliptic K3 fourfold Z_red (I_2* + 2I_0* + 2I_2)"),
        CertNode("C_H38_COXETER_D4", "Wannerer", "verified", "hodge38.lean",
                 "Triality weight ray t>0 on non-graphic Coxeter D4 (10-square diagonal SOS)"),
        CertNode("C_H40_ALLRANK_SPINE", "Wannerer", "verified", "hodge40.lean",
                 "All-rank irreducible Spine_{m+2}(k;2,...,2) HR positivity for all r>=4, k>=2"),
        CertNode("C_H42_SHIODA_INOSE", "Wall1_GHC", "verified", "hodge42.lean",
                 "Shioda-Inose Velu 2-isogenies + rank-19/rank-20 CM singular K3 loci"),
        CertNode("C_H43_F52_INTERVAL", "Conformal_Sigmoid", "verified", "hodge43.lean",
                 "T_F52_R1, R2, C1, C2 interval_verified (transversality gaps > 15..46)"),
        CertNode("C_H44_VORT_PI6_INTERVAL", "Conformal_Sigmoid", "verified", "hodge44.lean",
                 "T_VORT_PI6 near-pole complex Banach contraction cert (gap > 196)"),
        CertNode("C_H50_H53_FERMAT_HC4", "Fermat_HC", "verified", "hodge50-53.lean",
                 "Fermat 4-fold Tier-5/7/8 (X_54^4 3-step closes 77/78 in [3,80], 26683/26684) + X_70^4/X_56^6/X_72^6 2-torsion certs"),
        CertNode("C_H54_SIG_QUARTER", "Conformal_Sigmoid", "verified", "hodge54.lean",
                 "Generalized asymmetric sigmoid double-pole gamma_c=1/4 global uniqueness in (159/32, 5)"),
        CertNode("C_H55_SIG_HALF", "Conformal_Sigmoid", "verified", "hodge55.lean",
                 "Split-vortex complex Banach cert at gamma=1/2 (gap > 680)"),
        CertNode("C_H56_POHLMANN_PP", "Exotic_PP", "verified", "hodge56.lean",
                 "Simple CM 6-fold & 8-fold exotic Pohlmann (3,3) & (4,4) Hodge classes"),
        CertNode("C_H57_H59_WEIL_CM", "Exotic_PP", "verified", "hodge57,59.lean",
                 "Non-abelian simple Weil CM exotic (p,p) planes in real dim 8, 12, 16, 20, 24"),
        CertNode("C_H58_WALL3_QSQRT2_7", "Wall3_HC", "verified", "hodge58.lean",
                 "Open non-split fields Q(sqrt(-2)) det=5 & Q(sqrt(-7)) det=3 norm obstructions + primitivity"),
        CertNode("C_H60_H64_FERMAT_GHC3", "Fermat_GHC3", "verified", "hodge60-64.lean",
                 "6-Tier Fermat 3-fold GHC closure: all-odd-m family + m in [3,22] (DP2 osculating parabola closes X_19^3)"),
        CertNode("C_H65_SIG_HYST_SNAP", "Conformal_Sigmoid", "verified", "hodge65.lean",
                 "2-param z<->w continuation + 3-root bistable hysteresis (gamma=350) + topological twig-snap (-1, 1/5)"),
    ]
    for n in verified_nodes:
        eng.add_node(n, overwrite=False)

    obstructions = [
        CertNode("OBS_H14_NORM", "Wall3_HC", "obstructed", "hodge14.lean",
                 "Norm obstruction det(H) not in N(K^x): split CM direct sum impossible"),
        CertNode("OBS_H28_NONEUCLID", "Wannerer", "obstructed", "hodge28.lean",
                 "Non-Euclidean U_{3,5}+B1 counterexample Q = -8 < 0"),
        CertNode("OBS_H53_2TORSION_ZZ", "Integral_ZZ", "obstructed", "hodge53.lean / Atiyah-Hirzebruch",
                 "2-torsion denominator in Fermat distribution lattice (2*[1,20,24,42,61,62] on X_70^4); integral HC fails in general"),
        CertNode("OBS_H60_Z8_SPLIT", "Wall3_HC", "obstructed", "hodge60.lean",
                 "Z/8Z superelliptic Q(sqrt(-2)) Jacobian has det_K(H)=4=2^2 in N(K^x) (SPLIT, cannot hit det H=5)"),
        CertNode("OBS_SIG_TO_HODGE_CYCLE", "Cross_Bridge", "obstructed", "Structural_Obstruction",
                 "1D meromorphic sigmoid f_{beta,gamma}(z) carries no cycle-class map to H^{2p}(X,Q) or H^{2p}(X,Z)"),
    ]
    for n in obstructions:
        eng.add_node(n)

    missing_bridges = [
        CertNode("F1_COHOM_INST_PRYM", "Unified_Bridge", "missing_bridge", "OPEN",
                 "Concrete Hodge cohomology stack instantiation of WeilPrymCohomologyBridge (hodge27)"),
        CertNode("F2_ZRED_TATE_CYCLE", "Wall1_GHC", "missing_bridge", "OPEN",
                 "Algebraic 2-cycle on self-dual double elliptic K3 fourfold Z_red (transcendental<=4, hodge35/42)"),
        CertNode("F3_WANNERER_TO_KAHLER", "Cross_Bridge", "missing_bridge", "OPEN",
                 "Combinatorial Bergman-fan HR -> smooth projective Kahler cycle-class correspondence"),
        CertNode("F4_RAZOR_ORACLE_0PRIME", "Oracle_Limit", "missing_bridge", "OracleDetectorTheorems.lean",
                 "Zero-fuzz (w=0) razor-sharp anchor checkmate oracle (Turing degree 0')", jump_degree=1),
        CertNode("F6_PERIOD_SIGMOID_BRIDGE", "Cross_Bridge", "missing_bridge", "OPEN",
                 "Explicit morphism mapping Picard-Fuchs period ratios / normal functions (hodge21) onto f_{beta,gamma}(z)"),
        CertNode("F7_NONSPLIT_PRYM_QSQRT2", "Wall3_HC", "missing_bridge", "OPEN",
                 "Explicit curve/Prym realization of non-split Q(sqrt(-2)) Weil 4-fold (det H=5, positive Abel-Prym)"),
        CertNode("F8_INTEGRAL_TORSION_LIFT", "Integral_ZZ", "missing_bridge", "OPEN",
                 "Integral Z-cycle lift resolving 2-torsion Shioda-Aoki walls (X_70^4, X_56^6, X_72^6) / Voisin-Brauer test"),
        CertNode("F9_FERMAT3_DOMINANCE_COHOM", "Fermat_GHC3", "missing_bridge", "OPEN",
                 "Lean Jacobian-rank-3 dominance + Mathlib singular cohomology/Hironaka instantiation of Fermat3FoldUnirationalGHCBridge"),
        CertNode("F10_NON_UNIRULED_GHC", "General_GHC", "missing_bridge", "OPEN",
                 "Non-birational cycle constructor for non-uniruled varieties (kappa >= 0, e.g. X_25^3 K3 wall / general X)"),
    ]
    for n in missing_bridges:
        eng.add_node(n)

    targets = [
        CertNode("G_W3_CARRIER", "Wall3_HC", "open_target", "Target",
                 "Wall-3 non-split Weil fourfold algebraic cycle carrier"),
        CertNode("G_W1_CARRIER", "Wall1_GHC", "open_target", "Target",
                 "Wall-1 CY4 red-core GHC algebraic cycle carrier"),
        CertNode("T_WANNERER_ALLRANK", "Wannerer", "open_target", "Target",
                 "Unified all-rank Wannerer HR positivity (planar, 3D, Coxeter, irreducible Spine)"),
        CertNode("T_BRIDGE_WANNERER_HC", "Cross_Bridge", "open_target", "Target",
                 "Bridge connecting Riemannian/Wannerer Hodge-Riemann positivity and algebraic Hodge cycles"),
        CertNode("T_SIGMOID_ASYM_COMPLETE", "Conformal_Sigmoid", "open_target", "Target",
                 "Complete certified z<->w sigmoid phase diagram (symmetric -> double pole -> split vortex -> 3-root hysteresis -> twig-snap)"),
        CertNode("T_HODGE_PP_EXOTIC", "Exotic_PP", "open_target", "Target",
                 "Algebraicity of genuinely open exotic Hodge (p,p) classes (e.g. Q(sqrt(-2)) det=5 Weil fourfold)"),
        CertNode("T_HODGE_ZZ_INTEGRAL", "Integral_ZZ", "open_target", "Target",
                 "Integral (Z,Z) Hodge cycle resolution & 2-torsion obstruction classification"),
        CertNode("T_FERMAT_GHC3_UNCOND", "Fermat_GHC3", "open_target", "Target",
                 "Unconditional Lean proof of GHC on Fermat threefolds X_m^3 (m in [3, 22])"),
    ]
    for n in targets:
        eng.add_node(n, overwrite=False)

    edges = [
        HyperEdge(
            "E_SIG_FULL_PHASE",
            ("C_H22_DARBOUX", "C_H32_TFP_INTERVAL", "C_H43_F52_INTERVAL", "C_H44_VORT_PI6_INTERVAL",
             "C_H54_SIG_QUARTER", "C_H55_SIG_HALF", "C_H65_SIG_HYST_SNAP"),
            "T_SIGMOID_ASYM_COMPLETE", "Core",
            "Complete Lean-certified z<->w continuation: symmetric -> double pole -> split vortex -> 3-root hysteresis -> twig-snap",
            jump_cost=0, effort_cost=1.0,
        ),
        HyperEdge(
            "E_W_SPINE", ("C_H16_WANNERER", "C_H30_WANNERER_IRRED", "C_H40_ALLRANK_SPINE"),
            "T_WANNERER_ALLRANK", "Wannerer_Planar_Spine",
            "Sturm-Liouville T*S=I -> M(k;2,2) -> All-Rank Spine_{m+2}(k;2,...,2) Master Identity",
            jump_cost=0, effort_cost=1.0,
        ),
        HyperEdge(
            "E_W_3D_EUCLID", ("C_H28_WANNERER3D", "C_H29_WANNERER3D_U35", "C_H34_COXETER_CONE", "C_H38_COXETER_D4"),
            "T_WANNERER_ALLRANK", "Wannerer_3D_Coxeter",
            "Zonotope Hessian + Poly8 kernel + S2xS3 cone + Coxeter D4 triality ray",
            jump_cost=0, effort_cost=2.0,
        ),
        HyperEdge(
            "E_W_3D_NONEUCLID", ("C_H28_WANNERER3D", "OBS_H28_NONEUCLID"),
            "T_WANNERER_ALLRANK", "Wannerer_NonEuclidean_3D",
            "Dropping Euclidean Plucker realizability fails at U_{3,5}+B1 (Q = -8 < 0)",
            obstructed=True, obstruction_reason="Non-Euclidean counterexample Q=-8 in hodge28.lean",
        ),
        HyperEdge(
            "E_W3_SPLIT_CM", ("C_H14_WEIL", "OBS_H14_NORM"),
            "G_W3_CARRIER", "Wall3_SplitCM_Picture",
            "Direct-sum Lefschetz decomposition of Weil fourfold",
            obstructed=True, obstruction_reason="Norm obstruction det(H) not in N(K^x) in hodge14.lean",
        ),
        HyperEdge(
            "E_W3_PRYM_BRIDGE", ("C_H19_RAT_W4", "C_H26_QI_PRYM", "C_H27_BRIDGES", "F1_COHOM_INST_PRYM"),
            "G_W3_CARRIER", "Wall3_Prym_Bridge_Picture",
            "Positive Abel-Prym pairing (hodge19/26) + WeilPrymCohomologyBridge (hodge27) + Cohomology stack F1",
            jump_cost=0, effort_cost=1.5,
        ),
        HyperEdge(
            "E_W1_ZRED_K3",
            ("C_H21_REDCORE_PF", "C_H24_K3_RED", "C_H25_P4_DBL", "C_H35_ZRED_SELFDUAL_K3",
             "C_H42_SHIODA_INOSE", "F2_ZRED_TATE_CYCLE"),
            "G_W1_CARRIER", "Wall1_SelfDualK3_Picture",
            "5D red-core PF (hodge21) + Z/2xZ/2 self-dual K3 Z_red (hodge35) + Shioda-Inose (hodge42) + 2-cycle F2",
            jump_cost=0, effort_cost=2.0,
        ),
        HyperEdge(
            "E_W1_RAZOR_ORACLE", ("C_H32_TFP_INTERVAL", "F4_RAZOR_ORACLE_0PRIME"),
            "G_W1_CARRIER", "Wall1_RazorOracle_Picture",
            "Zero-fuzz (w=0) checkmate oracle readout on period integrals (exact 0' jump, blocked at max_jump=0)",
            jump_cost=0, effort_cost=0.5,
        ),
        HyperEdge(
            "E_PP_DIRECT_SIGMOID",
            ("T_SIGMOID_ASYM_COMPLETE", "OBS_SIG_TO_HODGE_CYCLE"),
            "T_HODGE_PP_EXOTIC", "PP_Direct_Sigmoid_Picture",
            "Attempt to deduce (p,p) algebraicity purely from 1D asymmetric sigmoid hysteresis/snap",
            obstructed=True, obstruction_reason="No cycle-class map from 1D f_{beta,gamma}(z) to H^{2p}(X,Q)",
        ),
        HyperEdge(
            "E_PP_Z8_SUPERELLIPTIC",
            ("C_H58_WALL3_QSQRT2_7", "OBS_H60_Z8_SPLIT"),
            "T_HODGE_PP_EXOTIC", "PP_Z8_Superelliptic_Picture",
            "Z/8Z curve family y^8=(x-t1)(x-t2)^4(x-t3)^4(x-t4)^7 for Q(sqrt(-2))",
            obstructed=True, obstruction_reason="hodge60 proved det_K(H)=4=2^2 in N(K^x) (SPLIT)",
        ),
        HyperEdge(
            "E_PP_SIGMOID_VIA_PF",
            ("T_SIGMOID_ASYM_COMPLETE", "C_H21_REDCORE_PF", "F6_PERIOD_SIGMOID_BRIDGE", "F1_COHOM_INST_PRYM"),
            "T_HODGE_PP_EXOTIC", "PP_Sigmoid_PeriodBridge_Picture",
            "Map Picard-Fuchs normal functions (hodge21) onto f_{beta,gamma}(z) via F6 + cohomology stack F1",
            jump_cost=0, effort_cost=4.0,
        ),
        HyperEdge(
            "E_PP_NONSPLIT_PRYM",
            ("C_H56_POHLMANN_PP", "C_H57_H59_WEIL_CM", "C_H58_WALL3_QSQRT2_7", "C_H27_BRIDGES",
             "F7_NONSPLIT_PRYM_QSQRT2", "F1_COHOM_INST_PRYM"),
            "T_HODGE_PP_EXOTIC", "PP_NonSplit_Prym_Picture",
            "Pohlmann/Weil CM atlas (hodge56-59) + non-split Q(sqrt(-2)) det=5 Prym F7 + cohomology stack F1",
            jump_cost=0, effort_cost=2.0,
        ),
        HyperEdge(
            "E_ZZ_PURE_COMBINATORIAL",
            ("C_H50_H53_FERMAT_HC4", "OBS_H53_2TORSION_ZZ"),
            "T_HODGE_ZZ_INTEGRAL", "ZZ_Pure_Rational_Shioda_Picture",
            "Pure Q-linear Shioda-Aoki transfers fail integrality at 2-torsion denominator (hodge53)",
            obstructed=True, obstruction_reason="2*[1,20,24,42,61,62] on X_70^4 & X_56^6/X_72^6 2-torsion walls (hodge53)",
        ),
        HyperEdge(
            "E_ZZ_DIRECT_SIGMOID",
            ("T_SIGMOID_ASYM_COMPLETE", "OBS_SIG_TO_HODGE_CYCLE"),
            "T_HODGE_ZZ_INTEGRAL", "ZZ_Direct_Sigmoid_Picture",
            "Attempt to read off Z-integrality / torsion purely from 1D sigmoid pole snap",
            obstructed=True, obstruction_reason="1D sigmoid poles have no integral cohomology lattice H^{2p}(X,Z)",
        ),
        HyperEdge(
            "E_ZZ_INTEGRAL_TORSION_LIFT",
            ("C_H50_H53_FERMAT_HC4", "C_H60_H64_FERMAT_GHC3", "F8_INTEGRAL_TORSION_LIFT"),
            "T_HODGE_ZZ_INTEGRAL", "ZZ_Integral_Torsion_Lift_Picture",
            "Resolve 2-torsion Fermat walls (X_70^4, X_56^6, X_72^6 in hodge53) via explicit integral cycle / Brauer-Voisin test F8",
            jump_cost=0, effort_cost=2.5,
        ),
        HyperEdge(
            "E_FERMAT3_UNCOND",
            ("C_H60_H64_FERMAT_GHC3", "F9_FERMAT3_DOMINANCE_COHOM"),
            "T_FERMAT_GHC3_UNCOND", "Fermat3_6Tier_Picture",
            "6-tier unirational/uniruled models (hodge60-64, m in [3,22]) + Lean dominance & Mathlib cohomology stack F9",
            jump_cost=0, effort_cost=1.5,
        ),
        HyperEdge(
            "E_CROSS_WANNERER_HC", ("T_WANNERER_ALLRANK", "G_W3_CARRIER", "F3_WANNERER_TO_KAHLER"),
            "T_BRIDGE_WANNERER_HC", "Cross_Wannerer_HC_Picture",
            "All-rank Wannerer HR positivity + Wall 3 Prym HC + Bergman-to-Kahler correspondence F3",
            jump_cost=0, effort_cost=2.5,
        ),
    ]
    for e in edges:
        eng.add_edge(e)

    return eng


def main():
    parser = argparse.ArgumentParser(
        description="Standalone hodge2..hodge65 Certificate Hypergraph Pathfinder & Picture Pivoter"
    )
    parser.add_argument("--target", default="T_HODGE_PP_EXOTIC", help="Target node to reconstruct")
    parser.add_argument("--assume", nargs="*", default=[], help="Hypothetical missing certificates to assume available")
    parser.add_argument("--max-jump", type=int, default=0, help="Maximum allowed Turing jump degree (0 = Baire 0 / computable)")
    parser.add_argument("--export-json", default="cert_hypergraph_v3_report.json", help="Export full analysis JSON")
    args = parser.parse_args()

    eng = build_hodge_hypergraph()
    scanned = eng.scan_lean_files()
    print(f"[cert_graph_engine3] Loaded {len(eng.nodes)} nodes, {len(eng.edges)} hyperedges, "
          f"{len(eng.boxes)} dyadic Q-boxes, {len(scanned)} local hodge*.lean files.")

    print("\n=== 1. DYADIC Q-BOX CONJUNCTIVE (SIZE + SHADE) MATRIX (hodge32/54/55/65) ===")
    by_name = {b.name: b for b in eng.boxes}
    box_pairs = []
    key_pairs = [
        ("T_HYST_R1", "T_HYST_R2"),
        ("T_HYST_R1", "T_HYST_R3"),
        ("T_HYST_R2", "T_HYST_R3"),
        ("T_FP_REAL", "T_HYST_R3"),
        ("T_FP_REAL", "T_HYST_R3_REF"),
        ("T_FP_G_QUART", "T_HYST_R3_REF"),
    ]
    for n1, n2 in key_pairs:
        if n1 in by_name and n2 in by_name:
            cmp = conjunctive_compare(by_name[n1], by_name[n2], beta_lo=0.01, beta_hi=0.05, size_thresh=Fraction(1, 8))
            box_pairs.append(cmp)
            print(f"  {n1:13s} vs {n2:13s} | {cmp['verdict']:26s} | "
                  f"d_P>={cmp['d_poincare_min']:<7.4f} | nat={cmp['nat_widths']} | bisects={cmp['bisect_steps']}")

    print(f"\n=== 2. AUTOMATIC PICTURE PIVOTING (max_jump={args.max_jump}) ===")
    pivots = {
        "T_SIGMOID_ASYM_COMPLETE": ["Core"],
        "T_WANNERER_ALLRANK": ["Wannerer_NonEuclidean_3D", "Wannerer_Planar_Spine", "Wannerer_3D_Coxeter"],
        "G_W3_CARRIER": ["Wall3_SplitCM_Picture", "Wall3_Prym_Bridge_Picture"],
        "G_W1_CARRIER": ["Wall1_RazorOracle_Picture", "Wall1_SelfDualK3_Picture"],
        "T_HODGE_PP_EXOTIC": [
            "PP_Direct_Sigmoid_Picture",
            "PP_Z8_Superelliptic_Picture",
            "PP_Sigmoid_PeriodBridge_Picture",
            "PP_NonSplit_Prym_Picture",
        ],
        "T_HODGE_ZZ_INTEGRAL": [
            "ZZ_Pure_Rational_Shioda_Picture",
            "ZZ_Direct_Sigmoid_Picture",
            "ZZ_Integral_Torsion_Lift_Picture",
        ],
        "T_FERMAT_GHC3_UNCOND": ["Fermat3_6Tier_Picture"],
    }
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
            print(f"    [{tag:6s}] {r['picture']:32s} | jump={r.get('jump_degree', 99):2d} | "
                  f"missing={r.get('missing_frontier', [])}{reason}")

    print(f"\n=== 3. HYPERGRAPH RECONSTRUCTOR FOR `{args.target}` ===")
    base_res = eng.dijkstra_hypergraph(args.target, max_jump=args.max_jump)
    print(f"  Obstructed: {base_res['obstructed']} | Jump: {base_res.get('jump_degree')} | Cost: {base_res['cost']}")
    print(f"  Minimal Missing Frontier: {base_res.get('missing_frontier', [])}")
    for st in base_res.get("derivation_steps", []):
        print(f"    [{st['picture']}] {st['premises']} ==> {st['conclusion']}")
        print(f"        via: {st['mechanism']}")

    assumed_set = set(args.assume) if args.assume else set(base_res.get("missing_frontier", []))
    hyp_res = eng.dijkstra_hypergraph(args.target, assumed_oracles=assumed_set, max_jump=args.max_jump)
    print(f"\n=== 4. WHAT-IF RECONSTRUCTION (Assuming {sorted(assumed_set)}) ===")
    print(f"  Obstructed: {hyp_res['obstructed']} | Remaining Missing: {hyp_res.get('missing_frontier', [])} | Cost: {hyp_res['cost']}")

    if args.export_json:
        with open(args.export_json, "w", encoding="utf-8") as f:
            json.dump({
                "dyadic_comparisons": box_pairs,
                "picture_pivots": pivot_report,
                "target_reconstruction": base_res,
                "what_if_reconstruction": hyp_res,
            }, f, indent=2)
        print(f"\n[OK] Exported {args.export_json}")


if __name__ == "__main__":
    main()
