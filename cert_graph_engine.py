#!/usr/bin/env python3
"""
cert_graph_engine.py
====================
Generalized Certificate Hypergraph Pathfinder, Missing-Certificate Reconstructor,
Automatic Picture Pivoter, and Dyadic Q-Box Conjunctive (Size + Shade) Engine.
Drop-in companion to `ledger2.py`.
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
# 1. DYADIC Q-BOX & SIGMOID CONJUNCTIVE (SIZE + SHADE) AMBIGUITY ENGINE
# ==============================================================================

def f1_sigmoid(x: float) -> float:
    return 1.0 + 4.0 / (1.0 + math.exp(-x))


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
        return (f1_sigmoid(float(self.x_lo)), f1_sigmoid(float(self.x_hi)))

    @property
    def size_shade_x(self) -> float:
        s0, s1 = self.shade_interval_x
        return s1 - s0

    def bisect_x(self) -> Tuple["DyadicQBox", "DyadicQBox"]:
        mid = (self.x_lo + self.x_hi) / 2
        left = DyadicQBox(f"{self.name}_L", self.equation, self.x_lo, mid, self.y_lo, self.y_hi, self.transversality_gap, self.status)
        right = DyadicQBox(f"{self.name}_R", self.equation, mid, self.x_hi, self.y_lo, self.y_hi, self.transversality_gap, self.status)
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
    """Compare two dyadic Q-boxes in BOTH natural-time shade separation
    (against fuzzy blur band [beta_lo, beta_hi]) AND box size (against tau).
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
    if not Path(csv_path).exists():
        return []
    df = pd.read_csv(csv_path)
    out = []
    for _, row in df.iterrows():
        xl, xh = parse_interval(str(row["box_x"]))
        yl, yh = parse_interval(str(row["box_y"]))
        out.append(DyadicQBox(
            name=str(row["trans_id"]).strip(),
            equation=str(row["equation"]).strip(),
            x_lo=xl, x_hi=xh, y_lo=yl, y_hi=yh,
            transversality_gap=float(row["transversality_gap"]),
            status=str(row["status"]).strip(),
        ))
    return out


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


# Lexicographic cost: (obstructed_flag, jump_deg, missing_count, residual_dim, effort_cost)
CostTuple = Tuple[int, int, int, int, float]


class CertificateGraphEngine:
    def __init__(self):
        self.nodes: Dict[str, CertNode] = {}
        self.edges: List[HyperEdge] = []
        self.boxes: List[DyadicQBox] = []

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
        """Knuth-style AND/OR hypergraph Dijkstra optimizing lexicographic cost:
           (obstructed_flag, jump_degree, missing_count, residual_dim, effort_cost).
        Deduplicates shared missing certificates across AND-branches.
        """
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
        """Evaluate every mathematical picture separately, prune obstructed ones
        (or ones violating max_jump), and rank viable pictures by lexicographic cost."""
        ranked = []
        for pic in pictures:
            res = self.dijkstra_hypergraph(
                target, allowed_pictures={pic, "Core"}, assumed_oracles=assumed_oracles, max_jump=max_jump
            )
            res["picture"] = pic
            ranked.append(res)
        ranked.sort(key=lambda r: r.get("cost", (1, 99, 99, 9999, 1e9)))
        return ranked


def build_hodge_hypergraph() -> CertificateGraphEngine:
    eng = CertificateGraphEngine()
    eng.load_from_ledger_or_csv("certificates.csv", "transversals.csv")

    extra_nodes = [
        CertNode("C_H34_COXETER_CONE", "Wannerer", "verified", "hodge34.lean",
                 "2-param S2xS3 weight cone (a,b) in (0,inf)^2 on Coxeter A4=M(K5)"),
        CertNode("C_H38_COXETER_D4", "Wannerer", "verified", "hodge38.lean",
                 "Triality weight ray t>0 on non-graphic Coxeter D4 (strict 10-square diagonal SOS)"),
        CertNode("C_H40_ALLRANK_SPINE", "Wannerer", "verified", "hodge40.lean",
                 "All-rank irreducible Spine_{m+2}(k;2,...,2) HR positivity for all r>=4, k>=2"),
        # Certified obstructions (trigger automatic picture pivoting)
        CertNode("OBS_H14_NORM", "Wall3_HC", "obstructed", "hodge14.lean",
                 "Norm obstruction det(H) not in N(K^x): split CM direct sum impossible"),
        CertNode("OBS_H28_NONEUCLID", "Wannerer", "obstructed", "hodge28.lean",
                 "Non-Euclidean U_{3,5}+B1 counterexample Q = -8 < 0"),
        # Atomic reconstructable missing bridge certificates (F1..F5)
        CertNode("F1_COHOM_INST_PRYM", "Unified_Bridge", "missing_bridge", "OPEN",
                 "Concrete Hodge cohomology stack instantiation of WeilPrymCohomologyBridge (hodge27)"),
        CertNode("F2_ZRED_TATE_CYCLE", "Wall1_GHC", "missing_bridge", "OPEN",
                 "Algebraic 2-cycle on self-dual double elliptic K3 fourfold Z_red (transcendental<=4, hodge35)"),
        CertNode("F3_WANNERER_TO_KAHLER", "Cross_Bridge", "missing_bridge", "OPEN",
                 "Combinatorial Bergman-fan HR -> smooth projective Kahler cycle-class correspondence"),
        CertNode("F4_RAZOR_ORACLE_0PRIME", "Oracle_Limit", "missing_bridge", "OracleDetectorTheorems.lean",
                 "Zero-fuzz (w=0) razor-sharp anchor checkmate oracle (Turing degree 0')", jump_degree=1),
        CertNode("F5_SHARPEN_F52_BOXES", "Conformal_Sigmoid", "missing_bridge", "transversals.csv",
                 "Interval-certified Taylor/IVT Lean upgrade for T_F52_R1..R2 & T_VORT_PI6", box_cost=2.0),
        # Composite milestone targets
        CertNode("T_WANNERER_ALLRANK", "Wannerer", "open_target", "Target",
                 "Unified all-rank Wannerer HR positivity (planar, 3D, Coxeter, irreducible Spine)"),
        CertNode("T_BRIDGE_WANNERER_HC", "Cross_Bridge", "open_target", "Target",
                 "Bridge connecting Riemannian/Wannerer Hodge-Riemann positivity and algebraic Hodge cycles"),
        CertNode("T_SIGMOID_ALL_CERTIFIED", "Conformal_Sigmoid", "open_target", "Target",
                 "All 6 transversals.csv Q-boxes upgraded to interval_verified"),
    ]
    for n in extra_nodes:
        eng.add_node(n)

    # Wannerer Pictures
    eng.add_edge(HyperEdge(
        "E_W_SPINE", ("C_H16_WANNERER", "C_H30_WANNERER_IRRED", "C_H40_ALLRANK_SPINE"),
        "T_WANNERER_ALLRANK", "Wannerer_Planar_Spine",
        "Sturm-Liouville T*S=I -> M(k;2,2) -> All-Rank Spine_{m+2}(k;2,...,2) Master Identity",
        jump_cost=0, effort_cost=1.0,
    ))
    eng.add_edge(HyperEdge(
        "E_W_3D_EUCLID", ("C_H28_WANNERER3D", "C_H29_WANNERER3D_U35", "C_H34_COXETER_CONE", "C_H38_COXETER_D4"),
        "T_WANNERER_ALLRANK", "Wannerer_3D_Coxeter",
        "Zonotope Hessian + Poly8 kernel + S2xS3 cone + Coxeter D4 triality ray",
        jump_cost=0, effort_cost=2.0,
    ))
    eng.add_edge(HyperEdge(
        "E_W_3D_NONEUCLID", ("C_H28_WANNERER3D", "OBS_H28_NONEUCLID"),
        "T_WANNERER_ALLRANK", "Wannerer_NonEuclidean_3D",
        "Dropping Euclidean Plucker realizability fails at U_{3,5}+B1 (Q = -8 < 0)",
        obstructed=True, obstruction_reason="Non-Euclidean counterexample Q=-8 in hodge28.lean",
    ))

    # Wall 3 HC Pictures
    eng.add_edge(HyperEdge(
        "E_W3_SPLIT_CM", ("C_H14_WEIL", "OBS_H14_NORM"),
        "G_W3_CARRIER", "Wall3_SplitCM_Picture",
        "Direct-sum Lefschetz decomposition of Weil fourfold",
        obstructed=True, obstruction_reason="Norm obstruction det(H) not in N(K^x) in hodge14.lean",
    ))
    eng.add_edge(HyperEdge(
        "E_W3_PRYM_BRIDGE", ("C_H19_RAT_W4", "C_H26_QI_PRYM", "C_H27_BRIDGES", "F1_COHOM_INST_PRYM"),
        "G_W3_CARRIER", "Wall3_Prym_Bridge_Picture",
        "Positive Abel-Prym pairing (hodge19/26) + WeilPrymCohomologyBridge (hodge27) + Cohomology stack F1",
        jump_cost=0, effort_cost=1.5,
    ))

    # Wall 1 GHC Pictures
    eng.add_edge(HyperEdge(
        "E_W1_ZRED_K3", ("C_H24_K3_RED", "C_H25_P4_DBL", "C_H35_ZRED_SELFDUAL_K3", "C_H42_SHIODA_INOSE", "F2_ZRED_TATE_CYCLE"),
        "G_W1_CARRIER", "Wall1_SelfDualK3_Picture",
        "Z/2xZ/2 quotient -> Z_red -> Shioda-Inose tower E'' (hodge42, trans<=3/2 on NL loci) + algebraic 2-cycle F2",
        jump_cost=0, effort_cost=2.0,
    ))
    eng.add_edge(HyperEdge(
        "E_W1_RAZOR_ORACLE", ("C_H32_TFP_INTERVAL", "F4_RAZOR_ORACLE_0PRIME"),
        "G_W1_CARRIER", "Wall1_RazorOracle_Picture",
        "Zero-fuzz (w=0) checkmate oracle readout on period integrals (exact 0' jump, blocked at max_jump=0)",
        jump_cost=0, effort_cost=0.5,
    ))

    # Cross-Domain Bridge Picture (Wannerer HR <-> Algebraic Hodge Cycles)
    eng.add_edge(HyperEdge(
        "E_CROSS_WANNERER_HC", ("T_WANNERER_ALLRANK", "G_W3_CARRIER", "F3_WANNERER_TO_KAHLER"),
        "T_BRIDGE_WANNERER_HC", "Cross_Wannerer_HC_Picture",
        "All-rank Wannerer HR positivity + Wall 3 Prym HC + Bergman-to-Kahler correspondence F3",
        jump_cost=0, effort_cost=2.5,
    ))

    # Sigmoid Transversal Upgrade Picture — CLOSED (6/6 interval_verified via hodge32 + hodge43 + hodge44)
    eng.add_edge(HyperEdge(
        "E_SIG_UPGRADE", ("C_H22_DARBOUX", "C_H32_TFP_INTERVAL", "C_H43_F52_INTERVAL", "C_H44_VORT_PI6_INTERVAL"),
        "T_SIGMOID_ALL_CERTIFIED", "Sigmoid_Interval_Picture",
        "Darboux transversality (hodge22) + T_FP_REAL (hodge32) + T_F52_R1..C2 (hodge43) + T_VORT_PI6 (hodge44)",
        jump_cost=0, effort_cost=1.0,
    ))
    return eng


def main():
    parser = argparse.ArgumentParser(description="Generalized Certificate Hypergraph Pathfinder & Picture Pivoter")
    parser.add_argument("--target", default="T_BRIDGE_WANNERER_HC", help="Target node to reconstruct")
    parser.add_argument("--assume", nargs="*", default=[], help="Hypothetical missing certificates to assume available")
    parser.add_argument("--max-jump", type=int, default=0, help="Maximum allowed Turing jump degree (0 = Baire 0 / computable)")
    parser.add_argument("--export-json", default="cert_hypergraph_report.json", help="Export full analysis JSON")
    args = parser.parse_args()

    eng = build_hodge_hypergraph()
    scanned = eng.scan_lean_files()
    print(f"Loaded {len(eng.nodes)} nodes, {len(eng.edges)} hyperedges, {len(eng.boxes)} dyadic Q-boxes, "
          f"{len(scanned)} local hodge*.lean files.")

    print("\n=== 1. DYADIC Q-BOX CONJUNCTIVE (SIZE + SHADE) MATRIX ===")
    box_pairs = []
    if len(eng.boxes) >= 2:
        fp_box = next((b for b in eng.boxes if b.name == "T_FP_REAL"), eng.boxes[0])
        for b in eng.boxes:
            if b.name != fp_box.name:
                cmp = conjunctive_compare(fp_box, b, beta_lo=0.01, beta_hi=0.05, size_thresh=Fraction(1, 8))
                box_pairs.append(cmp)
                print(f"  {cmp['pair'][0]:10s} vs {cmp['pair'][1]:11s} | {cmp['verdict']:25s} | "
                      f"d_P>={cmp['d_poincare_min']:<7.4f} | shade_ratio={cmp['shade_compression_ratio']:<6.4f} | "
                      f"bisects={cmp['bisect_steps']}")

    print(f"\n=== 2. AUTOMATIC PICTURE PIVOTING (max_jump={args.max_jump}) ===")
    pivots = {
        "T_SIGMOID_ALL_CERTIFIED": ["Sigmoid_Interval_Picture"],
        "T_WANNERER_ALLRANK": ["Wannerer_NonEuclidean_3D", "Wannerer_Planar_Spine", "Wannerer_3D_Coxeter"],
        "G_W3_CARRIER": ["Wall3_SplitCM_Picture", "Wall3_Prym_Bridge_Picture"],
        "G_W1_CARRIER": ["Wall1_RazorOracle_Picture", "Wall1_SelfDualK3_Picture"],
    }
    pivot_report = {}
    for tgt, pics in pivots.items():
        ranked = eng.pivot_across_pictures(tgt, pics, max_jump=args.max_jump)
        pivot_report[tgt] = ranked
        print(f"  Target: {tgt}")
        for r in ranked:
            tag = "PRUNED" if r["obstructed"] else "VIABLE"
            print(f"    [{tag}] {r['picture']:28s} | jump={r.get('jump_degree', 99)} | "
                  f"missing={r.get('missing_frontier', [])}")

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
