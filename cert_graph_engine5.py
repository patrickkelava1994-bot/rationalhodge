#!/usr/bin/env python3
"""
cert_graph_engine5.py
=====================
Upgraded Certificate Hypergraph Pathfinder & Automatic Picture Pivoter covering
the complete `hodge2`..`hodge72` Lean 4 + Mathlib4 archive.

Usage:
  python3 cert_graph_engine5.py
  python3 cert_graph_engine5.py --target T_HODGE_PP_EXOTIC
  python3 cert_graph_engine5.py --target T_FERMAT_GHC3_UNCOND
"""
import argparse
import glob
import heapq
import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple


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
        CertNode("C_H16_H40_WANNERER", "Wannerer", "verified", "hodge16,28-40.lean", "All-rank Wannerer HR positivity (planar, 3D, Coxeter A4/D4, Spine)"),
        CertNode("C_H19_H26_PRYM", "Wall3_HC", "verified", "hodge19,26.lean", "Q(sqrt(-3)) det=8 & Q(i) det=3 Prym rationality"),
        CertNode("C_H21_H42_WALL1", "Wall1_GHC", "verified", "hodge21,24,25,35,42.lean", "Red-core PF + elliptic K3 + self-dual Z_red + Shioda-Inose tower"),
        CertNode("C_H22_H65_SIGMOID", "Conformal_Sigmoid", "verified", "hodge22,32,43,44,54,55,65.lean", "Complete z<->w sigmoid phase diagram + hysteresis + twig-snap"),
        CertNode("C_H27_BRIDGES", "Bridges", "verified", "hodge27.lean", "Abstract WeilPrymCohomologyBridge & Wall-1 GHC bridge"),
        CertNode("C_H50_H53_FERMAT_HC4", "Fermat_HC", "verified", "hodge50-53.lean", "Fermat 4-fold 77/78 in [3,80] + X_70^4/X_56^6/X_72^6 2-torsion"),
        CertNode("C_H56_H59_EXOTIC_PP", "Exotic_PP", "verified", "hodge56-59.lean", "Pohlmann/Weil CM exotic (p,p) + Q(sqrt(-2)) det=5 & Q(sqrt(-7)) det=3"),
        CertNode("C_H60_H69_FERMAT_GHC3_24", "Fermat_GHC3", "verified", "hodge60-64,66,68,69.lean", "22/22 consecutive Fermat threefolds m in [3,24] closed (7 Tiers incl. DP1 O(1)) + all-k 4F3 K3"),
        CertNode("C_H67_H71_TRACKA_PPAV", "Wall3_HC", "verified", "hodge67,68,70,71.lean", "Z[5*sqrt(-2)] PPAV det_K=1/5 in A_4 + smooth J(D) on J_4=0 + 2D L=Q(sqrt(-2),sqrt(5)) + E0 j=8000"),
        CertNode("C_H70_H72_X25_ORDER8_AND_94OF95", "Fermat_GHC3", "verified", "hodge68,70,72.lean", "X_25^3 94/95 orbits closed (Tier 7 O(1)) + sole K3 wall E_25(mu) two-term collapse + Order-8 PF"),
        CertNode("C_H72_TWISTED_B25_SPIN6", "Wall3_HC", "verified", "hodge72.lean", "Universal untwisted KS forced-split + exact 12x12 B_{2,5} Hodge-star on Lambda^2_K(K^4) & Q(sqrt(5)) untwisting"),
    ]
    for n in verified: eng.add_node(n)

    obstructions = [
        CertNode("OBS_SIG_TO_HODGE_CYCLE", "Cross_Bridge", "obstructed", "Structural", "1D sigmoid carries no cycle-class map to H^{2p}(X,Q)"),
        CertNode("OBS_H53_2TORSION_ZZ", "Integral_ZZ", "obstructed", "hodge53.lean", "2-torsion walls on X_70^4, X_56^6, X_72^6"),
        CertNode("OBS_H60_Z8_SPLIT", "Wall3_HC", "obstructed", "hodge60.lean", "Genus-4 Z/8Z superelliptic Jacobian has det_K = 4 (SPLIT)"),
        CertNode("OBS_H67_CYCLOTOMIC_ETALE", "Wall3_HC", "obstructed", "hodge67.lean", "T^4+1 & T^2+2 have zero roots mod p==5,7 (mod 8)"),
        CertNode("OBS_H68_H71_CURVE_W2_ZERO", "Wall3_HC", "obstructed", "hodge68,71.lean", "Generic Weil 4-fold (rank NS=1) forces <W_2(D), Omega_+> == 0 for EVERY curve D in A_Z"),
        CertNode("OBS_H71_TYPEII_SPLIT", "Wall3_HC", "obstructed", "hodge71.lean", "Albert Type-II B_{2,5} action forces det_K(10 H_4) = (10 Q)^2 (SPLIT)"),
        CertNode("OBS_H72_UNTWISTED_KS_SPLIT", "Wall3_HC", "obstructed", "hodge72.lean", "Untwisted 6D K3 Kuga-Satake forces det_K(H_KS) = (d0^2 d1^2 d4 / 8)^2 (SPLIT)"),
    ]
    for n in obstructions: eng.add_node(n)

    missing = [
        CertNode("F1_COHOM_INST_PRYM", "Unified_Bridge", "missing_bridge", "OPEN", "Mathlib singular/Hodge cohomology stack for WeilPrymCohomologyBridge"),
        CertNode("F2_ZRED_TATE_CYCLE", "Wall1_GHC", "missing_bridge", "OPEN", "Algebraic 2-cycle on self-dual K3 fourfold Z_red"),
        CertNode("F8_INTEGRAL_TORSION_LIFT", "Integral_ZZ", "missing_bridge", "OPEN", "Integral Z-cycle / Brauer-Voisin test on X_70^4, X_56^6, X_72^6"),
        CertNode("F9_FERMAT3_DOMINANCE_COHOM", "Fermat_GHC3", "missing_bridge", "OPEN", "Lean Jacobian-rank-3 dominance + Mathlib cohomology stack"),
        CertNode("F10_X25_PG1_QUARTIC_K3_WALL", "General_GHC", "missing_bridge", "OPEN", "Sole remaining orbit (1/95) on X_25^3: p_g=1 K3 wall [1,1,11,16,21] (E_25(mu), trans rank 8)"),
        CertNode("F13_BRAUER_TWISTED_K3_KS", "Wall3_HC", "missing_bridge", "OPEN", "Brauer-twisted K3 / moduli of B_{2,5}-twisted sheaves M_v(S, alpha_B) correspondence realizing non-split det_K=5 Omega_+"),
    ]
    for n in missing: eng.add_node(n)

    targets = [
        CertNode("T_SIGMOID_ASYM_COMPLETE", "Conformal_Sigmoid", "open_target", "Target", "Complete certified z<->w sigmoid phase diagram"),
        CertNode("T_WANNERER_ALLRANK", "Wannerer", "open_target", "Target", "Unified all-rank Wannerer HR positivity"),
        CertNode("G_W1_CARRIER", "Wall1_GHC", "open_target", "Target", "Wall-1 CY4 red-core GHC algebraic cycle carrier"),
        CertNode("T_HODGE_PP_EXOTIC", "Exotic_PP", "open_target", "Target", "Algebraicity of genuinely open non-split Q(sqrt(-2)) det_K=5 Weil classes"),
        CertNode("T_HODGE_ZZ_INTEGRAL", "Integral_ZZ", "open_target", "Target", "Integral (Z,Z) Hodge cycle resolution"),
        CertNode("T_FERMAT_GHC3_UNCOND", "Fermat_GHC3", "open_target", "Target", "Unconditional GHC on Fermat threefolds X_m^3 through m = 25"),
    ]
    for n in targets: eng.add_node(n)

    edges = [
        HyperEdge("E_SIG_FULL", ("C_H22_H65_SIGMOID",), "T_SIGMOID_ASYM_COMPLETE", "Core", "Complete z<->w phase diagram (hodge22..65)"),
        HyperEdge("E_W_ALL", ("C_H16_H40_WANNERER",), "T_WANNERER_ALLRANK", "Core", "All-rank Wannerer HR positivity (hodge16..40)"),
        HyperEdge("E_W1_K3", ("C_H21_H42_WALL1", "F2_ZRED_TATE_CYCLE"), "G_W1_CARRIER", "Wall1_SelfDualK3_Picture", "Red-core PF + self-dual Z_red + Shioda-Inose + F2", effort_cost=2.0),
        HyperEdge("E_PP_SIGMOID", ("T_SIGMOID_ASYM_COMPLETE", "OBS_SIG_TO_HODGE_CYCLE"), "T_HODGE_PP_EXOTIC", "PP_Direct_Sigmoid_Picture", "Direct 1D sigmoid", obstructed=True, obstruction_reason="No cycle-class map from 1D sigmoid"),
        HyperEdge("E_PP_Z8_G4", ("C_H56_H59_EXOTIC_PP", "OBS_H60_Z8_SPLIT"), "T_HODGE_PP_EXOTIC", "PP_Z8_Genus4_Picture", "Genus-4 Z/8Z superelliptic Jacobian", obstructed=True, obstruction_reason="hodge60: det_K = 4 (SPLIT)"),
        HyperEdge("E_PP_Z8_ETALE", ("C_H67_H71_TRACKA_PPAV", "OBS_H67_CYCLOTOMIC_ETALE"), "T_HODGE_PP_EXOTIC", "PP_Z8_CyclicEtale_Picture", "Cyclic deg-5/7 etale Z/8Z cover", obstructed=True, obstruction_reason="hodge67: T^4+1 & T^2+2 rootless mod p==5,7 mod 8"),
        HyperEdge("E_PP_CURVE_W2", ("C_H67_H71_TRACKA_PPAV", "OBS_H68_H71_CURVE_W2_ZERO"), "T_HODGE_PP_EXOTIC", "PP_AnyCurve_W2_Picture", "Any curve W_2(D) inside generic non-split A_Z (incl. S_{det=1/5} cap M_4)", obstructed=True, obstruction_reason="hodge68+71: rank NS=1 forces <W_2(D), Omega_+> == 0 for EVERY curve D"),
        HyperEdge("E_PP_TYPEII", ("C_H67_H71_TRACKA_PPAV", "OBS_H71_TYPEII_SPLIT"), "T_HODGE_PP_EXOTIC", "PP_Albert_TypeII_B25_Picture", "Albert Type-II B_{2,5} extra RM divisors", obstructed=True, obstruction_reason="hodge71: det_K(10 H_4) = (10 Q)^2 (FORCED SPLIT)"),
        HyperEdge("E_PP_UNTWISTED_KS", ("C_H72_TWISTED_B25_SPIN6", "OBS_H72_UNTWISTED_KS_SPLIT"), "T_HODGE_PP_EXOTIC", "PP_Untwisted_K3_KS_Picture", "Untwisted 6D K3 Kuga-Satake (Markman split bridge)", obstructed=True, obstruction_reason="hodge72: universal det_K(H_KS) = (d0^2 d1^2 d4 / 8)^2 (FORCED SPLIT)"),
        HyperEdge("E_PP_TWISTED_KS", ("C_H56_H59_EXOTIC_PP", "C_H67_H71_TRACKA_PPAV", "C_H72_TWISTED_B25_SPIN6", "C_H27_BRIDGES", "F13_BRAUER_TWISTED_K3_KS", "F1_COHOM_INST_PRYM"),
                  "T_HODGE_PP_EXOTIC", "PP_BrauerTwisted_K3_KS_Picture",
                  "B_{2,5}-twisted K3 / moduli of twisted sheaves M_v(S, alpha_B) realizing non-split det_K=5 Omega_+ + F1", effort_cost=1.5),
        HyperEdge("E_ZZ_PURE", ("C_H50_H53_FERMAT_HC4", "OBS_H53_2TORSION_ZZ"), "T_HODGE_ZZ_INTEGRAL", "ZZ_Pure_Rational_Picture", "Pure Q-linear Shioda transfers", obstructed=True, obstruction_reason="hodge53: 2-torsion walls on X_70^4, X_56^6, X_72^6"),
        HyperEdge("E_ZZ_LIFT", ("C_H50_H53_FERMAT_HC4", "C_H60_H69_FERMAT_GHC3_24", "F8_INTEGRAL_TORSION_LIFT"), "T_HODGE_ZZ_INTEGRAL", "ZZ_Integral_Torsion_Lift_Picture", "Explicit integral cycle / Brauer-Voisin test F8", effort_cost=2.5),
        HyperEdge("E_GHC3_M25", ("C_H60_H69_FERMAT_GHC3_24", "C_H70_H72_X25_ORDER8_AND_94OF95", "F10_X25_PG1_QUARTIC_K3_WALL", "F9_FERMAT3_DOMINANCE_COHOM"),
                  "T_FERMAT_GHC3_UNCOND", "Fermat3_M3To25_SoleK3Wall_Picture",
                  "22/22 consecutive m in [3,24] + 94/95 on X_25^3 + sole p_g=1 K3 wall F10 (trans rank 8) + cohom stack F9", effort_cost=2.0),
    ]
    for e in edges: eng.add_edge(e)
    return eng


def main():
    parser = argparse.ArgumentParser(description="Standalone hodge2..hodge72 Certificate Hypergraph Pathfinder")
    parser.add_argument("--target", default="T_HODGE_PP_EXOTIC")
    parser.add_argument("--max-jump", type=int, default=0)
    parser.add_argument("--export-json", default="cert_hypergraph_v5_report.json")
    args = parser.parse_args()

    eng = build_hodge_hypergraph()
    scanned = eng.scan_lean_files()
    print(f"[cert_graph_engine5] Loaded {len(eng.nodes)} nodes, {len(eng.edges)} hyperedges, {len(scanned)} local hodge*.lean files.")

    pivots = {
        "T_SIGMOID_ASYM_COMPLETE": ["Core"],
        "T_WANNERER_ALLRANK": ["Core"],
        "G_W1_CARRIER": ["Wall1_SelfDualK3_Picture"],
        "T_HODGE_PP_EXOTIC": [
            "PP_Direct_Sigmoid_Picture",
            "PP_Z8_Genus4_Picture",
            "PP_Z8_CyclicEtale_Picture",
            "PP_AnyCurve_W2_Picture",
            "PP_Albert_TypeII_B25_Picture",
            "PP_Untwisted_K3_KS_Picture",
            "PP_BrauerTwisted_K3_KS_Picture",
        ],
        "T_HODGE_ZZ_INTEGRAL": ["ZZ_Pure_Rational_Picture", "ZZ_Integral_Torsion_Lift_Picture"],
        "T_FERMAT_GHC3_UNCOND": ["Fermat3_M3To25_SoleK3Wall_Picture"],
    }
    print(f"\n=== AUTOMATIC PICTURE PIVOTING (hodge2..hodge72, max_jump={args.max_jump}) ===")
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
