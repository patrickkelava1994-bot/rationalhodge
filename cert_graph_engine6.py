#!/usr/bin/env python3
"""
cert_graph_engine6.py
=====================
Master Certificate Hypergraph Pathfinder, Automatic Picture Pivoter, and
K3-Surface Infinity / Dynamical Traversal Classifier covering the complete
`hodge2`..`hodge80` Lean 4 + Mathlib4 archive.

Upgrades over v5 (`hodge72`):
  1. Integrates `hodge73.lean` (General A_3/D_3 descent obstruction pruning ALL single-K3
     over Q; zero-gap E_8(-1) split (D_5+A_1)^perp = <-2,-4>; explicit 4-param K3 family
     S(u0,p,r,s); X_25^3 Fibration 2 conifold (96v+49)^2).
  2. Integrates `hodge74.lean` (Q(sqrt(5)) doubling reduction on A_Z x A_Z with Rosati-sym
     S_16 splitting det_L=5 over Q(sqrt(5)) + rational descent i_1^*(Om_tr) = 2*Omega_+;
     Icosian H_4 == E_8(-1); single Q(sqrt(5))-RM K3 lattice L_12^{RM}).
  3. Integrates `hodge79.lean` (Universal ALL-(d, D) Track A infinite class + two brand-new
     all-integer-m Fermat threefold GHC classes: (1,3,4,m-2,m-6) and (2,3,4,m-1,m-8)/FamA).
  4. Integrates `hodge80.lean` (Galois intertwiner sigma(R_F(g1)) = C_I R_F(g1) C_I^{-1} &
     compact O(6) trace-sq bound 16 > 6 pruning ALL single Q(sqrt(5))-RM K3 surfaces
     `OBS_H80_SINGLE_RM_K3_COMPACT` -> isolates minimal h^{2,0}=2 degree-2-isogenous K3 pair
     `F15_DEG2_ISOGENOUS_K3_PAIR`; plus X_25^3 Fibration 2 collinear P1+P2+P3=O & height diag(3,2)).
  5. NEW MODULE: **K3 Infinity & Traversal Class Atlas** mapping every K3 / elliptic surface
     in `hodge2`..`hodge80` to its exact:
       - Infinity Arithmetic Mode (Mode I uniform / Mode II open cone / Mode III boundary v_oo),
       - Dynamical Traversal Class (Class I Finite/Halting, Class II Parabolic O(n^2) Fiber-Wrap,
         Class III Loxodromic Positive-Entropy Salem/Hyperbolic),
       - Transcendental Rank, Conifold Locus, and Dual-Fibration Entropy lower bound!

Usage:
  python3 cert_graph_engine6.py
  python3 cert_graph_engine6.py --target T_HODGE_PP_EXOTIC
  python3 cert_graph_engine6.py --target T_FERMAT_GHC3_UNCOND
"""
import argparse
import glob
import heapq
import json
import math
import re
from dataclasses import dataclass, asdict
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


@dataclass
class K3SurfaceCert:
    surface_id: str
    source: str
    kodaira_fibers: str
    picard_rank: int
    trans_rank: int
    mw_rank_lb: int
    dual_fibrations: int
    infinity_mode: str        # Mode I / Mode II / Mode III
    traversal_class: str      # Class I (Halting), Class II (Parabolic O(n^2)), Class III (Loxodromic Salem)
    growth_law: str
    entropy_lb: float
    conifold_or_jump: str


CostTuple = Tuple[int, int, int, int, float]


class CertificateGraphEngine:
    def __init__(self):
        self.nodes: Dict[str, CertNode] = {}
        self.edges: List[HyperEdge] = []
        self.k3_atlas: List[K3SurfaceCert] = []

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

    # --- K3 Surface Infinity & Dynamical Traversal Atlas ---
    eng.k3_atlas = [
        K3SurfaceCert(
            "K3_H69_X23_DP1", "hodge69.lean", "O(1) Rational Elliptic Surface (Euler 12, p_g=0)",
            picard_rank=10, trans_rank=0, mw_rank_lb=0, dual_fibrations=1,
            infinity_mode="Mode III (v_oo deg <= 12)", traversal_class="Class I (Halting / Rational)",
            growth_law="O(1) (birational to P^2)", entropy_lb=0.0, conifold_or_jump="p_g = 0 (unirational)",
        ),
        K3SurfaceCert(
            "K3_H09_DWORK_E_STAR", "hodge8,9,12.lean", "I_15 + I_3 + 6 I_1 (Tate 3-torsion)",
            picard_rank=18, trans_rank=4, mw_rank_lb=0, dual_fibrations=1,
            infinity_mode="Mode III (v_oo + Fricke 3-iso)", traversal_class="Class I/II (Torsion + Jumping CM)",
            growth_law="O(1) torsion / CM rank-20 jump", entropy_lb=0.0, conifold_or_jump="psi^6 = -16/9 (CM jump)",
        ),
        K3SurfaceCert(
            "K3_H24_WALL1_REDCORE", "hodge24.lean", "I_8 (oo) + elliptic K3 + Nagell-Lutz section",
            picard_rank=18, trans_rank=4, mw_rank_lb=1, dual_fibrations=1,
            infinity_mode="Mode III (O(2) v_oo = (0,0,8))", traversal_class="Class II (Parabolic Fiber-Wrap)",
            growth_law="O(n^2) quadratic (Shioda height)", entropy_lb=0.0, conifold_or_jump="Nagell-Lutz infinite order",
        ),
        K3SurfaceCert(
            "K3_H35_H42_ZRED_SELFDUAL", "hodge35,42.lean", "I_2* + 2 I_0* + 2 I_2 (Dual Velu-2 Self-Dual)",
            picard_rank=18, trans_rank=4, mw_rank_lb=1, dual_fibrations=2,
            infinity_mode="Mode III (v_oo = (2,3,6),(2,3,8))", traversal_class="Class III (Loxodromic Dual-Fib)",
            growth_law="O(lambda^n) (dual fibration)", entropy_lb=0.9624, conifold_or_jump="Rank-19 collision & Rank-20 CM",
        ),
        K3SurfaceCert(
            "K3_H66_ALLK_6K1_UNIV", "hodge66.lean", "Dual: (I_10+III*+5I_1) <-> (I_15+I_3+6I_1) (4F3)",
            picard_rank=18, trans_rank=4, mw_rank_lb=0, dual_fibrations=2,
            infinity_mode="Mode I (ALL k>=1) + Mode III (v_oo)", traversal_class="Class II/III (Velu-2/3 Dual Tower)",
            growth_law="O(n^2) / cyclic pullback tau=t^-m", entropy_lb=0.0, conifold_or_jump="tau = mu = 1728/3125 (rank 19)",
        ),
        K3SurfaceCert(
            "K3_H73_4PARAM_HILBERT_CORE", "hodge73.lean", "II* (E_8) + I_1* (D_5) + I_2 (A_1) + 5 I_1",
            picard_rank=16, trans_rank=6, mw_rank_lb=0, dual_fibrations=1,
            infinity_mode="Mode II (4-param open moduli) + Mode III", traversal_class="Class I/II (T(S)=U+U+<-2,-4>)",
            growth_law="4D moduli; C_I similitude deg 2", entropy_lb=0.9624, conifold_or_jump="T(S) x sqrt(5) -> Q_6^F (hodge72)",
        ),
        K3SurfaceCert(
            "K3_H74_ICOSIAN_RM_L12", "hodge74,80.lean", "Single Q(sqrt(5))-RM K3: T(S) = G_4 (+) E_8(-1)",
            picard_rank=10, trans_rank=12, mw_rank_lb=0, dual_fibrations=1,
            infinity_mode="Mode III (SO(2,4) x compact SO(0,6))", traversal_class="OBSTRUCTED (Compact O(6): 16 > 6)",
            growth_law="Cannot carry hyperbolic g1 (Tr^2=16)", entropy_lb=0.0, conifold_or_jump="PRUNED by hodge80",
        ),
        K3SurfaceCert(
            "K3_H68_H80_X25_SOLE_WALL", "hodge68,70,73,80.lean", "Triad: (IV+IV+I_8) <-> (I_0*+I_1*+11I_1) (F_i.F_j=2)",
            picard_rank=14, trans_rank=8, mw_rank_lb=2, dual_fibrations=3,
            infinity_mode="Mode III (Order-8 PF + v_oo)", traversal_class="Class III (Deg-4 Salem Triad, h_top>=2.12)",
            growth_law="Salem lam^4-8lam^3-2lam^2-8lam+1 (lam~8.35)", entropy_lb=2.1226,
            conifold_or_jump="mu* = -2^20*3^3/7^7 (u=-7/8, v=-49/96)",
        ),
    ]

    verified = [
        CertNode("C_H14_WEIL", "Wall3_HC", "verified", "hodge14.lean", "Weil 4-fold HR Gram + split/non-split norm obstruction"),
        CertNode("C_H16_H40_WANNERER", "Wannerer", "verified", "hodge16,28-40.lean", "All-rank Wannerer HR positivity (planar, 3D, Coxeter A4/D4, Spine)"),
        CertNode("C_H19_H26_PRYM", "Wall3_HC", "verified", "hodge19,26.lean", "Q(sqrt(-3)) det=8 & Q(i) det=3 Prym rationality"),
        CertNode("C_H21_H42_WALL1", "Wall1_GHC", "verified", "hodge21,24,25,35,42.lean", "Red-core PF + elliptic K3 + self-dual Z_red + Shioda-Inose tower"),
        CertNode("C_H22_H65_SIGMOID", "Conformal_Sigmoid", "verified", "hodge22,32,43,44,54,55,65.lean", "Complete z<->w sigmoid phase diagram + hysteresis + twig-snap"),
        CertNode("C_H27_BRIDGES", "Bridges", "verified", "hodge27.lean", "Abstract WeilPrymCohomologyBridge & Wall-1 GHC bridge"),
        CertNode("C_H50_H53_FERMAT_HC4", "Fermat_HC", "verified", "hodge50-53.lean", "Fermat 4-fold 77/78 in [3,80] + X_70^4/X_56^6/X_72^6 2-torsion"),
        CertNode("C_H56_H59_EXOTIC_PP", "Exotic_PP", "verified", "hodge56-59.lean", "Pohlmann/Weil CM exotic (p,p) + Q(sqrt(-2)) det=5 & Q(sqrt(-7)) det=3"),
        CertNode("C_H60_H79_FERMAT_GHC3_INF", "Fermat_GHC3", "verified", "hodge60-69,79.lean", "22/22 consecutive m in [3,24] + 3 ALL-m/ALL-odd infinite conic classes + all-k 4F3 K3"),
        CertNode("C_H67_H79_ALL_DD_WEIL", "Wall3_HC", "verified", "hodge67-74,79.lean", "ALL-(d,D) PPAV in A_4 + Q(sqrt(D)) doubling/descent + B_{d,D} untwisting + 4-param K3 S(u0,p,r,s)"),
        CertNode("C_H70_H80_X25_WALL_TRIAD", "Fermat_GHC3", "verified", "hodge68,70,73,80.lean", "X_25^3 K3 wall Order-8 PF + dual Fibration 2 conifold + collinear P1+P2+P3=O + Shioda diag(3,2) + loxodromic triad"),
        CertNode("C_H80_GALOIS_COMPACTNESS", "Wall3_HC", "verified", "hodge80.lean", "Galois intertwiner sigma(R_F)=C_I R_F C_I^-1 + compact O(6) bound 16 > 6 pruning ALL single RM-K3s"),
    ]
    for n in verified: eng.add_node(n)

    obstructions = [
        CertNode("OBS_SIG_TO_HODGE_CYCLE", "Cross_Bridge", "obstructed", "Structural", "1D sigmoid carries no cycle-class map to H^{2p}(X,Q)"),
        CertNode("OBS_H53_2TORSION_ZZ", "Integral_ZZ", "obstructed", "hodge53.lean", "2-torsion walls on X_70^4, X_56^6, X_72^6"),
        CertNode("OBS_H60_Z8_SPLIT", "Wall3_HC", "obstructed", "hodge60.lean", "Genus-4 Z/8Z superelliptic Jacobian has det_K = 4 (SPLIT)"),
        CertNode("OBS_H67_CYCLOTOMIC_ETALE", "Wall3_HC", "obstructed", "hodge67.lean", "T^4+1 & T^2+2 rootless mod p==5,7 mod 8"),
        CertNode("OBS_H68_H71_CURVE_W2_ZERO", "Wall3_HC", "obstructed", "hodge68,71.lean", "Generic Weil 4-fold (rank NS=1) forces <W_2(D), Omega_+> == 0 for EVERY curve D"),
        CertNode("OBS_H71_TYPEII_SPLIT", "Wall3_HC", "obstructed", "hodge71.lean", "Albert Type-II B_{2,5} forces det_K(10 H_4) = (10 Q)^2 (SPLIT)"),
        CertNode("OBS_H72_H73_SINGLE_Q_K3", "Wall3_HC", "obstructed", "hodge72,73.lean", "General A_3/D_3 descent: star_lam^2 = 1 iff det_K in N(K^x) — prunes ALL single K3s over Q (untwisted OR Brauer-twisted)"),
        CertNode("OBS_H80_SINGLE_RM_K3_COMPACT", "Wall3_HC", "obstructed", "hodge80.lean", "Tr(sigma(R_F(g1))^2) = 16 > 6 >= Tr(M^2) in O(6) — prunes ALL single Q(sqrt(5))-RM K3s (h^{2,0}=1)"),
    ]
    for n in obstructions: eng.add_node(n)

    missing = [
        CertNode("F1_COHOM_INST_PRYM", "Unified_Bridge", "missing_bridge", "OPEN", "Mathlib singular/Hodge cohomology stack for WeilPrymCohomologyBridge"),
        CertNode("F2_ZRED_TATE_CYCLE", "Wall1_GHC", "missing_bridge", "OPEN", "Algebraic 2-cycle on self-dual K3 fourfold Z_red"),
        CertNode("F8_INTEGRAL_TORSION_LIFT", "Integral_ZZ", "missing_bridge", "OPEN", "Integral Z-cycle / Brauer-Voisin test on X_70^4, X_56^6, X_72^6"),
        CertNode("F9_FERMAT3_DOMINANCE_COHOM", "Fermat_GHC3", "missing_bridge", "OPEN", "Lean Jacobian-rank-3 dominance + Mathlib cohomology stack"),
        CertNode("F10_X25_PG1_QUARTIC_K3_WALL", "General_GHC", "missing_bridge", "OPEN", "Non-birational algebraic cycle sweeping H^3 of X_25^3 K3 wall [1,1,11,16,21] (trans rank 8, loxodromic triad)"),
        CertNode("F15_DEG2_ISOGENOUS_K3_PAIR", "Wall3_HC", "missing_bridge", "OPEN", "Algebraic correspondence on degree-2-isogenous K3 pair (S_1, S_2) (h^{2,0}=2) realizing C_I similitude -> split Om_tr on A_Z x A_Z"),
    ]
    for n in missing: eng.add_node(n)

    targets = [
        CertNode("T_SIGMOID_ASYM_COMPLETE", "Conformal_Sigmoid", "open_target", "Target", "Complete certified z<->w sigmoid phase diagram"),
        CertNode("T_WANNERER_ALLRANK", "Wannerer", "open_target", "Target", "Unified all-rank Wannerer HR positivity"),
        CertNode("G_W1_CARRIER", "Wall1_GHC", "open_target", "Target", "Wall-1 CY4 red-core GHC algebraic cycle carrier"),
        CertNode("T_HODGE_PP_EXOTIC", "Exotic_PP", "open_target", "Target", "Algebraicity of genuinely open non-split (d, D) Weil classes"),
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
        HyperEdge("E_PP_Z8_ETALE", ("C_H67_H79_ALL_DD_WEIL", "OBS_H67_CYCLOTOMIC_ETALE"), "T_HODGE_PP_EXOTIC", "PP_Z8_CyclicEtale_Picture", "Cyclic deg-5/7 etale Z/8Z cover", obstructed=True, obstruction_reason="hodge67: T^4+1 & T^2+2 rootless mod p==5,7 mod 8"),
        HyperEdge("E_PP_CURVE_W2", ("C_H67_H79_ALL_DD_WEIL", "OBS_H68_H71_CURVE_W2_ZERO"), "T_HODGE_PP_EXOTIC", "PP_AnyCurve_W2_Picture", "Any curve W_2(D) inside generic non-split A_Z", obstructed=True, obstruction_reason="hodge68+71: rank NS=1 forces <W_2(D), Omega_+> == 0 for EVERY curve D"),
        HyperEdge("E_PP_TYPEII", ("C_H67_H79_ALL_DD_WEIL", "OBS_H71_TYPEII_SPLIT"), "T_HODGE_PP_EXOTIC", "PP_Albert_TypeII_B25_Picture", "Albert Type-II B_{2,5} extra RM divisors", obstructed=True, obstruction_reason="hodge71: det_K(10 H_4) = (10 Q)^2 (FORCED SPLIT)"),
        HyperEdge("E_PP_SINGLE_QK3", ("C_H67_H79_ALL_DD_WEIL", "OBS_H72_H73_SINGLE_Q_K3"), "T_HODGE_PP_EXOTIC", "PP_Single_Q_K3_Picture", "Any single K3 over Q (untwisted OR Brauer-twisted)", obstructed=True, obstruction_reason="hodge72+73: star_lam^2 = 1 iff det_K in N(K^x) (FORCED SPLIT)"),
        HyperEdge("E_PP_SINGLE_RMK3", ("C_H80_GALOIS_COMPACTNESS", "OBS_H80_SINGLE_RM_K3_COMPACT"), "T_HODGE_PP_EXOTIC", "PP_Single_RM_K3_Picture", "Any single Q(sqrt(5))-RM K3 (h^{2,0}=1, SO(2,4)xSO(0,6))", obstructed=True, obstruction_reason="hodge80: Tr(sigma(R_F(g1))^2) = 16 > 6 (COMPACT O(6) OBSTRUCTION)"),
        HyperEdge("E_PP_K3_PAIR", ("C_H56_H59_EXOTIC_PP", "C_H67_H79_ALL_DD_WEIL", "C_H80_GALOIS_COMPACTNESS", "C_H27_BRIDGES", "F15_DEG2_ISOGENOUS_K3_PAIR", "F1_COHOM_INST_PRYM"),
                  "T_HODGE_PP_EXOTIC", "PP_Deg2_Isogenous_K3Pair_Picture",
                  "Degree-2-isogenous K3 pair (S_1, S_2) (h^{2,0}=2) realizing C_I similitude -> split Om_tr on A_Z x A_Z -> i_1^* descent + F1", effort_cost=1.5),
        HyperEdge("E_ZZ_PURE", ("C_H50_H53_FERMAT_HC4", "OBS_H53_2TORSION_ZZ"), "T_HODGE_ZZ_INTEGRAL", "ZZ_Pure_Rational_Picture", "Pure Q-linear Shioda transfers", obstructed=True, obstruction_reason="hodge53: 2-torsion walls on X_70^4, X_56^6, X_72^6"),
        HyperEdge("E_ZZ_LIFT", ("C_H50_H53_FERMAT_HC4", "C_H60_H79_FERMAT_GHC3_INF", "F8_INTEGRAL_TORSION_LIFT"), "T_HODGE_ZZ_INTEGRAL", "ZZ_Integral_Torsion_Lift_Picture", "Explicit integral cycle / Brauer-Voisin test F8", effort_cost=2.5),
        HyperEdge("E_GHC3_M25", ("C_H60_H79_FERMAT_GHC3_INF", "C_H70_H80_X25_WALL_TRIAD", "F10_X25_PG1_QUARTIC_K3_WALL", "F9_FERMAT3_DOMINANCE_COHOM"),
                  "T_FERMAT_GHC3_UNCOND", "Fermat3_M3To25_LoxodromicWall_Picture",
                  "22/22 m in [3,24] + 3 ALL-m classes + X_25^3 loxodromic triad K3 wall F10 + cohom stack F9", effort_cost=2.0),
    ]
    for e in edges: eng.add_edge(e)
    return eng


def main():
    parser = argparse.ArgumentParser(description="hodge2..hodge80 Certificate Hypergraph & K3 Infinity/Traversal Classifier")
    parser.add_argument("--target", default="T_HODGE_PP_EXOTIC")
    parser.add_argument("--max-jump", type=int, default=0)
    parser.add_argument("--export-json", default="cert_hypergraph_v6_report.json")
    args = parser.parse_args()

    eng = build_hodge_hypergraph()
    scanned = eng.scan_lean_files()
    print(f"[cert_graph_engine6] Loaded {len(eng.nodes)} nodes, {len(eng.edges)} hyperedges, "
          f"{len(eng.k3_atlas)} K3 traversal certs, {len(scanned)} local hodge*.lean files.")

    print("\n=== K3 SURFACE INFINITY & DYNAMICAL TRAVERSAL ATLAS (hodge8..hodge80) ===")
    for k3 in eng.k3_atlas:
        print(f"  {k3.surface_id:27s} | rho={k3.picard_rank:2d} T={k3.trans_rank:2d} MW>={k3.mw_rank_lb} fibs={k3.dual_fibrations} | "
              f"{k3.traversal_class:38s} | h_top>={k3.entropy_lb:.4f}")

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
            "PP_Single_Q_K3_Picture",
            "PP_Single_RM_K3_Picture",
            "PP_Deg2_Isogenous_K3Pair_Picture",
        ],
        "T_HODGE_ZZ_INTEGRAL": ["ZZ_Pure_Rational_Picture", "ZZ_Integral_Torsion_Lift_Picture"],
        "T_FERMAT_GHC3_UNCOND": ["Fermat3_M3To25_LoxodromicWall_Picture"],
    }
    print(f"\n=== AUTOMATIC PICTURE PIVOTING (hodge2..hodge80, max_jump={args.max_jump}) ===")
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
            print(f"    [{tag:6s}] {r['picture']:34s} | missing={r.get('missing_frontier', [])}{reason}")

    base_res = eng.dijkstra_hypergraph(args.target, max_jump=args.max_jump)
    print(f"\n=== MINIMAL MISSING FRONTIER FOR `{args.target}` ===")
    print(f"  Missing Frontier: {base_res.get('missing_frontier', [])}")

    with open(args.export_json, "w", encoding="utf-8") as f:
        json.dump({
            "k3_infinity_traversal_atlas": [asdict(k) for k in eng.k3_atlas],
            "picture_pivots": pivot_report,
            "target_reconstruction": base_res,
        }, f, indent=2)
    print(f"[OK] Exported {args.export_json}")


if __name__ == "__main__":
    main()
