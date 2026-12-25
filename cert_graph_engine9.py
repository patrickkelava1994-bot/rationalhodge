#!/usr/bin/env python3
"""
cert_graph_engine9.py
=====================
Master Certificate Hypergraph Pathfinder, Automatic Picture Pivoter,
Geometric Carrier Infinity & Traversal Atlas, Fermat Infinite-Class Hierarchy,
and Dual-Track Milestone Tracker covering the complete `hodge2`..`hodge95`
Lean 4 + Mathlib4 archive.

Upgrades over v8 (`hodge91`):
  1. Integrates `hodge92.lean`:
       - Track A: Level-3 B^2 slice (w^2 = t2^4 t1^3 + t2 t1^2 + t2^5 + mu) exact
         Griffiths-Dwork ODE & uniform-in-m 3F2 hypergeometric Picard-Fuchs periods
         for both +-sqrt(5) 2-forms (alpha = 1/10, 3/10), conifold 27*mu^2 - 16 = 0
         with exact square-root exponents {0, 1, 1/2}.
       - Track B: X_25^3 K3 wall S_25 rank-3 commuting MW(F_5) Torelli subgroup
         {T_{5,Q0-Q1}, T_{5,Q0-Q2}, T_{5,R+}} + second Torelli-lifting Salem automorphism
         Psi_14 = T_{5,Q0-Q1} o T_4 (kappa=144, lam^4-148*lam^3-282*lam^2-148*lam+1,
         lam_max in (149, 150)) + certified non-commutation [Phi_14, Psi_14] != I
         (43997 != 38081 at (0, 0)).
  2. Integrates `hodge93.lean`:
       - Track A: Exact Z[z5]-integral Beukers-Heckman companion monodromy <A, B> in
         GL_3(Z[z5]), order-2 conifold complex reflection C = A^{-1} B = I_3 + v_r v_r^* H_BH
         (v_r^* H_BH v_r = -2), UNIMODULAR Toeplitz Hermitian form H_BH with pure rational
         integer minors (+3, -2, +1), and root-free LDL^* congruence
         U_ldl^* diag(+2, -1, -3) U_ldl = 6*H_BH proving signature (1, 2) at BOTH real places!
       - Track B: X_27^3 wall census collapsing the 6 surviving orbits from `harvester7.py`
         via Shioda 2-pair transfers ([1,10,19,24] & [2,20,11,21]) into 4 quartic K3
         components (all |det| = 27), plus Wall #1 [1,1,9,20,23] quartic K3 equation,
         Z/3Z-CM symmetry, and non-symplectic double-plane involution.
  3. Integrates `hodge94.lean`:
       - Track A: NEW CERTIFIED OBSTRUCTION `OBS_H94_Z5_CYCLOTOMIC_NON_BIQUADRATIC`!
         Unimodular 12x12 SNF U_12 Q_12^{BH} V_12 = diag(1^3, 5^9) proves det = 5^9
         (non-square via 1397^2 < 5^9 < 1398^2), PRUNING ALL cyclic Z/5Z-automorphism
         O(3) surfaces with d_new = 12 from carrying biquadratic Q(sqrt(5), sqrt(-d))
         Weil fourfolds (Clifford center is cyclic Q(z5)!); plus hyperbolic word
         W = A^2 B^2 with |Tr(W^3)|^2 = 119 +- 30*sqrt(5) > 9 at both real places.
       - Track B: X_27^3 Wall #1 [1,1,9,20,23] dual fibrations (I_0*+3I_4+6I_1 conifold
         64*t3^9-1=0 and j==0 isotrivial 2I_0*+2IV+2II), global degree-6 product dominance
         E_3 x Sigma -> Y_(1,1,9,20,23), 3 collinear Z/3Z-CM sections P_0+P_1+P_2=O
         (H_2 = (1/3) A_2), and unimodular 16x16 SNF diag(1^14, 4, 12) (det=-48,
         A_NS = Z/4 x Z/12, rho=16 < 18 ruling out Shioda-Inose, Q(sqrt(-3))-CM on T_6).
  4. Integrates `hodge95.lean`:
       - Track A: ESCAPES `OBS_H94_Z5_CYCLOTOMIC_NON_BIQUADRATIC` inside 3-moduli Level-2
         B^3 (d_new=16, square det_F(Q_8^F) = a^4 where a = (5+sqrt(5))/2 = 1^2 + phi^2):
         cutting out non-Z/5Z-invariant L_2(d) subset <-1,-1,-1> yields V_6^F(d), certified
         by zero-black-box invertible 6x6 Z[sqrt(5)] congruences to BOTH flagship non-split
         Weil fourfold lattices Q_6^Q(2) (d=2, D=5) AND 2*Q_6^Q(3) (d=3, D=5)!
       - Track B: X_27^3 Wall #3 [1,1,13,16,23] triple elliptic K3 triad
         (I_8+IV*+8I_1 <-> I_2+2I_4+III*+5I_1 <-> I_0*+I_4*+8I_1), exact 27th-power
         conifold 2^20*t3^27 + 5^5 = 0, Nagell-Lutz infinite-order 5*P_0 = (-48/49, 932/343)
         (<P_0, P_0> = 2/3), and unimodular 16x16 SNF diag(1^14, 4, 4) (det=-16,
         A_NS = Z/4 x Z/4, rho=16 < 18).

Usage:
  python3 cert_graph_engine9.py
  python3 cert_graph_engine9.py --target T_HODGE_PP_EXOTIC
  python3 cert_graph_engine9.py --target T_FERMAT_GHC3_UNCOND
"""
import argparse
import glob
import heapq
import json
import re
from dataclasses import dataclass, asdict
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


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
class GeometricCarrierCert:
    carrier_id: str
    source: str
    geometry: str
    h_pq_top: int
    alg_rank: int
    trans_rank: int
    mw_rank_lb: int
    dual_fibrations: int
    infinity_mode: str
    traversal_class: str
    growth_law: str
    entropy_lb: float
    conifold_or_status: str


@dataclass
class FermatInfClassCert:
    class_id: str
    source: str
    arity: str
    weight_tuple: str
    valid_range: str
    geometry_tier: str
    coniveau_engine: str


@dataclass
class MilestoneCert:
    milestone_id: str
    track: str
    status: str               # DONE / PARTIAL / OPEN
    deliverables: str
    summary: str


CostTuple = Tuple[int, int, int, int, float]


class CertificateGraphEngine:
    def __init__(self):
        self.nodes: Dict[str, CertNode] = {}
        self.edges: List[HyperEdge] = []
        self.carrier_atlas: List[GeometricCarrierCert] = []
        self.fermat_inf_atlas: List[FermatInfClassCert] = []
        self.milestones: List[MilestoneCert] = []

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

    # --- 1. Geometric Carrier Infinity & Traversal Atlas (17 Carriers, hodge8..hodge95) ---
    eng.carrier_atlas = [
        GeometricCarrierCert(
            "K3_H69_X23_DP1", "hodge69.lean", "O(1) Rational Elliptic Surface (Euler 12)",
            h_pq_top=0, alg_rank=10, trans_rank=0, mw_rank_lb=0, dual_fibrations=1,
            infinity_mode="Mode III (v_oo deg <= 12)", traversal_class="Class I (Halting / Rational)",
            growth_law="O(1) (birational to P^2)", entropy_lb=0.0, conifold_or_status="p_g = 0 (unirational)",
        ),
        GeometricCarrierCert(
            "K3_H09_DWORK_E_STAR", "hodge8,9,12.lean", "I_15 + I_3 + 6 I_1 (Tate 3-torsion K3)",
            h_pq_top=1, alg_rank=18, trans_rank=4, mw_rank_lb=0, dual_fibrations=1,
            infinity_mode="Mode III (v_oo + Fricke 3-iso)", traversal_class="Class I/II (Torsion + Jumping CM)",
            growth_law="O(1) torsion / CM rank-20 jump", entropy_lb=0.0, conifold_or_status="psi^6 = -16/9 (CM jump)",
        ),
        GeometricCarrierCert(
            "K3_H24_WALL1_REDCORE", "hodge24.lean", "I_8 (oo) + elliptic K3 + Nagell-Lutz section",
            h_pq_top=1, alg_rank=18, trans_rank=4, mw_rank_lb=1, dual_fibrations=1,
            infinity_mode="Mode III (O(2) v_oo = (0,0,8))", traversal_class="Class II (Parabolic Fiber-Wrap)",
            growth_law="O(n^2) quadratic (Shioda height)", entropy_lb=0.0, conifold_or_status="Nagell-Lutz infinite order",
        ),
        GeometricCarrierCert(
            "K3_H35_H42_ZRED_SELFDUAL", "hodge35,42.lean", "I_2* + 2 I_0* + 2 I_2 (Dual Velu-2 Self-Dual K3)",
            h_pq_top=1, alg_rank=18, trans_rank=4, mw_rank_lb=1, dual_fibrations=2,
            infinity_mode="Mode III (v_oo = (2,3,6),(2,3,8))", traversal_class="Class III (Loxodromic Dual-Fib)",
            growth_law="O(lambda^n) (dual fibration)", entropy_lb=0.9624, conifold_or_status="Rank-19 collision & Rank-20 CM",
        ),
        GeometricCarrierCert(
            "K3_H66_ALLK_6K1_UNIV", "hodge66.lean", "Dual: (I_10+III*+5I_1) <-> (I_15+I_3+6I_1) (4F3)",
            h_pq_top=1, alg_rank=18, trans_rank=4, mw_rank_lb=0, dual_fibrations=2,
            infinity_mode="Mode I (ALL k>=1) + Mode III (v_oo)", traversal_class="Class II/III (Velu-2/3 Dual Tower)",
            growth_law="O(n^2) / cyclic pullback tau=t^-m", entropy_lb=0.0, conifold_or_status="tau = mu = 1728/3125 (rank 19)",
        ),
        GeometricCarrierCert(
            "K3_H73_4PARAM_HILBERT_CORE", "hodge73.lean", "II* (E_8) + I_1* (D_5) + I_2 (A_1) + 5 I_1 K3",
            h_pq_top=1, alg_rank=16, trans_rank=6, mw_rank_lb=0, dual_fibrations=1,
            infinity_mode="Mode II (4-param open moduli)", traversal_class="Class I/II (T(S)=U+U+<-2,-4>)",
            growth_law="4D moduli; C_I similitude deg 2", entropy_lb=0.9624, conifold_or_status="T(S) x sqrt(5) -> Q_6^F",
        ),
        GeometricCarrierCert(
            "K3_H74_ICOSIAN_RM_L12", "hodge74,80,85.lean", "Single Q(sqrt(5))-RM K3: T(S) = G_4 (+) E_8(-1)",
            h_pq_top=1, alg_rank=10, trans_rank=12, mw_rank_lb=0, dual_fibrations=1,
            infinity_mode="Mode III (SO(2,4) x compact SO(0,6))", traversal_class="OBSTRUCTED (Compact O(6): 16 > 6)",
            growth_law="Cannot carry hyperbolic g1 (Tr^2=16)", entropy_lb=0.0, conifold_or_status="PRUNED by hodge80/85",
        ),
        GeometricCarrierCert(
            "K3_H81_H82_EVOLVING_PAIR", "hodge81,82.lean", "4-param Q(sqrt(5)) K3 pair S_1 --Velu 2--> S_1^sigma",
            h_pq_top=2, alg_rank=16, trans_rank=6, mw_rank_lb=0, dual_fibrations=2,
            infinity_mode="Mode II (4-param Q(sqrt(5)) locus)", traversal_class="ARITHMETIC HIT / BETTI SPLIT",
            growth_law="F-descent -> det_K=5; Betti -> split", entropy_lb=0.9624, conifold_or_status="Betti-split PRUNED by hodge82",
        ),
        GeometricCarrierCert(
            "K3_H68_H92_X25_SOLE_WALL", "hodge68..92.lean", "5 Fibrations: E_25(I_4+4IV, MW=1) <-> E'_25(I_0*+I_5, MW=4)",
            h_pq_top=1, alg_rank=14, trans_rank=8, mw_rank_lb=4, dual_fibrations=5,
            infinity_mode="Mode I/III (SNF Z/3xZ/6xZ/6 + Torelli)", traversal_class="Class III (Non-Abelian Torelli <Phi,Psi>)",
            growth_law="Phi lam~772.7 (h>6.65), Psi lam~149.9 (h>5.00)", entropy_lb=6.6498,
            conifold_or_status="16*t3^25+729=0; [Phi,Psi]!=I; Shioda-Inose PRUNED",
        ),
        GeometricCarrierCert(
            "K3_H93_H94_X27_WALL1_J0", "hodge93,94.lean", "X_27^3 Wall #1 [1,1,9,20,23]: (I_0*+3I_4) <-> j==0 (2I_0*+2IV+2II)",
            h_pq_top=1, alg_rank=16, trans_rank=6, mw_rank_lb=2, dual_fibrations=2,
            infinity_mode="Mode III (E_3 x Sigma deg-6 dominance)", traversal_class="Class II/III (j==0 Q(s-3)-CM, H_2=(1/3)A_2)",
            growth_law="Collinear P_0+P_1+P_2=O; SNF Z/4 x Z/12", entropy_lb=0.0,
            conifold_or_status="64*t3^9-1=0; det=-48; rho=16 < 18 (No Shioda-Inose)",
        ),
        GeometricCarrierCert(
            "K3_H95_X27_WALL3_TRIAD", "hodge95.lean", "X_27^3 Wall #3 [1,1,13,16,23]: (I_8+IV*)<->(I_2+2I_4+III*)<->(I_0*+I_4*)",
            h_pq_top=1, alg_rank=16, trans_rank=6, mw_rank_lb=1, dual_fibrations=3,
            infinity_mode="Mode III (27th-pow conifold + SNF Z/4xZ/4)", traversal_class="Class II/III (Triple Triad, 5*P_0 Nagell-Lutz)",
            growth_law="<P_0,P_0>=2/3; det=-16; triple dual fibs", entropy_lb=0.9624,
            conifold_or_status="2^20*t3^27+5^5=0; rho=16 < 18 (No Shioda-Inose)",
        ),
        GeometricCarrierCert(
            "CUBIC4_H85_HASSETT_C20", "hodge85.lean", "Hassett C_20 Veronese Cubic Fourfold (Brauer B_{2,5})",
            h_pq_top=1, alg_rank=2, trans_rank=21, mw_rank_lb=0, dual_fibrations=0,
            infinity_mode="Mode I (ALL d>0, D>1) + Q_5 aniso", traversal_class="OBSTRUCTED (ALL h^{p,q}=1: 6+8Ds^2>6)",
            growth_law="Exact B_{2,5} vs K3, yet h^{3,1}=1", entropy_lb=0.0, conifold_or_status="PRUNED by hodge85 (ALL C_d)",
        ),
        GeometricCarrierCert(
            "SURF_H86_CHEB5_D3D5_O3", "hodge86,88.lean", "Cheb-5 O(3) S(c,d1,d0): I_0*+II*+II+2IV+10I_1 (d=3,D=5)",
            h_pq_top=2, alg_rank=22, trans_rank=12, mw_rank_lb=4, dual_fibrations=1,
            infinity_mode="Mode II (2-moduli Cheb-5 ceiling)", traversal_class="CEILING HIT (ALL 11 Cheb-5 <= 2 mod)",
            growth_law="Q(sqrt(5))-RM, det=75^2, center Q(s5,s-3)", entropy_lb=0.9624, conifold_or_status="Base-change <=2 mod PRUNED by hodge88",
        ),
        GeometricCarrierCert(
            "SURF_H88_CHEB5_VELU2TOR", "hodge88.lean", "Cheb-5 2-tor O(3) S_{2tor}: I_0*+III+2I_0*+5I_2+5I_1",
            h_pq_top=2, alg_rank=22, trans_rank=12, mw_rank_lb=2, dual_fibrations=2,
            infinity_mode="Mode II (2-moduli self-closed Velu 2)", traversal_class="CEILING HIT (2 mod, det=80^2)",
            growth_law="Self-closed Velu 2-isogeny over Q", entropy_lb=0.9624, conifold_or_status="2-moduli Cheb-5 ceiling (hodge88)",
        ),
        GeometricCarrierCert(
            "SURF_H91_H94_Z5_B2_CYCLIC", "hodge91..94.lean", "Level-3 B^2 Z/5Z-Aut O(3) (c2=c6=0): I_5*+II*+15I_1",
            h_pq_top=2, alg_rank=22, trans_rank=12, mw_rank_lb=0, dual_fibrations=1,
            infinity_mode="Mode I (3F2 PF + Unimodular Z[z5] H_BH)", traversal_class="OBSTRUCTED (Cyclic Q(z5): det Q_12 = 5^9)",
            growth_law="Non-compact U(1,2)^2 (|Tr W^3|^2 > 9), non-sq det", entropy_lb=0.9624, conifold_or_status="PRUNED by hodge94 (cyclic center Q(z5))",
        ),
        GeometricCarrierCert(
            "SURF_H89_H90_S6_6MOD_O3", "hodge89,90.lean", "Non-Base-Change 6-Moduli O(3) S_6: 3I_0*+3III+3I_2+3I_1",
            h_pq_top=2, alg_rank=22, trans_rank=12, mw_rank_lb=2, dual_fibrations=2,
            infinity_mode="Mode II (6 free moduli > 4D SU(2,2)!)", traversal_class="VIABLE ESCAPE A (det=-96^2, H=diag(3,3))",
            growth_law="Breaks Cheb-5 ceiling 3x; Velu 2-isog", entropy_lb=0.9624, conifold_or_status="OPEN FRONTIER F17 (needs RM sublocus)",
        ),
        GeometricCarrierCert(
            "SURF_H95_B3_NONZ5_SLICE", "hodge91,95.lean", "Level-2 B^3 (3 mod, d_new=16) cut by non-Z/5Z L_2(d)",
            h_pq_top=2, alg_rank=18, trans_rank=16, mw_rank_lb=0, dual_fibrations=1,
            infinity_mode="Mode II (3 mod B^3; a = 1^2 + phi^2)", traversal_class="VIABLE ESCAPE B (V_6^F(d) == Q_6^Q(d), d=2,3)",
            growth_law="Exact Z[sqrt(5)] 6x6 isom to d=2 & d=3 Weil", entropy_lb=0.9624, conifold_or_status="Escapes hodge94; needs geometric L_2(d) & F17",
        ),
    ]

    # --- 2. Fermat Threefold GHC Infinite-Family Atlas (11 Classes, hodge60..hodge84) ---
    eng.fermat_inf_atlas = [
        FermatInfClassCert("INF_H60_ODD_11K", "hodge60.lean", "1-param (ALL odd m)", "(1, 1, k, k+2, 2k-2)", "m = 2k+1 >= 7", "Split Conic Bundle", "Direct odd-m"),
        FermatInfClassCert("INF_H79_ALLM_134", "hodge79.lean", "1-param (ALL int m)", "(1, 3, 4, m-2, m-6)", "m >= 11", "Split Conic Bundle", "8-interval floor (subsumed by Master A)"),
        FermatInfClassCert("INF_H79_ALLM_234", "hodge79.lean", "1-param (ALL int m)", "(2, 3, 4, m-1, m-8)", "m >= 13", "Split Conic Bundle", "10-interval floor (subsumed by Master B)"),
        FermatInfClassCert("INF_H83_2INF_FAMI", "hodge83.lean", "2-param (Double-Inf)", "(1, r, r+1, m-2, m-2r)", "r >= 2, m >= 2r+2", "All-4-Parity Split Conic", "Pure N-Hermite"),
        FermatInfClassCert("INF_H83_2INF_FAMII", "hodge83.lean", "2-param (Double-Inf)", "(2, r, r+1, m-1, m-2r-2)", "r >= 2, m >= 2r+4", "All-4-Parity Split Conic", "Pure N-Hermite"),
        FermatInfClassCert("INF_H84_3INF_MASTERA", "hodge84.lean", "3-param (TRIPLE-INF)", "(a, b, a+b, m-2a, m-2b)", "a,b >= 1, m > max(2a,2b)", "Universal Bezout Diag Conic", "Pure N-Hermite (incl. gcd(a,m)>1)"),
        FermatInfClassCert("INF_H84_3INF_MASTERB", "hodge84.lean", "3-param (TRIPLE-INF)", "(a, 2(a+c), m-2a, m-c, m-a-c)", "a,c >= 1, m > 2(a+c)", "Universal Bezout Q-Split Conic", "Pure N-Hermite (subsumes FamE)"),
        FermatInfClassCert("INF_H84_CUBIC_C1", "hodge84.lean", "1-param (ALL int m)", "(1, 12, m-3, m-4, m-6)", "m >= 13", "Cubic Surface (Line + Conic)", "Degree-3/6 Hermite (12-interval)"),
        FermatInfClassCert("INF_H84_CUBIC_C2", "hodge84.lean", "1-param (ALL int m)", "(1, 9, m-2, m-3, m-5)", "m >= 11", "Cubic Surface (Segre-Kollar)", "Degree-3 Hermite (2 skew curves)"),
        FermatInfClassCert("INF_H84_CUBIC_C3", "hodge84.lean", "1-param (ALL int m)", "(2, 9, m-1, m-4, m-6)", "m >= 11", "Cubic Surface (Segre-Kollar)", "Degree-3 Hermite (2 skew curves)"),
        FermatInfClassCert("INF_H84_CUBIC_C4", "hodge84.lean", "1-param (ALL int m)", "(3, 12, m-1, m-6, m-8)", "m >= 13", "Cubic Surface (Segre-Kollar)", "Degree-3 Hermite (2 skew curves)"),
    ]

    # --- 3. Dual-Track Milestone Tracker (M0.1..M3.2) ---
    eng.milestones = [
        MilestoneCert("M0.1", "Archive", "DONE", "hodge2..hodge95.lean", "All Lean 4 modules certified with standard axioms [propext, Classical.choice, Quot.sound]"),
        MilestoneCert("M0.2", "Archive", "DONE", "cert_graph_engine9.py", "Hypergraph, 17-carrier atlas, & milestone tracker upgraded through hodge95"),
        MilestoneCert("M1.1", "Track B", "DONE", "hodge87,93.lean", "X_25^3 sole wall & X_27^3 6->4 wall collapse to quartic K3 double-plane fibrations"),
        MilestoneCert("M1.2", "Track B", "DONE", "harvester7.py", "6-tier wall-cracker (hodge60/84 zero-search + Toric + Tier-5); X_26^3 100% closed, 98.31% overall"),
        MilestoneCert("M1.3", "Track B", "PARTIAL", "hodge88..hodge95.lean", "X_25^3 non-abelian Torelli <Phi,Psi> + X_27^3 Wall #1 (j==0, rho=16) & Wall #3 (triad, rho=16); non-birational H^3 cycle OPEN"),
        MilestoneCert("M1.4", "Track B", "OPEN", "F9_FERMAT3_DOMINANCE_COHOM", "Lean Jacobian-rank-3 dominance + Mathlib cohomology stack for X_m^3"),
        MilestoneCert("M2.1", "Track A", "DONE", "hodge86,87.lean", "Betti-rational Hilbert KS isogeny M_D in M_8(Z) + exact iff coupling criterion J_- = U_diag J_+ U_diag"),
        MilestoneCert("M2.2", "Track A", "PARTIAL", "hodge88..hodge95.lean", "Cheb-5<=2 mod & cyclic Z/5Z B^2 (det=5^9) pruned; 6-mod S_6 & Level-2 B^3 -> Q_6^Q(2,3) Z[sqrt(5)] isoms proved; 4D coupled locus OPEN"),
        MilestoneCert("M2.3", "Track A", "OPEN", "F17_COUPLED_LOCUS_AND_KS_ALGEBRAICITY", "Algebraic cycle on S x (A_Z x A_Z) realizing T(S) -> H^2(A_Z x A_Z) / KS Hodge Conjecture"),
        MilestoneCert("M2.4", "Track A", "OPEN", "F1_COHOM_INST_PRYM", "Instantiate WeilPrymCohomologyBridge (hodge27) in Mathlib4"),
        MilestoneCert("M3.1", "Shared", "OPEN", "Mathlib4 Cohomology", "Smooth projective complex manifolds, Betti/Hodge cohomology, cycle-class map"),
        MilestoneCert("M3.2", "Shared", "OPEN", "Unconditional Capstone", "Wire hodge19,26,27,cohom,hodge60..95 into M3.1"),
    ]

    # --- 4. Verified Nodes (hodge2..hodge95) ---
    verified = [
        CertNode("C_H14_WEIL", "Wall3_HC", "verified", "hodge14.lean", "Weil 4-fold HR Gram + split/non-split norm obstruction"),
        CertNode("C_H16_H40_WANNERER", "Wannerer", "verified", "hodge16,28-40.lean", "All-rank Wannerer HR positivity (planar, 3D, Coxeter A4/D4, Spine)"),
        CertNode("C_H19_H26_PRYM", "Wall3_HC", "verified", "hodge19,26.lean", "Q(sqrt(-3)) det=8 & Q(i) det=3 Prym rationality"),
        CertNode("C_H21_H42_WALL1", "Wall1_GHC", "verified", "hodge21,24,25,35,42.lean", "Red-core PF + elliptic K3 + self-dual Z_red + Shioda-Inose tower"),
        CertNode("C_H22_H65_SIGMOID", "Conformal_Sigmoid", "verified", "hodge22,32,43,44,54,55,65.lean", "Complete z<->w sigmoid phase diagram + hysteresis + twig-snap"),
        CertNode("C_H27_BRIDGES", "Bridges", "verified", "hodge27.lean", "Abstract WeilPrymCohomologyBridge & Wall-1 GHC bridge"),
        CertNode("C_H50_H53_FERMAT_HC4", "Fermat_HC", "verified", "hodge50-53.lean", "Fermat 4-fold 77/78 in [3,80] + X_70^4/X_56^6/X_72^6 2-torsion"),
        CertNode("C_H56_H59_EXOTIC_PP", "Exotic_PP", "verified", "hodge56-59.lean", "Pohlmann/Weil CM exotic (p,p) + Q(sqrt(-2)) det=5 & Q(sqrt(-7)) det=3"),
        CertNode("C_H60_H84_FERMAT_GHC3_3INF", "Fermat_GHC3", "verified", "hodge60-69,79,83,84.lean", "22/22 m in [3,24] + X_26^3 closed + 2 TRIPLE-INF Master Hermite conic + 4 ALL-m cubic classes"),
        CertNode("C_H67_H79_ALL_DD_WEIL", "Wall3_HC", "verified", "hodge67-74,79.lean", "ALL-(d,D) PPAV in A_4 + Q(sqrt(D)) doubling/descent + B_{d,D} untwisting"),
        CertNode("C_H81_H82_EVOLVING_KS_AUDIT", "Wall3_HC", "verified", "hodge81,82.lean", "4-param Q(sqrt(5)) K3 pair + T(S_1)_Q==Q_6^Q + Skolem-Noether U_0 + F-descent vs Betti split"),
        CertNode("C_H85_HASSETT_AND_Q12_ESCAPE", "Wall3_HC", "verified", "hodge85.lean", "Hassett C_20 Brauer B_{2,5} + ALL-(d,D) h^{p,q}=1 no-go + Q-rational Q_{12}(d,D)"),
        CertNode("C_H86_H87_BETTI_KS_MD_IFF", "Wall3_HC", "verified", "hodge86,87.lean", "Betti-rational M_D in M_8(Z) KS_F(Q_{12})->A_Z x A_Z + exact iff coupling J_- = U_diag J_+ U_diag"),
        CertNode("C_H88_H90_S6_6MODULI_O3", "Wall3_HC", "verified", "hodge88,89,90.lean", "Cheb-5 <=2 mod census + 6-moduli non-base-change O(3) S_6 (det=-96^2, H=diag(3,3), Velu 2-isog)"),
        CertNode("C_H91_H94_Z5_BH_MONODROMY", "Wall3_HC", "verified", "hodge91,92,93,94.lean", "4-mod Z/5Z ball tower + 3F2 PF + unimodular Z[z5] H_BH sig(1,2) + non-compact W^3 + det(Q_12)=5^9 obstruction"),
        CertNode("C_H95_B3_NONZ5_WEIL_ISOMS", "Wall3_HC", "verified", "hodge95.lean", "Level-2 B^3 (3 mod, a=1^2+phi^2) non-Z/5Z orthogonal slices V_6^F(d) == Q_6^Q(2) & 2*Q_6^Q(3) over Z[sqrt(5)]"),
        CertNode("C_H87_H92_X25_NONABELIAN_TORELLI", "Fermat_GHC3", "verified", "hodge68,70,73,80,81,87-92.lean", "X_25^3 wall 5 fibs, SNF Z/3xZ/6xZ/6, P_14, rank-3 commuting MW(F_5), & non-abelian Torelli <Phi_14, Psi_14>"),
        CertNode("C_H93_H95_X27_K3_WALL_CENSUS", "Fermat_GHC3", "verified", "hodge93,94,95.lean", "X_27^3 6->4 K3 wall collapse + Wall #1 (j==0, E_3 x Sigma, det=-48, rho=16) + Wall #3 (triple triad, det=-16, rho=16, 2^20*t3^27+5^5=0)"),
    ]
    for n in verified: eng.add_node(n)

    # --- 5. Certified Obstructions (13 Obstructions, hodge53..hodge95) ---
    obstructions = [
        CertNode("OBS_SIG_TO_HODGE_CYCLE", "Cross_Bridge", "obstructed", "Structural", "1D sigmoid carries no cycle-class map to H^{2p}(X,Q)"),
        CertNode("OBS_H53_2TORSION_ZZ", "Integral_ZZ", "obstructed", "hodge53.lean", "2-torsion walls on X_70^4, X_56^6, X_72^6"),
        CertNode("OBS_H60_Z8_SPLIT", "Wall3_HC", "obstructed", "hodge60.lean", "Genus-4 Z/8Z superelliptic Jacobian has det_K = 4 (SPLIT)"),
        CertNode("OBS_H67_CYCLOTOMIC_ETALE", "Wall3_HC", "obstructed", "hodge67.lean", "T^4+1 & T^2+2 rootless mod p==5,7 mod 8"),
        CertNode("OBS_H68_H71_CURVE_W2_ZERO", "Wall3_HC", "obstructed", "hodge68,71.lean", "Generic Weil 4-fold (rank NS=1) forces <W_2(D), Omega_+> == 0 for EVERY curve D"),
        CertNode("OBS_H71_TYPEII_SPLIT", "Wall3_HC", "obstructed", "hodge71.lean", "Albert Type-II B_{2,5} forces det_K(10 H_4) = (10 Q)^2 (SPLIT)"),
        CertNode("OBS_H72_H73_SINGLE_Q_K3", "Wall3_HC", "obstructed", "hodge72,73.lean", "General A_3/D_3 descent: star_lam^2 = 1 iff det_K in N(K^x) — prunes ALL single K3s over Q"),
        CertNode("OBS_H80_SINGLE_RM_K3_COMPACT", "Wall3_HC", "obstructed", "hodge80.lean", "Tr(sigma(R_F(g1))^2) = 16 > 6 >= Tr(M^2) in O(6) — prunes ALL single Q(sqrt(5))-RM K3s"),
        CertNode("OBS_H82_KS_BETTI_SPLIT", "Wall3_HC", "obstructed", "hodge82.lean", "Betti-rational P_{8,Q} splits KS(S_1)xKS(S_1^sigma) ONLY into SPLIT 2*H_sp(+)2*H_sp"),
        CertNode("OBS_H85_ALL_HPQ1_COMPACT", "Wall3_HC", "obstructed", "hodge85.lean", "ALL-(d,D) boost Tr(sigma(R_F(g1))^2) = 6+8Ds^2 > 6 — prunes ALL h^{p,q}=1 motives (incl. Hassett C_d)"),
        CertNode("OBS_H88_CHEB5_MAX_2MODULI", "Wall3_HC", "obstructed", "hodge88.lean", "All 11 biquadratic Chebyshev-5 O(3) base-change families have <= 2 free moduli (< 4D SU(2,2) domain)"),
        CertNode("OBS_H94_Z5_CYCLOTOMIC_NON_BIQUADRATIC", "Wall3_HC", "obstructed", "hodge94.lean", "Cyclic Z/5Z-automorphism O(3) surfaces (d_new=12) have det(Q_12^{BH}) = 5^9 (non-square) => cyclic center Q(z5), NOT biquadratic Q(sqrt(5), sqrt(-d))"),
        CertNode("OBS_H89_H95_K3_WALLS_NO_SHIODA_INOSE", "Fermat_GHC3", "obstructed", "hodge89,90,94,95.lean", "X_25^3 (rho=14, det=-108) & X_27^3 Wall #1 (rho=16, det=-48) & Wall #3 (rho=16, det=-16) all have rho < 18, ruling out Shioda-Inose E_8^2 factorization"),
    ]
    for n in obstructions: eng.add_node(n)

    # --- 6. Remaining Open Missing Frontier Bridges ---
    missing = [
        CertNode("F1_COHOM_INST_PRYM", "Unified_Bridge", "missing_bridge", "OPEN", "Mathlib singular/Hodge cohomology stack for WeilPrymCohomologyBridge"),
        CertNode("F2_ZRED_TATE_CYCLE", "Wall1_GHC", "missing_bridge", "OPEN", "Algebraic 2-cycle on self-dual K3 fourfold Z_red"),
        CertNode("F8_INTEGRAL_TORSION_LIFT", "Integral_ZZ", "missing_bridge", "OPEN", "Integral Z-cycle / Brauer-Voisin test on X_70^4, X_56^6, X_72^6"),
        CertNode("F9_FERMAT3_DOMINANCE_COHOM", "Fermat_GHC3", "missing_bridge", "OPEN", "Lean Jacobian-rank-3 dominance + Mathlib cohomology stack"),
        CertNode("F10_X25_X27_NONBIRATIONAL_H3_CYCLES", "General_GHC", "missing_bridge", "OPEN", "Non-birational algebraic cycles sweeping H^3 of X_25^3 sole wall (rho=14) & X_27^3 4 K3 wall components (rho=16)"),
        CertNode("F17_COUPLED_LOCUS_AND_KS_ALGEBRAICITY", "Wall3_HC", "missing_bridge", "OPEN", "4D Cliff^+(C_I)-coupled non-cyclic Q(sqrt(5))-RM locus (inside 6-mod S_6 or 3-mod B^3 non-Z/5Z slice) + algebraic cycle realizing T(S)->H^2(A_Z x A_Z)"),
    ]
    for n in missing: eng.add_node(n)

    # --- 7. Grand Targets ---
    targets = [
        CertNode("T_SIGMOID_ASYM_COMPLETE", "Conformal_Sigmoid", "open_target", "Target", "Complete certified z<->w sigmoid phase diagram"),
        CertNode("T_WANNERER_ALLRANK", "Wannerer", "open_target", "Target", "Unified all-rank Wannerer HR positivity"),
        CertNode("G_W1_CARRIER", "Wall1_GHC", "open_target", "Target", "Wall-1 CY4 red-core GHC algebraic cycle carrier"),
        CertNode("T_HODGE_PP_EXOTIC", "Exotic_PP", "open_target", "Target", "Algebraicity of genuinely open non-split (d, D) Weil classes"),
        CertNode("T_HODGE_ZZ_INTEGRAL", "Integral_ZZ", "open_target", "Target", "Integral (Z,Z) Hodge cycle resolution"),
        CertNode("T_FERMAT_GHC3_UNCOND", "Fermat_GHC3", "open_target", "Target", "Unconditional GHC on Fermat threefolds X_m^3 through m = 27 (+ Triple-Infinite classes)"),
    ]
    for n in targets: eng.add_node(n)

    # --- 8. Hyperedges (12 Track A Pictures: 11 PRUNED + 1 VIABLE | 2 Track B Pictures: 1 PRUNED + 1 VIABLE) ---
    edges = [
        HyperEdge("E_SIG_FULL", ("C_H22_H65_SIGMOID",), "T_SIGMOID_ASYM_COMPLETE", "Core", "Complete z<->w phase diagram (hodge22..65)"),
        HyperEdge("E_W_ALL", ("C_H16_H40_WANNERER",), "T_WANNERER_ALLRANK", "Core", "All-rank Wannerer HR positivity (hodge16..40)"),
        HyperEdge("E_W1_K3", ("C_H21_H42_WALL1", "F2_ZRED_TATE_CYCLE"), "G_W1_CARRIER", "Wall1_SelfDualK3_Picture", "Red-core PF + self-dual Z_red + Shioda-Inose + F2", effort_cost=2.0),

        # Track A: 11 PRUNED Pictures
        HyperEdge("E_PP_SIGMOID", ("T_SIGMOID_ASYM_COMPLETE", "OBS_SIG_TO_HODGE_CYCLE"), "T_HODGE_PP_EXOTIC",
                  "PP_Direct_Sigmoid_Picture", "Direct 1D sigmoid", obstructed=True,
                  obstruction_reason="No cycle-class map from 1D sigmoid"),
        HyperEdge("E_PP_Z8_G4", ("C_H56_H59_EXOTIC_PP", "OBS_H60_Z8_SPLIT"), "T_HODGE_PP_EXOTIC",
                  "PP_Z8_Genus4_Picture", "Genus-4 Z/8Z superelliptic Jacobian", obstructed=True,
                  obstruction_reason="hodge60: det_K = 4 (SPLIT)"),
        HyperEdge("E_PP_Z8_ETALE", ("C_H67_H79_ALL_DD_WEIL", "OBS_H67_CYCLOTOMIC_ETALE"), "T_HODGE_PP_EXOTIC",
                  "PP_Z8_CyclicEtale_Picture", "Cyclic deg-5/7 etale Z/8Z cover", obstructed=True,
                  obstruction_reason="hodge67: T^4+1 & T^2+2 rootless mod p==5,7 mod 8"),
        HyperEdge("E_PP_CURVE_W2", ("C_H67_H79_ALL_DD_WEIL", "OBS_H68_H71_CURVE_W2_ZERO"), "T_HODGE_PP_EXOTIC",
                  "PP_AnyCurve_W2_Picture", "Any curve W_2(D) inside generic non-split A_Z", obstructed=True,
                  obstruction_reason="hodge68+71: rank NS=1 forces <W_2(D), Omega_+> == 0 for EVERY curve D"),
        HyperEdge("E_PP_TYPEII", ("C_H67_H79_ALL_DD_WEIL", "OBS_H71_TYPEII_SPLIT"), "T_HODGE_PP_EXOTIC",
                  "PP_Albert_TypeII_B25_Picture", "Albert Type-II B_{2,5} extra RM divisors", obstructed=True,
                  obstruction_reason="hodge71: det_K(10 H_4) = (10 Q)^2 (FORCED SPLIT)"),
        HyperEdge("E_PP_SINGLE_QK3", ("C_H67_H79_ALL_DD_WEIL", "OBS_H72_H73_SINGLE_Q_K3"), "T_HODGE_PP_EXOTIC",
                  "PP_Single_Q_K3_Picture", "Any single K3 over Q (untwisted OR Brauer-twisted)", obstructed=True,
                  obstruction_reason="hodge72+73: star_lam^2 = 1 iff det_K in N(K^x) (FORCED SPLIT)"),
        HyperEdge("E_PP_SINGLE_RMK3", ("C_H85_HASSETT_AND_Q12_ESCAPE", "OBS_H80_SINGLE_RM_K3_COMPACT"), "T_HODGE_PP_EXOTIC",
                  "PP_Single_RM_K3_Picture", "Any single Q(sqrt(5))-RM K3 (h^{2,0}=1, SO(2,4)xSO(0,6))", obstructed=True,
                  obstruction_reason="hodge80: Tr(sigma(R_F(g1))^2) = 16 > 6 (COMPACT O(6) OBSTRUCTION)"),
        HyperEdge("E_PP_K3_PAIR_BETTI", ("C_H81_H82_EVOLVING_KS_AUDIT", "OBS_H82_KS_BETTI_SPLIT"), "T_HODGE_PP_EXOTIC",
                  "PP_Deg2_Isogenous_K3Pair_Betti_Picture", "Betti-rational Kuga-Satake of K3 pair (S_1 -> S_1^sigma)", obstructed=True,
                  obstruction_reason="hodge82: F-descent hits det_K=5 arithmetically, but Betti-rational P_{8,Q} forces SPLIT 2*H_sp(+)2*H_sp"),
        HyperEdge("E_PP_HASSETT_ALL_HPQ1", ("C_H85_HASSETT_AND_Q12_ESCAPE", "OBS_H85_ALL_HPQ1_COMPACT"), "T_HODGE_PP_EXOTIC",
                  "PP_Hassett_Cubic4_AllHpq1_Picture", "Any h^{p,q}=1 motive (ALL Hassett cubic 4-folds C_d incl. C_20, GM 4-folds, HKs)", obstructed=True,
                  obstruction_reason="hodge85: ALL-(d,D) boost Tr(sigma(R_F(g1))^2) = 6+8Ds^2 > 6 (UNIVERSAL COMPACT O(6) NO-GO)"),
        HyperEdge("E_PP_CHEB5_O3_CEILING", ("C_H86_H87_BETTI_KS_MD_IFF", "OBS_H88_CHEB5_MAX_2MODULI"), "T_HODGE_PP_EXOTIC",
                  "PP_Chebyshev5_BaseChange_O3_Picture", "Chebyshev-5 base-change O(3) surfaces (all 11 biquadratic families)", obstructed=True,
                  obstruction_reason="hodge88: ALL 11 biquadratic Cheb-5 O(3) families have <= 2 free moduli (< 4D SU(2,2) domain)"),
        HyperEdge("E_PP_CYCLIC_Z5_B2", ("C_H91_H94_Z5_BH_MONODROMY", "OBS_H94_Z5_CYCLOTOMIC_NON_BIQUADRATIC"), "T_HODGE_PP_EXOTIC",
                  "PP_Cyclic_Z5Aut_B2_O3_Picture", "Cyclic Z/5Z-automorphism O(3) surfaces with d_new = 12 (Level-3 B^2)", obstructed=True,
                  obstruction_reason="hodge94: det(Q_12^{BH}) = 5^9 (non-square) forces cyclic quartic center Q(z5), NOT biquadratic Q(sqrt(5), sqrt(-d))"),

        # Track A: SOLE SURVIVING VIABLE PICTURE (Non-Base-Change / Non-Cyclic p_g=2 O(3) + Betti-Rational M_D Isogeny!)
        HyperEdge("E_PP_NONCYCLIC_O3_BETTIKS",
                  ("C_H56_H59_EXOTIC_PP", "C_H67_H79_ALL_DD_WEIL", "C_H85_HASSETT_AND_Q12_ESCAPE",
                   "C_H86_H87_BETTI_KS_MD_IFF", "C_H88_H90_S6_6MODULI_O3", "C_H95_B3_NONZ5_WEIL_ISOMS",
                   "C_H27_BRIDGES", "F17_COUPLED_LOCUS_AND_KS_ALGEBRAICITY", "F1_COHOM_INST_PRYM"),
                  "T_HODGE_PP_EXOTIC", "PP_NonCyclic_Pg2_O3_BettiKS_Picture",
                  "Non-cyclic p_g=2 O(3) (6-mod S_6 det=-96^2 OR 3-mod Level-2 B^3 non-Z/5Z slice V_6^F(d)==Q_6^Q(d)) + Betti-rational M_D -> F17 + F1",
                  effort_cost=1.5),

        # Integral (Z,Z)
        HyperEdge("E_ZZ_PURE", ("C_H50_H53_FERMAT_HC4", "OBS_H53_2TORSION_ZZ"), "T_HODGE_ZZ_INTEGRAL",
                  "ZZ_Pure_Rational_Picture", "Pure Q-linear Shioda transfers", obstructed=True,
                  obstruction_reason="hodge53: 2-torsion walls on X_70^4, X_56^6, X_72^6"),
        HyperEdge("E_ZZ_LIFT", ("C_H50_H53_FERMAT_HC4", "C_H60_H84_FERMAT_GHC3_3INF", "F8_INTEGRAL_TORSION_LIFT"),
                  "T_HODGE_ZZ_INTEGRAL", "ZZ_Integral_Torsion_Lift_Picture",
                  "Explicit integral cycle / Brauer-Voisin test F8", effort_cost=2.5),

        # Track B: 1 PRUNED (Shioda-Inose) + 1 VIABLE (X_25^3 Non-Abelian Torelli + X_27^3 4 K3 Wall Census)
        HyperEdge("E_GHC3_K3_SI", ("C_H87_H92_X25_NONABELIAN_TORELLI", "C_H93_H95_X27_K3_WALL_CENSUS",
                                   "OBS_H89_H95_K3_WALLS_NO_SHIODA_INOSE"),
                  "T_FERMAT_GHC3_UNCOND", "Fermat3_K3Walls_ShiodaInose_Picture",
                  "Shioda-Inose E_8^2 factorization on X_25^3 & X_27^3 K3 walls", obstructed=True,
                  obstruction_reason="hodge89-95: X_25^3 (rho=14, det=-108), X_27^3 Wall #1 (rho=16, det=-48) & Wall #3 (rho=16, det=-16) all have rho < 18"),
        HyperEdge("E_GHC3_M27", ("C_H60_H84_FERMAT_GHC3_3INF", "C_H87_H92_X25_NONABELIAN_TORELLI",
                                 "C_H93_H95_X27_K3_WALL_CENSUS", "F10_X25_X27_NONBIRATIONAL_H3_CYCLES",
                                 "F9_FERMAT3_DOMINANCE_COHOM"),
                  "T_FERMAT_GHC3_UNCOND", "Fermat3_TripleInf_And_X25X27K3Walls_Picture",
                  "22/22 m<=24 + X_26^3 + Triple-Inf/C1..C4 + X_25^3 non-abelian Torelli + X_27^3 4 K3 walls + non-birational H^3 cycles F10 + cohom F9",
                  effort_cost=2.0),
    ]
    for e in edges: eng.add_edge(e)
    return eng


def save_dashboard(eng: CertificateGraphEngine, out_png: str = "cert_hypergraph_v9_dashboard.png"):
    plt.rcParams.update({
        "figure.facecolor": "#0b1020", "axes.facecolor": "#121a30", "axes.edgecolor": "#2c3b63",
        "axes.labelcolor": "#e2e8f0", "xtick.color": "#cbd5e1", "ytick.color": "#cbd5e1",
        "text.color": "#f1f5f9", "grid.color": "#243154", "grid.alpha": 0.55,
    })
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(15.2, 5.5), dpi=160)

    # Left panel: Picture Pruning Ledger through hodge95
    cats = ["Track A\n(Exotic Weil HC)", "Track B\n(Fermat X_m^3 GHC)", "Integral (Z,Z)\nHodge Cycles"]
    pruned = [11, 1, 1]
    viable = [1, 1, 1]
    x = np.arange(len(cats))
    ax1.bar(x, pruned, width=0.5, color="#f43f5e", label="Certified PRUNED Pictures (Lean Obstructions)")
    ax1.bar(x, viable, width=0.5, bottom=pruned, color="#10b981", label="Surviving VIABLE Frontier Pictures")
    for i in range(len(cats)):
        ax1.text(x[i], pruned[i] / 2, f"{pruned[i]} pruned", ha="center", va="center", fontweight="bold", color="white")
        ax1.text(x[i], pruned[i] + viable[i] + 0.25, f"{viable[i]} viable", ha="center", va="bottom", fontweight="bold", color="#34d399")
    ax1.set_xticks(x); ax1.set_xticklabels(cats)
    ax1.set_ylim(0, 14)
    ax1.set_ylabel("Number of Certified Pictures")
    ax1.set_title("Certificate Hypergraph v9 (hodge2..hodge95): Picture Pruning", fontweight="bold")
    ax1.grid(True, axis="y"); ax1.legend(facecolor="#0f172a", edgecolor="#334155")

    # Right panel: Geometric Carrier Atlas Breakdown by Traversal / Status Class
    status_labels = ["Viable Escapes\n(S_6, B^3 slice)", "Loxodromic / Triad\nK3 Walls (X_25, X_27)", "Certified Obstructed\n/ Ceiling Pruned", "Halting / Parabolic\n/ Classical Cores"]
    counts = [
        sum(1 for c in eng.carrier_atlas if "VIABLE ESCAPE" in c.traversal_class),
        sum(1 for c in eng.carrier_atlas if any(k in c.carrier_id for k in ("X25", "X27", "ZRED"))),
        sum(1 for c in eng.carrier_atlas if any(k in c.traversal_class for k in ("OBSTRUCTED", "CEILING", "BETTI SPLIT"))),
        0,
    ]
    counts[3] = len(eng.carrier_atlas) - sum(counts[:3])
    colors_r = ["#10b981", "#fbbf24", "#f43f5e", "#38bdf8"]
    y2 = np.arange(len(status_labels))
    bars = ax2.barh(y2, counts, height=0.55, color=colors_r)
    for b, cnt in zip(bars, counts):
        ax2.text(cnt + 0.15, b.get_y() + b.get_height() / 2, str(cnt), va="center", fontweight="bold", color="#f8fafc")
    ax2.set_yticks(y2); ax2.set_yticklabels(status_labels)
    ax2.invert_yaxis()
    ax2.set_xlim(0, max(counts) + 2)
    ax2.set_xlabel("Certified Geometric Carriers (17 Total)")
    ax2.set_title("Geometric Carrier Atlas (hodge8..hodge95): 17 Surfaces & Fourfolds", fontweight="bold")
    ax2.grid(True, axis="x")

    plt.tight_layout()
    plt.savefig(out_png, dpi=160, facecolor=fig.get_facecolor())
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description="hodge2..hodge95 Master Certificate Hypergraph, Carrier Atlas & Milestone Engine")
    parser.add_argument("--target", default="T_HODGE_PP_EXOTIC")
    parser.add_argument("--max-jump", type=int, default=0)
    parser.add_argument("--export-json", default="cert_hypergraph_v9_report.json")
    parser.add_argument("--export-png", default="cert_hypergraph_v9_dashboard.png")
    args = parser.parse_args()

    eng = build_hodge_hypergraph()
    scanned = eng.scan_lean_files()
    print(f"[cert_graph_engine9] Loaded {len(eng.nodes)} nodes, {len(eng.edges)} hyperedges, "
          f"{len(eng.carrier_atlas)} geometric carriers, {len(eng.fermat_inf_atlas)} Fermat infinite classes, "
          f"{len(eng.milestones)} milestones, {len(scanned)} local hodge*.lean files.")

    print("\n=== 1. GEOMETRIC CARRIER INFINITY & TRAVERSAL ATLAS (hodge8..hodge95) ===")
    for c in eng.carrier_atlas:
        print(f"  {c.carrier_id:27s} | h_top={c.h_pq_top} alg={c.alg_rank:2d} T={c.trans_rank:2d} | "
              f"{c.traversal_class:45s} | h_ent>={c.entropy_lb:.4f}")

    print("\n=== 2. DUAL-TRACK MILESTONE TRACKER (M0.1..M3.2) ===")
    for m in eng.milestones:
        print(f"  [{m.status:7s}] {m.milestone_id} ({m.track:7s}) | {m.deliverables:37s} | {m.summary}")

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
            "PP_Deg2_Isogenous_K3Pair_Betti_Picture",
            "PP_Hassett_Cubic4_AllHpq1_Picture",
            "PP_Chebyshev5_BaseChange_O3_Picture",
            "PP_Cyclic_Z5Aut_B2_O3_Picture",
            "PP_NonCyclic_Pg2_O3_BettiKS_Picture",
        ],
        "T_HODGE_ZZ_INTEGRAL": ["ZZ_Pure_Rational_Picture", "ZZ_Integral_Torsion_Lift_Picture"],
        "T_FERMAT_GHC3_UNCOND": [
            "Fermat3_K3Walls_ShiodaInose_Picture",
            "Fermat3_TripleInf_And_X25X27K3Walls_Picture",
        ],
    }
    print(f"\n=== 3. AUTOMATIC PICTURE PIVOTING (hodge2..hodge95, max_jump={args.max_jump}) ===")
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
            print(f"    [{tag:6s}] {r['picture']:44s} | missing={r.get('missing_frontier', [])}{reason}")

    base_res = eng.dijkstra_hypergraph(args.target, max_jump=args.max_jump)
    print(f"\n=== 4. MINIMAL MISSING FRONTIER FOR `{args.target}` ===")
    print(f"  Missing Frontier: {base_res.get('missing_frontier', [])}")

    save_dashboard(eng, args.export_png)
    with open(args.export_json, "w", encoding="utf-8") as f:
        json.dump({
            "archive_span": "hodge2..hodge95",
            "geometric_carrier_atlas": [asdict(c) for c in eng.carrier_atlas],
            "fermat_infinite_class_atlas": [asdict(fc) for fc in eng.fermat_inf_atlas],
            "milestones": [asdict(m) for m in eng.milestones],
            "picture_pivots": pivot_report,
            "target_reconstruction": base_res,
        }, f, indent=2)
    print(f"[OK] Exported {args.export_json} and {args.export_png}")


if __name__ == "__main__":
    main()
