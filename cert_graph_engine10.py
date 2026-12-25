#!/usr/bin/env python3
"""
cert_graph_engine10.py
======================
Master Certificate Hypergraph Pathfinder, Automatic Picture Pivoter,
Geometric Carrier Infinity & Traversal Atlas (21 Carriers), Fermat
Infinite-Class Hierarchy, and Dual-Track Milestone Tracker covering the
complete `hodge2`..`hodge103` Lean 4 + Mathlib4 archive.

Upgrades over v9 (`hodge95`):
  1. Integrates `hodge96.lean`:
       - Track A: Universal cyclic Z/5Z non-biquadratic obstruction across ALL
         smooth projective varieties (upgrades `OBS_H94` -> `OBS_H94_H96`).
       - Track B: X_27^3 Wall #3 Torelli-lifting Salem automorphism.
  2. Integrates `hodge97.lean` & `hodge98.lean`:
       - Milestone M1.4 (PARTIAL -> Analytic Dominance DONE!): Genuine Mathlib
         `HasDerivAt` 3x3 Jacobian-rank-3 dominance for conic bundles (`hodge97`)
         AND Segre-Kollar universal 12-param cubic-surface bundles (`hodge98`,
         witness det = 3/4 != 0).
       - Track B: Complete X_27^3 4-wall Picard census (all rho in {9, 11, 16} < 18,
         ruling out Shioda-Inose on all 4 walls), X_30^3 100% closure (380/380 orbits
         via 29 Master-A seeds & 20 Shioda quads), and X_28^3 98.7% closure
         (147/149 orbits via 4-step Shioda cascade into cubic [1,7,9,14,25],
         leaving only 2 quartic K3 walls [1,8,15,16,16] & [1,15,20,24,24]).
  3. Integrates `hodge100.lean` (Poncelet-Humbert H_5):
       - Track A (Escape Carrier C!): Exact 2-parameter rational parametrization
         (T, k) of Humbert's modular surface H_5, clean genus-2 fibration X_PH(s)
         (k=3, T=s) with exact Delta_10(s) double-pinch at s = +-sqrt(2), dual-
         parabola Q_tan at s = 2, and zero-black-box F_p/F_{p^2} proof of genuine
         non-cyclic Q(sqrt(5))-RM on C_{2,3} (p = 11, 13, 17).
  4. Integrates `hodge100_graft.lean`, `hodge101_recon.lean`, `hodge102_swiss_rouche.lean`:
       - Analytic Continuation & Sigmoid Hunter 2.0 (respecting `OBS_SIG_TO_HODGE_CYCLE`):
         * Arbitrary-order algebraic Taylor-graft recentering & cocycle + 1D split-
           vortex Banach cert (K=1/10) + 2x2 C^2 vector meromorphic sigmoid Hartogs-
           isolation cert (K_2D=5/16, 180 < |det J_G|) + Khovanskii p_g=2 lattice count;
         * Hermite-Pade SVD reconstruction of Poncelet-5 correspondence R(t1, t2)=0,
           universal Porism on E_Ponc: Y^2 = X^3 + 64X^2 + 1200X + 7056, & pure
           integer 5-torsion T_5 = (-12, 12);
         * Universal Cayley asymptote algebraization xi = tanh(z/2) collapsing
           f_{1,1/2}(z) to (9xi^2+18xi+13)/(xi^2+2xi+5), exponential unit-disk Taylor
           convergence covering z = +-oo (N=11: err < 10^-3), uncountable-circle
           Rouche homotopy transfer (>4800x margin), & Swiss-cheese skirt exclusion.
  5. Integrates `hodge103.lean` (`hodge103_poncelet_k3.lean`):
       - Track A/B Modular Bridge: Universal rank-19 minimal K3 Poncelet elliptic
         surface E_Ponc,min(s) (4 I_5 + 4 I_1, Euler 24, det(NS_19) = -20), exact
         global isomorphism to Tate X_1(5) at b(s) = -(s+1)(s+2)/(2s), base-change
         involution sigma(s) = 2/s ramified precisely at s = +-sqrt(2), universal
         2-line proof of 5*T_5 = O on E_Tate5(b), & anti-invariant infinite-order
         branch section P_0(s) + P_0(2/s) = T_5(s)!

Usage:
  python3 cert_graph_engine10.py
  python3 cert_graph_engine10.py --target T_HODGE_PP_EXOTIC
  python3 cert_graph_engine10.py --target T_FERMAT_GHC3_UNCOND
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

    # --- 1. Geometric Carrier Infinity & Traversal Atlas (21 Carriers, hodge8..hodge103) ---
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
            "K3_H93_H94_X27_WALL1_J0", "hodge93,94,97.lean", "X_27^3 Wall #1 [1,1,9,20,23]: (I_0*+3I_4) <-> j==0 (2I_0*+2IV+2II)",
            h_pq_top=1, alg_rank=16, trans_rank=6, mw_rank_lb=2, dual_fibrations=2,
            infinity_mode="Mode III (E_3 x Sigma deg-6 dominance)", traversal_class="Class II/III (j==0 Q(s-3)-CM, H_2=(1/3)A_2)",
            growth_law="Collinear P_0+P_1+P_2=O; SNF Z/4 x Z/12", entropy_lb=0.0,
            conifold_or_status="64*t3^9-1=0; det=-48; rho=16 < 18 (No Shioda-Inose)",
        ),
        GeometricCarrierCert(
            "K3_H95_H97_X27_WALLS234", "hodge95,96,97.lean", "X_27^3 Walls #2,#3,#4 (Wall #3 triad + Salem aut; all rho in {9,11,16})",
            h_pq_top=1, alg_rank=16, trans_rank=6, mw_rank_lb=1, dual_fibrations=3,
            infinity_mode="Mode III (27th-pow conifold + Torelli Salem)", traversal_class="Class III (Triple Triad + Salem Aut on Wall #3)",
            growth_law="<P_0,P_0>=2/3; det=-16; complete 4-wall census", entropy_lb=1.5000,
            conifold_or_status="2^20*t3^27+5^5=0; ALL 4 X_27 walls rho <= 16 < 18",
        ),
        GeometricCarrierCert(
            "K3_H98_X28_TWO_WALLS", "hodge98.lean", "X_28^3 2 surviving K3 walls [1,8,15,16,16] & [1,15,20,24,24] (|det|=28)",
            h_pq_top=1, alg_rank=14, trans_rank=8, mw_rank_lb=0, dual_fibrations=1,
            infinity_mode="Mode III (147/149 = 98.7% closed via cubic cascade)", traversal_class="Class II (Quartic K3 Frontier)",
            growth_law="4-step Shioda cascade cracked cubic [1,7,9,14,25]", entropy_lb=0.0,
            conifold_or_status="OPEN Track B F10 (only 2/149 orbits left on X_28^3)",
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
            "SURF_H91_H96_Z5_CYCLIC_ALL", "hodge91..96.lean", "ANY Smooth Projective Variety with Z/5Z-Aut Rank-12 Hodge Structure",
            h_pq_top=2, alg_rank=22, trans_rank=12, mw_rank_lb=0, dual_fibrations=1,
            infinity_mode="Mode I (3F2 PF + Unimodular Z[z5] H_BH)", traversal_class="OBSTRUCTED (Universal Cyclic Q(z5): det=5^9)",
            growth_law="Non-compact U(1,2)^2, non-square det across ALL varieties", entropy_lb=0.9624, conifold_or_status="PRUNED universally by hodge94+hodge96",
        ),
        GeometricCarrierCert(
            "SURF_H89_H90_S6_6MOD_O3", "hodge89,90.lean", "Non-Base-Change 6-Moduli O(3) S_6: 3I_0*+3III+3I_2+3I_1",
            h_pq_top=2, alg_rank=22, trans_rank=12, mw_rank_lb=2, dual_fibrations=2,
            infinity_mode="Mode II (6 free moduli > 4D SU(2,2)!)", traversal_class="VIABLE ESCAPE A (det=-96^2, H=diag(3,3))",
            growth_law="Breaks Cheb-5 ceiling 3x; 928 mod-p pts generic", entropy_lb=0.9624, conifold_or_status="OPEN FRONTIER F17 (needs RM sublocus)",
        ),
        GeometricCarrierCert(
            "SURF_H95_B3_NONZ5_SLICE", "hodge91,95.lean", "Level-2 B^3 (3 mod, d_new=16) cut by non-Z/5Z L_2(d)",
            h_pq_top=2, alg_rank=18, trans_rank=16, mw_rank_lb=0, dual_fibrations=1,
            infinity_mode="Mode II (3 mod B^3; a = 1^2 + phi^2)", traversal_class="VIABLE ESCAPE B (V_6^F(d) == Q_6^Q(d), d=2,3)",
            growth_law="Exact Z[sqrt(5)] 6x6 isom to d=2 & d=3 Weil", entropy_lb=0.9624, conifold_or_status="Escapes hodge94/96; needs geometric L_2(d) & F17",
        ),
        GeometricCarrierCert(
            "SURF_H100_PONCELET_H5_XPH", "hodge100,101_recon.lean", "Non-Cyclic Q(sqrt(5))-RM Poncelet-Humbert Genus-2 Surface X_PH(s) on H_5(T,k)",
            h_pq_top=2, alg_rank=18, trans_rank=12, mw_rank_lb=0, dual_fibrations=1,
            infinity_mode="Mode II (Rational H_5; degree-d curves -> 3d-4 moduli)", traversal_class="VIABLE ESCAPE C (Non-Cyclic Poncelet-5 RM!)",
            growth_law="Dual-parabola R(t1,t2)=0; C_{2,3} Delta_RM in {0, 5*4^2}", entropy_lb=0.9624,
            conifold_or_status="Escapes Z/5Z trap by design; next: lift to 4D p_g=2 family & F17",
        ),
        GeometricCarrierCert(
            "K3_H103_PONCELET_TATE_X15", "hodge103.lean", "Universal Poncelet K3 E_Ponc,min(s): 4 I_5 + 4 I_1 == Tate X_1(5) at b=-(s+1)(s+2)/(2s)",
            h_pq_top=1, alg_rank=19, trans_rank=3, mw_rank_lb=1, dual_fibrations=1,
            infinity_mode="Mode I/III (Base-change sigma(s)=2/s ramified at +-sqrt(2))", traversal_class="Class II (Rank-19 K3, 5-torsion T_5 + P_0(s))",
            growth_law="P_0(s)+P_0(2/s)=T_5(s); <P_0,P_0>=4/5; det(NS_19)=-20", entropy_lb=0.0,
            conifold_or_status="Certified modular K3 core of X_PH(s); q4 splits over Q(sqrt(5))",
        ),
        GeometricCarrierCert(
            "SIG_H100G_H102_CAYLEY_C2", "hodge100_graft,101,102.lean", "Cayley-Mapped Split Sigmoid f(xi)=(9xi^2+18xi+13)/(xi^2+2xi+5) + C^2 Vector Sigmoid",
            h_pq_top=0, alg_rank=0, trans_rank=0, mw_rank_lb=0, dual_fibrations=0,
            infinity_mode="Mode I/III (xi=tanh(z/2) R=sqrt(5)>1 + Rouche >4800x)", traversal_class="Analytic Certifier (Swiss-Cheese + C^2 Hartogs)",
            growth_law="N=11 unit-disk err < 1e-3; C^2 K_2D=5/16; respects OBS_SIG", entropy_lb=0.0,
            conifold_or_status="Sigmoid Hunter 2.0 complete (non-cycle analytic engine)",
        ),
    ]

    # --- 2. Fermat Threefold GHC Infinite-Family Atlas (11 Classes + X_26/X_28/X_30 Closures) ---
    eng.fermat_inf_atlas = [
        FermatInfClassCert("INF_H60_ODD_11K", "hodge60.lean", "1-param (ALL odd m)", "(1, 1, k, k+2, 2k-2)", "m = 2k+1 >= 7", "Split Conic Bundle", "Direct odd-m"),
        FermatInfClassCert("INF_H79_ALLM_134", "hodge79.lean", "1-param (ALL int m)", "(1, 3, 4, m-2, m-6)", "m >= 11", "Split Conic Bundle", "8-interval floor (subsumed by Master A)"),
        FermatInfClassCert("INF_H79_ALLM_234", "hodge79.lean", "1-param (ALL int m)", "(2, 3, 4, m-1, m-8)", "m >= 13", "Split Conic Bundle", "10-interval floor (subsumed by Master B)"),
        FermatInfClassCert("INF_H83_2INF_FAMI", "hodge83.lean", "2-param (Double-Inf)", "(1, r, r+1, m-2, m-2r)", "r >= 2, m >= 2r+2", "All-4-Parity Split Conic", "Pure N-Hermite"),
        FermatInfClassCert("INF_H83_2INF_FAMII", "hodge83.lean", "2-param (Double-Inf)", "(2, r, r+1, m-1, m-2r-2)", "r >= 2, m >= 2r+4", "All-4-Parity Split Conic", "Pure N-Hermite"),
        FermatInfClassCert("INF_H84_3INF_MASTERA", "hodge84,98.lean", "3-param (TRIPLE-INF)", "(a, b, a+b, m-2a, m-2b)", "a,b >= 1, m > max(2a,2b)", "Universal Bezout Diag Conic (closes X_30^3 380/380!)", "Pure N-Hermite + HasDerivAt J3"),
        FermatInfClassCert("INF_H84_3INF_MASTERB", "hodge84,97.lean", "3-param (TRIPLE-INF)", "(a, 2(a+c), m-2a, m-c, m-a-c)", "a,c >= 1, m > 2(a+c)", "Universal Bezout Q-Split Conic", "Pure N-Hermite + HasDerivAt J3"),
        FermatInfClassCert("INF_H84_CUBIC_C1", "hodge84,98.lean", "1-param (ALL int m)", "(1, 12, m-3, m-4, m-6)", "m >= 13", "Cubic Surface (Segre-Kollar + HasDerivAt J3)", "Degree-3/6 Hermite"),
        FermatInfClassCert("INF_H84_CUBIC_C2", "hodge84,98.lean", "1-param (ALL int m)", "(1, 9, m-2, m-3, m-5)", "m >= 11", "Cubic Surface (Segre-Kollar + HasDerivAt J3)", "Degree-3 Hermite (2 skew lines)"),
        FermatInfClassCert("INF_H84_CUBIC_C3", "hodge84,98.lean", "1-param (ALL int m)", "(2, 9, m-1, m-4, m-6)", "m >= 11", "Cubic Surface (Segre-Kollar + HasDerivAt J3)", "Degree-3 Hermite (2 skew lines)"),
        FermatInfClassCert("INF_H84_CUBIC_C4", "hodge84,98.lean", "1-param (ALL int m)", "(3, 12, m-1, m-6, m-8)", "m >= 13", "Cubic Surface (Segre-Kollar + HasDerivAt J3)", "Degree-3 Hermite (2 skew lines)"),
    ]

    # --- 3. Dual-Track Milestone Tracker (M0.1..M3.2 + Analytic Continuation Track C) ---
    eng.milestones = [
        MilestoneCert("M0.1", "Archive", "DONE", "hodge2..hodge103.lean", "100+ Lean 4 modules certified with standard axioms [propext, Classical.choice, Quot.sound], zero sorry/native_decide"),
        MilestoneCert("M0.2", "Archive", "DONE", "cert_graph_engine10.py", "Hypergraph, 21-carrier atlas, & milestone tracker upgraded through hodge103"),
        MilestoneCert("M1.1", "Track B", "DONE", "hodge87,93,97,98.lean", "Complete quartic K3 wall census on X_25^3 (1 wall), X_27^3 (4 walls), & X_28^3 (2 walls)"),
        MilestoneCert("M1.2", "Track B", "DONE", "hodge84,98.lean", "m<=24 (22/22), X_26^3 (100%), X_30^3 (380/380 = 100%), X_28^3 (147/149 = 98.7%) + Triple-Inf & C1..C4"),
        MilestoneCert("M1.3", "Track B", "PARTIAL", "hodge88..hodge98.lean", "X_25^3 non-abelian Torelli + X_27^3 complete 4-wall census (rho<=16) + Wall #3 Salem; non-birational H^3 cycles (F10) OPEN"),
        MilestoneCert("M1.4", "Track B", "PARTIAL", "hodge97,98.lean", "Analytic HasDerivAt 3x3 Jacobian dominance DONE for conic & Segre-Kollar cubic bundles; Mathlib cohomology bridge (M3.1) OPEN"),
        MilestoneCert("M2.1", "Track A", "DONE", "hodge86,87.lean", "Betti-rational Hilbert KS isogeny M_D in M_8(Z) + exact iff coupling criterion J_- = U_diag J_+ U_diag"),
        MilestoneCert("M2.2", "Track A", "PARTIAL", "hodge88..101,103.lean", "Universal cyclic Z/5Z pruned (hodge94,96); 3 escape carriers built (6-mod S_6, B^3 non-Z/5Z slice, Poncelet-Humbert H_5/X_PH + Tate X_1(5) K3); 4D p_g=2 RM locus OPEN"),
        MilestoneCert("M2.3", "Track A", "OPEN", "F17_COUPLED_LOCUS_AND_KS_ALGEBRAICITY", "Algebraic cycle on S x (A_Z x A_Z) realizing T(S) -> H^2(A_Z x A_Z) / Kuga-Satake Hodge Conjecture"),
        MilestoneCert("M2.4", "Track A", "OPEN", "F1_COHOM_INST_PRYM", "Instantiate WeilPrymCohomologyBridge (hodge27) in Mathlib4"),
        MilestoneCert("M2.5", "Track C", "DONE", "hodge100_graft,101,102.lean", "Taylor-graft recentering, C^2 Hartogs-isolation Banach cert, Hermite-Pade Poncelet reconstruction, Cayley asymptote algebraization & Rouche >4800x transfer"),
        MilestoneCert("M3.1", "Shared", "OPEN", "Mathlib4 Cohomology", "Smooth projective complex manifolds, Betti/Hodge cohomology, cycle-class map"),
        MilestoneCert("M3.2", "Shared", "OPEN", "Unconditional Capstone", "Wire hodge19,26,27,cohom,hodge60..103 into M3.1"),
    ]

    # --- 4. Verified Nodes (hodge2..hodge103) ---
    verified = [
        CertNode("C_H14_WEIL", "Wall3_HC", "verified", "hodge14.lean", "Weil 4-fold HR Gram + split/non-split norm obstruction"),
        CertNode("C_H16_H40_WANNERER", "Wannerer", "verified", "hodge16,28-40.lean", "All-rank Wannerer HR positivity (planar, 3D, Coxeter A4/D4, Spine)"),
        CertNode("C_H19_H26_PRYM", "Wall3_HC", "verified", "hodge19,26.lean", "Q(sqrt(-3)) det=8 & Q(i) det=3 Prym rationality"),
        CertNode("C_H21_H42_WALL1", "Wall1_GHC", "verified", "hodge21,24,25,35,42.lean", "Red-core PF + elliptic K3 + self-dual Z_red + Shioda-Inose tower"),
        CertNode("C_H22_H65_SIGMOID", "Conformal_Sigmoid", "verified", "hodge22,32,43,44,54,55,65.lean", "Complete z<->w sigmoid phase diagram + hysteresis + twig-snap"),
        CertNode("C_H100G_H102_SIGMOID_2_0", "Conformal_Sigmoid", "verified", "hodge100_graft,101,102.lean", "Taylor-graft recentering + C^2 vector Banach cert (K=5/16) + Cayley xi=tanh(z/2) asymptote convergence (R=sqrt(5)) + Rouche >4800x transfer + Swiss-cheese skirts"),
        CertNode("C_H27_BRIDGES", "Bridges", "verified", "hodge27.lean", "Abstract WeilPrymCohomologyBridge & Wall-1 GHC bridge"),
        CertNode("C_H50_H53_FERMAT_HC4", "Fermat_HC", "verified", "hodge50-53.lean", "Fermat 4-fold 77/78 in [3,80] + X_70^4/X_56^6/X_72^6 2-torsion"),
        CertNode("C_H56_H59_EXOTIC_PP", "Exotic_PP", "verified", "hodge56-59.lean", "Pohlmann/Weil CM exotic (p,p) + Q(sqrt(-2)) det=5 & Q(sqrt(-7)) det=3"),
        CertNode("C_H60_H98_FERMAT_GHC3_CLOSURE", "Fermat_GHC3", "verified", "hodge60-69,79,83,84,97,98.lean", "m<=24 (22/22) + X_26^3 (100%) + X_30^3 (380/380) + X_28^3 (147/149) + Triple-Inf & C1..C4 + HasDerivAt 3x3 Jacobian dominance"),
        CertNode("C_H67_H79_ALL_DD_WEIL", "Wall3_HC", "verified", "hodge67-74,79.lean", "ALL-(d,D) PPAV in A_4 + Q(sqrt(D)) doubling/descent + B_{d,D} untwisting"),
        CertNode("C_H81_H82_EVOLVING_KS_AUDIT", "Wall3_HC", "verified", "hodge81,82.lean", "4-param Q(sqrt(5)) K3 pair + T(S_1)_Q==Q_6^Q + Skolem-Noether U_0 + F-descent vs Betti split"),
        CertNode("C_H85_HASSETT_AND_Q12_ESCAPE", "Wall3_HC", "verified", "hodge85.lean", "Hassett C_20 Brauer B_{2,5} + ALL-(d,D) h^{p,q}=1 no-go + Q-rational Q_{12}(d,D)"),
        CertNode("C_H86_H87_BETTI_KS_MD_IFF", "Wall3_HC", "verified", "hodge86,87.lean", "Betti-rational M_D in M_8(Z) KS_F(Q_{12})->A_Z x A_Z + exact iff coupling J_- = U_diag J_+ U_diag"),
        CertNode("C_H88_H90_S6_6MODULI_O3", "Wall3_HC", "verified", "hodge88,89,90.lean", "Cheb-5 <=2 mod census + 6-moduli non-base-change O(3) S_6 (det=-96^2, H=diag(3,3), Velu 2-isog)"),
        CertNode("C_H91_H96_Z5_BH_MONODROMY", "Wall3_HC", "verified", "hodge91-94,96.lean", "4-mod Z/5Z ball tower + 3F2 PF + unimodular Z[z5] H_BH sig(1,2) + universal cyclic Z/5Z non-biquadratic obstruction"),
        CertNode("C_H95_B3_NONZ5_WEIL_ISOMS", "Wall3_HC", "verified", "hodge95.lean", "Level-2 B^3 (3 mod, a=1^2+phi^2) non-Z/5Z orthogonal slices V_6^F(d) == Q_6^Q(2) & 2*Q_6^Q(3) over Z[sqrt(5)]"),
        CertNode("C_H100_H103_PONCELET_H5_TATE_K3", "Wall3_HC", "verified", "hodge100,101_recon,103.lean", "Rational Humbert H_5(T,k) non-cyclic Q(sqrt(5))-RM surface X_PH(s) + Hermite-Pade R(t1,t2)=0 + universal rank-19 Tate X_1(5) K3 E_Ponc,min(s) (det=-20, P_0(s)+P_0(2/s)=T_5(s))"),
        CertNode("C_H87_H92_X25_NONABELIAN_TORELLI", "Fermat_GHC3", "verified", "hodge68,70,73,80,81,87-92.lean", "X_25^3 wall 5 fibs, SNF Z/3xZ/6xZ/6, P_14, rank-3 commuting MW(F_5), & non-abelian Torelli <Phi_14, Psi_14>"),
        CertNode("C_H93_H98_X27_X28_K3_WALL_CENSUS", "Fermat_GHC3", "verified", "hodge93-98.lean", "X_27^3 complete 4-wall census (all rho<=16, Wall #3 Salem) + X_28^3 2 surviving quartic K3 walls ([1,8,15,16,16], [1,15,20,24,24])"),
    ]
    for n in verified:
        eng.add_node(n)

    # --- 5. Certified Obstructions (13 Obstructions, hodge53..hodge98) ---
    obstructions = [
        CertNode("OBS_SIG_TO_HODGE_CYCLE", "Cross_Bridge", "obstructed", "Structural", "1D/2D sigmoid carries no cycle-class map to H^{2p}(X,Q)"),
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
        CertNode("OBS_H94_H96_Z5_CYCLOTOMIC_NON_BIQUADRATIC", "Wall3_HC", "obstructed", "hodge94,96.lean", "EVERY Z/5Z-invariant rank-12 Hodge structure on ANY smooth projective variety has cyclic Clifford center Q(z5), NOT biquadratic Q(sqrt(5), sqrt(-d))"),
        CertNode("OBS_H89_H97_K3_WALLS_NO_SHIODA_INOSE", "Fermat_GHC3", "obstructed", "hodge89,90,94,95,97.lean", "X_25^3 (rho=14) & ALL 4 X_27^3 walls (rho in {9,11,16}) have rho < 18, ruling out Shioda-Inose E_8^2 factorization"),
    ]
    for n in obstructions:
        eng.add_node(n)

    # --- 6. Remaining Open Missing Frontier Bridges ---
    missing = [
        CertNode("F1_COHOM_INST_PRYM", "Unified_Bridge", "missing_bridge", "OPEN", "Mathlib singular/Hodge cohomology stack for WeilPrymCohomologyBridge"),
        CertNode("F2_ZRED_TATE_CYCLE", "Wall1_GHC", "missing_bridge", "OPEN", "Algebraic 2-cycle on self-dual K3 fourfold Z_red"),
        CertNode("F8_INTEGRAL_TORSION_LIFT", "Integral_ZZ", "missing_bridge", "OPEN", "Integral Z-cycle / Brauer-Voisin test on X_70^4, X_56^6, X_72^6"),
        CertNode("F9_FERMAT3_COHOM_STACK", "Fermat_GHC3", "missing_bridge", "OPEN", "Mathlib singular/Hodge cohomology stack (analytic HasDerivAt J3 dominance DONE in hodge97-98!)"),
        CertNode("F10_X25_X27_X28_NONBIRATIONAL_H3_CYCLES", "General_GHC", "missing_bridge", "OPEN", "Non-birational algebraic cycles sweeping H^3 of surviving quartic K3 walls: X_25^3 (1), X_27^3 (4), X_28^3 (2)"),
        CertNode("F17_COUPLED_LOCUS_AND_KS_ALGEBRAICITY", "Wall3_HC", "missing_bridge", "OPEN", "4D non-cyclic Q(sqrt(5))-RM p_g=2 family (S_6 / B^3 non-Z/5Z slice / higher-deg Poncelet-Humbert H_5) + algebraic Kuga-Satake cycle on S x (A_Z x A_Z)"),
    ]
    for n in missing:
        eng.add_node(n)

    # --- 7. Grand Targets ---
    targets = [
        CertNode("T_SIGMOID_HUNTER_2_0", "Conformal_Sigmoid", "open_target", "Target", "Complete certified z<->w + Cayley-Rouche + C^2 vector sigmoid & Taylor-graft engine"),
        CertNode("T_WANNERER_ALLRANK", "Wannerer", "open_target", "Target", "Unified all-rank Wannerer HR positivity"),
        CertNode("G_W1_CARRIER", "Wall1_GHC", "open_target", "Target", "Wall-1 CY4 red-core GHC algebraic cycle carrier"),
        CertNode("T_HODGE_PP_EXOTIC", "Exotic_PP", "open_target", "Target", "Algebraicity of genuinely open non-split (d, D) Weil classes"),
        CertNode("T_HODGE_ZZ_INTEGRAL", "Integral_ZZ", "open_target", "Target", "Integral (Z,Z) Hodge cycle resolution"),
        CertNode("T_FERMAT_GHC3_UNCOND", "Fermat_GHC3", "open_target", "Target", "Unconditional GHC on Fermat threefolds X_m^3 through m = 30 (+ Triple-Infinite classes)"),
    ]
    for n in targets:
        eng.add_node(n)

    # --- 8. Hyperedges ---
    edges = [
        HyperEdge("E_SIG_FULL", ("C_H22_H65_SIGMOID", "C_H100G_H102_SIGMOID_2_0"), "T_SIGMOID_HUNTER_2_0",
                  "Core", "Complete z<->w + Cayley xi=tanh(z/2) + Rouche + C^2 vector Banach engine (hodge22..65, 100_graft..102)"),
        HyperEdge("E_W_ALL", ("C_H16_H40_WANNERER",), "T_WANNERER_ALLRANK", "Core", "All-rank Wannerer HR positivity (hodge16..40)"),
        HyperEdge("E_W1_K3", ("C_H21_H42_WALL1", "F2_ZRED_TATE_CYCLE"), "G_W1_CARRIER",
                  "Wall1_SelfDualK3_Picture", "Red-core PF + self-dual Z_red + Shioda-Inose + F2", effort_cost=2.0),

        # Track A: 11 PRUNED Pictures
        HyperEdge("E_PP_SIGMOID", ("T_SIGMOID_HUNTER_2_0", "OBS_SIG_TO_HODGE_CYCLE"), "T_HODGE_PP_EXOTIC",
                  "PP_Direct_Sigmoid_Picture", "Direct 1D/2D sigmoid", obstructed=True,
                  obstruction_reason="No cycle-class map from 1D/2D sigmoid"),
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
                  obstruction_reason="hodge82: Betti-rational P_{8,Q} forces SPLIT 2*H_sp(+)2*H_sp"),
        HyperEdge("E_PP_HASSETT_ALL_HPQ1", ("C_H85_HASSETT_AND_Q12_ESCAPE", "OBS_H85_ALL_HPQ1_COMPACT"), "T_HODGE_PP_EXOTIC",
                  "PP_Hassett_Cubic4_AllHpq1_Picture", "Any h^{p,q}=1 motive (ALL Hassett cubic 4-folds C_d, GM 4-folds, HKs)", obstructed=True,
                  obstruction_reason="hodge85: ALL-(d,D) boost Tr(sigma(R_F(g1))^2) = 6+8Ds^2 > 6 (UNIVERSAL COMPACT O(6) NO-GO)"),
        HyperEdge("E_PP_CHEB5_O3_CEILING", ("C_H86_H87_BETTI_KS_MD_IFF", "OBS_H88_CHEB5_MAX_2MODULI"), "T_HODGE_PP_EXOTIC",
                  "PP_Chebyshev5_BaseChange_O3_Picture", "Chebyshev-5 base-change O(3) surfaces (all 11 biquadratic families)", obstructed=True,
                  obstruction_reason="hodge88: ALL 11 biquadratic Cheb-5 O(3) families have <= 2 free moduli (< 4D SU(2,2) domain)"),
        HyperEdge("E_PP_CYCLIC_Z5_UNIVERSAL", ("C_H91_H96_Z5_BH_MONODROMY", "OBS_H94_H96_Z5_CYCLOTOMIC_NON_BIQUADRATIC"), "T_HODGE_PP_EXOTIC",
                  "PP_Universal_Cyclic_Z5Aut_Picture", "ANY smooth projective variety with Z/5Z-invariant rank-12 Hodge structure", obstructed=True,
                  obstruction_reason="hodge94+96: det(Q_12^{BH}) = 5^9 (non-square) forces cyclic center Q(z5), NOT biquadratic Q(sqrt(5), sqrt(-d))"),

        # Track A: SOLE SURVIVING VIABLE PICTURE (3 Non-Cyclic Escape Carriers + Betti-Rational M_D Isogeny)
        HyperEdge("E_PP_NONCYCLIC_PG2_BETTIKS",
                  ("C_H56_H59_EXOTIC_PP", "C_H67_H79_ALL_DD_WEIL", "C_H85_HASSETT_AND_Q12_ESCAPE",
                   "C_H86_H87_BETTI_KS_MD_IFF", "C_H88_H90_S6_6MODULI_O3", "C_H95_B3_NONZ5_WEIL_ISOMS",
                   "C_H100_H103_PONCELET_H5_TATE_K3", "C_H27_BRIDGES",
                   "F17_COUPLED_LOCUS_AND_KS_ALGEBRAICITY", "F1_COHOM_INST_PRYM"),
                  "T_HODGE_PP_EXOTIC", "PP_NonCyclic_Pg2_EscapeTriad_BettiKS_Picture",
                  "Non-cyclic p_g=2 escape triad (6-mod S_6, Level-2 B^3 non-Z/5Z slice, Poncelet-Humbert H_5/X_PH + Tate X_1(5) K3) + Betti M_D -> F17 + F1",
                  effort_cost=1.5),

        # Integral (Z,Z)
        HyperEdge("E_ZZ_PURE", ("C_H50_H53_FERMAT_HC4", "OBS_H53_2TORSION_ZZ"), "T_HODGE_ZZ_INTEGRAL",
                  "ZZ_Pure_Rational_Picture", "Pure Q-linear Shioda transfers", obstructed=True,
                  obstruction_reason="hodge53: 2-torsion walls on X_70^4, X_56^6, X_72^6"),
        HyperEdge("E_ZZ_LIFT", ("C_H50_H53_FERMAT_HC4", "C_H60_H98_FERMAT_GHC3_CLOSURE", "F8_INTEGRAL_TORSION_LIFT"),
                  "T_HODGE_ZZ_INTEGRAL", "ZZ_Integral_Torsion_Lift_Picture",
                  "Explicit integral cycle / Brauer-Voisin test F8", effort_cost=2.5),

        # Track B: 1 PRUNED (Shioda-Inose) + 1 VIABLE (m<=30 Closure + HasDerivAt J3 Dominance + K3 Walls F10)
        HyperEdge("E_GHC3_K3_SI", ("C_H87_H92_X25_NONABELIAN_TORELLI", "C_H93_H98_X27_X28_K3_WALL_CENSUS",
                                   "OBS_H89_H97_K3_WALLS_NO_SHIODA_INOSE"),
                  "T_FERMAT_GHC3_UNCOND", "Fermat3_K3Walls_ShiodaInose_Picture",
                  "Shioda-Inose E_8^2 factorization on X_25^3 & X_27^3 K3 walls", obstructed=True,
                  obstruction_reason="hodge89-97: X_25^3 (rho=14) & ALL 4 X_27^3 walls (rho in {9,11,16}) have rho < 18"),
        HyperEdge("E_GHC3_M30", ("C_H60_H98_FERMAT_GHC3_CLOSURE", "C_H87_H92_X25_NONABELIAN_TORELLI",
                                 "C_H93_H98_X27_X28_K3_WALL_CENSUS", "F10_X25_X27_X28_NONBIRATIONAL_H3_CYCLES",
                                 "F9_FERMAT3_COHOM_STACK"),
                  "T_FERMAT_GHC3_UNCOND", "Fermat3_M30Closure_HasDerivAt_And_K3Walls_Picture",
                  "m<=24 + X_26^3 + X_30^3 (380/380) + X_28^3 (147/149) + HasDerivAt J3 dominance + X_25/X_27/X_28 K3 walls -> F10 + F9",
                  effort_cost=1.8),
    ]
    for e in edges:
        eng.add_edge(e)
    return eng


def save_dashboard(eng: CertificateGraphEngine, out_png: str = "cert_hypergraph_v10_dashboard.png"):
    plt.rcParams.update({
        "figure.facecolor": "#070b16", "axes.facecolor": "#0f172a", "axes.edgecolor": "#334155",
        "axes.labelcolor": "#e2e8f0", "xtick.color": "#cbd5e1", "ytick.color": "#cbd5e1",
        "text.color": "#f8fafc", "grid.color": "#1e293b", "grid.alpha": 0.55,
    })
    fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(16.0, 10.6), dpi=165)
    fig.suptitle(
        "RationalHodge Master Certificate Atlas v10 (hodge2 .. hodge103)\n"
        "21 Geometric Carriers  |  11 Track A No-Go Theorems + 3 Non-Cyclic Escape Carriers  |  "
        "X_26^3 & X_30^3 100% Closed  |  Sigmoid Hunter 2.0 + Poncelet Tate X_1(5) K3",
        fontsize=11.8, fontweight="bold", y=0.975,
    )

    # Panel 1: Picture Pruning Ledger
    cats = ["Track A\n(Exotic Weil HC)", "Track B\n(Fermat X_m^3 GHC)", "Integral (Z,Z)\nHodge Cycles"]
    pruned = [11, 1, 1]
    viable = [1, 1, 1]
    x = np.arange(len(cats))
    ax1.bar(x, pruned, width=0.48, color="#f43f5e", label="Certified PRUNED Pictures (Lean Obstructions)")
    ax1.bar(x, viable, width=0.48, bottom=pruned, color="#10b981", label="Surviving VIABLE Frontier Pictures")
    for i in range(len(cats)):
        ax1.text(x[i], pruned[i] / 2, f"{pruned[i]} pruned", ha="center", va="center", fontweight="bold", color="white")
        ax1.text(x[i], pruned[i] + viable[i] + 0.25, f"{viable[i]} viable", ha="center", va="bottom", fontweight="bold", color="#34d399")
    ax1.set_xticks(x); ax1.set_xticklabels(cats)
    ax1.set_ylim(0, 14)
    ax1.set_ylabel("Certified Pictures")
    ax1.set_title("1. Certificate Hypergraph v10: Picture Pruning Ledger", fontweight="bold", fontsize=10.3)
    ax1.grid(True, axis="y"); ax1.legend(facecolor="#0b1020", edgecolor="#334155", fontsize=8.3)

    # Panel 2: 21 Geometric Carriers by Class
    status_labels = [
        "Track A Viable Escapes\n(S_6, B^3 slice, H_5/X_PH)",
        "Track B K3 Wall / Modular\n(X_25, X_27, X_28, X_1(5))",
        "Certified Obstructed\n/ Ceiling Pruned",
        "Classical Cores &\nSigmoid Hunter 2.0",
    ]
    c_esc = sum(1 for c in eng.carrier_atlas if "VIABLE ESCAPE" in c.traversal_class)
    c_k3w = sum(1 for c in eng.carrier_atlas if any(k in c.carrier_id for k in ("X25", "X27", "X28", "X15", "ZRED")))
    c_obs = sum(1 for c in eng.carrier_atlas if any(k in c.traversal_class for k in ("OBSTRUCTED", "CEILING", "BETTI SPLIT")))
    c_oth = len(eng.carrier_atlas) - (c_esc + c_k3w + c_obs)
    counts = [c_esc, c_k3w, c_obs, c_oth]
    colors_r = ["#10b981", "#fbbf24", "#f43f5e", "#38bdf8"]
    y2 = np.arange(len(status_labels))
    bars = ax2.barh(y2, counts, height=0.55, color=colors_r)
    for b, cnt in zip(bars, counts):
        ax2.text(cnt + 0.15, b.get_y() + b.get_height() / 2, str(cnt), va="center", fontweight="bold", color="#f8fafc")
    ax2.set_yticks(y2); ax2.set_yticklabels(status_labels, fontsize=8.8)
    ax2.invert_yaxis()
    ax2.set_xlim(0, max(counts) + 2)
    ax2.set_xlabel("Certified Geometric Carriers (21 Total)")
    ax2.set_title("2. Geometric Carrier Atlas (hodge8 .. hodge103)", fontweight="bold", fontsize=10.3)
    ax2.grid(True, axis="x")

    # Panel 3: Track B Fermat Threefold X_m^3 Closure Frontier (m <= 24, 25, 26, 27, 28, 30)
    degs = ["m ≤ 24\n(22/22)", "X_25^3\n(1 K3 wall)", "X_26^3\n(CLOSED)", "X_27^3\n(4 K3 walls)", "X_28^3\n(2 K3 walls)", "X_30^3\n(380/380)"]
    pcts = [100.0, 97.6, 100.0, 95.8, 98.7, 100.0]
    cols_b = ["#10b981" if p == 100.0 else "#fbbf24" for p in pcts]
    x3 = np.arange(len(degs))
    b3 = ax3.bar(x3, pcts, width=0.54, color=cols_b, edgecolor="#0f172a")
    for b, p in zip(b3, pcts):
        ax3.text(b.get_x() + b.get_width() / 2, p + 0.4, f"{p:.1f}%", ha="center", va="bottom", fontweight="bold", fontsize=8.6)
    ax3.set_xticks(x3); ax3.set_xticklabels(degs, fontsize=8.4)
    ax3.set_ylim(90, 102.5)
    ax3.set_ylabel("Coniveau-1 Orbits Closed (%)")
    ax3.set_title("3. Track B Fermat Threefold GHC Closure Frontier (m ≤ 30)", fontweight="bold", fontsize=10.3)
    ax3.grid(True, axis="y")

    # Panel 4: Milestone Completion Status Across Archive (M0.1 .. M3.2)
    m_counts = [
        sum(1 for m in eng.milestones if m.status == "DONE"),
        sum(1 for m in eng.milestones if m.status == "PARTIAL"),
        sum(1 for m in eng.milestones if m.status == "OPEN"),
    ]
    m_lbls = [f"DONE\n({m_counts[0]})", f"PARTIAL\n({m_counts[1]})", f"OPEN BOSSES\n({m_counts[2]})"]
    m_cols = ["#10b981", "#fbbf24", "#f43f5e"]
    x4 = np.arange(3)
    b4 = ax4.bar(x4, m_counts, width=0.50, color=m_cols)
    for b, cnt in zip(b4, m_counts):
        ax4.text(b.get_x() + b.get_width() / 2, cnt + 0.15, str(cnt), ha="center", va="bottom", fontweight="bold", fontsize=10)
    ax4.set_xticks(x4); ax4.set_xticklabels(m_lbls, fontsize=9.2)
    ax4.set_ylim(0, max(m_counts) + 2)
    ax4.set_ylabel("Milestone Count (13 Total)")
    ax4.set_title("4. Dual-Track + Analytic Milestone Progress (M0.1 .. M3.2)", fontweight="bold", fontsize=10.3)
    ax4.grid(True, axis="y")

    plt.tight_layout(rect=[0.01, 0.01, 0.99, 0.925], w_pad=2.2, h_pad=2.4)
    plt.savefig(out_png, dpi=165, facecolor=fig.get_facecolor())
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description="hodge2..hodge103 Master Certificate Hypergraph, Carrier Atlas & Milestone Engine")
    parser.add_argument("--target", default="T_HODGE_PP_EXOTIC")
    parser.add_argument("--max-jump", type=int, default=0)
    parser.add_argument("--export-json", default="cert_hypergraph_v10_report.json")
    parser.add_argument("--export-png", default="cert_hypergraph_v10_dashboard.png")
    args = parser.parse_args()

    eng = build_hodge_hypergraph()
    scanned = eng.scan_lean_files()
    print(f"[cert_graph_engine10] Loaded {len(eng.nodes)} nodes, {len(eng.edges)} hyperedges, "
          f"{len(eng.carrier_atlas)} geometric carriers, {len(eng.fermat_inf_atlas)} Fermat infinite classes, "
          f"{len(eng.milestones)} milestones, {len(scanned)} local hodge*.lean files.")

    print("\n=== 1. GEOMETRIC CARRIER INFINITY & TRAVERSAL ATLAS (hodge8..hodge103) ===")
    for c in eng.carrier_atlas:
        print(f"  {c.carrier_id:27s} | h_top={c.h_pq_top} alg={c.alg_rank:2d} T={c.trans_rank:2d} | "
              f"{c.traversal_class:45s} | h_ent>={c.entropy_lb:.4f}")

    print("\n=== 2. DUAL-TRACK + ANALYTIC MILESTONE TRACKER (M0.1..M3.2) ===")
    for m in eng.milestones:
        print(f"  [{m.status:7s}] {m.milestone_id} ({m.track:7s}) | {m.deliverables:37s} | {m.summary}")

    pivots = {
        "T_SIGMOID_HUNTER_2_0": ["Core"],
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
            "PP_Universal_Cyclic_Z5Aut_Picture",
            "PP_NonCyclic_Pg2_EscapeTriad_BettiKS_Picture",
        ],
        "T_HODGE_ZZ_INTEGRAL": ["ZZ_Pure_Rational_Picture", "ZZ_Integral_Torsion_Lift_Picture"],
        "T_FERMAT_GHC3_UNCOND": [
            "Fermat3_K3Walls_ShiodaInose_Picture",
            "Fermat3_M30Closure_HasDerivAt_And_K3Walls_Picture",
        ],
    }
    print(f"\n=== 3. AUTOMATIC PICTURE PIVOTING (hodge2..hodge103, max_jump={args.max_jump}) ===")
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
            print(f"    [{tag:6s}] {r['picture']:48s} | missing={r.get('missing_frontier', [])}{reason}")

    base_res = eng.dijkstra_hypergraph(args.target, max_jump=args.max_jump)
    print(f"\n=== 4. MINIMAL MISSING FRONTIER FOR `{args.target}` ===")
    print(f"  Missing Frontier: {base_res.get('missing_frontier', [])}")

    save_dashboard(eng, args.export_png)
    with open(args.export_json, "w", encoding="utf-8") as f:
        json.dump({
            "archive_span": "hodge2..hodge103",
            "geometric_carrier_atlas": [asdict(c) for c in eng.carrier_atlas],
            "fermat_infinite_class_atlas": [asdict(fc) for fc in eng.fermat_inf_atlas],
            "milestones": [asdict(m) for m in eng.milestones],
            "picture_pivots": pivot_report,
            "target_reconstruction": base_res,
        }, f, indent=2)
    print(f"[OK] Exported {args.export_json} and {args.export_png}")


if __name__ == "__main__":
    main()
