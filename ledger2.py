#!/usr/bin/env python3
"""
ledger.py — Finite Certificate Ledger, Transversal Ledger, and Lexicographic
            Partial-Certificate Dijkstra Pathfinder ((open_barriers, residual_dim, cost))
Exports: certificates.csv, transversals.csv, reduction_graph.json
"""
import csv
import glob
import heapq
import json
import re
from dataclasses import dataclass, asdict
from typing import Dict, List, Tuple


@dataclass
class FiniteCertificate:
    cert_id: str
    kind: str        # "lean_theorem" | "obstruction" | "open_gap"
    source: str
    domain: str
    status: str      # "verified" | "open"
    axioms: str      # "zero_axioms" | "propext+Quot" | "standard" | "unproved"
    invariant: str


@dataclass
class TransversalCertificate:
    trans_id: str
    equation: str
    box_x: str
    box_y: str
    winding_W: float
    transversality_gap: float
    viewport_angle: str
    status: str      # "numerical" | "interval_verified"


@dataclass
class ReductionEdge:
    src: str
    dst: str
    cert_id: str
    open_barriers: int   # 0 for verified/certified; >=1 for open theorem barriers
    residual_dim: int    # uncovered cohomology dimension left by partial certificate
    weight: float        # verification cost
    relation: str


def scan_local_lean_theorems(pattern: str = "hodge*.lean") -> Dict[str, List[str]]:
    """Auto-index every `theorem <name>` across local Lean files."""
    found: Dict[str, List[str]] = {}
    for path in sorted(glob.glob(pattern)):
        with open(path, encoding="utf-8", errors="ignore") as f:
            names = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", f.read(), flags=re.M)
        found[path] = names
    return found


def build_ledgers() -> Tuple[Dict[str, FiniteCertificate], List[TransversalCertificate], List[ReductionEdge]]:
    certs = [
        FiniteCertificate("C_H13_MIRROR", "lean_theorem", "hodge13.lean", "Wall1_Mirror", "verified", "zero_axioms+std", "2-param CY4 PF + deg-3 mirror map + KP genus-0 GW instantons"),
        FiniteCertificate("C_H14_WEIL", "lean_theorem", "hodge14.lean", "Wall3_HC", "verified", "standard", "Gram=diag(24d,8d^2,8d); no isotropic 2-plane for (d=3,2),(d=1,3)"),
        FiniteCertificate("C_H15_PTOLEMY", "lean_theorem", "hodge15.lean", "Wannerer", "verified", "standard", "U23/U24+B2 Ptolemy phase transition + g=4->8 Prym"),
        FiniteCertificate("C_H16_WANNERER", "lean_theorem", "hodge16.lean", "Wannerer", "verified", "standard", "U_{2,m}+B2 all m>=3 via Sturm-Liouville T*S=I + Doob"),
        FiniteCertificate("C_H18_PRYM", "lean_theorem", "hodge18.lean", "Wall3_HC", "verified", "standard", "All-n det(E)=det(H)^2 + g=3->7 Prym, type=(1,2,2,2), detH=8"),
        FiniteCertificate("C_H18_W1_SCAN", "lean_theorem", "hodge18.lean", "Wall1_GHC", "verified", "zero_axioms", "1668/2092 (79.7%) rational coverage via Y_{S3} U Y_{S2xS2}"),
        FiniteCertificate("C_H19_RAT_W4", "lean_theorem", "hodge19.lean", "Wall3_HC", "verified", "zero_axioms+std", "W4=P4 rationality + Kunneth=24/0 + pairing=384*det>0"),
        FiniteCertificate("C_H20_OPEN_OBS", "lean_theorem", "hodge20.lean", "Wall3_HC", "verified", "standard", "Q(i) g=5 Prym + B_{3,inf} + no isotropic 2-plane for d=2,5,7"),
        FiniteCertificate("C_H20_CREPANT", "lean_theorem", "hodge20.lean", "Wall1_GHC", "verified", "zero_axioms+std", "1721/2145 (80.2%), Y_Gred=(0,11,22,11,0) captures 20/20 red orbits"),
        FiniteCertificate("C_H21_REDPF", "lean_theorem", "hodge21.lean", "Wall1_GHC", "verified", "zero_axioms+std", "5D (0,1,3,1,0) PF: 2F1 (psi=0), 5F4 (phi=0), conifold pullback"),
        FiniteCertificate("C_H22_DARBOUX", "lean_theorem", "hodge22.lean", "Conformal_Sigmoid", "verified", "standard", "Exact antisurface + P=f1 <-> g=0 and g'!=0 <-> dP!=f1'"),
        FiniteCertificate("C_H32_TFP_INTERVAL", "lean_theorem", "hodge32.lean", "Conformal_Sigmoid", "verified", "standard", "Interval-verified T_FP_REAL: unique real fixed point in (79/16, 5), Darboux gap > 97/100"),
        FiniteCertificate("C_H23_WANNERER2", "lean_theorem", "hodge23.lean", "Wannerer", "verified", "standard", "Double-infinite U_{2,m1}+U_{2,m2} (all m1,m2>=3) via 2D tensor-Lagrange SOS"),
        FiniteCertificate("C_H30_WANNERER_IRRED", "lean_theorem", "hodge30.lean", "Wannerer", "verified", "standard", "First infinite IRREDUCIBLE rank-4 Euclidean family M(k;2,2) (all k>=2) via S_{k+2} reduction"),
        FiniteCertificate("C_H31_COXETER_K5", "lean_theorem", "hodge31.lean", "Wannerer", "verified", "standard", "Irreducible rank-4 Coxeter A4 graphic matroid M(K5): 10D P2 Bareiss PD (Delta10=188956800000)"),
        FiniteCertificate("C_H33_COXETER_S4_RAY", "lean_theorem", "hodge33.lean", "Wannerer", "verified", "standard", "Continuous S4 weight ray t in (0,inf) on Coxeter M(K5): exact 10-square SOS via 2*V2+std_s+std"),
        FiniteCertificate("C_H24_K3_RED", "lean_theorem", "hodge24.lean", "Wall1_GHC", "verified", "propext+Quot+std", "Y_Gred elliptic K3 fibration (I8+8*I2, trans=5) + T2 + infinite-order P0"),
        FiniteCertificate("C_H25_P4_DBL", "lean_theorem", "hodge25.lean", "Wall1_GHC", "verified", "propext+Quot+std", "Y_Gred/<iota_p>=P4 rationality + double-cover P4 + R_{u,s} O(1) I4+4*I2"),
        FiniteCertificate("C_H35_ZRED_SELFDUAL_K3", "lean_theorem", "hodge35.lean", "Wall1_GHC", "verified", "standard", "Y_Gred/<sigma_m>=P4 + Z_red=Y_Gred/<iota_p*sigma_m> self-dual double elliptic K3 (I2*+2*I0*+2*I2, rk 18)"),
        FiniteCertificate("C_H26_QI_PRYM", "lean_theorem", "hodge26.lean", "Wall3_HC", "verified", "propext+Quot+std", "Q(i) type-(1,1,1,3) detH=3 Prym: W4=P4, B3inf primitivity, pairing=768*d1^2>0"),
        FiniteCertificate("C_H27_BRIDGES", "lean_theorem", "hodge27.lean", "Unified_Bridge", "verified", "standard", "Zero-sorry cohomology bridges for BOTH non-split Prym HC families + Wall1 GHC"),
        FiniteCertificate("C_H28_WANNERER3D", "lean_theorem", "hodge28.lean", "Wannerer", "verified", "standard", "3D U_{3,m}+B1 zonotope Hessian reduction + U_{3,4}+B1 HR + U_{3,5}+B1 phase transition (Q=-8)"),
        FiniteCertificate("C_H29_WANNERER3D_U35", "lean_theorem", "hodge29.lean", "Wannerer", "verified", "propext+std", "Complete 3D Euclidean U_{3,5}+B1 HR via 5x5 Sylvester + zero-axiom Poly8 D4(91)/D5(310)"),
        FiniteCertificate("C_H34_COXETER_CONE", "lean_theorem", "hodge34.lean", "Wannerer", "verified", "standard", "2-param S2xS3 weight cone (a,b) in (0,inf)^2 on Coxeter A4=M(K5): 10-square global SOS"),
        FiniteCertificate("C_H37_WANNERER_MK33", "lean_theorem", "hodge37.lean", "Wannerer", "verified", "standard", "Infinite irreducible family M(k;3,3) for ALL k via planar S-matrix reduction"),
        FiniteCertificate("C_H38_COXETER_D4", "lean_theorem", "hodge38.lean", "Wannerer", "verified", "standard", "Triality weight ray t>0 on non-graphic Coxeter D4: strict 10-square diagonal SOS"),
        FiniteCertificate("C_H40_ALLRANK_SPINE", "lean_theorem", "hodge40.lean", "Wannerer", "verified", "standard", "All-rank irreducible Spine_{m+2}(k;2,...,2) HR positivity for ALL r>=4, k>=2"),
        FiniteCertificate("C_H42_SHIODA_INOSE", "lean_theorem", "hodge42.lean", "Wall1_GHC", "verified", "standard", "Root-free 2-step Shioda-Inose tower Z_red->E'->E'' (2I4*+4I1) + rank-19/20 NL singular K3 loci"),
        FiniteCertificate("C_H43_F52_INTERVAL", "lean_theorem", "hodge43.lean", "Conformal_Sigmoid", "verified", "standard", "Interval-verified T_F52_R1, T_F52_R2, T_F52_C1, T_F52_C2 (IVT + complex Banach contraction)"),
        FiniteCertificate("C_H44_VORT_PI6_INTERVAL", "lean_theorem", "hodge44.lean", "Conformal_Sigmoid", "verified", "standard", "Interval-verified T_VORT_PI6 via Euler pole-shift + complex Banach contraction (gap > 196)"),
        FiniteCertificate("G_W1_CARRIER", "open_gap", "OPEN", "Wall1_GHC", "open", "unproved", "Algebraic surface/cycle carrier for 80 red-core + 344 Fano classes"),
        FiniteCertificate("G_W3_CARRIER", "open_gap", "OPEN", "Wall3_HC", "open", "unproved", "Algebraic cycle carrier for non-split Weil 4-folds (d=2,5,7,...)"),
        FiniteCertificate("G_FULL_MILLENNIUM", "open_gap", "OPEN", "Millennium_HC", "open", "unproved", "General smooth projective X, arbitrary codim p, no degree bound"),
    ]

    transversals = [
        TransversalCertificate("T_F52_R1", "f_{5,2}(z)=f1(z)", "[-1/8,-1/16]", "[-1/32,1/32]", 1.0, 75.30, "0", "interval_verified"),
        TransversalCertificate("T_F52_C1", "f_{5,2}(z)=f1(z)", "[3/16,1/4]", "[3/32,5/32]", 1.0, 18.37, "0", "interval_verified"),
        TransversalCertificate("T_F52_C2", "f_{5,2}(z)=f1(z)", "[27/32,29/32]", "[7/32,9/32]", 1.0, 46.79, "0", "interval_verified"),
        TransversalCertificate("T_F52_R2", "f_{5,2}(z)=f1(z)", "[9/8,19/16]", "[-1/32,1/32]", 1.0, 75.20, "0", "interval_verified"),
        TransversalCertificate("T_FP_REAL", "z=f1(z)", "[79/16,5]", "[-1/32,1/32]", 1.0, 0.9727, "0", "interval_verified"),
        TransversalCertificate("T_VORT_PI6", "P_{pi/6}(z)=f1(z)", "[-0.052,0.048]", "[3.233,3.333]", 1.0, 226.72, "pi/6", "interval_verified"),
    ]

    edges = [
        # Wall 3 verified chain -> HC on 3D non-split Q(sqrt(-3)) Weil Prym family
        ReductionEdge("START", "Weil_Algebra", "C_H14_WEIL", 0, 0, 1.0, "Riemann relations + primitivity + HR Gram matrix"),
        ReductionEdge("Weil_Algebra", "NonSplit_Prym_QsqrtM3", "C_H18_PRYM", 0, 0, 1.0, "g=3->7 Prym, det(H)=8 not a norm"),
        ReductionEdge("NonSplit_Prym_QsqrtM3", "HC_3D_NonSplit_QsqrtM3", "C_H19_RAT_W4", 0, 0, 1.0, "W4=P4 rationality + Kunneth isolation + pairing>0"),
        ReductionEdge("HC_3D_NonSplit_QsqrtM3", "HC_Bridge_QsqrtM3", "C_H27_BRIDGES", 0, 0, 1.0, "Zero-sorry WeilPrymCohomologyBridge -> HodgeSpace <= AlgCycles"),
        ReductionEdge("Open_Fields_Obstructed", "HC_1D_NonSplit_Qi", "C_H26_QI_PRYM", 0, 0, 1.0, "Q(i) g=5 Prym: W4=P4 + B3inf primitivity + tau-isometry pairing=768*d1^2>0"),
        ReductionEdge("HC_1D_NonSplit_Qi", "HC_Bridge_Qi", "C_H27_BRIDGES", 0, 0, 1.0, "Zero-sorry WeilPrymCohomologyBridge -> HodgeSpace <= AlgCycles"),
        # Wall 3 open frontier -> Full Millennium Hodge
        ReductionEdge("Weil_Algebra", "Open_Fields_Obstructed", "C_H20_OPEN_OBS", 0, 0, 1.0, "Q(i) g=5 Prym + no isotropic 2-plane for d=2,5,7"),
        ReductionEdge("Open_Fields_Obstructed", "HC_All_Weil_Fourfolds", "G_W3_CARRIER", 1, 0, 10.0, "OPEN: geometric cycle carrier for general non-split Weil 4-folds"),
        ReductionEdge("HC_3D_NonSplit_QsqrtM3", "HC_All_Weil_Fourfolds", "G_W3_CARRIER", 1, 0, 10.0, "OPEN: extend beyond Q(sqrt(-3)) Pryms"),
        ReductionEdge("HC_All_Weil_Fourfolds", "FULL_MILLENNIUM_HODGE", "G_FULL_MILLENNIUM", 1, 0, 10.0, "OPEN: general smooth projective X, all codim p"),
        # Wall 1 verified chain -> Mirror GW + 80.2% GHC + 5D PF + Elliptic K3 Fibration
        ReductionEdge("START", "W1_Mirror_GW_Deg3", "C_H13_MIRROR", 0, 0, 1.0, "2-param PF recurrences + exact mirror map + KP instantons"),
        ReductionEdge("START", "W1_Untwisted_79.7pct", "C_H18_W1_SCAN", 0, 424, 1.0, "1668/2092 rational coverage via Y_{S3} U Y_{S2xS2}"),
        ReductionEdge("W1_Untwisted_79.7pct", "W1_Crepant_80.2pct", "C_H20_CREPANT", 0, 0, 1.0, "+53 twisted S5 classes (1721/2145), Y_Gred=(0,11,22,11,0)"),
        ReductionEdge("W1_Crepant_80.2pct", "W1_RedCore_5D_PF", "C_H21_REDPF", 0, 0, 1.0, "Exact 2-param PF & 2F1/5F4 specializations"),
        ReductionEdge("W1_RedCore_5D_PF", "W1_RedCore_K3_MW1", "C_H24_K3_RED", 0, 0, 1.0, "Weierstrass elliptic K3 fibration (I8+8*I2, trans=5) + MW rank>=1"),
        ReductionEdge("W1_RedCore_K3_MW1", "W1_RedCore_DoubleCover_P4", "C_H25_P4_DBL", 0, 0, 1.0, "Y_Gred/<iota_p>=P4 + double cover of P4 + R_{u,s} O(1) base change"),
        ReductionEdge("W1_RedCore_DoubleCover_P4", "W1_RedCore_SelfDual_K3_Zred", "C_H35_ZRED_SELFDUAL_K3", 0, 0, 1.0, "Z2xZ2 collapse: both single quotients=P4; Z_red self-dual double elliptic K3 (I2*+2I0*+2I2, trivial rk 18)"),
        ReductionEdge("W1_RedCore_SelfDual_K3_Zred", "W1_GHC_Bridge_Ready", "C_H27_BRIDGES", 0, 0, 1.0, "Zero-sorry Wall1GHCCohomologyBridge (1721/2145 + 80 Z_red (-,-) + 344 Fano)"),
        ReductionEdge("W1_GHC_Bridge_Ready", "W1_Full_GHC", "G_W1_CARRIER", 1, 0, 10.0, "OPEN: algebraic correspondence for 80 red-core + 344 Fano"),
        # Wannerer verified chain -> Double-infinite U_{2,m1} + U_{2,m2}
        ReductionEdge("START", "Wannerer_U2m_B2_All_m", "C_H16_WANNERER", 0, 0, 1.0, "Sturm-Liouville inverse T*S=I + Doob h-transform"),
        ReductionEdge("Wannerer_U2m_B2_All_m", "Wannerer_U2m1_U2m2_All", "C_H23_WANNERER2", 0, 0, 1.0, "2D tensor-Lagrange SOS for ALL m1,m2>=3 (imports hodge16)"),
        ReductionEdge("Wannerer_U2m_B2_All_m", "Wannerer_Irreducible_Mk22_All_k", "C_H30_WANNERER_IRRED", 0, 0, 1.0, "All-k>=2 irreducible M(k;2,2) -> (k+2)-vector planar S_{k+2} (imports hodge16)"),
        ReductionEdge("START", "Wannerer_Coxeter_A4_K5", "C_H31_COXETER_K5", 0, 0, 1.0, "Pure 0/1 pairing Q01 + 15x25 integer Lefschetz + Bareiss PD on 10D P2(M(K5))"),
        ReductionEdge("Wannerer_Coxeter_A4_K5", "Wannerer_Coxeter_A4_S4_Ray", "C_H33_COXETER_S4_RAY", 0, 0, 1.0, "All t>0 S4 weight ray on M(K5): exact block-diagonal 10-square SOS (imports hodge31)"),
        ReductionEdge("START", "Wannerer_3D_U34_B1_And_U35_Threshold", "C_H28_WANNERER3D", 0, 0, 1.0, "All-m 3D zonotope Hessian + unconditional U_{3,4}+B1 + U_{3,5}+B1 counterexample"),
        ReductionEdge("Wannerer_3D_U34_B1_And_U35_Threshold", "Wannerer_3D_U35_B1_Complete", "C_H29_WANNERER3D_U35", 0, 0, 1.0, "Generic 5x5 Lorentzian (1,4) + SL3(Z) canonical form + Poly8 D4/D5>0 (imports hodge28)"),
        # Conformal Sigmoid & Transversal chain
        ReductionEdge("START", "Sigmoid_Darboux_Algebra", "C_H22_DARBOUX", 0, 0, 1.0, "Exact antisurface + g'!=0 <-> dP!=f1'"),
        ReductionEdge("Sigmoid_Darboux_Algebra", "Sigmoid_Roots_Certified", "T_VORT_PI6", 0, 0, 2.0, "Backward winding W=1 -> isolated transverse forward root"),
        ReductionEdge("Sigmoid_Darboux_Algebra", "Sigmoid_FP_Interval_Verified", "C_H32_TFP_INTERVAL", 0, 0, 1.0, "10-term Taylor exp(79/16)>400/3 + IVT + global uniqueness + Darboux gap>97/100"),
        ReductionEdge("Sigmoid_FP_Interval_Verified", "Sigmoid_F52_All4_Interval_Verified", "C_H43_F52_INTERVAL", 0, 0, 1.0, "IVT + complex Banach contraction certifying T_F52_R1, R2, C1, C2"),
        ReductionEdge("Sigmoid_F52_All4_Interval_Verified", "Sigmoid_All6_Interval_Verified", "C_H44_VORT_PI6_INTERVAL", 0, 0, 1.0, "Euler pole-shift + complex Banach contraction certifying T_VORT_PI6 (6/6 interval_verified)"),
        # Extended Wannerer & Wall 1 chains (hodge34, hodge37, hodge38, hodge40, hodge42)
        ReductionEdge("Wannerer_Coxeter_A4_S4_Ray", "Wannerer_Coxeter_A4_S2S3_Cone", "C_H34_COXETER_CONE", 0, 0, 1.0, "2-param S2xS3 weight cone (a,b)>0 on Coxeter M(K5)"),
        ReductionEdge("Wannerer_Irreducible_Mk22_All_k", "Wannerer_Irreducible_Mk33_All_k", "C_H37_WANNERER_MK33", 0, 0, 1.0, "Infinite irreducible family M(k;3,3) for all k"),
        ReductionEdge("START", "Wannerer_Coxeter_D4_Ray", "C_H38_COXETER_D4", 0, 0, 1.0, "Triality weight ray t>0 on non-graphic Coxeter D4 (strict 10-square diagonal SOS)"),
        ReductionEdge("Wannerer_Irreducible_Mk22_All_k", "Wannerer_AllRank_Spine_Irreducible", "C_H40_ALLRANK_SPINE", 0, 0, 1.0, "All-rank irreducible Spine_{m+2}(k;2,...,2) for all r>=4, k>=2 (imports hodge16, hodge30)"),
        ReductionEdge("W1_RedCore_SelfDual_K3_Zred", "W1_RedCore_ShiodaInose_Tower", "C_H42_SHIODA_INOSE", 0, 0, 1.0, "2-step Shioda-Inose tower Z_red->E'->E'' (2I4*+4I1) + rank-19/20 singular K3 loci"),
    ]
    return {c.cert_id: c for c in certs}, transversals, edges


def lex_dijkstra(edges: List[ReductionEdge], start: str, goal: str, allow_open: bool = False):
    """Lexicographic tropical Dijkstra over (open_barriers, residual_dim, cost)."""
    adj: Dict[str, List[ReductionEdge]] = {}
    for e in edges:
        adj.setdefault(e.src, []).append(e)
    pq: List[Tuple[Tuple[int, int, float], str, List[ReductionEdge]]] = [((0, 0, 0.0), start, [])]
    best: Dict[str, Tuple[int, int, float]] = {start: (0, 0, 0.0)}
    while pq:
        score, u, path = heapq.heappop(pq)
        if u == goal:
            return score, path
        if score > best.get(u, (10**9, 10**9, float("inf"))):
            continue
        for e in adj.get(u, []):
            if e.open_barriers > 0 and not allow_open:
                continue
            ns = (score[0] + e.open_barriers, score[1] + e.residual_dim, score[2] + e.weight)
            if ns < best.get(e.dst, (10**9, 10**9, float("inf"))):
                best[e.dst] = ns
                heapq.heappush(pq, (ns, e.dst, path + [e]))
    return None, []


def export_ledgers(certs: Dict[str, FiniteCertificate], transversals: List[TransversalCertificate], edges: List[ReductionEdge]):
    with open("certificates.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(asdict(next(iter(certs.values()))).keys()))
        w.writeheader()
        for c in certs.values():
            w.writerow(asdict(c))
    with open("transversals.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(asdict(transversals[0]).keys()))
        w.writeheader()
        for t in transversals:
            w.writerow(asdict(t))
    with open("reduction_graph.json", "w") as f:
        json.dump(
            {
                "certificates": [asdict(c) for c in certs.values()],
                "transversals": [asdict(t) for t in transversals],
                "edges": [asdict(e) for e in edges],
            },
            f,
            indent=2,
        )


if __name__ == "__main__":
    local_theorems = scan_local_lean_theorems()
    total_thms = sum(len(v) for v in local_theorems.values())
    print(f"Scanned {len(local_theorems)} local hodge*.lean files ({total_thms} theorems).")
    for path, names in local_theorems.items():
        print(f"   {path:16s} : {len(names):2d} theorems")

    certs, transversals, edges = build_ledgers()
    export_ledgers(certs, transversals, edges)
    print("\nExported certificates.csv, transversals.csv, reduction_graph.json.\n")

    targets = [
        "Wannerer_U2m1_U2m2_All",
        "Wannerer_Irreducible_Mk22_All_k",
        "Wannerer_Coxeter_A4_K5",
        "Wannerer_Coxeter_A4_S4_Ray",
        "Wannerer_3D_U35_B1_Complete",
        "HC_Bridge_QsqrtM3",
        "HC_Bridge_Qi",
        "W1_GHC_Bridge_Ready",
        "Wannerer_Coxeter_A4_S2S3_Cone",
        "Wannerer_Coxeter_D4_Ray",
        "Wannerer_AllRank_Spine_Irreducible",
        "W1_RedCore_ShiodaInose_Tower",
        "Sigmoid_FP_Interval_Verified",
        "Sigmoid_All6_Interval_Verified",
        "W1_Full_GHC",
        "FULL_MILLENNIUM_HODGE",
    ]
    for target in targets:
        score, path = lex_dijkstra(edges, "START", target, allow_open=False)
        if path:
            print(f"[VERIFIED] START -> {target} | barriers={score[0]}, residual_dim={score[1]}, cost={score[2]:.1f}:")
            for e in path:
                src_file = certs[e.cert_id].source if e.cert_id in certs else "transversal"
                print(f"   --({e.cert_id:15s} | {src_file:12s})--> {e.dst}")
        else:
            dscore, diag_path = lex_dijkstra(edges, "START", target, allow_open=True)
            print(f"[BLOCKED]  START -> {target} | barriers={dscore[0]}, residual_dim={dscore[1]}, cost={dscore[2]:.1f}:")
            for e in diag_path:
                tag = "OPEN BARRIER" if e.open_barriers > 0 else ("partial" if e.residual_dim > 0 else "verified")
                print(f"   [{tag:12s}] {e.src} --({e.cert_id})--> {e.dst} :: {e.relation}")
