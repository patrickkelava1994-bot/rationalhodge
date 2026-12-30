#!/usr/bin/env python3
"""
cert_ledger.py — Finite Certificate Ledger, Transversal Ledger, and Dijkstra Pathfinder
Exports: certificates.csv, transversals.csv, reduction_graph.json
"""
import csv
import glob
import heapq
import json
import re
from dataclasses import dataclass, asdict
from typing import Dict, List, Optional, Tuple


@dataclass
class FiniteCertificate:
    cert_id: str
    kind: str        # "lean_theorem" | "obstruction" | "open_gap"
    source: str
    domain: str
    status: str      # "verified" | "open"
    axioms: str      # "zero_axioms" | "standard" | "unproved"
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
    weight: float    # finite for verified/numerical; float("inf") for open barriers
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
        FiniteCertificate("C_H14_WEIL", "lean_theorem", "hodge14.lean", "Wall3_HC", "verified", "standard", "Gram=diag(24d,8d^2,8d)"),
        FiniteCertificate("C_H15_PTOLEMY", "lean_theorem", "hodge15.lean", "Wannerer", "verified", "standard", "U23/U24+B2 Ptolemy phase transition"),
        FiniteCertificate("C_H16_WANNERER", "lean_theorem", "hodge16.lean", "Wannerer", "verified", "standard", "U_{2,m}+B2 all m>=3"),
        FiniteCertificate("C_H18_PRYM", "lean_theorem", "hodge18.lean", "Wall3_HC", "verified", "standard", "g=3->7 Prym, type=(1,2,2,2), detH=8"),
        FiniteCertificate("C_H18_W1_SCAN", "lean_theorem", "hodge18.lean", "Wall1_GHC", "verified", "zero_axioms", "1668/2092 (79.7%) rational coverage"),
        FiniteCertificate("C_H19_RAT_W4", "lean_theorem", "hodge19.lean", "Wall3_HC", "verified", "zero_axioms+std", "W4=P4, Kunneth=24/0, pairing=384*det>0"),
        FiniteCertificate("C_H20_OPEN_OBS", "lean_theorem", "hodge20.lean", "Wall3_HC", "verified", "standard", "No isotropic 2-plane for d=2,5,7"),
        FiniteCertificate("C_H20_CREPANT", "lean_theorem", "hodge20.lean", "Wall1_GHC", "verified", "zero_axioms+std", "1721/2145 (80.2%), Y_Gred=(0,11,22,11,0)"),
        FiniteCertificate("C_H21_REDPF", "lean_theorem", "hodge21.lean", "Wall1_GHC", "verified", "zero_axioms+std", "5D (0,1,3,1,0) PF: 2F1 (psi=0), 5F4 (phi=0)"),
        FiniteCertificate("C_H22_DARBOUX", "lean_theorem", "hodge22.lean", "Conformal_Sigmoid", "verified", "standard", "P=f1 <-> g=0 and g'!=0 <-> dP!=f1'"),
        FiniteCertificate("G_W1_CARRIER", "open_gap", "OPEN", "Wall1_GHC", "open", "unproved", "Algebraic surface correspondence for 5D motive + 344 Fano"),
        FiniteCertificate("G_W3_CARRIER", "open_gap", "OPEN", "Wall3_HC", "open", "unproved", "Algebraic cycle carrier for non-split Weil 4-folds (d=2,5,7,...)"),
        FiniteCertificate("G_FULL_MILLENNIUM", "open_gap", "OPEN", "Millennium_HC", "open", "unproved", "General smooth projective X, arbitrary codim p, no degree bound"),
    ]

    transversals = [
        TransversalCertificate("T_F52_R1", "f_{5,2}(z)=f1(z)", "[-1/8,-1/16]", "[-1/32,1/32]", 1.0, 75.30, "0", "numerical"),
        TransversalCertificate("T_F52_C1", "f_{5,2}(z)=f1(z)", "[3/16,1/4]", "[3/32,5/32]", 1.0, 18.37, "0", "numerical"),
        TransversalCertificate("T_F52_C2", "f_{5,2}(z)=f1(z)", "[27/32,29/32]", "[7/32,9/32]", 1.0, 46.79, "0", "numerical"),
        TransversalCertificate("T_F52_R2", "f_{5,2}(z)=f1(z)", "[9/8,19/16]", "[-1/32,1/32]", 1.0, 75.20, "0", "numerical"),
        TransversalCertificate("T_FP_REAL", "z=f1(z)", "[79/16,5]", "[-1/32,1/32]", 1.0, 0.9727, "0", "numerical"),
        TransversalCertificate("T_VORT_PI6", "P_{pi/6}(z)=f1(z)", "[-0.052,0.048]", "[3.233,3.333]", 1.0, 226.72, "pi/6", "numerical"),
    ]

    edges = [
        # Wall 3 verified chain -> HC on 3D non-split Q(sqrt(-3)) Weil Prym family
        ReductionEdge("START", "Weil_Algebra", "C_H14_WEIL", 1.0, "Riemann relations + primitivity + HR Gram matrix"),
        ReductionEdge("Weil_Algebra", "NonSplit_Prym_QsqrtM3", "C_H18_PRYM", 1.0, "g=3->7 Prym, det(H)=8 not a norm"),
        ReductionEdge("NonSplit_Prym_QsqrtM3", "HC_3D_NonSplit_QsqrtM3", "C_H19_RAT_W4", 1.0, "W4=P4 rationality + Kunneth isolation + pairing>0"),
        # Wall 3 open frontier -> Full Millennium Hodge
        ReductionEdge("Weil_Algebra", "Open_Fields_Obstructed", "C_H20_OPEN_OBS", 1.0, "No isotropic 2-plane for d=2,5,7"),
        ReductionEdge("Open_Fields_Obstructed", "HC_All_Weil_Fourfolds", "G_W3_CARRIER", float("inf"), "OPEN: geometric cycle carrier for general non-split Weil 4-folds"),
        ReductionEdge("HC_3D_NonSplit_QsqrtM3", "HC_All_Weil_Fourfolds", "G_W3_CARRIER", float("inf"), "OPEN: extend beyond Q(sqrt(-3)) Pryms"),
        ReductionEdge("HC_All_Weil_Fourfolds", "FULL_MILLENNIUM_HODGE", "G_FULL_MILLENNIUM", float("inf"), "OPEN: general smooth projective X, all codim p"),
        # Wall 1 verified chain -> 80.2% GHC + 5D red-core PF
        ReductionEdge("START", "W1_Untwisted_79.7pct", "C_H18_W1_SCAN", 1.0, "1668/2092 rational coverage via Y_{S3} U Y_{S2xS2}"),
        ReductionEdge("W1_Untwisted_79.7pct", "W1_Crepant_80.2pct", "C_H20_CREPANT", 1.0, "+53 twisted S5 classes, Y_Gred=(0,11,22,11,0)"),
        ReductionEdge("W1_Crepant_80.2pct", "W1_RedCore_5D_PF", "C_H21_REDPF", 1.0, "Exact 2-param PF & 2F1/5F4 specializations"),
        ReductionEdge("W1_RedCore_5D_PF", "W1_Full_GHC", "G_W1_CARRIER", float("inf"), "OPEN: algebraic correspondence for 5D motive + 344 Fano"),
        # Wannerer & Conformal Sigmoid chains
        ReductionEdge("START", "Wannerer_U2m_B2_All_m", "C_H16_WANNERER", 1.0, "Discrete Sturm-Liouville inverse + Doob transform"),
        ReductionEdge("START", "Sigmoid_Darboux_Algebra", "C_H22_DARBOUX", 1.0, "Exact antisurface + g'!=0 <-> dP!=f1'"),
        ReductionEdge("Sigmoid_Darboux_Algebra", "Sigmoid_Roots_Certified", "T_VORT_PI6", 2.0, "Backward winding W=1 -> isolated transverse forward root"),
    ]
    return {c.cert_id: c for c in certs}, transversals, edges


def dijkstra(edges: List[ReductionEdge], start: str, goal: str, allow_open: bool = False):
    adj: Dict[str, List[ReductionEdge]] = {}
    for e in edges:
        adj.setdefault(e.src, []).append(e)
    pq: List[Tuple[float, str, List[ReductionEdge]]] = [(0.0, start, [])]
    best: Dict[str, float] = {start: 0.0}
    while pq:
        cost, u, path = heapq.heappop(pq)
        if u == goal:
            return cost, path
        if cost > best.get(u, float("inf")):
            continue
        for e in adj.get(u, []):
            w = e.weight
            if w == float("inf"):
                if not allow_open:
                    continue
                w = 1e6
            nc = cost + w
            if nc < best.get(e.dst, float("inf")):
                best[e.dst] = nc
                heapq.heappush(pq, (nc, e.dst, path + [e]))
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
                "edges": [
                    {**asdict(e), "weight": "INF" if e.weight == float("inf") else e.weight}
                    for e in edges
                ],
            },
            f,
            indent=2,
        )


if __name__ == "__main__":
    local_theorems = scan_local_lean_theorems()
    total_thms = sum(len(v) for v in local_theorems.values())
    print(f"Scanned {len(local_theorems)} local hodge*.lean files ({total_thms} theorems).")

    certs, transversals, edges = build_ledgers()
    export_ledgers(certs, transversals, edges)
    print("Exported certificates.csv, transversals.csv, reduction_graph.json.\n")

    for target in ["HC_3D_NonSplit_QsqrtM3", "W1_RedCore_5D_PF", "W1_Full_GHC", "FULL_MILLENNIUM_HODGE"]:
        cost, path = dijkstra(edges, "START", target, allow_open=False)
        if path:
            print(f"[VERIFIED] START -> {target} (cost={cost:.1f}):")
            for e in path:
                print(f"   --({e.cert_id} | {certs[e.cert_id].source})--> {e.dst}")
        else:
            _, diag_path = dijkstra(edges, "START", target, allow_open=True)
            barriers = [e for e in diag_path if e.weight == float("inf")]
            print(f"[BLOCKED]  START -> {target} | Minimum open barriers = {len(barriers)}:")
            for e in diag_path:
                tag = "OPEN BARRIER" if e.weight == float("inf") else "verified"
                print(f"   [{tag:12s}] {e.src} --({e.cert_id})--> {e.dst} :: {e.relation}")
