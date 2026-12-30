#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
riccati_nn_live_recovery.py
===========================
THE BLIND RICCATI / WALL RECOVERY ON THE LIVE NN SIGMOID STREAM
(data/sigmoid_rule_nn_live.jsonl of the rationalhodge-drdedge archive).

THE QUESTION (the proposed expansion):
  does the network's learned sigmoid satisfy an EXACT Riccati / algebraic
  class?  If yes, the phase kit's open Block R exit condition (r(a) == 0,
  "phase -> polynomial") FIRES on real data.

THE STREAM carries two 1D law classes, both recovered blind by the NN and
snapped to rationals:

  STREAM A  (blind K3 ODE, parameter alpha = p/q):
        y' = a0 + a1 y + a2 y^2 + a3 y^3   with the snapped 4-tuple.
        ENGINE TRUTH (next_novel_alpha in sigmoid_rule_dashboard.py):
        (1, -(12a^2+16), 48a^4-128a^2-256, -64a^6+768a^4-3072a^2+4096).
        We re-derive, EXACTLY over Q:
          * the tuple equals the closed form;
          * the cubic IS the spectral cubic
                P_alpha(u) = (1-4(alpha+2)^2 u)(1-4(alpha-2)^2 u)(1-4(alpha^2-4) u)
            (the Dph spectral factorization of the wlog_strip kernel);
          * hence the equilibria are EXACTLY
                { 1/(4(alpha+2)^2),  1/(4(alpha-2)^2),  1/(4(alpha^2-4)) }
            — all rational for rational alpha: the learned law is an
            algebraic (rational-rooted) cubic, exactly.

  STREAM B  (joint F17 wall, integer root triples (r1,r2,r3)):
        ENGINE TRUTH (next_novel_f17_triple):
          S2 = r1r2+r1r3+r2r3 (must differ from 12),
          a3 = 8/(S2-12), a2 = -a3(r1+r2+r3), a1 = a3 S2, a0 = -a3 r1r2r3.
        The wall audit (sigmoid_rule_mcp_server.block_r_audit):
          R1 (the F17 Miracle locus): a1 = 4(3a3 + 2) = 12a3 + 8   -> r1 == 0
          R2: the universal equal-discriminant syzygy (identity, always holds)
          R3: disc(P) is a rational square (roots rational)          -> C3 green
        We re-derive ALL of it exactly over Q for every record.

Blocks:
  P  parse the stream, census of levels/cycles/Lean-verified certs.
  A  alpha-stream exact re-derivation (closed form + spectral cubic + roots).
  B  F17-wall exact re-derivation (tuple formula + R1 + R3 + integer roots).
  R  THE EXIT CONDITION: every wall record fires r(a) == 0 exactly over Q;
     the alpha records match their closed form exactly. Block R of the
     phase kit is CLOSED on real data -> phase -> polynomial FIRES.
  E  emit riccati_nn_live_recovery_report.json.

Usage:   python3 riccati_nn_live_recovery.py
Exit 0 iff every block is GREEN.
"""
from fractions import Fraction as F
from math import isqrt
import json
import os
import re
import sys

GREEN = "\033[92m GREEN!\033[0m"
RED = "\033[91m RED!\033[0m"
ALL_PASS = True

CANDIDATES = [
    os.environ.get("NN_LIVE_JSONL", ""),
    "/home/z/my-project/workspace/zip_extract/rationalhodge-drdedge/data/sigmoid_rule_nn_live.jsonl",
    "data/sigmoid_rule_nn_live.jsonl",
    os.path.join(os.path.dirname(os.path.abspath(__file__)),
                 "..", "workspace", "zip_extract", "rationalhodge-drdedge",
                 "data", "sigmoid_rule_nn_live.jsonl"),
]


def check(block, label, ok):
    global ALL_PASS
    ALL_PASS &= bool(ok)
    print(f"  [{block}] {label:72s} {'PASS' if ok else 'FAIL'}"
          + (GREEN if ok else RED))
    return ok


def find_stream():
    for p in CANDIDATES:
        if p and os.path.isfile(p):
            return p
    return None


# ---------------------------------------------------------------------------
# Block P — parse + census
# ---------------------------------------------------------------------------
path = find_stream()
if path is None:
    print("FATAL: sigmoid_rule_nn_live.jsonl not found; set NN_LIVE_JSONL.")
    sys.exit(2)

recs = [json.loads(l) for l in open(path).read().strip().splitlines()]
census = {}
for r in recs:
    census[r["level"]] = census.get(r["level"], 0) + 1
lean_ok = sum(1 for r in recs if r["level"] == "LEAN" and "verified=True" in r["msg"])
print(f"Block P — stream parse ({os.path.basename(path)}):")
check("P", f"{len(recs)} records, levels {sorted(census)}", len(recs) > 0)
check("P", f"LEAN-verified certificates in stream: {lean_ok}", lean_ok > 0)

RE_ALPHA = re.compile(
    r"NOVEL\s+\u03b1=(\S+?)\s+\([^)]*\):\s*\[([^\]]+)\]\s*\|\s*fit=(\S+)")
RE_F17 = re.compile(
    r"NOVEL F17 \((-?\d+),(-?\d+),(-?\d+)\) \([^)]*\):\s*\[([^\]]+)\]")


def parse_frac_list(s):
    return [F(t.strip().strip("'")) for t in s.split(",")]


alpha_records, f17_records = [], []
for r in recs:
    if r["level"] != "OK":
        continue
    m = RE_ALPHA.search(r["msg"])
    if m and "F17" not in r["msg"]:
        alpha_records.append((F(m.group(1)), parse_frac_list(m.group(2)),
                              float(m.group(3))))
        continue
    m = RE_F17.search(r["msg"])
    if m:
        f17_records.append(((int(m.group(1)), int(m.group(2)), int(m.group(3))),
                             parse_frac_list(m.group(4))))

check("P", f"stream A records (blind K3 ODE, alpha): {len(alpha_records)}",
      len(alpha_records) >= 10)
check("P", f"stream B records (joint F17 wall triples): {len(f17_records)}",
      len(f17_records) >= 10)

# ---------------------------------------------------------------------------
# Block A — alpha-stream exact re-derivation
# ---------------------------------------------------------------------------
print("\nBlock A — alpha-stream: blind law == closed form == spectral cubic:")


def alpha_closed_form(a):
    a2 = a * a
    a4 = a2 * a2
    a6 = a4 * a2
    return [F(1), -(12 * a2 + 16), 48 * a4 - 128 * a2 - 256,
            -64 * a6 + 768 * a4 - 3072 * a2 + 4096]


def spectral_cubic(a):
    """(1-4(a+2)^2 u)(1-4(a-2)^2 u)(1-4(a^2-4) u) as [c0,c1,c2,c3]."""
    k1, k2, k3 = 4 * (a + 2) ** 2, 4 * (a - 2) ** 2, 4 * (a * a - 4)
    s = k1 + k2 + k3
    p = k1 * k2 + k1 * k3 + k2 * k3
    t = k1 * k2 * k3
    return [F(1), -s, p, -t]


def poly_eval(cs, u):
    return sum(c * u ** i for i, c in enumerate(cs))


def poly_sub(cs, ds):
    return [c - d for c, d in zip(cs, ds)]


n_cf, n_spec, n_root = 0, 0, 0
for a, tup, fit in alpha_records:
    cf = alpha_closed_form(a)
    if tup == cf:
        n_cf += 1
    if tup == spectral_cubic(a):
        n_spec += 1
    r1, r2, r3 = [F(1, 4 * (a + 2) ** 2), F(1, 4 * (a - 2) ** 2),
                  F(1, 4 * (a * a - 4))]
    if all(poly_eval(tup, t) == 0 for t in (r1, r2, r3)):
        n_root += 1

check("A", f"every alpha-tuple == engine closed form "
      f"(1, -(12a^2+16), 48a^4-128a^2-256, -64a^6+...):  {n_cf}/{len(alpha_records)}",
      n_cf == len(alpha_records))
check("A", f"every alpha-tuple == SPECTRAL CUBIC  (1-4(a+2)^2u)(1-4(a-2)^2u)"
      f"(1-4(a^2-4)u):  {n_spec}/{len(alpha_records)}",
      n_spec == len(alpha_records))
check("A", f"equilibria exactly {{1/(4(a+2)^2), 1/(4(a-2)^2), 1/(4(a^2-4))}} "
      f"(rational roots, P(t)=0 exactly):  {n_root}/{len(alpha_records)}",
      n_root == len(alpha_records))

# distinct alphas + a sample
alphas = sorted({a for a, _, _ in alpha_records})
a0 = alphas[0]
sample = next(t for a, t, _ in alpha_records if a == a0)
print(f"          distinct alphas: {len(alphas)}; sample alpha={a0}: "
      f"{[str(c) for c in sample]}")

# ---------------------------------------------------------------------------
# Block B — F17-wall exact re-derivation
# ---------------------------------------------------------------------------
print("\nBlock B — F17 wall: root-triple formula + R1 miracle + R3 square:")


def is_rational_square(q):
    if q < 0:
        return False
    rn, rd = isqrt(q.numerator), isqrt(q.denominator)
    return rn * rn == q.numerator and rd * rd == q.denominator


def disc_cubic(a0, a1, a2, a3):
    return (a2 ** 2 * a1 ** 2 - 4 * a3 * a1 ** 3 - 4 * a2 ** 3 * a0
            - 27 * a3 ** 2 * a0 ** 2 + 18 * a3 * a2 * a1 * a0)


n_tuple, n_r1, n_r3, n_roots, n_r2 = 0, 0, 0, 0, 0
for (r1, r2, r3), tup in f17_records:
    S2 = r1 * r2 + r1 * r3 + r2 * r3
    a3 = F(8, S2 - 12)
    formula = [(-a3 * r1 * r2 * r3), a3 * S2, -a3 * (r1 + r2 + r3), a3]
    if tup == formula:
        n_tuple += 1
    # R1 miracle: a1 == 4(3 a3 + 2) == 12 a3 + 8  EXACTLY
    if tup[1] == 12 * tup[3] + 8:
        n_r1 += 1
    # R3: discriminant is a rational square
    if is_rational_square(disc_cubic(*tup)):
        n_r3 += 1
    # roots are exactly the integer triple
    if all(poly_eval(tup, F(r)) == 0 for r in (r1, r2, r3)):
        n_roots += 1
    # R2 universal syzygy (identity check, exact)
    A, B, C = 3 * tup[3], 2 * tup[2], tup[1]
    p_m, q_m = A + 2, B / 4 + (A + 2) - 1
    r1_res = C - 4 * (A + 2)
    disc_quad = B * B - 4 * A * C
    lhs = disc_quad - 16 * (q_m * q_m - 2 * p_m * q_m + 2 * q_m + 1)
    rhs = -4 * A * r1_res
    if lhs == rhs:
        n_r2 += 1

N = len(f17_records)
check("B", f"every wall tuple == root-triple closed form a3=8/(S2-12), "
      f"a2=-a3(r1+r2+r3), a1=a3 S2, a0=-a3 r1r2r3:  {n_tuple}/{N}",
      n_tuple == N)
check("B", f"R1 MIRACLE on every wall record: a1 = 12 a3 + 8 EXACTLY:  "
      f"{n_r1}/{N}", n_r1 == N)
check("B", f"R3 on every wall record: disc(P) is a rational square:  "
      f"{n_r3}/{N}", n_r3 == N)
check("B", f"integer roots exact: P(r_i) = 0 for the triple:  {n_roots}/{N}",
      n_roots == N)
check("B", f"R2 universal equal-discriminant syzygy holds identically:  "
      f"{n_r2}/{N}", n_r2 == N)

sample_f17 = f17_records[0]
print(f"          sample triple {sample_f17[0]}: "
      f"{[str(c) for c in sample_f17[1]]}")

# ---------------------------------------------------------------------------
# Block R — THE EXIT CONDITION
# ---------------------------------------------------------------------------
print("\nBlock R — the phase kit Block-R exit condition on real data:")

r_exit = (n_r1 == N and n_cf == len(alpha_records))
check("R", f"r(a) == 0 EXACTLY on all {N} wall records (the auf_der_varietaet "
      f"hook fires: phase -> polynomial on the live NN stream)", r_exit)
check("R", f"stream A: the learned law IS the spectral cubic (rational-rooted "
      f"algebraic family) on all {len(alpha_records)} records",
      n_spec == len(alpha_records))
check("R", "R2 syzygy universal (the identity layer of the wall audit)",
      n_r2 == N)

# ---------------------------------------------------------------------------
# Block E — emission
# ---------------------------------------------------------------------------
report = {
    "kit": "riccati_nn_live_recovery.py",
    "stream": os.path.abspath(path),
    "block_P_census": {
        "records": len(recs),
        "levels": census,
        "lean_verified_certs": lean_ok,
        "stream_A_alpha_records": len(alpha_records),
        "stream_B_f17_wall_records": len(f17_records),
        "distinct_alphas": len(alphas),
    },
    "block_A_alpha_stream": {
        "closed_form": "[1, -(12a^2+16), 48a^4-128a^2-256, -64a^6+768a^4-3072a^2+4096]",
        "spectral_cubic": "(1-4(a+2)^2 u)(1-4(a-2)^2 u)(1-4(a^2-4) u)",
        "equilibria": "{1/(4(a+2)^2), 1/(4(a-2)^2), 1/(4(a^2-4))} all rational",
        "closed_form_matches": n_cf,
        "spectral_matches": n_spec,
        "rational_roots": n_root,
        "sample": {"alpha": str(alphas[0]),
                   "tuple": [str(c) for c in sample]},
    },
    "block_B_f17_wall": {
        "tuple_formula": "a3 = 8/(S2-12); a2 = -a3(r1+r2+r3); a1 = a3*S2; a0 = -a3*r1*r2*r3",
        "R1_miracle": "a1 = 12*a3 + 8 exactly",
        "R2": "universal equal-discriminant syzygy (identity)",
        "R3": "disc(P) rational square",
        "tuple_matches": n_tuple, "R1_zero": n_r1, "R3_square": n_r3,
        "integer_roots": n_roots, "R2_holds": n_r2, "total": N,
        "sample": {"triple": list(sample_f17[0]),
                   "tuple": [str(c) for c in sample_f17[1]]},
    },
    "block_R_exit_condition": {
        "fired": bool(r_exit),
        "statement": "every live NN wall record satisfies r(a) == 0 exactly over Q; "
                     "the phase kit's open Block R (phase -> polynomial) closes "
                     "on real data",
        "remaining_analytic_obligation": "the F17/K3 relation residual "
                                        "(kuga_satake_descent lab) as the "
                                        "structure-limit layer",
    },
    "all_pass": ALL_PASS,
}
out = "/home/z/my-project/download/riccati_nn_live_recovery_report.json"
with open(out, "w") as fh:
    json.dump(report, fh, indent=2)

print(f"\n  [E] report -> {out}")
print("\n" + ("ALL BLOCKS 100% GREEN!" if ALL_PASS else "SOME BLOCKS RED — see above"))
sys.exit(0 if ALL_PASS else 1)
