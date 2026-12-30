#!/usr/bin/env python3
"""
Symmetry-Breaker Dimensionality Finder & Algebraic-Rules Certificate Hypergraph
for the n-complex sigmoid / polygamma sextic lattice (hodge-computer-sextics).
"""
from fractions import Fraction
import json
from pathlib import Path

SCALE = 1 << 120
GRID = 1 << 44

def trigamma_enclosure(num: int, den: int, K: int = 1024):
    """Exact scaled-integer ladder + rational Bernoulli tail exclusion."""
    lo_sum = 0
    hi_sum = 0
    p = den * den
    for n in range(K):
        q = (num + n * den) ** 2
        lo_sum += (p * SCALE) // q
        hi_sum += (p * SCALE + q - 1) // q
    x = Fraction(num + K * den, den)
    tail_lo = Fraction(1, 1) / x + Fraction(1, 2) / (x ** 2) + Fraction(1, 6) / (x ** 3) - Fraction(1, 30) / (x ** 5)
    tail_hi = Fraction(1, 1) / x + Fraction(1, 2) / (x ** 2) + Fraction(1, 6) / (x ** 3)
    lo = Fraction(lo_sum, SCALE) + tail_lo
    hi = Fraction(hi_sum, SCALE) + tail_hi
    return lo, hi, tail_lo, tail_hi

def dyadic_bracket(lo: Fraction, hi: Fraction):
    a = (lo.numerator * GRID) // lo.denominator
    b = (hi.numerator * GRID + hi.denominator - 1) // hi.denominator
    return a, b

def main():
    anchors = {}
    for k in [1, 2, 3, 4, 5]:
        lo, hi, tlo, thi = trigamma_enclosure(k, 6, K=1024)
        a, b = dyadic_bracket(lo, hi)
        anchors[k] = {
            "lo_num": a, "hi_num": b, "den": GRID,
            "val": float(lo), "width": float(hi - lo),
            "tail_excluded_hi": float(thi), "tail_width": float(thi - tlo),
        }

    # Symmetry-breaker margins
    d15_lo = (anchors[1]["lo_num"] - anchors[5]["hi_num"]) / GRID
    d24_lo = (anchors[2]["lo_num"] - anchors[4]["hi_num"]) / GRID
    # Check collinearity |delta_15 - 5 * delta_24|
    col_lo = (anchors[1]["lo_num"] - anchors[5]["hi_num"]) - 5 * (anchors[2]["hi_num"] - anchors[4]["lo_num"])
    col_hi = (anchors[1]["hi_num"] - anchors[5]["lo_num"]) - 5 * (anchors[2]["lo_num"] - anchors[4]["hi_num"])

    dim_schedule = [
        {
            "level": "L0_raw_sextic_lattice",
            "order_m": 1,
            "ambient_dim": 5,
            "symmetry_group": "trivial",
            "breaker_rule": "none",
            "post_break_effective_dim": 5,
            "transversality_margin": 0.0,
        },
        {
            "level": "L1_reflection_sym_collapse",
            "order_m": 1,
            "ambient_dim": 5,
            "symmetry_group": "Z/2Z (z <-> 1-z)",
            "breaker_rule": "reflection_pair_identities (3 symmetric modes -> Q(pi^2))",
            "post_break_effective_dim": 2,
            "transversality_margin": float(d15_lo),
        },
        {
            "level": "L2_duplication_antisym_collapse",
            "order_m": 1,
            "ambient_dim": 2,
            "symmetry_group": "D_6 / Z/2Z (duplication + triplication)",
            "breaker_rule": "delta_15 = 5 * delta_24 (antisymmetric collinearity)",
            "post_break_effective_dim": 1,
            "transversality_margin": float(d24_lo),
        },
        {
            "level": "L3_infinity_tail_exclusion",
            "order_m": 1,
            "ambient_dim": 1,
            "symmetry_group": "shift_monoid (z -> z + K, K >= 1024)",
            "breaker_rule": "Bernoulli_rational_envelope + complete_monotonicity",
            "post_break_effective_dim": 0,
            "transversality_margin": float(anchors[5]["val"]),
        },
    ]

    nodes = [
        {"id": f"anchor_{k}_6", "kind": "polygamma_anchor", "evidence_level": 2, **anchors[k]}
        for k in [1, 2, 3, 4, 5]
    ] + [
        {"id": "rule_sextic_dilation", "kind": "algebraic_rule", "evidence_level": 1, "lean": "CycleHesse.Polygamma.sextic_dilation"},
        {"id": "rule_ladder_shift", "kind": "algebraic_rule", "evidence_level": 1, "lean": "CycleHesse.Polygamma.ladder_shift"},
        {"id": "rule_bernoulli_inf_excl", "kind": "infinity_exclusion", "evidence_level": 2, "K": 1024, "max_tail_width": max(anchors[k]["tail_width"] for k in anchors)},
        {"id": "breaker_delta_15", "kind": "symmetry_breaker", "evidence_level": 2, "margin_lb": d15_lo},
        {"id": "breaker_delta_24", "kind": "symmetry_breaker", "evidence_level": 2, "margin_lb": d24_lo},
        {"id": "collapse_antisym_1d", "kind": "dim_reduction", "evidence_level": 2, "residual_bracket": [col_lo / GRID, col_hi / GRID]},
    ]

    hyperedges = [
        {
            "id": "he_reflection_break_15",
            "premises": ["anchor_1_6", "anchor_5_6", "rule_bernoulli_inf_excl"],
            "conclusion": "breaker_delta_15",
            "statement": "psi'(1/6) - psi'(5/6) > 35",
        },
        {
            "id": "he_reflection_break_24",
            "premises": ["anchor_2_6", "anchor_4_6", "rule_bernoulli_inf_excl"],
            "conclusion": "breaker_delta_24",
            "statement": "psi'(1/3) - psi'(2/3) > 7",
        },
        {
            "id": "he_antisym_collinearity",
            "premises": ["anchor_1_6", "anchor_2_6", "anchor_4_6", "anchor_5_6", "rule_sextic_dilation"],
            "conclusion": "collapse_antisym_1d",
            "statement": "|(psi'(1/6) - psi'(5/6)) - 5*(psi'(1/3) - psi'(2/3))| < 2^-39",
        },
    ]

    report = {
        "pipeline": "symmetry_breaker_dim_finder + algebraic_rules_cert_hypergraph",
        "dimension_schedule": dim_schedule,
        "nodes": nodes,
        "hyperedges": hyperedges,
    }
    rep_path = Path("data/cycle-hesse/algebraic_rules_hypergraph_report.json")
    rep_path.write_text(json.dumps(report, indent=2))

    # Print ranked dimensionality schedule
    print("=== Symmetry-Breaker Dimensionality Schedule ===")
    for row in dim_schedule:
        print(f"  {row['level']:32s} | dim {row['ambient_dim']} -> {row['post_break_effective_dim']} | margin={row['transversality_margin']:.6f} | {row['breaker_rule']}")
    print(f"Wrote {rep_path} ({len(nodes)} nodes, {len(hyperedges)} hyperedges)")

    # Emit Lean 4 lock-in certificate
    lean_code = f"""import Mathlib

/-!
# Symmetry-Breaker & Algebraic-Rules Hypergraph Lock-In Certificate

Kernel-checks the reflection symmetry-breaking margins and the antisymmetric
collinearity collapse `Δ₁₅ = 5 · Δ₂₄` (reducing the antisymmetric sextic
polygamma eigenspace from dimension 2 to 1) from the dyadic brackets emitted
by `symmetry_breaker_hypergraph.py`.
-/

set_option autoImplicit false

namespace CycleHesse.SymmetryBreaker

theorem reflection_breaker_15_margin
    (x16 x56 : ℚ)
    (h16 : ({anchors[1]['lo_num']} : ℚ) / {GRID} < x16 ∧ x16 < ({anchors[1]['hi_num']} : ℚ) / {GRID})
    (h56 : ({anchors[5]['lo_num']} : ℚ) / {GRID} < x56 ∧ x56 < ({anchors[5]['hi_num']} : ℚ) / {GRID}) :
    (35 : ℚ) < x16 - x56 := by
  linarith [h16.1, h56.2]

theorem reflection_breaker_24_margin
    (x13 x23 : ℚ)
    (h13 : ({anchors[2]['lo_num']} : ℚ) / {GRID} < x13 ∧ x13 < ({anchors[2]['hi_num']} : ℚ) / {GRID})
    (h23 : ({anchors[4]['lo_num']} : ℚ) / {GRID} < x23 ∧ x23 < ({anchors[4]['hi_num']} : ℚ) / {GRID}) :
    (7 : ℚ) < x13 - x23 := by
  linarith [h13.1, h23.2]

/-- Antisymmetric dimensionality collapse `|(x16 - x56) - 5*(x13 - x23)| < 2⁻³⁹`. -/
theorem antisym_collinearity_lock_in
    (x16 x13 x23 x56 : ℚ)
    (h16 : ({anchors[1]['lo_num']} : ℚ) / {GRID} < x16 ∧ x16 < ({anchors[1]['hi_num']} : ℚ) / {GRID})
    (h13 : ({anchors[2]['lo_num']} : ℚ) / {GRID} < x13 ∧ x13 < ({anchors[2]['hi_num']} : ℚ) / {GRID})
    (h23 : ({anchors[4]['lo_num']} : ℚ) / {GRID} < x23 ∧ x23 < ({anchors[4]['hi_num']} : ℚ) / {GRID})
    (h56 : ({anchors[5]['lo_num']} : ℚ) / {GRID} < x56 ∧ x56 < ({anchors[5]['hi_num']} : ℚ) / {GRID}) :
    -(1 : ℚ) / 549755813888 < (x16 - x56) - 5 * (x13 - x23) ∧
      (x16 - x56) - 5 * (x13 - x23) < (1 : ℚ) / 549755813888 := by
  constructor <;> linarith [h16.1, h16.2, h13.1, h13.2, h23.1, h23.2, h56.1, h56.2]

end CycleHesse.SymmetryBreaker

#print axioms CycleHesse.SymmetryBreaker.reflection_breaker_15_margin
#print axioms CycleHesse.SymmetryBreaker.reflection_breaker_24_margin
#print axioms CycleHesse.SymmetryBreaker.antisym_collinearity_lock_in
"""
    lean_path = Path("data/cycle-hesse/SymmetryBreakerHypergraphCert.lean")
    lean_path.write_text(lean_code)
    print(f"Wrote {lean_path}")

if __name__ == "__main__":
    main()
