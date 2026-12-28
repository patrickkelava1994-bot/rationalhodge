#!/usr/bin/env python3
"""Exact divisor-layer / polygamma spectral diagnostic for Fermat Hodge sextuples.

This script does NOT numerically approximate polygamma values.  It checks the
finite multiplicity symmetries which the polygamma convolution detects exactly.

For q >= 2 and r >= 1, set
    P_r(t) = sum_{b in B} psi^(r)(<t*b>_q / q),  t in (Z/qZ)^*.
The multiplicative Fourier eigenvalue at a Dirichlet character chi is
    (-1)^(r+1) r! q^(r+1) L(r+1, chi-bar),
which is nonzero for r+1 > 1 by the Euler product.  Thus this convolution is
invertible on the finite group algebra.  Its output has a quotient symmetry
iff the input multiplicity function has that symmetry.

For the reflection-odd kernel
    psi^(r)(x) - psi^(r)(1-x),
only odd characters survive, with eigenvalue twice the above.  Therefore its
profile is identically zero iff B is inversion-symmetric (every b is paired
with q-b, with multiplicity).

The executable checks below are exact integer/modular checks of those input
symmetries and of the Shioda residue-sum condition.  They are not Lean proofs,
not cycle constructions, and not a replacement for IsAlgCert.
"""
from __future__ import annotations

import argparse
import json
import math
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, Iterable, List, Sequence, Tuple


EXAMPLES = [
    ("m32_residual", 32, [1, 9, 17, 20, 24, 25]),
    ("m33_residual", 33, [1, 4, 16, 22, 25, 31]),
    ("m50_residual", 50, [1, 7, 27, 30, 41, 44]),
    ("m50_Aoki_terminal_a4", 50, [4, 14, 24, 30, 34, 44]),
]


def units(q: int) -> List[int]:
    return [u for u in range(1, q) if math.gcd(u, q) == 1]


def divisors(n: int) -> List[int]:
    return [d for d in range(1, n + 1) if n % d == 0]


def decompose_gcd_layers(m: int, alpha: Sequence[int]) -> Dict[int, List[int]]:
    """Group a_i=g*b_i by q=m/g; each b_i is a unit modulo q."""
    if m < 2 or not alpha:
        raise ValueError("need m >= 2 and a nonempty character")
    layers: Dict[int, List[int]] = defaultdict(list)
    for a in alpha:
        if not (0 < a < m):
            raise ValueError(f"entry {a} is not in 1..m-1")
        g = math.gcd(a, m)
        q = m // g
        b = a // g
        if math.gcd(b, q) != 1:
            raise AssertionError("gcd normalization failed")
        layers[q].append(b)
    return {q: sorted(bs) for q, bs in sorted(layers.items(), reverse=True)}


def kernel_of_reduction(q: int, d: int) -> List[int]:
    if q % d:
        raise ValueError(f"{d} does not divide {q}")
    return [u for u in units(q) if u % d == (1 % d)]


def stable_under_kernel(q: int, beta: Sequence[int], d: int) -> bool:
    """Whether the beta multiset is invariant under ker(U_q -> U_d)."""
    original = Counter(beta)
    return all(Counter((k * b) % q for b in beta) == original
               for k in kernel_of_reduction(q, d))


def quotient_symmetries(q: int, beta: Sequence[int]) -> List[dict]:
    out = []
    for d in divisors(q):
        kernel = kernel_of_reduction(q, d)
        stable = stable_under_kernel(q, beta, d)
        out.append({
            "target_modulus": d,
            "kernel_size": len(kernel),
            "kernel": kernel,
            "multiplicity_invariant": stable,
        })
    return out


def pair_symmetry(q: int, beta: Sequence[int]) -> dict:
    """Whether the layer is invariant under the involution b -> -b."""
    c = Counter(beta)
    mismatches = []
    for b in sorted(c):
        if c[b] != c[(-b) % q]:
            mismatches.append({"b": b, "multiplicity": c[b],
                               "complement": (-b) % q,
                               "complement_multiplicity": c[(-b) % q]})
    return {"inversion_symmetric": not mismatches,
            "mismatches": mismatches}


def multiplicative_stabilizer(q: int, beta: Sequence[int]) -> List[int]:
    """Units u for which multiplication by u preserves the beta multiset."""
    original = Counter(beta)
    return [u for u in units(q)
            if Counter((u * b) % q for b in beta) == original]


def multiplicative_order(q: int, u: int) -> int:
    if math.gcd(u, q) != 1:
        raise ValueError("u must be a unit modulo q")
    x = 1
    for n in range(1, len(units(q)) + 1):
        x = (x * u) % q
        if x == 1:
            return n
    raise AssertionError("unit order exceeded group order")


def kernel_coset_matches(q: int, beta: Sequence[int]) -> List[dict]:
    """Find divisor-reduction kernels whose single coset is exactly beta."""
    target = Counter(beta)
    matches = []
    for d in divisors(q):
        kernel = kernel_of_reduction(q, d)
        if len(kernel) != len(beta):
            continue
        seen = set()
        for u in units(q):
            coset = tuple(sorted((u * k) % q for k in kernel))
            if coset in seen:
                continue
            seen.add(coset)
            if Counter(coset) == target:
                matches.append({
                    "target_modulus": d,
                    "coset_representative": min(coset),
                    "coset": list(coset),
                    "kernel": kernel,
                })
    return matches


def layer_residue_profile(m: int, q: int, beta: Sequence[int]) -> Dict[int, int]:
    """Contribution (m/q)*sum(<t*b>_q) for t in U_m."""
    g = m // q
    return {t: g * sum((t * b) % q for b in beta) for t in units(m)}


def profile_factors_through(m: int, profile: Dict[int, int], d: int) -> bool:
    """Whether a function on U_m depends only on t mod d."""
    if m % d:
        return False
    seen: Dict[int, int] = {}
    for t, value in profile.items():
        residue = t % d
        if residue in seen and seen[residue] != value:
            return False
        seen[residue] = value
    return True


def smallest_profile_modulus(m: int, profile: Dict[int, int]) -> int:
    for d in divisors(m):
        if profile_factors_through(m, profile, d):
            return d
    return m


def build_report(m: int, alpha: Sequence[int], label: str = "") -> dict:
    layers = decompose_gcd_layers(m, alpha)
    U = units(m)
    total = {
        t: sum((t * a) % m for a in alpha)
        for t in U
    }
    target = (len(alpha) // 2) * m if len(alpha) % 2 == 0 else None
    layer_rows = []
    for q, beta in layers.items():
        profile = layer_residue_profile(m, q, beta)
        symmetries = quotient_symmetries(q, beta)
        stable_targets = [x["target_modulus"] for x in symmetries
                          if x["multiplicity_invariant"]]
        # Smallest target d with a nontrivial reduction kernel, if any.
        nontrivial = [x for x in symmetries
                      if x["kernel_size"] > 1 and x["multiplicity_invariant"]]
        stabilizer = multiplicative_stabilizer(q, beta)
        layer_rows.append({
            "q": q,
            "gcd_layer_scale": m // q,
            "normalized_entries": beta,
            "entry_count": len(beta),
            "pair_symmetry": pair_symmetry(q, beta),
            "multiplicative_stabilizer": stabilizer,
            "multiplicative_stabilizer_size": len(stabilizer),
            "multiplicative_stabilizer_element_orders": {
                str(u): multiplicative_order(q, u) for u in stabilizer
            },
            "exact_kernel_coset_matches": kernel_coset_matches(q, beta),
            "quotient_symmetries": symmetries,
            "nontrivial_quotient_targets": [x["target_modulus"] for x in nontrivial],
            "residue_profile_minimum_modulus_on_U_m": smallest_profile_modulus(m, profile),
            "residue_profile_values": sorted(set(profile.values())),
        })
    return {
        "label": label,
        "modulus": m,
        "character": list(alpha),
        "length": len(alpha),
        "unit_count": len(U),
        "gcd_layers": layer_rows,
        "shioda_residue_sums": sorted(set(total.values())),
        "shioda_target": target,
        "is_hodge_by_exact_residue_test": target is not None and set(total.values()) == {target},
        "has_vanishing_pair": any(alpha[i] + alpha[j] == m
                                   for i in range(len(alpha))
                                   for j in range(i + 1, len(alpha))),
        "interpretation": (
            "The polygamma convolution gives an exact spectral fingerprint of each gcd layer. "
            "Its quotient/pair symmetries are inferred from exact multiplicity invariance, "
            "not from floating-point special-function evaluation."
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json-out", type=Path, default=None)
    args = parser.parse_args()
    reports = [build_report(m, a, label) for label, m, a in EXAMPLES]
    result = {
        "schema": "polygamma-shell-spectral-probe/v1",
        "polygamma_order": 1,
        "function": "trigamma psi^(1)",
        "analytic_eigenvalue": "(-1)^(r+1) r! q^(r+1) L(r+1, chi_bar)",
        "reflection_odd_eigenvalue": "2 * (-1)^(r+1) r! q^(r+1) L(r+1, chi_bar) for chi(-1)=-1; zero for even chi",
        "nonvanishing_reason": "Euler product for Dirichlet L(s,chi) at real s=r+1>1",
        "scope": "Exact finite group/multiset checks plus analytic spectral identity; not Lean/kernel verified and not a geometric cycle bridge.",
        "examples": reports,
    }
    rendered = json.dumps(result, indent=2) + "\n"
    if args.json_out:
        args.json_out.write_text(rendered, encoding="utf-8")
        print(f"wrote {args.json_out}")
    else:
        print(rendered, end="")
    for row in reports:
        layers = [(x["q"], x["normalized_entries"], x["nontrivial_quotient_targets"])
                  for x in row["gcd_layers"]]
        print(f"{row['label']} m={row['modulus']}: "
              f"Hodge={row['is_hodge_by_exact_residue_test']} "
              f"Hodge sums={row['shioda_residue_sums']} layers={layers}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
