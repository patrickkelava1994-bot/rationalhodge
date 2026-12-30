#!/usr/bin/env python3
"""Create a repaired copy of the user's OMA H2 Lean leaf.

Run from the Lake project directory:
    python3 /path/to/repair_h2_leaf.py

The original file is left untouched. A sibling file ending in `.fixed.lean`
is written only after all expected source anchors have been found.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import sys

DEFAULT_NAME = "wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H2.R1.lean"

CENTRAL_THEOREM = r'''theorem centralTateWordIndex_card_range
    (m : ℕ) (u : ℕ → ℕ) :
    Fintype.card
      {z : TateWordIndex m u //
        (-2 : ℤ) < tateWeight m u z ∧
        tateWeight m u z ≤ 0} =
      ∑ i ∈ Finset.range (m + 1),
        m.choose i * i.choose (i / 2) * u (m - i) := by
  classical
  let e :
      {z : TateWordIndex m u //
        (-2 : ℤ) < tateWeight m u z ∧
        tateWeight m u z ≤ 0} ≃
      Σ b : TateFiberBase m u,
        {w : Word b.1.1 //
          (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }

  calc
    Fintype.card
        {z : TateWordIndex m u //
          (-2 : ℤ) < tateWeight m u z ∧ tateWeight m u z ≤ 0}
        =
      Fintype.card
        (Σ b : TateFiberBase m u,
          {w : Word b.1.1 //
            (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0}) :=
      Fintype.card_congr e

    _ = ∑ b : TateFiberBase m u,
        Fintype.card
          {w : Word b.1.1 //
            (-2 : ℤ) < wordWeight w ∧ wordWeight w ≤ 0} := by
      rw [Fintype.card_sigma]

    _ = ∑ b : TateFiberBase m u,
        Nat.choose b.1.1 (b.1.1 / 2) := by
      apply Fintype.sum_congr
      intro b
      exact centralWord_card b.1.1

    _ = ∑ i : Fin (m + 1),
        ∑ q : Fin (Nat.choose m i.1) × Fin (u (m - i.1)),
          Nat.choose i.1 (i.1 / 2) := by
      simp only [TateFiberBase, Fintype.sum_sigma]

    _ = ∑ i : Fin (m + 1),
        Nat.choose m i.1 * Nat.choose i.1 (i.1 / 2) * u (m - i.1) := by
      apply Fintype.sum_congr
      intro i
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

    _ = ∑ i ∈ Finset.range (m + 1),
        m.choose i * i.choose (i / 2) * u (m - i) := by
      let f : ℕ → ℕ := fun j =>
        m.choose j * Nat.choose j (j / 2) * u (m - j)
      change (∑ i : Fin (m + 1), f (i : ℕ)) =
        ∑ i ∈ Finset.range (m + 1), f i
      exact Fin.sum_univ_eq_sum_range f (m + 1)
'''

RANK_REPLACEMENT = r'''    have hfin_r : finrank ℚ (Fin r → ℚ) = r := by
      rw [Module.finrank_fintype_fun_eq_card]
      simp

    have hM_bound :
        finrank ℚ (Submodule.map D_geom K) ≤ r := by
      calc
        finrank ℚ (Submodule.map D_geom K)
            = finrank ℚ (LinearMap.range (L.comp Φ)) := hrn.symm
        _ ≤ finrank ℚ (Fin r → ℚ) := hle_r
        _ = r := hfin_r

    have hgeom_bound :
        finrank ℚ (LinearMap.range D_geom) ≤ (z m).2.1 + r := by
      calc
        finrank ℚ (LinearMap.range D_geom)
            ≤ (z m).2.1 +
                finrank ℚ (Submodule.map D_geom K) := hquot_bound
        _ ≤ (z m).2.1 + r := by omega

    rw [hD_eq]
    exact le_trans hDle hgeom_bound
'''


def replace_once(source: str, old: str, new: str, label: str) -> str:
    count = source.count(old)
    if count != 1:
        raise ValueError(f"Expected exactly one occurrence of {label}; found {count}.")
    return source.replace(old, new, 1)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", default=DEFAULT_NAME,
                        help=f"source Lean file (default: {DEFAULT_NAME})")
    args = parser.parse_args()

    src_path = Path(args.source).expanduser().resolve()
    if not src_path.is_file():
        print(f"Source file not found: {src_path}", file=sys.stderr)
        return 2

    source = src_path.read_text(encoding="utf-8")

    # Replace the central-weight cardinality proof as a whole. In particular,
    # eta-expand the natural-index summand before applying Fin's sum/range lemma.
    start_marker = "theorem centralTateWordIndex_card_range\n"
    end_marker = "\nend TwoTateCore"
    start = source.find(start_marker)
    if start < 0:
        raise ValueError("Could not find centralTateWordIndex_card_range theorem.")
    end = source.find(end_marker, start)
    if end < 0:
        raise ValueError("Could not find end TwoTateCore after central theorem.")
    source = source[:start] + CENTRAL_THEOREM.rstrip("\n") + source[end:]

    # `main` must introduce the base-case premise only after the let-bound
    # definitions have been exposed. An early `intro hbase` leaves the arrow
    # in the goal and makes the first tuple constructor ill-typed.
    source = replace_once(
        source,
        "  intro hKunneth hSlant n d X hX k hk hbase\n",
        "  intro hKunneth hSlant n d X hX k hk\n",
        "main's intro line",
    )
    source = replace_once(
        source,
        "  let u := residualCount (fun m => (z m).1)\n"
        "  refine ⟨u, residualCount_zero _, fun m hm => ?_⟩\n",
        "  let u := residualCount (fun m => (z m).1)\n"
        "  change (z 1).2.2.1 → _\n"
        "  intro hbase\n"
        "  refine ⟨u, residualCount_zero _, fun m hm => ?_⟩\n",
        "main's base-case introduction",
    )

    # Install the finite-dimensionality witness as a local instance, then use
    # rank-nullity on L ∘ Φ to bound rank(D_geom restricted to K).
    source = replace_once(
        source,
        "    obtain ⟨hfin, D_geom, hDle, Φ, hΦ_mem, hΦ_inj⟩ := hSlant n d X hX k hk hbase m hm\n",
        "    obtain ⟨hfin, D_geom, hDle, Φ, hΦ_mem, hΦ_inj⟩ := hSlant n d X hX k hk hbase m hm\n"
        "    letI : FiniteDimensional ℚ ↥(Wm.map Bm.mkQ) := hfin\n",
        "geometric finite-dimensionality witness",
    )
    source = replace_once(
        source,
        RANK_REPLACEMENT.split("    have hfin_r :", 1)[0]
        + "    have hfin_r : finrank ℚ (Fin r → ℚ) = r := by\n"
        + "      rw [Module.finrank_fintype_fun_eq_card]; simp\n"
        + "    omega\n",
        RANK_REPLACEMENT,
        "rank-nullity conclusion",
    )

    out_path = src_path.with_name(src_path.stem + ".fixed.lean")
    if out_path.exists():
        print(f"Refusing to overwrite existing output: {out_path}", file=sys.stderr)
        return 3
    out_path.write_text(source, encoding="utf-8")
    print(f"Wrote repaired copy: {out_path}")
    print("Original source was not modified.")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError) as exc:
        print(f"Repair failed: {exc}", file=sys.stderr)
        raise SystemExit(1)
