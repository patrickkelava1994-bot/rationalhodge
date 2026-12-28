#!/usr/bin/env python3
"""Apply the bounded nested two-pair search update to rationalhodge.

Run from anywhere:
    python3 apply_nested_twopair_patch.py /path/to/rationalhodge

The patch is intentionally exact: every expected source fragment must occur
once. It computes all replacements before writing either existing file.
"""
from __future__ import annotations

import sys
from pathlib import Path


TEST_FILE = r'''"""Regression tests for the exact Fermat certificate atlas search engine."""
import unittest

import fermat_cert_atlas as atlas


class NestedTwoPairTests(unittest.TestCase):
    def test_degree50_wst_witness_requires_one_nested_level(self):
        m = 50
        alpha = (1, 7, 27, 30, 41, 44)

        # Depth zero is exactly the old one-layer search: the WST residual stays open.
        self.assertIsNone(atlas.find_twopair(m, alpha, nested_depth=0))

        witness = atlas.find_twopair(m, alpha, nested_depth=1)
        self.assertIsNotNone(witness)
        self.assertEqual(witness["kind"], "twopair")
        self.assertEqual(witness["member"], list(alpha))
        self.assertEqual(
            (witness["x"], witness["y"], witness["quad"], witness["sext"]),
            (4, 24, [1, 26, 27, 46], [4, 7, 24, 30, 41, 44]),
        )

        inner = witness["sub"]
        self.assertEqual(inner["kind"], "twopair")
        self.assertEqual(
            (inner["x"], inner["y"], inner["quad"], inner["sext"]),
            (14, 16, [7, 16, 36, 41], [4, 14, 24, 30, 34, 44]),
        )
        self.assertEqual(inner["sub"]["kind"], "aoki")
        self.assertEqual((inner["sub"]["d"], inner["sub"]["a"]), (5, 4))

        def verify(node):
            self.assertTrue(atlas.check_is_hodge(m, tuple(node["member"])))
            if node["kind"] == "twopair":
                x, y = node["x"], node["y"]
                q, s = node["quad"], node["sext"]
                self.assertEqual(
                    sorted(node["member"] + [x, m-x, y, m-y]),
                    sorted(q + s),
                )
                self.assertTrue(atlas.check_is_hodge(m, tuple(q)))
                self.assertTrue(atlas.check_is_hodge(m, tuple(s)))
                verify(node["sub"])
            else:
                self.assertEqual(node["kind"], "aoki")
                self.assertIsNotNone(atlas.find_aoki(m, node["member"]))

        verify(witness)
        term = atlas.emit_isalgcert_term(m, witness)
        self.assertEqual(term.count("@IsAlgCert.cancelVP 50"), 4)
        self.assertIn("@IsAlgCert.aokiOdd 50 5 4", term)

    def test_degree50_census_has_no_open_orbits_at_nested_depth_one(self):
        row = atlas.census_degree(
            50, lifts=(), try_cancel2=True, time_budget=600.0,
            twopair_max=130, lift_depth=0, nested_twopair_depth=1,
        )
        self.assertEqual(row["orbit_count"], 17)
        self.assertEqual(row["open_reps"], [])
        self.assertEqual(
            row["orbit_kinds"],
            {"cancel1": 13, "twopair": 2, "aoki": 2},
        )
        target = next(o for o in row["orbits"]
                      if o["rep"] == [1, 7, 27, 30, 41, 44])
        self.assertEqual(target["status"], "twopair")
        self.assertEqual(target["witness"]["sub"]["kind"], "twopair")


if __name__ == "__main__":
    unittest.main(verbosity=2)
'''


def replace_once(text: str, old: str, new: str, label: str) -> str:
    count = text.count(old)
    if count != 1:
        raise RuntimeError(f"{label}: expected exactly one match, found {count}")
    return text.replace(old, new, 1)


def patch(root: Path) -> None:
    scanner_path = root / "fermat_cert_atlas.py"
    runbook_path = root / "RUNBOOK.md"
    test_path = root / "test_fermat_cert_atlas.py"
    for path in (scanner_path, runbook_path):
        if not path.is_file():
            raise FileNotFoundError(path)
    if test_path.exists():
        raise FileExistsError(f"Refusing to overwrite {test_path}")

    src = scanner_path.read_text(encoding="utf-8")
    doc = runbook_path.read_text(encoding="utf-8")

    src = replace_once(
        src,
        "def find_twopair(m: int, alpha: Sequence[int]) -> Optional[Witness]:",
        "def find_twopair(m: int, alpha: Sequence[int],\n"
        "                 nested_depth: int = 0) -> Optional[Witness]:",
        "twopair signature",
    )
    src = replace_once(
        src,
        "    The repo grammar's `.cancel2` is the special case S = ZST sextuple; the\n"
        "    m = 33 exceptional witness needs S = cancel1-closed sextuple.",
        "    The repo grammar's `.cancel2` is the special case S = ZST sextuple; the\n"
        "    m = 33 exceptional witness needs S = cancel1-closed sextuple.\n\n"
        "    `nested_depth` counts additional two-pair decompositions below this node:\n"
        "    0 preserves the original one-layer search; 1 permits\n"
        "    `twopair -> twopair -> terminal` (the degree-50 WST witness).",
        "twopair doc",
    )
    src = replace_once(
        src,
        "                sub = sub_certify_sextuple(m, s)\n"
        "                if sub is None:\n"
        "                    continue",
        "                sub = sub_certify_sextuple(m, s)\n"
        "                if sub is None and nested_depth > 0:\n"
        "                    sub = find_twopair(m, s, nested_depth - 1)\n"
        "                if sub is None:\n"
        "                    continue",
        "nested recursive branch",
    )
    src = replace_once(
        src,
        "def direct_cert(m: int, alpha: Sequence[int],\n"
        "                try_cancel2: bool = True,\n"
        "                twopair: bool = True) -> Optional[Witness]:",
        "def direct_cert(m: int, alpha: Sequence[int],\n"
        "                try_cancel2: bool = True,\n"
        "                twopair: bool = True,\n"
        "                nested_twopair_depth: int = 1) -> Optional[Witness]:",
        "direct_cert signature",
    )
    src = replace_once(
        src,
        "            finder = {\"vp\": find_vp, \"zst\": find_zst,\n"
        "                      \"cancel1\": find_cancel1, \"cancel2\": find_cancel2,\n"
        "                      \"glue\": find_glue, \"twopair\": find_twopair}[kind]\n"
        "            for mu in members:\n"
        "                w = finder(m, mu)",
        "            finder = {\"vp\": find_vp, \"zst\": find_zst,\n"
        "                      \"cancel1\": find_cancel1, \"cancel2\": find_cancel2,\n"
        "                      \"glue\": find_glue}[kind]\n"
        "            for mu in members:\n"
        "                if kind == \"twopair\":\n"
        "                    w = find_twopair(m, mu, nested_twopair_depth)\n"
        "                else:\n"
        "                    w = finder(m, mu)",
        "direct finder dispatch",
    )
    src = replace_once(
        src,
        "            twopair_max: int = 130) -> Optional[Witness]:",
        "            twopair_max: int = 130,\n"
        "            nested_twopair_depth: int = 1) -> Optional[Witness]:",
        "certify signature",
    )
    src = replace_once(
        src,
        "    w = direct_cert(m, alpha, try_cancel2=try_cancel2,\n"
        "                    twopair=(m <= twopair_max))",
        "    w = direct_cert(m, alpha, try_cancel2=try_cancel2,\n"
        "                    twopair=(m <= twopair_max),\n"
        "                    nested_twopair_depth=nested_twopair_depth)",
        "certify direct call",
    )
    src = replace_once(
        src,
        "        sub = certify(m // g, tuple(a // g for a in alpha),\n"
        "                      depth, lifts, visited, try_cancel2, twopair_max)",
        "        sub = certify(m // g, tuple(a // g for a in alpha),\n"
        "                      depth, lifts, visited, try_cancel2, twopair_max,\n"
        "                      nested_twopair_depth)",
        "descent propagation",
    )
    src = replace_once(
        src,
        "            sub = certify(d * m, lam, depth - 1, lifts, visited, try_cancel2,\n"
        "                          twopair_max)",
        "            sub = certify(d * m, lam, depth - 1, lifts, visited, try_cancel2,\n"
        "                          twopair_max, nested_twopair_depth)",
        "ascent propagation",
    )
    src = replace_once(
        src,
        "                  lift_depth: int = 2) -> Dict[str, object]:",
        "                  lift_depth: int = 2,\n"
        "                  nested_twopair_depth: int = 1) -> Dict[str, object]:",
        "census signature",
    )
    src = replace_once(
        src,
        "            w = certify(m, rep, depth=lift_depth, lifts=lifts,\n"
        "                        try_cancel2=try_cancel2, twopair_max=twopair_max)",
        "            w = certify(m, rep, depth=lift_depth, lifts=lifts,\n"
        "                        try_cancel2=try_cancel2, twopair_max=twopair_max,\n"
        "                        nested_twopair_depth=nested_twopair_depth)",
        "census certify call",
    )
    src = replace_once(
        src,
        "    m, lifts, try_cancel2, time_budget, twopair_max, lift_depth = spec\n"
        "    t0 = time.time()\n"
        "    row = census_degree(m, lifts, try_cancel2, time_budget, twopair_max,\n"
        "                        lift_depth)",
        "    (m, lifts, try_cancel2, time_budget, twopair_max, lift_depth,\n"
        "     nested_twopair_depth) = spec\n"
        "    t0 = time.time()\n"
        "    row = census_degree(m, lifts, try_cancel2, time_budget, twopair_max,\n"
        "                        lift_depth, nested_twopair_depth)",
        "parallel worker",
    )
    src = replace_once(
        src,
        "    ap.add_argument(\"--twopair-max-deg\", type=int, default=130,\n"
        "                    help=\"two-pair search allowed only at levels <= this \"\n"
        "                         \"(cost control; the m=33 lift lives at 66)\")",
        "    ap.add_argument(\"--twopair-max-deg\", type=int, default=130,\n"
        "                    help=\"two-pair search allowed only at levels <= this \"\n"
        "                         \"(cost control; the m=33 lift lives at 66)\")\n"
        "    ap.add_argument(\"--twopair-depth\", type=int, default=1,\n"
        "                    help=\"additional nested two-pair levels below the first \"\n"
        "                         \"(0 = legacy one-layer search; 1 finds the m=50 WST chain)\")",
        "CLI arg",
    )
    src = replace_once(
        src,
        "    lifts = tuple(int(x) for x in args.lifts.split(\",\"))",
        "    if args.twopair_depth < 0:\n"
        "        ap.error(\"--twopair-depth must be >= 0\")\n"
        "    lifts = tuple(int(x) for x in args.lifts.split(\",\"))",
        "CLI validation",
    )
    src = replace_once(
        src,
        "    jobs = [(m, lifts, not args.no_cancel2, args.time_budget,\n"
        "             args.twopair_max_deg, args.lift_depth) for m in degree_list]",
        "    jobs = [(m, lifts, not args.no_cancel2, args.time_budget,\n"
        "             args.twopair_max_deg, args.lift_depth, args.twopair_depth)\n"
        "            for m in degree_list]",
        "job tuple",
    )
    src = replace_once(
        src,
        "            row = census_degree(m, lifts, not args.no_cancel2,\n"
        "                                args.time_budget, args.twopair_max_deg,\n"
        "                                args.lift_depth)",
        "            row = census_degree(m, lifts, not args.no_cancel2,\n"
        "                                args.time_budget, args.twopair_max_deg,\n"
        "                                args.lift_depth, args.twopair_depth)",
        "single worker call",
    )
    src = replace_once(
        src,
        "        \"lifts\": list(lifts),\n"
        "        \"degrees\": [degrees[m] for m in sorted(degrees)],",
        "        \"lifts\": list(lifts),\n"
        "        \"twopair_max_deg\": args.twopair_max_deg,\n"
        "        \"twopair_depth\": args.twopair_depth,\n"
        "        \"degrees\": [degrees[m] for m in sorted(degrees)],",
        "report config",
    )

    doc = replace_once(
        doc,
        "| `--twopair-max-deg K` | two-pair search only at levels ≤ K | the dominant cost; 400 covers lifts of m ≤ 100 by 2 and 3 |",
        "| `--twopair-max-deg K` | two-pair search only at levels ≤ K | the dominant cost; 400 covers lifts of m ≤ 100 by 2 and 3 |\n"
        "| `--twopair-depth N` | additional nested two-pair levels below the first | default 1; use 0 to reproduce the pre-WST one-layer search |",
        "runbook knob",
    )
    doc = replace_once(
        doc,
        "Per-degree cost warning: the two-pair rule is O((m/2)² · 210 · units) per orbit\n"
        "member — that's why m = 50 took 234 s here and anything ≥ 100 is minutes-per-orbit.\n"
        "`--twopair-max-deg` exists precisely so you can run wide ranges cheaply and\n"
        "then re-attack only the OPEN orbits with the budget raised.",
        "Per-degree cost warning: one two-pair layer enumerates candidate complementary\n"
        "pairs and 4-subsets of the resulting ten-entry multiset. Each additional nested\n"
        "level may repeat that search on candidate sextuples. Keep `--twopair-depth` small\n"
        "(1 is enough for the degree-50 WST chain); use `--twopair-max-deg` to keep the\n"
        "extra work away from high-degree lift levels. Set depth 0 for the legacy search.",
        "runbook cost",
    )
    doc = replace_once(
        doc,
        "- **m = 50: 16 of 17 close**; the survivor is `[1, 7, 27, 30, 41, 44]`\n"
        "  (log line in `census_log_3_53.txt`). It exhausted direct rules + two-pair at 50,\n"
        "  lifts {2, 3} to depth 2 with two-pair at level 100. First suggested attack:\n"
        "  `--degrees 50 --lifts 2,3,5 --lift-depth 3 --twopair-max-deg 400 --time-budget 7200`.",
        "- **m = 50: all 17 primitive indecomposable orbits close with `--twopair-depth 1`.**\n"
        "  The formerly OPEN representative `[1, 7, 27, 30, 41, 44]` is now found\n"
        "  automatically by a nested chain (the earlier depth-0 atlas remains a valid\n"
        "  record of the old search boundary):\n"
        "  `alpha ⊎ {4,46} ⊎ {24,26} = [1,26,27,46] ⊎ [4,7,24,30,41,44]`, then\n"
        "  `[4,7,24,30,41,44] ⊎ {14,36} ⊎ {16,34} = [7,16,36,41] ⊎ [4,14,24,30,34,44]`;\n"
        "  the terminal sextuple is the `d=5, a=4` Aoki standard element. The regression\n"
        "  test `test_fermat_cert_atlas.py` checks this chain and its emitted Lean term.",
        "runbook m50 status",
    )

    # Only commit the two updates after all exact-source checks have succeeded.
    scanner_path.write_text(src, encoding="utf-8")
    runbook_path.write_text(doc, encoding="utf-8")
    test_path.write_text(TEST_FILE, encoding="utf-8")
    print("Patched:")
    print(f"  {scanner_path}")
    print(f"  {runbook_path}")
    print(f"  {test_path}")
    print("Next: python3 -m unittest -v test_fermat_cert_atlas.py")


if __name__ == "__main__":
    target = Path(sys.argv[1]).expanduser().resolve() if len(sys.argv) > 1 else Path.cwd()
    patch(target)
