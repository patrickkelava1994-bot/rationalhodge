"""Regression tests for the exact Fermat certificate atlas search engine."""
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
