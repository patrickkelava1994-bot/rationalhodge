import unittest

import hodge_frontier_aoki as scan


class FermatFrontierTests(unittest.TestCase):
    def test_degree33_level_lift_arithmetic(self):
        report = scan.audit_degree33_level_lift()
        self.assertTrue(report["all_exact_arithmetic_checks_pass"], report)

    def test_degree33_has_one_non_quasi_residual_orbit(self):
        row = scan.audit_degree(33, {}, 5_000_000, 10)
        self.assertEqual(row["hodge_character_multisets"], 990)
        self.assertEqual(row["indecomposable_orbit_count_before_Aoki_quasi"], 2)
        self.assertEqual(row["quasi_decomposable_orbit_count"], 1)
        self.assertEqual(row["residual_orbit_count"], 1)
        self.assertEqual(row["residual_orbit_representatives"], [[1, 4, 16, 22, 25, 31]])

    def test_degree33_second_pair_free_orbit_quasi_decomposes(self):
        units = scan.units_mod_m(33)
        witness = scan.has_quasi_decomposition((1, 4, 15, 23, 26, 30), 33, units)
        self.assertIsNotNone(witness)
        self.assertEqual(witness[0], 12)
        self.assertEqual(witness[1], (1, 12, 23, 30))
        self.assertEqual(witness[2], (4, 15, 21, 26))


if __name__ == "__main__":
    unittest.main(verbosity=2)
