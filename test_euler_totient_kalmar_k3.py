import unittest

from euler_totient_kalmar_k3 import build_certificate, kalmar_phi, phi


class EulerTotientKalmarK3Tests(unittest.TestCase):
    def test_small_weighted_kalmar_values(self):
        self.assertEqual(phi(1), 1)
        self.assertEqual(phi(12), 4)
        self.assertEqual(kalmar_phi(1), 1)
        self.assertEqual(kalmar_phi(2), 1)
        self.assertEqual(kalmar_phi(3), 2)
        self.assertEqual(kalmar_phi(4), 3)
        self.assertEqual(kalmar_phi(6), 6)

    def test_exact_k3_branch_surface_certificate(self):
        report = build_certificate()
        self.assertEqual(
            report["coefficient_table_rows_i_columns_j"],
            [
                [1, 2, 10, 50, 250],
                [1, 6, 38, 230, 1350],
                [3, 22, 158, 1062, 6830],
                [9, 78, 622, 4558, 31598],
                [27, 270, 2358, 18622, 137766],
            ],
        )
        charts = report["smoothness_certificate"]["charts"]
        self.assertEqual(len(charts), 4)
        self.assertTrue(all(c["gcd_is_one"] for c in charts))
        self.assertTrue(report["smoothness_certificate"]["all_four_charts_smooth"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
