import unittest
from fractions import Fraction

from polygamma_orbit_certificate import RESIDUALS, certify_residual


class PolygammaOrbitCertificateTests(unittest.TestCase):
    def test_residual_profiles_separate_exact_stabilizer_cosets(self):
        expected = {
            32: ([1, 9, 17, 25], 4, Fraction(27, 1)),
            33: ([1, 4, 16, 25, 31], 4, Fraction(18, 1)),
            50: ([1], 20, Fraction(7, 50)),
        }
        for m, alpha in RESIDUALS.items():
            with self.subTest(modulus=m):
                row = certify_residual(m, alpha, N=120)
                stabilizer, orbit_size, threshold = expected[m]
                self.assertEqual(row["stabilizer"], stabilizer)
                self.assertEqual(row["orbit_size"], orbit_size)
                self.assertEqual(len(row["signature_cosets"]), orbit_size)
                gap = row["minimum_inter_coset_gap"]
                self.assertGreater(
                    Fraction(gap["numerator"], gap["denominator"]), threshold
                )
                self.assertTrue(row["verified"])

    def test_denominator_layers(self):
        rows = {
            m: certify_residual(m, alpha, N=120)
            for m, alpha in RESIDUALS.items()
        }
        self.assertEqual(set(rows[32]["denominator_layers"]), {"32", "8", "4"})
        self.assertEqual(set(rows[33]["denominator_layers"]), {"33", "3"})
        self.assertEqual(set(rows[50]["denominator_layers"]), {"50", "25", "5"})


if __name__ == "__main__":
    unittest.main(verbosity=2)
