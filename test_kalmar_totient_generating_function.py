import unittest

from kalmar_totient_generating_function import (
    kalmar_grid, rational_gf_grid, kalmar_phi, phi, formula_text
)


class KalmárGeneratingFunctionTests(unittest.TestCase):
    def test_small_values(self):
        self.assertEqual(phi(1), 1)
        self.assertEqual(phi(12), 4)
        self.assertEqual(kalmar_phi(1), 1)
        self.assertEqual(kalmar_phi(2), 1)
        self.assertEqual(kalmar_phi(3), 2)
        self.assertEqual(kalmar_phi(4), 3)
        self.assertEqual(kalmar_phi(6), 6)

    def test_p2_q3_grid(self):
        expected = [
            [1, 2, 10, 50, 250],
            [1, 6, 38, 230, 1350],
            [3, 22, 158, 1062, 6830],
            [9, 78, 622, 4558, 31598],
            [27, 270, 2358, 18622, 137766],
        ]
        self.assertEqual(kalmar_grid(2, 3, 4, 4), expected)
        self.assertEqual(rational_gf_grid(2, 3, 4, 4), expected)

    def test_other_prime_pair(self):
        self.assertEqual(
            kalmar_grid(3, 5, 4, 3),
            rational_gf_grid(3, 5, 4, 3)
        )

    def test_formula_specialization(self):
        f = formula_text(2, 3)
        self.assertIn("1 - (2)*X - (3)*Y + (6)*X*Y", f["numerator"])
        self.assertIn("1 + (-3)*X + (-5)*Y + (11)*X*Y", f["denominator"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
