import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import exact_algebraicity as ea


class ExactAlgebraicityTests(unittest.TestCase):
    def test_quadratic_relation_disappears_after_moving_last_point(self):
        baseline = [[1, t, t * t] for t in range(6)]
        changed = [[1, t, t * t] for t in range(5)] + [[1, 5, 26]]

        relation_result = ea.exact_polynomial_matrix(
            baseline, 2, homogeneous=True, variable_names=["X", "Y", "Z"]
        )
        self.assertEqual(relation_result["rank_over_Q"], 5)
        self.assertEqual(relation_result["kernel_dimension_over_Q"], 1)
        self.assertEqual(relation_result["relations"][0]["polynomial"], "-X*Z + Y^2 = 0")

        changed_result = ea.exact_polynomial_matrix(
            changed, 2, homogeneous=True, variable_names=["X", "Y", "Z"]
        )
        self.assertTrue(changed_result["full_column_rank"])
        self.assertEqual(abs(int(changed_result["determinant"])), 288)
        self.assertEqual(changed_result["kernel_dimension_over_Q"], 0)

    def test_decimal_strings_are_exact_rationals(self):
        result = ea.exact_polynomial_matrix(
            [["1.25"], ["2.50"]],
            1,
            homogeneous=True,
            variable_names=["x"],
        )
        self.assertEqual(result["basis_exponents"], [[1]])
        self.assertEqual(result["evaluation_matrix"], [["5/4"], ["5/2"]])
        self.assertEqual(result["rank_over_Q"], 1)

    def test_newton_lattice_certificate_is_unit_triangular(self):
        result = ea.diagonal_lattice_certificate(8)
        self.assertEqual(result["matrix_dimension"], 45)
        self.assertTrue(result["lower_triangular"])
        self.assertEqual(result["determinant"], "1")
        self.assertIn("does not classify", result["not_a_transcendence_certificate"])

    def test_rejects_non_rational_and_inconsistent_data(self):
        with self.assertRaises(ValueError):
            ea.exact_polynomial_matrix([["pi"]], 1)
        with self.assertRaises(ValueError):
            ea.exact_polynomial_matrix([[1, 2], [3]], 1)


if __name__ == "__main__":
    unittest.main()
