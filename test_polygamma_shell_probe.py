import unittest
from polygamma_shell_probe import build_report


class PolygammaShellProbeTests(unittest.TestCase):
    def test_degree32_hodge_and_hidden_kernel_fibre(self):
        row = build_report(32, [1, 9, 17, 20, 24, 25])
        self.assertTrue(row["is_hodge_by_exact_residue_test"])
        layers = {x["q"]: x for x in row["gcd_layers"]}
        self.assertEqual(layers[32]["normalized_entries"], [1, 9, 17, 25])
        self.assertIn(8, layers[32]["nontrivial_quotient_targets"])
        self.assertEqual(layers[32]["exact_kernel_coset_matches"][0]["target_modulus"], 8)
        self.assertFalse(layers[32]["pair_symmetry"]["inversion_symmetric"])

    def test_degree33_unit_layer_has_no_proper_quotient_symmetry(self):
        row = build_report(33, [1, 4, 16, 22, 25, 31])
        self.assertTrue(row["is_hodge_by_exact_residue_test"])
        unit = next(x for x in row["gcd_layers"] if x["q"] == 33)
        self.assertEqual(unit["nontrivial_quotient_targets"], [])
        # A nontrivial setwise stabilizer remains, but it is not the kernel
        # of either proper divisor reduction U_33 -> U_3 or U_11.
        self.assertEqual(unit["multiplicative_stabilizer"], [1, 4, 16, 25, 31])
        self.assertEqual(unit["multiplicative_stabilizer_size"], 5)

    def test_degree50_unit_group_reduction_to_25_is_trivial_kernel(self):
        row = build_report(50, [1, 7, 27, 30, 41, 44])
        self.assertTrue(row["is_hodge_by_exact_residue_test"])
        unit = next(x for x in row["gcd_layers"] if x["q"] == 50)
        row25 = next(x for x in unit["quotient_symmetries"]
                     if x["target_modulus"] == 25)
        self.assertEqual(row25["kernel_size"], 1)

    def test_m50_aoki_terminal_is_a_full_kernel_coset(self):
        row = build_report(50, [4, 14, 24, 30, 34, 44])
        self.assertTrue(row["is_hodge_by_exact_residue_test"])
        q25 = next(x for x in row["gcd_layers"] if x["q"] == 25)
        self.assertEqual(q25["normalized_entries"], [2, 7, 12, 17, 22])
        q5 = next(x for x in q25["quotient_symmetries"]
                  if x["target_modulus"] == 5)
        self.assertEqual(q5["kernel_size"], 5)
        self.assertTrue(q5["multiplicity_invariant"])
        self.assertEqual(q25["exact_kernel_coset_matches"][0]["target_modulus"], 5)


if __name__ == "__main__":
    unittest.main(verbosity=2)
