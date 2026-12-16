"""Negative controls and combinatorial checks for the G160 upper bound."""

import importlib.util
import unittest
from itertools import combinations, permutations
from pathlib import Path

spec = importlib.util.spec_from_file_location("nonreal", Path(__file__).with_name("nonreal.py"))
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class ComplexTests(unittest.TestCase):
    def test_degree_bound(self):
        # Cayley–Menger support and multilinear coefficient in NONREAL.md.
        blocks = ("12347", "12457", "12578", "12568")
        edges = set(checker.real.EDGES)
        cliques = [set(combinations(map(int, block), 2)) for block in blocks]
        self.assertTrue(edges <= set.union(*cliques))
        support = [clique-edges for clique in cliques]
        missing = set.union(*support)
        self.assertEqual(missing, {(1, 7), (1, 8), (2, 4), (2, 5)})
        terms = sum(all(edge in row for edge, row in zip(p, support))
                    for p in permutations(missing))
        self.assertEqual(2 * 2**4 * terms, 160)

    def test_full_complex_set(self):
        extra = checker.real.load(checker.DEFAULT)
        self.assertGreater(checker.verify_nonreal(checker.real.load(), extra), 0)

    def test_duplicate(self):
        extra = checker.real.load(checker.DEFAULT)
        extra["centres"][1] = extra["centres"][0]
        with self.assertRaisesRegex(ValueError, "overlapping"):
            checker.read_centres(extra, 16)

    def test_wrong_count(self):
        extra = checker.real.load(checker.DEFAULT)
        extra["centres"].pop()
        with self.assertRaisesRegex(ValueError, "count"):
            checker.read_centres(extra, 16)

    def test_real_locus(self):
        extra = checker.real.load(checker.DEFAULT)
        for z in extra["centres"][0]:
            z[1] = 0
        with self.assertRaisesRegex(ValueError, "real locus"):
            checker.read_centres(extra, 16)

    def test_forged_complex_coordinate(self):
        extra = checker.real.load(checker.DEFAULT)
        extra["centres"][0][2][1] += extra["scale"]
        with self.assertRaisesRegex(ValueError, "inclusion"):
            checker.verify_nonreal(checker.real.load(), extra)


if __name__ == "__main__":
    unittest.main()
