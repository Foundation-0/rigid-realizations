"""Finite mutations of the real-root certificate and exact arithmetic checks."""

import importlib.util
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

# Load the sibling checker under Python's -I without importing discovery code.
spec = importlib.util.spec_from_file_location("verify", Path(__file__).with_name("verify.py"))
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class ProofTests(unittest.TestCase):
    def setUp(self):
        self.data = checker.load()
        self.data["boxes"] = self.data["boxes"][:1]
        self.data["claimed_real_count"] = 1
        self.box = self.data["boxes"][0]

    def test_catalogue_graphs(self):
        # Grasegger, Koutschan and Tsigaridas, Table 16
        # https://arxiv.org/pdf/1710.08237#page=22
        for name, code, perm in (
            ("G160", 49724126, [1, 3, 8, 5, 4, 7, 2, 6]),
            ("G640", 7345971057, [1, 2, 6, 7, 5, 9, 3, 4, 8]),
            ("G2560", 3559487592083, [1, 2, 10, 6, 3, 8, 5, 4, 7, 9]),
        ):
            with self.subTest(graph=name):
                n, edges, _ = checker.GRAPHS[name]
                self.assertEqual(sorted(perm), list(range(1, n+1)))
                self.assertEqual(len(edges), 3*n-6)
                self.assertEqual(len(set(edges)), len(edges))
                encoded = 0
                for u, v in edges:
                    self.assertTrue(1 <= u < v <= n)
                    i, j = sorted((perm[u-1], perm[v-1]))
                    encoded |= 1 << ((j-1)*(j-2)//2 + i-1)
                self.assertEqual(encoded, code)

    def test_reflection_pairs_and_distinct_vertices(self):
        for name in ("g160", "g640", "g2560"):
            data = checker.load(checker.DEFAULT.with_name(name+".json"))
            edges, lengths, boxes = checker.parse(data)
            pin, err = checker.frame(edges, lengths)
            self.assertEqual(err, 0)
            for a, b in zip(boxes[::2], boxes[1::2], strict=True):
                mirror = [(-hi, -lo) if i % 3 == 2 else (lo, hi)
                          for i, (lo, hi) in enumerate(a)]
                self.assertEqual(mirror, b)
                full = [(x, x) for x in pin] + a
                points = [full[j:j+3] for j in range(0, len(full), 3)]
                self.assertTrue(checker.disjoint(points))

    def test_single_root_and_parameter_margin(self):
        for name, n in (("g160", 8), ("g640", 9), ("g2560", 10)):
            with self.subTest(graph=name):
                data = checker.load(checker.DEFAULT.with_name(name+".json"))
                data["boxes"] = data["boxes"][:1]
                data["claimed_real_count"] = 1
                enclosures, step = checker.verify(data, with_step=True)
                points, radius = enclosures[0]
                self.assertEqual(len(points), n)
                self.assertGreater(radius, 0)
                self.assertGreater(step, 0)
                self.assertIsInstance(step, Fraction)
                self.assertTrue(all(type(x) is Fraction for point in points for x in point))

    def test_inflation_preserves_separation(self):
        # R = 1. A contraction cap alone would allow k=64, but k=8 touches.
        boxes = [[(Fraction(i-1), Fraction(i+1))] for i in (0, 16)]
        k, step = checker.basin(boxes, Fraction(1, 128), [1, 1], Fraction(1, 8))
        self.assertEqual(k, 4)
        self.assertEqual(step, Fraction(1))

    def test_dyadic_rounding_error_is_counted(self):
        # C is dyadic and cannot equal 5/3. Its residual against 3/5 must
        # include the error from rounding the matrix before elimination.
        y, d, defect = checker.preconditioner([[3]], 5)
        self.assertEqual(defect, [abs(5*d - 3*y[0][0])])
        self.assertGreater(defect[0], 0)

    def test_touching_closed_boxes(self):
        self.data["boxes"].append([[hi, str(Fraction(hi)+1)] for _, hi in self.box])
        self.data["claimed_real_count"] = 2
        with self.assertRaisesRegex(ValueError, "overlap"):
            checker.verify(self.data)

    def test_too_wide(self):
        for pair in self.box:
            lo, hi = map(Fraction, pair)
            pair[:] = [str(lo-10**6), str(hi+10**6)]
        with self.assertRaisesRegex(ValueError, "contraction"):
            checker.verify(self.data)

    def test_wrong_positive_bar(self):
        self.data["lengths"][-1] = str(Fraction(self.data["lengths"][-1])+1)
        with self.assertRaisesRegex(ValueError, "inclusion"):
            checker.verify(self.data)

    def test_singular_centre(self):
        self.box[:] = [["-1", "1"] for _ in self.box]
        with self.assertRaisesRegex(ValueError, "singular"):
            checker.verify(self.data)

    def test_collinear_pin(self):
        for edge, value in (([1, 2], "2"), ([1, 3], "1"), ([2, 3], "1")):
            self.data["lengths"][self.data["edges"].index(edge)] = value
        with self.assertRaisesRegex(ValueError, "pin"):
            checker.verify(self.data)

    def test_exact_pin_irrational_height(self):
        edges = ((1, 2), (1, 3), (2, 3))
        pin, err = checker.frame(edges, [Fraction(2)]*3)
        self.assertLess(pin[7]**2, 3)
        self.assertGreater((pin[7]+err)**2, 3)

    def test_mislabelling_and_types(self):
        for key, bad in (("graph", "G"), ("n", 7), ("complex_count", 1),
                         ("edges", self.data["edges"][::-1]), ("pinned", [True, 2, 3]),
                         ("unknowns", []), ("claimed_real_count", 2),
                         ("claimed_real_count", True)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                checker.verify({**self.data, key: bad})

    def test_inexact_or_malformed_interval(self):
        for bad in ("0.25", "1/0", 1, True, "nan", "1e-8"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.box[0][0] = bad
                checker.verify(self.data)

    def test_ambiguous_json(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "case.json"
            for bad in ('{"n":8,"n":9}', '1.0', 'NaN', 'Infinity'):
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    path.write_text(bad, encoding="utf-8")
                    checker.load(path)


if __name__ == "__main__":
    unittest.main()
