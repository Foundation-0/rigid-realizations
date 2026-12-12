"""Independent small matrix controls and negative tests for the fold system."""

import importlib.util
import unittest
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent


def sibling(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


folds = sibling("folds")
stiffness = sibling("stiffness")


class MarginTests(unittest.TestCase):
    def test_sylvester_strict_boundary(self):
        # Eigenvalues 25 and 49 with an off-diagonal coupling.
        g = ((37, 12), (12, 37))
        self.assertTrue(stiffness.above(g, 24))
        self.assertFalse(stiffness.above(g, 25))
        self.assertFalse(stiffness.above(g, 26))
        a, b = stiffness.singular_bracket(g)
        self.assertLess(a, 5)
        self.assertGreaterEqual(b, 5)
        with self.assertRaisesRegex(ValueError, "singular"):
            stiffness.singular_bracket(((4, 4), (4, 4)))

    def test_gap_includes_box_width(self):
        data = folds.proof.load()
        data.update(boxes=data["boxes"][:1], claimed_real_count=1)
        boxes = folds.proof.verify(data)
        lower, upper = stiffness.gaps(boxes)[0]
        self.assertTrue(0 < lower <= upper)
        with self.assertRaisesRegex(ValueError, "wide"):
            stiffness.gaps([(boxes[0][0], Q(1))])

    def test_cell_fails_near_flattening(self):
        split = (True, False, False)
        self.assertEqual(stiffness.cell([Q(4), Q(2), Q(2)], split), (12, Q(2, 9)))
        self.assertIsNone(stiffness.cell([Q(4), Q(1), Q(1)], split)[1])

    def test_curvature_and_fold_corruption(self):
        data = folds.proof.load(HERE / "certificates/g640.json")
        for side in ("low", "high"):
            row = folds.proof.load(HERE / f"certificates/fold-{side}.json")
            t, lo, hi = folds.fold(data, row)
            self.assertTrue(0 < t and lo <= hi)
            self.assertTrue(lo > 0 if side == "low" else hi < 0)
            row[-1] = str(t + Q(1, 10**15))
            with self.assertRaisesRegex(ValueError, "inclusion"):
                folds.fold(data, row)


if __name__ == "__main__":
    unittest.main()
