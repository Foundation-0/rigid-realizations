"""Recheck spatial certificates, enclose stiffness gaps and test cell bounds."""

import argparse
import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED = {"G160": 144, "G640": 312, "G2560": 824}


def sibling(name):
    """Load a fixed sibling under Python -I without extending the import path."""
    spec = importlib.util.spec_from_file_location(name, HERE / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="*", type=Path, help="defaults to all three certificates")
    parser.add_argument("--check-counts", action="store_true",
                        help="require the reported count on each supplied graph")
    args = parser.parse_args()
    verifier = sibling("verify")
    stiffness = sibling("stiffness")
    paths = args.paths or [HERE / "certificates" / (g.lower() + ".json") for g in EXPECTED]
    try:
        for path in paths:
            data = verifier.load(path)
            boxes = verifier.verify(data, report=True)
            graph = data["graph"]
            if not args.paths and path.stem != graph.lower():
                raise ValueError(f"unexpected graph in {path.name}")
            if args.check_counts and len(boxes) != EXPECTED[graph]:
                raise ValueError(f"{graph} expected {EXPECTED[graph]} boxes, got {len(boxes)}")
            if tuple(map(tuple, data["edges"])) != stiffness.GRAPHS[data["n"]]:
                raise ValueError("graph mismatch between stiffness audit and verifier")
            stiffness.audit(boxes, data["lengths"])
        stiffness.benchmark()
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
