"""Emit the exact brackets, independent C inputs, expected verdicts and lifted boxes."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import contact
import origami
from exact import Q, records, require, totals


def rational(value):
    if type(value) is Q:
        return str(value)
    raise TypeError("unexpected certificate type")


def main(directory):
    geometry = origami.run()
    contacts = contact.run()
    require(len(records) == 51 and len(totals) == 27, "missing certificates")
    with (directory / "local").open("w", encoding="ascii") as inputs, \
         (directory / "verdict").open("w", encoding="ascii") as answers:
        for name, (p, interval, a, left, right, sign) in records.items():
            print(name, *interval, *p)
            print(name, len(a)-1, *a, file=inputs)
            print(name, left, right, sign, file=answers)
    with (directory / "global").open("w", encoding="ascii") as inputs, \
         (directory / "counts").open("w", encoding="ascii") as answers:
        for name, (p, n) in totals.items():
            print(name, len(p)-1, *p, file=inputs)
            print(name, n, file=answers)
    data = dict(origami=geometry, contacts=contacts)
    (directory / "boxes.json").write_text(
        json.dumps(data, default=rational, indent=2, sort_keys=True)+"\n", encoding="ascii")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: proof.py OUTPUT_DIRECTORY")
    main(Path(sys.argv[1]))
