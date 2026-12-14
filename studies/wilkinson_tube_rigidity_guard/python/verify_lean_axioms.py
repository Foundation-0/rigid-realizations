#!/usr/bin/env python3
"""Exhaustive Pure-Init Lean 4.36.0 theorem, banned-token, and axiom auditor.

Scans every `.lean` file under `lean/WilkinsonRigidityGuard/`, strips block
and line comments, rejects banned tactics/declarations (`sorry`, `admit`,
`axiom`, `native_decide`, `omega`, `grind`, `funext`), discovers every public
`theorem`, and invokes `lake env lean` with `#print axioms` on every single
theorem to verify `axioms ⊆ {propext}`.
"""

from __future__ import annotations

import os
import pathlib
import re
import subprocess
import sys
import tempfile


BANNED_TOKENS = ("sorry", "admit", "native_decide", "omega", "grind", "funext")
ALLOWED_AXIOMS = frozenset({"propext"})


def strip_comments(source: str) -> str:
    """Strip nested Lean block comments `/- ... -/` and line comments `-- ...`."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_string = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                i += 1
        else:
            if ch == '"':
                in_string = True
                out.append(ch)
                i += 1
            elif ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and source[i] != "\n":
                    i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def main() -> int:
    study_root = pathlib.Path(__file__).resolve().parent.parent
    lean_root = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (study_root / "lean")
    src_dir = lean_root / "WilkinsonRigidityGuard"
    if not src_dir.is_dir():
        print(f"FAIL: source directory not found: {src_dir}", file=sys.stderr)
        return 1

    theorems: list[tuple[str, str]] = []
    per_module: dict[str, list[str]] = {}

    lean_files = sorted(src_dir.glob("*.lean"))
    root_file = lean_root / "WilkinsonRigidityGuard.lean"
    if root_file.is_file():
        scan_files = [root_file] + lean_files
    else:
        scan_files = lean_files

    for path in scan_files:
        cleaned = strip_comments(path.read_text(encoding="utf-8"))
        for tok in BANNED_TOKENS:
            if re.search(rf"\b{tok}\b", cleaned):
                print(f"FAIL: banned token `{tok}` found in {path.name}", file=sys.stderr)
                return 1
        if re.search(r"^\s*axiom\b", cleaned, flags=re.M):
            print(f"FAIL: `axiom` declaration found in {path.name}", file=sys.stderr)
            return 1
        if path.parent == src_dir:
            mods: list[str] = []
            for match in re.finditer(r"^(?!private\s+)theorem\s+([A-Za-z0-9_']+)", cleaned, flags=re.M):
                name = match.group(1)
                theorems.append((path.stem, f"WilkinsonRigidityGuard.{name}"))
                mods.append(name)
            per_module[path.stem] = mods

    if not theorems:
        print("FAIL: zero public theorems discovered", file=sys.stderr)
        return 1

    print(f"DISCOVERED_PUBLIC_THEOREMS={len(theorems)}")
    for mod, names in per_module.items():
        print(f"  {mod}: {len(names)} theorems")

    base_tmp = os.environ.get("RIGID_WILKINSON_TMPDIR") or None
    with tempfile.TemporaryDirectory(prefix="lean_axiom_audit_", dir=base_tmp) as tmpdir:
        check_file = pathlib.Path(tmpdir) / "CheckAllAxioms.lean"
        lines = ["import WilkinsonRigidityGuard"]
        for _, fq in theorems:
            lines.append(f"#print axioms {fq}")
        check_file.write_text("\n".join(lines) + "\n", encoding="utf-8")

        proc = subprocess.run(
            ["lake", "env", "lean", str(check_file)],
            cwd=str(lean_root),
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            print(f"FAIL: `lake env lean` exited with {proc.returncode}", file=sys.stderr)
            print(proc.stdout, file=sys.stderr)
            print(proc.stderr, file=sys.stderr)
            return 1

    zero_axiom = 0
    propext_only = 0
    bad: list[tuple[str, list[str]]] = []
    checked = 0
    for raw_line in proc.stdout.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        m_some = re.match(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", line)
        if m_none:
            checked += 1
            zero_axiom += 1
        elif m_some:
            checked += 1
            thm = m_some.group(1)
            axs = {a.strip() for a in m_some.group(2).split(",") if a.strip()}
            if not axs.issubset(ALLOWED_AXIOMS):
                bad.append((thm, sorted(axs)))
            else:
                propext_only += 1
        else:
            print(f"FAIL: unexpected lean output: {line}", file=sys.stderr)
            return 1

    print(f"CHECKED={checked}/{len(theorems)} ZERO_AXIOM={zero_axiom} PROPEXT_ONLY={propext_only}")
    if checked != len(theorems):
        print(f"FAIL: checked count mismatch ({checked} != {len(theorems)})", file=sys.stderr)
        return 1
    if bad:
        print("FAIL: forbidden axioms detected:", file=sys.stderr)
        for thm, axs in bad:
            print(f"  {thm}: {axs}", file=sys.stderr)
        return 1

    print("ALL_THEOREMS_AXIOMS_SUBSET_PROPEXT=PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
