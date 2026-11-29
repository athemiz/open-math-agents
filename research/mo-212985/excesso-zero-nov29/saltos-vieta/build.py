"""Compile the signed remainder theorem against the genuine prefix definitions."""

import argparse
import os
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=ROOT / "lean-4.33.1-windows/bin/lean.exe")
    parser.add_argument("--mathlib", type=Path, default=ROOT / "mathlib")
    args = parser.parse_args()
    lake = args.mathlib.resolve() / ".lake"
    libraries = [lake / "build/lib/lean", *lake.glob("packages/*/.lake/build/lib/lean"), ROOT]
    source = HERE / "SmallSignedRemainders.lean"
    proc = subprocess.run([str(args.lean.resolve()), "-j1", str(source)],
                          env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libraries))),
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    source.with_suffix(".log").write_bytes(proc.stdout)
    report = proc.stdout.decode("utf8", "replace")
    print(report)
    proc.check_returncode()
    for name in ("vieta_orbit", "quarter_remainder", "signed_remainder", "primitive_cofactor", "primitive_gap"):
        match = re.search(rf"\.{name}' depends on axioms:\s*\[([^\]]+)\]", report)
        if not match or {s.strip() for s in match.group(1).split(",")} != {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected axioms for {name}")


if __name__ == "__main__":
    main()
