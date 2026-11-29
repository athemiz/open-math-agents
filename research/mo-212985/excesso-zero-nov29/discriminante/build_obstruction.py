"""Compile and check the modular certificates against the continuous Lean result."""

import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def build(lean, mathlib):
    build_dir = HERE.parent / "lean"
    spec = importlib.util.spec_from_file_location("coverage_build", build_dir / "build.py")
    coverage_build = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(coverage_build)
    library = mathlib / ".lake"
    paths = [library / "build/lib/lean", *library.glob("packages/*/.lake/build/lib/lean"),
             build_dir, *(ROOT / name for name in coverage_build.DEPENDENCIES), ROOT]
    module = HERE / "TerminalObstruction.lean"
    # Check the explicit small certificate and the nearest actual terminal
    # witnesses in the archived windows against the rows used by Lean.
    windows = json.loads((HERE / "witness_windows.json").read_bytes())["rows"]
    expected = [(5, 1, 3), *((r["Y"], r["nearest_witnessed_q"], r["nearest_q_witnesses"][0])
                              for r in windows)]
    section = module.read_text(encoding="utf8").split("def certificates :", 1)[1].split("set_option", 1)[0]
    actual = [tuple(map(int, row)) for row in re.findall(r"\((\d+), (\d+), (\d+)\)", section)]
    if actual != expected:
        raise ValueError("Lean certificate rows disagree with the archived windows")
    process = subprocess.run([str(lean.resolve()), "-j1", str(module)],
                             env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths))),
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (HERE / "TerminalObstruction.log").write_bytes(process.stdout)
    print(process.stdout.decode("utf8", "replace"))
    process.check_returncode()
    report = process.stdout.decode("utf8")
    for theorem in ("catalog", "exclusion", "uniqueness_of_remaining_witnesses"):
        match = re.search(rf"\.{theorem}' depends on axioms:\s*\[([^\]]+)\]", report)
        if not match or {a.strip() for a in match.group(1).split(",")} != coverage_build.AXIOMS:
            raise ValueError(f"Unexpected axioms for {theorem}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=ROOT / "lean-4.33.1-windows/bin/lean.exe")
    parser.add_argument("--mathlib", type=Path, default=ROOT / "mathlib")
    args = parser.parse_args()
    build(args.lean, args.mathlib.resolve())
