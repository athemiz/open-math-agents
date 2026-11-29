"""Rebuild the rank proof using the existing finite-bound and Mathlib objects."""
from argparse import ArgumentParser
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = ("EqualRanks", "RankCountEnvelope", "ChebyshevRanks", "ThreeToOne")


def main():
    sys.stdout.reconfigure(encoding="utf8")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--only", choices=MODULES)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    mathlib = args.mathlib.resolve()
    certificate = ROOT / "excesso-zero-nov29" / "lean"
    dependencies = runpy.run_path(str(certificate / "build.py"))["DEPENDENCIES"]
    paths = [mathlib / ".lake/build/lib/lean",
             *sorted(mathlib.glob(".lake/packages/*/.lake/build/lib/lean")),
             out, certificate, *(ROOT / name for name in dependencies), ROOT]
    environment = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)))
    modules = (args.only,) if args.only else MODULES
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for module in modules:
        cmd = [str(args.lean.resolve()), "-j", "2", f"--root={HERE}",
               "-o", str(out / (module + ".olean")), str(HERE / (module + ".lean"))]
        result = subprocess.run(cmd, env=environment, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf8")
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        reports = re.findall(r"depends on axioms: \[([^\]]+)\]", result.stdout)
        if not reports or any(set(names.split(", ")) - allowed for names in reports):
            raise RuntimeError(f"Unexpected axiom report for {module}")


if __name__ == "__main__":
    main()
