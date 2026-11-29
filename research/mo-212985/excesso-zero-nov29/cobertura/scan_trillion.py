"""Run one of the two exhaustive scans from the near-pair extension to 10^27."""

import argparse
import json
import subprocess
import sys
from pathlib import Path


START = 36_400_000_000_000
END = 45_500_000_000_000
CHUNK = 700_000_000_000


def scan(method, location, drivers, library, primesum, jobs):
    script = drivers / ("busca_em_blocos.py" if method == "blocks" else "distancias_em_lacunas.py")
    extra = ["--width", "2048"] if method == "blocks" else ["--radius", "0"]
    parts = []
    for lo in range(START, END, CHUNK):
        hi = min(lo + CHUNK, END)
        target = location / f"{method}-{hi}.json"
        args = [sys.executable, "-B", str(script), str(lo), str(hi), "--jobs", str(jobs),
                "--primesum", str(primesum), "--library", str(library), *extra]
        if not target.exists():
            temporary = target.with_suffix(".partial")
            subprocess.run([*args, "--output", str(temporary)], check=True)
            temporary.replace(target)
        part = json.loads(target.read_bytes())
        if (part["start_exclusive"], part["end_inclusive"]) != (lo, hi):
            raise ValueError(f"Mismatched endpoints in {target}")
        parts.append(part)
        print(f"Completed {method} through {hi}, {len(part['hits'])} candidate(s).", flush=True)
    combined = location / f"{method}-complete.json"
    combined.write_text(json.dumps(parts, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("method", choices=["blocks", "gaps"])
    for name in ("location", "drivers", "library", "primesum"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    scan(args.method, args.location, args.drivers, args.library, args.primesum, args.jobs)
