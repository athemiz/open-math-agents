"""Replay both sides of the determinant classification for reduced cofactor 31."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent.parent
SMALL = ROOT / "centros-primitivos"
LARGE = ROOT / "altura-e-determinante"
PIVOT = 50_000_000


def output(command, folder):
    return subprocess.check_output(command, cwd=folder, text=True)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    if not __debug__:
        raise RuntimeError("run without Python optimization")
    python = [sys.executable, "-B"]
    print(output([*python, "intervalo_da_excecao.py"], ROOT / "intervalo-da-excecao").strip())
    config = json.loads((LARGE / "cells.json").read_bytes())
    require(config["min_p"] == PIVOT + 1, "the two intervals must cover all positive P")
    output([*python, "check_height.py", "--cells", str(len(config["h_intervals"])),
            "--min-p", str(PIVOT+1), "--check", "cells.json"], LARGE)

    with TemporaryDirectory() as directory:
        exe = ".exe" if sys.platform == "win32" else ""
        small = str(Path(directory) / ("centers" + exe))
        large = str(Path(directory) / ("heights" + exe))
        subprocess.run(["go", "build", "-o", small, "centros.go", "direto.go"], cwd=SMALL, check=True)
        subprocess.run(["go", "build", "-o", large, "scan_height.go"], cwd=LARGE, check=True)
        output([*python, "compare_reference.py", small], SMALL)
        by_label = json.loads(output([small, "-max", str(PIVOT)], SMALL))
        direct = json.loads(output([small, "-max", str(PIVOT), "-direct"], SMALL))
        require([row["c"] for row in by_label] == [1, 2, 31, 62], "missing square allocation")
        require(len(direct) == len(by_label), "missing direct check")
        for left, right in zip(by_label, direct):
            require(all(left[k] == right[k] for k in ["c", "modular", "primitive", "hits"]),
                    "the two methods disagree on a small-center class")
            require(not left["hits"], "a small-center determinant survived")
        print("Small centers:", sum(row["primitive"] for row in by_label), "primitive pairs, no survivor")

        raw = output([large, "-cells", "cells.json"], LARGE)
        checked = Path(directory) / "large.json"
        checked.write_text(raw, encoding="utf8")
        output([*python, "check_height.py", "--audit-scan", "cells.json", str(checked)], LARGE)
        result = json.loads(raw)
        expected_pairs = sum(config["full_odd_pair_counts"])
        require(result["odd_pairs"] == expected_pairs, "ratio-pair total differs from the floor sum")
        require(result["denominators"] == sum((a+1)//2 for a in config["limits"]),
                "incomplete enumeration of odd denominators")
        require(not result["needs_big_integer_replay"], "unprocessed large quotients")
        require(not result["candidates"], "a large-center determinant survived")
        print("Large centers:", expected_pairs, "ratio pairs,", result["progression_points"],
              "progression points, no survivor")


if __name__ == "__main__":
    main()
