#!/usr/bin/env python3
"""Exclude surviving primitive directions using one lower anchor per window."""

import argparse
from fractions import Fraction as F
import json
from math import ceil, floor
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
WINDOWS = HERE / "windows.json"


def exp_interval(x):
    assert 0 <= x < 251
    total = term = F(1)
    for j in range(1, 250):
        term = term * x / j
        total += term
    return total, total + term * x / 250 / (1 - x / 251)


def triangle(t):
    return F(t * (t + 1), 2)


def remaining_windows(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    assert data["windows"]
    for row in data["windows"]:
        left, right = map(F, row["log_interval"])
        assert left <= right
        first = ceil(exp_interval(left)[0])
        last = floor(exp_interval(right)[1])
        yield tuple(row["direction"]), (left, right), (first, last)


def query(path, cutoff, algorithm, threads, *extra):
    command = [str(path.resolve()), str(cutoff), algorithm, f"--threads={threads}", *extra]
    return int(subprocess.check_output(command, text=True).strip())


def oracle_anchor(b, sums, counts, threads, lmo):
    count = query(counts, b, "--gourdon", threads)
    assert count == query(counts, b, "--deleglise-rivat", threads)
    mass = query(sums, b, "--deleglise_rivat", threads)
    assert mass == query(sums, b, "--deleglise_rivat", threads, "--alpha=2")
    if lmo:
        assert mass == query(sums, b, "--lmo", threads)
    return {"cutoff": b, "pi": count, "P": mass}


def sign_enclosure(b0, b1, mass, ratio, target_index):
    initial = mass - triangle(target_index)
    width = b1 - b0
    step_low = min(F(0), b0 + 1 - ratio * (target_index + ratio * width + (1 + ratio) / 2))
    step_high = max(F(0), b1 - ratio * (target_index + (1 + ratio) / 2))
    lower_bound, upper_bound = initial + width * step_low, initial + width * step_high
    assert lower_bound > 0 or upper_bound < 0
    return {
        "anchor_target_index": str(target_index),
        "anchor_difference": str(initial),
        "one_step_bounds": [str(step_low), str(step_high)],
        "all_differences": [str(lower_bound), str(upper_bound)],
        "outward_integer_bounds": [floor(lower_bound), ceil(upper_bound)],
        "sign": 1 if lower_bound > 0 else -1,
    }


def exclude(direction, log_interval, cutoffs, anchor):
    n, _, w = direction
    b0, b1 = cutoffs
    assert 0 < n < w and b0 <= b1 and anchor["cutoff"] == b0
    nonprime_rank = b0 - anchor["pi"]
    ratio = F(w, w - n)
    mass = triangle(b0) - anchor["P"]
    target_from_zero = ratio * nonprime_rank
    shift = 7 - 5 * ratio
    return {
        "direction": list(direction),
        "log_cutoffs": [str(x) for x in log_interval],
        "integer_cutoffs": list(cutoffs),
        "anchor": anchor,
        "target_shift_from_zero_to_28": str(shift),
        "origins": {
            "from_28": sign_enclosure(b0, b1, mass, ratio, target_from_zero + shift),
            "from_zero": sign_enclosure(b0, b1, mass, ratio, target_from_zero),
        },
    }


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--windows", type=Path, default=WINDOWS)
    parser.add_argument("--primesum", type=Path)
    parser.add_argument("--primecount", type=Path)
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--lmo", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    if bool(args.primesum) != bool(args.primecount):
        parser.error("supply both oracle paths or neither")
    if args.lmo and not args.primesum:
        parser.error("rechecking by LMO requires the oracle paths")
    if not args.primesum and not args.check:
        parser.error("supply oracle paths or a record to check")
    old = json.loads(args.check.read_text(encoding="utf-8")) if args.check else None
    saved = {tuple(row["direction"]): row["anchor"] for row in old["exclusions"]} if old else {}
    answers = []
    for direction, log_interval, cutoffs in remaining_windows(args.windows):
        if args.primesum:
            anchor = oracle_anchor(cutoffs[0], args.primesum, args.primecount, args.threads, args.lmo)
        else:
            anchor = saved[direction]
        answers.append(exclude(direction, log_interval, cutoffs, anchor))
    record = {"exclusions": answers}
    if args.check:
        assert record == old
    encoded = json.dumps(record, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded, encoding="utf-8")
    print(encoded)


if __name__ == "__main__":
    main()
