"""Certify the closest phase-grid levels on both sides of each A066527 endpoint."""

import argparse
import json
from math import isqrt
from pathlib import Path

from check_a066527_levels import (
    clipped_cells, floor_gap, is_prime, levels, pack, prime_divisors_through,
    strict_level_bounds, triangle,
)


def next_prime(p, trial):
    for x in range(p + 1, 2 * p):
        if is_prime(x, trial):
            return x
    raise ArithmeticError(f"No prime found after {p} in the search interval")


def forward_cells(row, limit, trial):
    s = triangle(row["triangular_index"])
    b = row["lower_anchor"]
    c = s + row["excess"]
    u = triangle(b) - c
    relative_count = 0
    before = c - b
    while True:
        low, high = max(s, before), min(limit, c)
        if low < high:
            yield low, high, b, u, relative_count
        if c >= limit:
            return
        before = c
        b += 1
        while is_prime(b, trial):
            u += b
            relative_count += 1
            b += 1
        c += b
        assert c == triangle(b) - u


def ceil_gap(s, u, q):
    lower = floor_gap(s, u, q)
    remainder = 8*q*q*u - 4*lower**2
    equal = remainder >= 0 and remainder**2 == 16*q*q*lower**2*(8*s + 1)
    return lower + int(not equal)


def check(row, trial):
    p, t = row["terminal_prime"], row["triangular_index"]
    s = triangle(t)
    successor = next_prime(p, trial)
    far = s + successor
    left = list(clipped_cells(row, trial))
    right = list(forward_cells(row, far, trial))
    assert left[0][1] == right[0][0] == s
    assert left[-1][0] == s - p and right[-1][1] == far
    assert all(a[1] == b[0] for a, b in zip(right, right[1:]))
    u_at_s = left[0][3]
    _, _, _, u_far, k_far = right[-1]

    for q in range(2, 129):
        earlier = [level for level in levels(left, q, s) if level[0] < s]
        later = levels(right, q, s)
        first_left, last_left = strict_level_bounds(left, q, s)
        first_right = 1 - ceil_gap(s, u_at_s, q)
        last_right = q*k_far - ceil_gap(far, u_far, q)
        assert [level[4] for level in earlier] == list(range(first_left, last_left + 1))
        assert [level[4] for level in later] == list(range(first_right, last_right + 1))
        if not earlier or not later:
            continue
        left_label, right_label = earlier[-1][4], later[0][4]
        has_integral_phase = (
            right_label - left_label == 2 and (left_label + 1) % q == 0
        )
        assert has_integral_phase == (row["excess"] == 0)
        assert right_label - left_label == 1 + int(has_integral_phase)
        distance_left, distance_right = earlier[-1][-1], -later[0][-1]
        return {
            "p": p, "next_prime": successor, "s": s, "adjacent_prime_sums": [s - p, far],
            "q_minimum": q, "level_before": pack(q, earlier[-1]),
            "level_after": pack(q, later[0]), "labels_mod_q": [left_label % q, right_label % q],
            "label_difference": right_label - left_label, "triple": has_integral_phase,
            "left_distance": str(distance_left), "right_distance": str(distance_right),
            "total_distance": str(distance_left + distance_right),
        }
    raise ArithmeticError(f"No bilateral sample of size at most 128 at p={p}")


def main():
    research = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchors", type=Path, default=research / "two_index_windows.json")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    rows = json.loads(args.anchors.read_text(encoding="utf-8"))["known_anchors"]
    trial = prime_divisors_through(isqrt(2 * max(row["terminal_prime"] for row in rows)))
    result = [check(row, trial) for row in rows]
    output = json.dumps({"rows": result}, indent=2) + "\n"
    if args.output:
        args.output.write_text(output, encoding="utf-8")
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
