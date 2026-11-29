#!/usr/bin/env python3
"""Exclude whole upper blocks using exact boundary sums and counts."""

import argparse
from bisect import bisect_left
from dataclasses import dataclass
from fractions import Fraction
import json
from math import ceil, floor, gcd, isqrt, lcm
from pathlib import Path
import subprocess


def triangle(t):
    return t * (t + 1) // 2


def root_lower(mass):
    scale = 1 << 80
    root = isqrt((8 * mass + 1) * scale * scale)
    return Fraction(root - scale, 2 * scale)


@dataclass(frozen=True)
class Block:
    left: int
    step: int
    count: int
    capacity: int
    residual_sum: int
    initial_sum: int
    terminal_sum: int

    @classmethod
    def make(cls, first, last, step, count, initial_sum, terminal_sum):
        if not 0 < first <= last or not 0 < count or (last - first) % step:
            raise ValueError("invalid block progression")
        capacity = (last - first) // step - count + 1
        base = first * count + step * count * (count - 1) // 2
        residual, remainder = divmod(terminal_sum - initial_sum - base, step)
        if remainder or capacity < 0 or not 0 <= residual <= count * capacity:
            raise ValueError("infeasible block endpoints")
        return cls(first, step, count, capacity, residual, initial_sum, terminal_sum)

    def bounds(self, rank):
        tail = self.count - rank
        quotient, remainder = divmod(self.residual_sum, self.count)
        base = self.initial_sum + rank * self.left + self.step * rank * (rank - 1) // 2
        low = max(0, self.residual_sum - tail * self.capacity)
        high = rank * quotient + max(0, remainder - tail)
        return base + self.step * low, base + self.step * high

    def distance_bound(self, mass):
        """Lower bound for the distance to any prefix allowed by this block."""
        if mass < self.initial_sum:
            return self.initial_sum - mass
        if mass > self.terminal_sum:
            return mass - self.terminal_sum
        left, right = 0, self.count
        while left < right:
            middle = (left + right) // 2
            if self.bounds(middle)[1] < mass:
                left = middle + 1
            else:
                right = middle
        low, _ = self.bounds(left)
        if low <= mass:
            return 0
        _, previous = self.bounds(left - 1)
        return min(low - mass, mass - previous)

    def strip(self):
        """Return a rational affine strip containing every inverse triangular rank."""
        root_error = Fraction(1, 1 << 81)
        start, end = map(root_lower, (self.initial_sum, self.terminal_sum))
        slope = (end - start) / self.count
        slope_low = max(Fraction(0), slope - root_error / self.count)
        slope_high = slope + root_error / self.count
        deviation_low = (slope_low**2 - self.step) / 2 - Fraction(
            self.step * self.capacity, self.count
        )
        deviation_high = (slope_high**2 - self.step) / 2
        max_product = (self.count // 2) * ((self.count + 1) // 2)
        denominator = start + Fraction(1, 2)
        lower_offset = start + min(Fraction(0), deviation_low * max_product) / denominator
        upper_offset = start + root_error + max(Fraction(0), deviation_high * max_product) / denominator
        return slope, lower_offset, upper_offset


def floor_sum(count, denominator, slope, intercept):
    """Sum floor((slope*i + intercept)/denominator) over 0 <= i < count."""
    answer = 0
    while count:
        q, slope = divmod(slope, denominator)
        answer += q * count * (count - 1) // 2
        q, intercept = divmod(intercept, denominator)
        answer += q * count
        top = slope * count + intercept
        if top < denominator:
            break
        count, intercept = divmod(top, denominator)
        denominator, slope = slope, denominator
    return answer


def affine_sum(left, right, slope, offset):
    denominator = lcm(slope.denominator, offset.denominator)
    a, b = int(slope * denominator), int(offset * denominator)
    return floor_sum(right - left + 1, denominator, a, a * left + b)


def sparse_points(left, right, slope, low, high, total):
    """Enumerate points in a thin strip by pruning zero-count rank ranges."""
    if total == 0:
        return
    if left == right:
        for value in range(ceil(low + slope * left), floor(high + slope * left) + 1):
            yield left, value
        return
    middle = (left + right) // 2
    first = point_count(left, middle, slope, low, high)
    yield from sparse_points(left, middle, slope, low, high, first)
    yield from sparse_points(middle + 1, right, slope, low, high, total - first)


def point_count(left, right, slope, low, high):
    return (
        affine_sum(left, right, slope, high)
        + affine_sum(left, right, -slope, -low)
        + right - left + 1
    )


def prime_triangles(block):
    """Use triangular parity to count four residue slices of the strip."""
    slope, low, high = block.strip()
    total = 0
    candidates = []
    for t_residue in range(4):
        rank_parity = (triangle(t_residue) - block.initial_sum) % 2
        first, last = 1 - rank_parity, (block.count - rank_parity) // 2
        if first > last:
            continue
        slope_slice = slope / 2
        low_slice, high_slice = (
            (offset + slope * rank_parity - t_residue) / 4 for offset in (low, high)
        )
        size = point_count(first, last, slope_slice, low_slice, high_slice)
        total += size
        for j, v in sparse_points(first, last, slope_slice, low_slice, high_slice, size):
            rank, t = 2 * j + rank_parity, 4 * v + t_residue
            mass = triangle(t)
            minimum, maximum = block.bounds(rank)
            if t >= 0 and minimum <= mass <= maximum:
                candidates.append((rank, t))
    return total, sorted(candidates)


def parity_diagonals(block, numerator, denominator):
    if denominator <= 0 or gcd(numerator, denominator) != 1:
        raise ValueError("the direction must be reduced with positive denominator")
    if numerator % 4 != 2 or denominator % 2 != 1:
        raise ValueError("the direction does not preserve the parity obstruction")
    slope, low, high = block.strip()
    delta = numerator - denominator * slope
    first = ceil(min(delta, block.count * delta) - denominator * high)
    last = floor(max(delta, block.count * delta) - denominator * low)
    inverse = pow(numerator, -1, denominator)
    for z in range(first, last + 1):
        k = z * inverse % denominator
        t = (numerator * k - z) // denominator
        if triangle(t) % 2 == (block.initial_sum + k) % 2:
            raise ValueError(f"parity admits diagonal {z}")
    return [first, last]


def check_case(upper, lower, diagonal=None):
    (p0, i0, y0), (p1, i1, y1) = upper
    if not 2 <= p0 < p1 or i0 > i1:
        raise ValueError("invalid upper cuts for an odd progression")
    if i1 == i0:
        if y0 != y1:
            raise ValueError("upper sums differ at equal ranks")
        return {"upper_ranks": 0, "strip_pairs_after_parity": 0, "upper_envelope_pairs": 0, "survivors": []}
    prime_block = Block.make((p0 + 1) | 1, p1 - (1 - p1 % 2), 2, i1 - i0, y0, y1)
    if diagonal is not None:
        direction, interval = diagonal["direction"], diagonal["interval"]
        if parity_diagonals(prime_block, *direction) != interval:
            raise ValueError("diagonal interval mismatch")
    strip_count, candidates = prime_triangles(prime_block)
    survivors = candidates
    distance_bound = None
    if lower is not None:
        lower_data = [(b, b - rank, triangle(b) - mass) for b, rank, mass in lower]
        if len(lower_data) < 2 or not lower_data[0][2] <= y0 < y1 <= lower_data[-1][2]:
            raise ValueError("the lower block does not cover the upper mass interval")
        nonprime_blocks = [
            Block.make(b0 + 1, b1, 1, j1 - j0, c0, c1)
            for (b0, j0, c0), (b1, j1, c1) in zip(lower_data, lower_data[1:])
        ]
        terminal_sums = [block.terminal_sum for block in nonprime_blocks]
        survivors = []
        for rank, t in candidates:
            mass = triangle(t)
            block = nonprime_blocks[bisect_left(terminal_sums, mass)]
            distance = block.distance_bound(mass)
            distance_bound = distance if distance_bound is None else min(distance_bound, distance)
            if not distance:
                survivors.append((rank, t))
    result = {
        "upper_ranks": prime_block.count,
        "strip_pairs_after_parity": strip_count,
        "upper_envelope_pairs": len(candidates),
        "survivors": [list(pair) for pair in survivors],
    }
    if distance_bound is not None:
        result["minimum_lower_distance_bound"] = distance_bound
    return result


def query(path, x, algorithm, threads):
    result = subprocess.check_output([str(path.resolve()), str(x), algorithm, f"--threads={threads}"], text=True)
    return int(result.strip())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path)
    parser.add_argument("--primesum", type=Path)
    parser.add_argument("--primecount", type=Path)
    parser.add_argument("--threads", type=int, default=2)
    args = parser.parse_args()
    if bool(args.primesum) != bool(args.primecount):
        parser.error("supply both oracle paths or neither")
    document = json.loads(args.record.read_text(encoding="utf-8"))
    seen = {}
    for case in document["blocks"]:
        for x, rank, mass in case["upper"] + (case.get("lower") or []):
            if x in seen:
                if seen[x] != (rank, mass):
                    raise ValueError(f"inconsistent repeated anchor at {x}")
                continue
            if args.primesum:
                for algorithm in ("--gourdon", "--deleglise-rivat"):
                    if query(args.primecount, x, algorithm, args.threads) != rank:
                        raise ValueError(f"prime count mismatch at {x} using {algorithm}")
                for algorithm in ("--deleglise_rivat", "--lmo"):
                    if query(args.primesum, x, algorithm, args.threads) != mass:
                        raise ValueError(f"prime sum mismatch at {x} using {algorithm}")
            seen[x] = (rank, mass)
        result = check_case(case["upper"], case.get("lower"), case.get("diagonal"))
        if "result" in case and result != case["result"]:
            raise ValueError(f"result mismatch at {case['upper'][0][0]}")
        print(json.dumps({"interval": [v[0] for v in case["upper"]], **result}), flush=True)
    if "verified_anchors" in document and document["verified_anchors"] != len(seen):
        raise ValueError("anchor count mismatch")
    if "endpoint_evaluations_with_dual_audit" in document and document["endpoint_evaluations_with_dual_audit"] != 4 * len(seen):
        raise ValueError("dual audit evaluation count mismatch")
    if "next_triangle_index" in document:
        mass = max(case["upper"][-1][2] for case in document["blocks"])
        t = (isqrt(8 * mass + 1) + 1) // 2
        if t != document["next_triangle_index"] or triangle(t) - 1 != document["inclusive_value_bound"]:
            raise ValueError("upper mass and inclusive bound mismatch")
    print(json.dumps({"anchors": len(seen), "oracle_evaluations": 4 * len(seen) if args.primesum else 0}))


if __name__ == "__main__":
    main()
