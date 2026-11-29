"""Independently reconstruct the Pell targets and recalculate one side at its final cutoffs."""

import argparse
from collections import Counter
import json
from math import isqrt
from pathlib import Path
from subprocess import check_output


def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    for divisor in range(5, isqrt(n) + 1, 6):
        if n % divisor == 0 or n % (divisor + 2) == 0:
            return False
    return True


def pell_audit(limit):
    targets, first_omitted = [], {}
    # Each coordinate obeys the scalar trace recurrence. Check minimality in x.
    for d, first in ((1, 3), (3, 5), (5, 19), (6, 7), (7, 15)):
        for x in range(2, first + 1):
            quotient, rem = divmod(x * x - 1, 8 * d)
            is_solution = rem == 0 and isqrt(quotient) ** 2 == quotient
            assert is_solution == (x == first)
        prev, x = 1, first
        while True:
            value, remainder = divmod(x * x - 1, 8)
            y = isqrt(value // d)
            assert not remainder and d * y * y == value
            if value > limit:
                first_omitted[d] = value
                break
            targets.append((value, d, y, (x - 1) // 2))
            prev, x = x, 2 * first * x - prev
    # D=2 would give (x-4y)(x+4y)=1, with only the zero value.
    small_limit = min(limit, 1000000)
    brute = set()
    for t in range(1, isqrt(2 * small_limit) + 1):
        value = t * (t + 1) // 2
        if value <= small_limit:
            for d in (1, 2, 3, 5, 6, 7):
                if d * isqrt(value // d) ** 2 == value:
                    brute.add(value)
    assert brute == {v for v, _, _, _ in targets if v <= small_limit}
    return sorted(targets), first_omitted


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path)
    parser.add_argument("--side", choices=("nonprime", "prime"), required=True)
    parser.add_argument("--method", choices=("lmo", "deleglise_rivat"), required=True)
    parser.add_argument("--primesum", required=True)
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    data = json.loads(args.records.read_bytes())
    rows = data["rows"]
    targets, omitted = pell_audit(data["inclusive_limit"])
    assert targets == [(r["value"], r["squarefree_part"], r["square_root_of_quotient"], r["triangular_index"]) for r in rows]
    hits = []
    for i, row in enumerate(reversed(rows)):
        target = row["value"]
        cut = row[args.side]["cutoff"]
        assert prime(cut) == (args.side == "prime")
        mass = int(check_output([args.primesum, str(cut), "--" + args.method, f"-t{args.threads}"]))
        actual = mass if args.side == "prime" else cut * (cut + 1) // 2 - mass
        assert actual == row[args.side]["at"] and actual - cut == row[args.side]["before"]
        assert actual - cut < target <= actual
        if actual == target:
            hits.append(target)
        print(f"{i+1}/{len(rows)} cutoff={cut}", flush=True)
    result = dict(side=args.side, exact_prime_sum_method=args.method, inclusive_limit=data["inclusive_limit"],
                  candidate_count=len(rows), by_squarefree_part=dict(Counter(r["squarefree_part"] for r in rows)),
                  first_omitted_by_part=omitted, hits=sorted(hits))
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
