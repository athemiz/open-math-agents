"""Independently reconstruct all hits in the ten published anchor rectangles."""

import argparse
import json
from math import isqrt
from pathlib import Path
from subprocess import check_output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path)
    parser.add_argument("--primesum", type=Path, required=True)
    parser.add_argument("--primesieve", type=Path, required=True)
    args = parser.parse_args()
    anchors = json.loads(args.record.read_text(encoding="utf8"))["known_anchors"]

    def sum_primes(x):
        return int(check_output([str(args.primesum.resolve()), str(x), "-l", "-t2"], text=True))

    tested = 0
    for entry in anchors:
        b, t = entry["lower_anchor"], entry["triangular_index"]
        low, high = b-entry["radius"], b+entry["radius"]
        width = entry["half_width"]
        prefix = sum_primes(low)
        assert sum_primes(entry["terminal_prime"]) == t*(t+1)//2
        assert b*(b+1)//2 - sum_primes(b) == t*(t+1)//2 + entry["excess"]
        assert b*(b-1)//2 - sum_primes(b-1) < t*(t+1)//2
        listing = check_output([str(args.primesieve.resolve()), str(low+1), str(high), "-p"])
        primes = list(map(int, listing.split()))
        assert len(primes)+1 == entry["lower_prefixes"]
        inputs = [(x-t, x*(x+1)//2) for x in range(t-width, t+width+1)]
        found = []
        for pos, cutoff in enumerate([low, *primes]):
            if pos:
                prefix += cutoff
            for shift, upper in inputs:
                tested += 1
                discriminant = 8*(upper+prefix)+1
                root = isqrt(discriminant)
                if root*root == discriminant:
                    found.append((cutoff,shift,(root-1)//2))
        expected = [(h["cutoff"],h["triangular_shift"],h["mixed_index"]) for h in entry["hits"]]
        assert sorted(found) == sorted(expected)
        assert prefix == sum_primes(high)
    print(f"Independently tested {tested:,} pairs at {len(anchors)} anchors.")


if __name__ == "__main__":
    main()
