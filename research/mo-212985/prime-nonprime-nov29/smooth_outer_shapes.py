"""Enumerate primitive three-square progressions with 53-smooth common difference."""

from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
import json
from itertools import combinations
from math import gcd
from pathlib import Path


PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
TABLE_HASH = "80f3cd4e2535285f9a5c5811d9646b60523f7caef6fb0506202af761a743da98"


def largest_smooth_prime(n):
    largest = 1
    for p in PRIMES:
        if n % p == 0:
            largest = p
            while n % p == 0:
                n //= p
        if n == 1:
            return largest
    return None


def solve(table):
    radical_max = {1: 1}
    for p in PRIMES:
        radical_max.update({d * p: p for d in radical_max})
    summary = {p: {"shapes": 0, "survivors": 0, "minimum": None} for p in PRIMES}
    by_exact_support = {}
    examples, four_prime, primitive, from_two_m = [], [], set(), set()
    digest = sha256()
    rows = 0
    with table.open("rb") as source:
        for line in source:
            digest.update(line)
            if line.startswith(b"#") or not line.strip():
                continue
            rad, left, plus, right, equals, total, _ = line.split()
            a, b, m = map(int, (left, right, total))
            assert plus == b"+" and equals == b"=" and a+b == m and gcd(a,b) == 1
            rows += 1
            known = radical_max[int(rad[:-1])]
            # Independent recovery from (m-n)+(m+n)=2m. Those two odd terms
            # are coprime for a primitive pair, so this is itself a table row.
            if a%2 and b%2 and a < b:
                m2,n2 = m//2,(b-a)//2
                if gcd(m2,n2) == 1 and (m2-n2)%2 and largest_smooth_prime(n2) is not None:
                    from_two_m.add((m2,n2))
            for n in {a, b}:
                if (m-n) % 2 == 0:
                    continue
                other = largest_smooth_prime(m+n)
                if other is None:
                    continue
                assert (m, n) not in primitive
                primitive.add((m, n))
                bound = max(known, other)
                v = m*n*(m-n)*(m+n)//2
                leg, leg2 = m*m-n*n, 2*m*n
                r, h, s = abs(leg-leg2), m*m+n*n, leg+leg2
                assert h*h-r*r == s*s-h*h == 8*v
                shape = {"m":m, "n":n, "V":v, "roots":[r,h,s]}
                c = Fraction(8*v, s*s)
                admissible = 1800*c < 59
                support = tuple(q for q in PRIMES if v % q == 0)
                by_exact_support[support] = min(c, by_exact_support.get(support, c))
                for p in PRIMES:
                    if bound <= p:
                        d = summary[p]
                        d["shapes"] += 1
                        d["survivors"] += int(admissible)
                        if d["minimum"] is None or c < d["minimum"][0]:
                            d["minimum"] = (c, shape)
                if admissible and bound <= 13:
                    examples.append(shape)
                if admissible and len(support) <= 4:
                    four_prime.append({**shape, "support":list(support)})
    assert rows == 1663449 and digest.hexdigest() == TABLE_HASH
    assert from_two_m == primitive
    for record in summary.values():
        if record["minimum"] is not None:
            ratio, shape = record["minimum"]
            record["minimum"] = {"fraction": str(ratio), **shape}
    def contained(sup):
        shapes = [value for factors,value in by_exact_support.items() if set(factors) <= sup]
        return min(shapes, default=Fraction(1))
    admissible_supports = [
        factors for factors, c in by_exact_support.items() if 1800*c < 59
    ]
    minimal = sorted([sorted(s) for s in admissible_supports
                      if not any(set(z)<set(s) for z in admissible_supports)], key=lambda s:(len(s),s))
    # All subsets of the first 16 primes with three elements, including sets
    # with no admissible square progression at any scale.
    triples = [list(s) for s in combinations(PRIMES, 3) if 1800*contained(set(s)) < 59]
    return {"table_sha256":digest.hexdigest(), "rows":rows, "total_shapes":len(primitive),
            "bounds":summary, "possible_three_prime_supports":triples,
            "minimal_supports":minimal,"survivors_through_13":examples,
            "survivors_with_four_primes":four_prime}


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("table", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    result = solve(args.table)
    args.output.write_text(json.dumps(result, indent=2)+"\n", encoding="ascii")
    for p, row in result["bounds"].items():
        print(p, row["shapes"], row["survivors"])
    print("Smallest eligible supports:", result["possible_three_prime_supports"])
