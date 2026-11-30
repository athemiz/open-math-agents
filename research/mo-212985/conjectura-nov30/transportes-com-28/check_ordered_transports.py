"""Recompute exact nested prime and nonprime balances and their shared knots."""

import json
from itertools import accumulate
from math import isqrt


LOWER = ((7, 9), (29, 34), (143, 160), (911, 989), (1457, 1575),
         (2721, 2923), (29210, 30808), (39547, 41653), (453621, 472830),
         (1808976, 1877617), (2345107, 2432340))
UPPER = ((4, 5), (7, 11), (516, 1327), (2904, 8539), (328777, 1207429))


def prime_flags(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p::p] = bytes(1 + (limit - p * p) // p)
    return flags


def terms(flags, lo, hi, *, prime):
    return (n for n in range(lo, hi + 1) if flags[n] == prime)


def audit(first, second):
    first_knots = enumerate(accumulate(first), start=1)
    second_knots = enumerate(accumulate(second), start=1)
    i, u = next(first_knots)
    j, v = next(second_knots)
    matches = []
    while True:
        if u == v:
            matches.append((i, j, u))
            next_first = next(first_knots, None)
            next_second = next(second_knots, None)
            if next_first is None or next_second is None:
                assert next_first is None and next_second is None
                break
            i, u = next_first
            j, v = next_second
        elif u < v:
            i, u = next(first_knots)
        else:
            j, v = next(second_knots)
    return {
        "mass": u,
        "first_terms": i,
        "second_terms": j,
        "internal_matches": matches[:-1],
        "internal_second_boundaries_that_split_first": j - len(matches),
    }


def main():
    flags = prime_flags(max(n for _, n in LOWER + UPPER))
    lower = []
    for t, cutoff in LOWER:
        assert not flags[cutoff]
        result = audit(terms(flags, 1, t, prime=True),
                       terms(flags, t + 1, cutoff, prime=False))
        assert t * (t + 1) // 2 == sum(terms(flags, 1, cutoff, prime=False))
        lower.append({"t": t, "B": cutoff, **result})
    upper = []
    for t, cutoff in UPPER:
        assert flags[cutoff]
        result = audit(terms(flags, 1, t, prime=False),
                       terms(flags, t + 1, cutoff, prime=True))
        assert t * (t + 1) // 2 == sum(terms(flags, 1, cutoff, prime=True))
        upper.append({"t": t, "p": cutoff, **result})
    print(json.dumps({"lower": lower, "upper": upper}, indent=2))


if __name__ == "__main__":
    main()
