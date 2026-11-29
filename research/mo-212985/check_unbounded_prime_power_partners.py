"""Find all later triangular prime prefixes at prime-power distance from early ones."""

import argparse
from heapq import heappop, heappush
from itertools import compress
import json
from math import isqrt
from pathlib import Path


def triangle(n):
    return n*(n+1)//2


def factor(n):
    out = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0)+1
            n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        out[n] = 1
    return out


def is_power_of(n, p):
    while n > 1 and n % p == 0:
        n //= p
    return n == 1


def candidates(a):
    d_values = {}
    for d in (1, 2):
        bases = factor(triangle(a+d)-triangle(a))
        if len(bases) == 1:
            d_values[d] = next(iter(bases))
    anchor = 2*a+1
    for p, u in factor(anchor).items():
        unit = p**u
        cofactor = anchor//unit
        if is_power_of((cofactor+1)//2, p):
            d_values[unit] = p
        if is_power_of(cofactor+2, p):
            d_values[2*unit] = p
    values = sorted(a+d for d in d_values)
    for b in values:
        assert is_power_of(triangle(b)-triangle(a), d_values[b-a])
    return values


def primes_forever():
    # Odd-only segments. Generate base primes independently for every segment;
    # their number grows only with the square root of the current cutoff.
    yield 2
    width = 1 << 19
    lo = 3
    while True:
        hi = lo+2*(width-1)
        root = isqrt(hi)
        base = bytearray(b"\x01")*(root+1)
        base[:2] = bytes(2)
        for p in range(2, isqrt(root)+1):
            if base[p]:
                base[p*p::p] = bytes((root-p*p)//p+1)
        odd = bytearray(b"\x01")*width
        for p in compress(range(3, root+1, 2), base[3::2]):
            first = max(p*p, ((lo+p-1)//p)*p)
            if first % 2 == 0:
                first += p
            if first <= hi:
                start = (first-lo)//2
                odd[start::p] = bytes((width-1-start)//p+1)
        yield from compress(range(lo, hi+1, 2), odd)
        lo = hi+2


def scan(cap):
    waiting = []
    seed = []
    total = 0
    last = 0
    matches = []
    for rank, p in enumerate(primes_forever(), 1):
        previous = total
        total += p
        while waiting and waiting[0][0] <= total:
            y, row, b = heappop(waiting)
            assert previous < y <= total
            case = {"b": b, "target": y, "p": p, "rank": rank, "below": y-previous,
                    "above": total-y, "previous_prime": last}
            seed[row]["candidates"].append(case)
            if y == total:
                matches.append({"earlier_p":seed[row]["p"], **case})
        if p <= cap:
            root = isqrt(8*total+1)
            if root*root == 8*total+1:
                a = root//2
                assert triangle(a) == total
                row = len(seed)
                seed.append({"p":p,"rank":rank,"y":total,"a":a,"candidates":[]})
                for b in candidates(a):
                    heappush(waiting, (triangle(b), row, b))
        elif not waiting:
            return {"earlier_prime_cap":cap,"last_prime_scanned":p,"seeds":seed,
                    "prime_power_matches":matches}
        last = p


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out", type=Path)
    cli.add_argument("--cap", type=int, default=100_000_000)
    args = cli.parse_args()
    for a in range(1, 151):
        brute = [b for b in range(a+1, 5*a+4) if len(factor(triangle(b)-triangle(a))) == 1]
        assert candidates(a) == brute, a
    result = scan(args.cap)
    args.out.write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    print(len(result["seeds"]), sum(len(s["candidates"]) for s in result["seeds"]),
          result["last_prime_scanned"], result["prime_power_matches"])


if __name__ == "__main__":
    main()
