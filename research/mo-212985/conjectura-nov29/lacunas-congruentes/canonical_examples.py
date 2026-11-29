"""Find and independently replay actual first crossings with flat lower residues."""

import argparse
import json
from functools import cache
from math import gcd, isqrt
from pathlib import Path


CASES = [(3, 3, 0, 0), (16, 16, 0, 0), (48, 48, 0, 0),
         (30, 192, 0, 0), (24, 96, 7, 35)]


def triangular(n):
    return n * (n + 1) // 2


def sieve(limit):
    primes = bytearray(b"\x01") * (limit + 1)
    primes[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if primes[p]:
            primes[p*p::p] = bytes((limit - p*p) // p + 1)
    return primes


def build(limit):
    prime = sieve(6 * limit + 100)
    upper, lower, p, b = 0, 0, 1, 0
    best = {}
    for t in range(1, limit + 1):
        y = triangular(t)
        while lower < y:
            b += 1
            if not prime[b]:
                lower += b
        while upper < y:
            p += 1
            while not prime[p]:
                p += 1
            upper += p
        lower_error, upper_error, h = lower-y, upper-y, b-t
        if not (lower_error and upper_error and h):
            continue
        u = triangular(b) - lower
        for m, n, r, s in CASES:
            if h % (2*m) or (u+r) % m or (upper_error-s) % n:
                continue
            # Rank the examples by the larger of the two fractional overshoots.
            num, den = max((lower_error*p, b*p), (upper_error*b, b*p))
            key = (m, n, r, s)
            if key in best:
                a, d, _ = best[key]
                if num*d >= a*den:
                    continue
            best[key] = (num, den, dict(M=m, N=n, r=r, s=s, t=t, B=b, p=p,
                                        Y=y, U=u, E_C=lower_error, E_P=upper_error))
    assert set(CASES) == best.keys(), (set(CASES) - best.keys())
    return [best[key][2] for key in CASES]


@cache
def trial_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % k for k in range(3, isqrt(n)+1, 2))


def replay(rows):
    assert [(x["M"], x["N"], x["r"], x["s"]) for x in rows] == CASES
    # An independent prime sum using the floor-quotient sieve, without bit flags.
    def prime_sum(x):
        quotients = list(range(1, isqrt(x)+1))
        quotients += [x//k for k in range(isqrt(x), 0, -1) if x//k > isqrt(x)]
        mass = {v: triangular(v)-1 for v in quotients}
        for q in range(2, isqrt(x)+1):
            if mass[q] == mass[q-1]:
                continue
            for v in reversed(quotients):
                if v < q*q:
                    break
                mass[v] -= q*(mass[v//q] - mass[q-1])
        return mass[x]

    for x in rows:
        t, b, p = x["t"], x["B"], x["p"]
        y, u, low, high = x["Y"], x["U"], x["E_C"], x["E_P"]
        m, n, r, s = x["M"], x["N"], x["r"], x["s"]
        assert trial_prime(p) and not trial_prime(b)
        assert y == triangular(t) and u == prime_sum(b)
        assert triangular(b)-u == y+low and prime_sum(p) == y+high
        assert 0 < low < b and 0 < high < p
        assert (b-t) % (2*m) == (u+r) % m == 0
        assert low % m == r and high % n == s


def check_moduli():
    for n in range(2, 257):
        allowed = {triangular(t) % n for t in range(2*n)}
        bad = set(range(n)) - allowed
        pair = any(gcd((u-v) % n, n) == 1 for u in bad for v in bad)
        odd = n // (n & -n)
        assert (not pair) == (odd in (1, 3)), n


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--build", type=int, metavar="LAST_PIVOT")
    args = parser.parse_args()
    path = Path(__file__).with_name("examples.json")
    if args.build:
        rows = build(args.build)
        replay(rows)
        path.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    else:
        rows = json.loads(path.read_bytes())
        replay(rows)
    check_moduli()
    print(f"Verified {len(rows)} genuine canonical rows and all unit-step tests through 256.")
