"""Verify the finite part of the penultimate-prime and deeper-rank tests."""

from argparse import ArgumentParser
import json
from math import isqrt, prod
from pathlib import Path

from isolated_arithmetic_checks import factors, prime, sieve, triangle
from legendre235_check import prime_count_and_sum


LIMIT = 8_100_000
RANK = 16


def certify_upper(row):
    p = row["UpperPrime"]
    Y = int(row["Sum"])
    before = prime_count_and_sum(p - 1)["prime_sum"]
    at = prime_count_and_sum(p)["prime_sum"]
    assert at - before == p
    assert (Y - before, at - Y) == (row["Below"], row["Above"])
    return dict(p=p, before=before, at=at)


def scan_small(coverage):
    ps = sieve(LIMIT)
    marks = bytearray(LIMIT + 1)
    for q in ps:
        marks[q] = 1
    Y, U, nprimes = 0, 0, 0
    observed, exceptions = [], []
    for B in range(1, LIMIT):
        if marks[B]:
            U += B
            nprimes += 1
            continue
        Y += B
        if B < 4:
            continue
        root = isqrt(8 * Y + 1)
        if root * root != 8 * Y + 1:
            continue
        t = (root - 1) // 2
        row = coverage[B]
        assert (t, Y, triangle(B) - Y) == (row["Index"], int(row["Sum"]), U)
        observed.append(dict(B=B, t=t, Y=Y, U=U, terminal_primes=list(reversed(ps[max(0, nprimes - RANK):nprimes]))))
        found = []
        for k, q in enumerate(reversed(ps[max(0, nprimes - RANK):nprimes]), 1):
            if k >= 2 and (Y % q == 0 or U % q == 0):
                found.append(dict(rank=k, q=q, divides_Y=Y % q == 0, divides_U=U % q == 0))
        if found:
            exceptions.append(dict(B=B, t=t, Y=Y, U=U, factors=found, upper=certify_upper(row)))
    assert {r["B"] for r in observed} == {B for B in coverage if 4 <= B < LIMIT}
    assert [(r["B"], d["q"]) for r in exceptions for d in r["factors"]
            if d["rank"] == 2 and d["divides_Y"]] == [(34, 29)]
    assert not any(d["rank"] == 2 and d["divides_U"] for r in exceptions for d in r["factors"])
    return observed, exceptions


def extra_check(row, primes):
    B, t, Y = row["Endpoint"], row["Index"], int(row["Sum"])
    h, J = B - t, B + t + 1
    U = triangle(B) - Y
    assert h * J == 2 * U and triangle(t) == Y and 2 * t >= B
    half_divisors = {}
    for label, vals in (("Y", (t, t + 1)), ("U", (h, J)), ("T_B", (B, B + 1))):
        actual = []
        for val in vals:
            decomposition = factors(val, primes)
            assert prod(q**e for q, e in decomposition) == val
            actual += [p for p, e in decomposition for _ in range(e) if B + 1 < 2 * p and p <= B]
        half_divisors[label] = sorted(actual)
    assert half_divisors["Y"] == [q for q in (t, t + 1) if B + 1 < 2 * q <= 2 * B and prime(q, primes)]
    assert half_divisors["U"] == sorted(J // d for d in (2, 3) if J % d == 0
                                      and B + 1 < 2 * (J // d) <= 2 * B and prime(J // d, primes))
    assert half_divisors["T_B"] == []
    assert len(half_divisors["Y"]) <= 1 and len(half_divisors["U"]) <= 1
    assert not (set(half_divisors["Y"]) & set(half_divisors["U"]))

    root = isqrt(8 * h * h + 1)
    a_floor = (root - (2 * h + 1)) // 2
    # F(a) = (a-a0) * (a+a0+2h+1); the inequality |F(a)| < r
    # therefore requires |a-a0| < B/(2h+1).
    radius = B // (2 * h + 1) + 2
    pell = root * root == 8 * h * h + 1
    if pell:
        assert a_floor % 2 == 0
    near = []
    for a in range(max(1, a_floor - radius), min(h, a_floor + radius + 1)):
        r = t + 1 + a
        F = a * a + (2 * h + 1) * a - h * (h - 1)
        if abs(F) >= r or not prime(r, primes):
            continue
        assert (2 * (Y - U) - F) % r == 0
        divides = (Y - U) % r == 0
        assert divides == (F == 0)
        if divides:
            assert pell and t % 2 == 0 and a == a_floor
        near.append(dict(r=r, F=F, divides_interval_difference=divides))
    p = row["UpperPrime"]
    return dict(B=B, t=t, h=h, Y=Y, U=U, terminal_prime=p,
                upper_excess=row["Above"], terminal_divides_lower_difference=(Y - U) % p == 0,
                half_divisors=half_divisors,
                pell=pell, checked_near_pell_center=near)


def main():
    work = Path(__file__).resolve().parent
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--coverage", type=Path, default=work / "cobertura_36t.json")
    cli.add_argument("--output", type=Path, default=work / "legendre235_rank.json")
    args = cli.parse_args()
    coverage = {r["Endpoint"]: r for r in json.loads(
        args.coverage.read_text(encoding="utf-8"))[
        "all_triangular_nonprime_pairs"] if r["Endpoint"] >= 4}
    observed, exceptions = scan_small(coverage)
    ps = sieve(isqrt(2 * max(coverage)) + 1)
    large_controls = [extra_check(row, ps) for row in coverage.values()]
    result = dict(complete=True, limit_exclusive=LIMIT, max_rank=RANK, small_cutoffs=observed,
                  rank_exceptions=exceptions, all_recorded_pair_controls=large_controls)
    output = args.output
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(len(observed), "triangular lower cuts below", LIMIT)
    print([(row["B"], row["factors"]) for row in exceptions])
    print("Upper-half divisors of U:", [(r["B"], r["half_divisors"]["U"]) for r in large_controls
                                        if r["half_divisors"]["U"]])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable arithmetic checks.")
    main()
