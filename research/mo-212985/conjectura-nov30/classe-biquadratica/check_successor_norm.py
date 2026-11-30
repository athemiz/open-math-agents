"""Verify a simultaneous local-global norm obstruction at a genuine upper crossing."""

import json
from math import isqrt
from pathlib import Path


def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def triangle(index):
    return index * (index + 1) // 2


def legendre(value, p):
    result = pow(value % p, (p - 1) // 2, p)
    assert result in (0, 1, p - 1)
    return -1 if result == p - 1 else result


def complete_quotient_cycle(D, h, denominator):
    root_floor = isqrt(D)
    assert root_floor * root_floor < D
    states = {}
    while (h, denominator) not in states:
        states[h, denominator] = len(states)
        numerator_floor = h + root_floor + (denominator < 0)
        shift = numerator_floor // denominator
        h = shift * denominator - h
        denominator, remainder = divmod(D - h * h, denominator)
        assert remainder == 0 and denominator != 0
    start = states[h, denominator]
    return start, frozenset(list(states)[start:])


def check_predecessor_catalog(rows):
    ramified_obstructions = {
        3115: 5, 176637805: 151, 706985480161: 13, 1673744414056: 5,
    }
    inert_obstructions = {564, 343101, 1123993716, 9284694604}
    classified = set()
    for row in rows:
        p, t = row["p"], row["t"]
        B, excess = row["canonical_lower_cutoff"], row["lower_excess_at_endpoint"]
        before, target = row["jump"]
        assert prime(p) and target == triangle(t) == before + p
        U = triangle(B) - target - excess
        D = 8 * (before + U) + 1
        if B == 6:
            assert D == 121
        elif B == 9:
            assert D == 273 and (2 * B + 1)**2 - D == 8 * p
        elif B in inert_obstructions:
            assert legendre(D, p) == -1
        else:
            ell = ramified_obstructions[B]
            assert prime(ell) and D % ell == 0 and D % (ell * ell) != 0
            assert legendre(2 * p, ell) == -1
        classified.add(B)
    assert classified == {6, 9} | inert_obstructions | ramified_obstructions.keys()


def check_successor_witness(row, bilateral):
    p, t = row["p"], row["t"]
    B = row["canonical_lower_cutoff"]
    q = bilateral["next_prime"]
    assert (p, q, t, B) == (8539, 8543, 2904, 3115)

    # This small independent replay stays within the archived witness.
    primes = [k for k in range(2, q + 1) if prime(k)]
    assert primes[-2:] == [p, q]
    Y, successor = sum(primes[:-1]), sum(primes)
    U = sum(k for k in primes if k <= B)
    before_cut = triangle(B - 1) - sum(k for k in primes if k <= B - 1)
    assert Y == triangle(t) == 4218060 and successor == 4226603
    assert (U, before_cut, triangle(B) - U) == (633492, 4216563, 4219678)
    assert before_cut < Y < triangle(B) - U and triangle(B) - U - Y == 1618
    assert bilateral["adjacent_prime_sums"] == [Y - p, successor]

    A, D = 8 * successor + 1, 8 * (successor + U) + 1
    assert A == 33812825 and isqrt(A)**2 < A
    assert (2 * t + 1)**2 - A == -8 * q
    assert D == 38880761 and prime(D) and D % 8 == 1
    assert legendre(D, q) == legendre(-2 * q, D) == 1

    roots = {b for b in range(4 * q) if (b * b - D) % (8 * q) == 0}
    assert roots == {9573, 26659, 7513, 24599}
    start, principal = complete_quotient_cycle(D, 1, 2)
    assert (start, len(principal), min(principal)) == (1, 1063, (171, 6128))
    for b in sorted(roots):
        start, choices = complete_quotient_cycle(D, b, 4 * q)
        minimum = (309, 6176) if b % q == 7513 else (309, 6280)
        assert (start, len(choices), min(choices)) == (3, 1315, minimum)
        assert choices.isdisjoint(principal)
        print("Ideal", b, "period", len(choices), "minimum", minimum)


def main():
    folder = Path(__file__).resolve().parents[2] / "upper-level-audit"
    rows = json.loads((folder / "results.json").read_bytes())["rows"]
    bilateral = json.loads((folder / "bilateral_results.json").read_bytes())["rows"]
    assert len(rows) == len(bilateral) == 10
    check_predecessor_catalog(rows)
    print("Predecessor: only B=9 is nonsquare and passes both local norms")
    check_successor_witness(next(row for row in rows if row["p"] == 8539),
                            next(row for row in bilateral if row["p"] == 8539))
    print("Successor at B=3115: both local; no second integral norm")


if __name__ == "__main__":
    main()
