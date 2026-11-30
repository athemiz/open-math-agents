"""Replay the short-suffix factor tests and the genuine packing control."""

import json
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path


def prime(n):
    if n == 2:
        return True
    if n < 2 or n % 2 == 0:
        return False
    return all(n % divisor for divisor in range(3, isqrt(n) + 1, 2))


def triangle(n):
    return n * (n + 1) // 2


def terminal_suffix(row):
    B, t, p = (row[key] for key in ("B", "t", "p"))
    Y, U, previous, following = (
        int(row[key]) for key in ("target", "P_B", "preceding_prime_sum", "P_p")
    )
    assert Y == triangle(t) == triangle(B) - U
    assert previous < Y <= following == previous + p and p > t
    target = Y - previous
    # P(t) cancels from the distance between C(t) and the shifted prefix.
    s, error = t, target
    primes = []
    while s > 0:
        if prime(s):
            primes.append(s)
        elif error >= s:
            error -= s
        else:
            break
        s -= 1
    assert (s > 0 and not prime(s) and 0 <= error < s) or s == error == 0
    u, J, R, k = t - s, t + s + 1, sum(primes), len(primes)
    assert target == u * J // 2 - R + error
    if 2 * R == k * J:
        assert target == (u - k) * J // 2 + error
    return s, error, primes, target


def check_packing():
    t, B = 911, 989
    sources = [n for n in range(2, t + 1) if prime(n)]
    targets = [n for n in range(t + 1, B + 1) if not prime(n)]
    N, O = len(targets), sum(n % 2 for n in targets)
    assert sum(sources) == sum(targets) == 64615
    assert (N, O, len(sources)) == (68, 29, 156)
    assert 2*N + O - len(sources) - 1 == 8
    assert sorted([3, 5, 2, 7]) == [n for n in range(2, 8) if prime(n)]
    assert (3 + 5, 2 + 7, 1 + 4 + 6) == (8, 9, 11)


def check_constants():
    L = Fraction("31.4")
    assert Fraction(".1")*L**2 - Fraction("2.46")*L - Fraction("2.255") > 0
    assert 2*Fraction(".1")*L > Fraction("2.46")
    assert (1 + Fraction(".2")*L/(L-Fraction("1.1")))/(L-1) < Fraction(".04")
    assert (Fraction("2.5") - Fraction("2.05") - 2*Fraction(".04"))/2 == Fraction(".185")
    assert (Fraction(".185") - Fraction(".18"))*150 == Fraction(".75")
    assert 4*Fraction("1.05")/Fraction(".98") < Fraction("4.3")
    assert 2*Fraction("1.05")/(Fraction(".98")*Fraction(".99")) < Fraction("2.2")


def main():
    catalog = (
        Path(__file__).resolve().parents[2]
        / "conjectura-nov29" / "niveis-do-deficit" / "catalogo" / "catalog.json"
    )
    data = json.loads(catalog.read_text(encoding="utf-8-sig"))["rows"]
    rows = {row["B"]: row for row in data}
    assert terminal_suffix(rows[9]) == (0, 0, [7, 5, 3, 2], 11)
    assert gcd(28, 17) == 1
    assert terminal_suffix(rows[34]) == (27, 26, [29], 54)
    assert gcd(30, 3, 26 - 29) == 3
    expected = {
        2432340: (883245, 7918563),
        19124668901030: (10837077424314, 67249120003203),
    }
    for B, (error, target) in expected.items():
        t = rows[B]["t"]
        assert terminal_suffix(rows[B]) == (t - 3, error, [], target)
        assert gcd(3*(t-1), error) == 3
        assert target % 3 == 0
    check_packing()
    check_constants()
    print("Genuine suffix factors, the overlap at 28, and the packing control verified")


if __name__ == "__main__":
    main()
