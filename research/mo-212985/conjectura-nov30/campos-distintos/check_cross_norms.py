"""Replay mixed norm obstructions on the archived genuine crossings."""

import json
from math import isqrt
from pathlib import Path


WORK = Path(__file__).resolve().parents[2]
NOV29 = WORK / "conjectura-nov29"


def read(path):
    return json.loads(path.read_bytes())


def prime(n):
    return n >= 2 and all(n % v for v in range(2, isqrt(n) + 1))


def is_square(n):
    return n > 0 and isqrt(n)**2 == n


def controls():
    lower = read(NOV29 / "niveis-do-deficit/catalogo/catalog.json")["rows"]
    lower_neighbours = {
        int(row["B"]): row for row in
        read(NOV29 / "duas-fatoracoes-reais/transported_witnesses.json")["records"]
    }
    for row in lower:
        B, t, p, U, S = (int(row[k]) for k in ("B", "t", "p", "P_B", "P_p"))
        neighbours = {int(r["lag"]): r for r in lower_neighbours[B]["neighbors"]}
        q = int(neighbours[1]["q"])
        assert int(neighbours[-1]["prime_mass"]) == int(row["preceding_prime_sum"]) == S-p
        assert int(neighbours[1]["prime_mass"]) == S+q
        assert B*(B+1)//2-U == t*(t+1)//2 <= S
        yield B, t, p, q, U, S

    upper = read(WORK / "upper-level-audit/results.json")["rows"]
    upper_neighbours = {
        int(row["p"]): row
        for row in read(WORK / "upper-level-audit/bilateral_results.json")["rows"]
    }
    for row in upper:
        p, t, B, excess = (
            int(row[k]) for k in ("p", "t", "canonical_lower_cutoff", "lower_excess_at_endpoint")
        )
        S = t*(t+1)//2
        end = upper_neighbours[p]
        q = int(end["next_prime"])
        assert int(end["s"]) == S
        assert list(map(int, end["adjacent_prime_sums"])) == [S-p, S+q]
        U = B*(B+1)//2-S-excess
        yield B, t, p, q, U, S


def predicted_norm(k, x, y, p, q):
    term, remainder = divmod(k*(k*x+y)*(p*k*y-q*x), 2)
    assert remainder == 0
    return (p*k*k+q)**2 + term


def valuation_unit(n, ell):
    assert n != 0
    valuation = 0
    while n % ell == 0:
        n //= ell
        valuation += 1
    return valuation, n


def inert(D, ell):
    e, unit = valuation_unit(D, ell)
    return e % 2 == 0 and pow(unit, (ell-1)//2, ell) == ell-1


def small_weight_witness(H, D, primes):
    if H == 0:
        return None
    for ell in primes:
        if H % ell == 0 and valuation_unit(H, ell)[0] % 2 and inert(D, ell):
            return ell
    return None


def weighted_witness(x, y, p, q, D, primes):
    before, after = x*x-8*p, y*y+8*q
    bad = 2*p*q*(q*x*x+p*y*y)
    for ell in primes:
        degree = (ell-1)//2
        if bad % ell == 0:
            continue
        if (pow(before, degree, ell), pow(after, degree, ell), pow(D, degree, ell)) != (1, 1, ell-1):
            continue
        roots = [k for k in range(ell) if predicted_norm(k, x, y, p, q) % ell == 0]
        assert len(roots) == 4
        k = roots[0]
        if predicted_norm(k, x, y, p, q) % (ell*ell) == 0:
            k += ell
        assert valuation_unit(predicted_norm(k, x, y, p, q), ell)[0] == 1
        return ell, k
    return None


def check_564():
    B, t, p, q = 564, 516, 1327, 1361
    primes = [n for n in range(2, q+1) if prime(n)]
    assert primes[-2:] == [p, q]
    S = sum(primes[:-1])
    U = sum(n for n in primes if n <= B)
    assert S == t*(t+1)//2 == 133386 and U == 25800
    assert (B-1)*B//2-sum(n for n in primes if n < B) < S < B*(B+1)//2-U
    A, C = 8*(S-p)+1, 8*(S+q+U)+1
    assert (A, C) == (1056473, 1284377)
    assert not any(map(is_square, (A, C, A*C)))
    assert (2*t+1)**2-A == 8*p
    trace, coefficient = 20173486306595082390694345, 17800602325345736609887
    assert trace % 2 == coefficient % 2 == 1
    assert trace**2-C*coefficient**2 == -8*q
    for k, ell, expected in ((-1, 677, 146621952), (1, 1601, 106969214)):
        H = predicted_norm(k, 2*t+1, 2*B+1, p, q)
        assert prime(ell) and H == expected
        assert valuation_unit(H, ell)[0] == 1 and inert(A*C, ell)


def main():
    check_564()
    primes = [ell for ell in range(3, 10_001, 2) if prime(ell)]
    weighted_primes = [ell for ell in primes if ell <= 269]
    archive = sorted(set(controls()))
    natural_count = squareclass_count = weighted_count = 0
    for B, t, p, q, U, S in archive:
        centers = (2*t+1, 2*B+1)
        actual = (8*S+1, 8*(S+U)+1)
        natural = squareclass_miss = weighted = False
        for i, x in enumerate(centers):
            for j, y in enumerate(centers):
                D = (actual[i]-8*p)*(actual[j]+8*q)
                predicted_before, predicted_after = x*x-8*p, y*y+8*q
                assert predicted_before > 0 and D > 0
                outside_span = not any(is_square(D*v) for v in (
                    1, predicted_before, predicted_after, predicted_before*predicted_after
                ))
                squareclass_miss |= outside_span
                natural |= any(
                    small_weight_witness(predicted_norm(k, x, y, p, q), D, primes) is not None
                    for k in (-1, 1)
                )
                witness = weighted_witness(x, y, p, q, D, weighted_primes)
                assert outside_span == (witness is not None)
                weighted |= witness is not None
        assert squareclass_miss == weighted == ((B, p) != (9, 11))
        assert (B, p) != (9, 11) or not natural
        natural_count += natural
        squareclass_count += squareclass_miss
        weighted_count += weighted
    assert (len(archive), natural_count, squareclass_count, weighted_count) == (29, 26, 28, 28)
    print(f"{len(archive)} genuine cutoffs; {natural_count} obstructions with k=+-1, ell<=10000")
    print(f"{weighted_count} explicit weighted witnesses with ell<=269; the hit 28 passes")
    print("B=564: both individual free norms exist; inert 677 and 1601 obstruct the mixed norm")


if __name__ == "__main__":
    main()
