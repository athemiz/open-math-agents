"""Certify the minimum number of prime omissions at each archived lower hit."""

import argparse
import json
import subprocess
from collections import Counter
from math import isqrt
from pathlib import Path


WITNESSES = {
    1: None,
    9: (11, ()),
    34: (67, (37, 43, 53)),
    160: (349, (167, 197, 227)),
    989: (2477, (1279, 1327, 1361, 1429)),
    1575: (4093, (3931, 4007)),
    2923: (7949, (5641, 5737)),
    30808: (96737, (40961, 41047, 41141)),
    41653: (132929, (93763, 93979)),
    472830: (1686749, (798871, 798961)),
    1877617: (7065089, (6517747, 6517891)),
    2432340: (9239933, (3520163, 3520427, 3520667)),
    11504355: (46077961, (23130509, 23130889)),
    41577291: (173297107, (137306969, 137307403)),
    58350828: (245648659, (193819079, 193819123)),
    87388600: (372208231, (109765153, 109765393)),
    304770375: (1343338879, (1311495677, 1311496463)),
    419791181: (1865955997, (1074525533, 1074526199)),
    663430730: (2983842733, (1986502957, 1986503041)),
    17009850813: (82559408641, (37819338343, 37819338521, 37819338701)),
    19124668901030: (106016100865679, (19383490431049, 19383490431427)),
}


def triangle(n):
    return n * (n + 1) // 2


def prime_table(limit):
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p::p] = b"\0" * ((limit - p * p) // p + 1)
    return [n for n, bit in enumerate(flags) if bit]


def least_prime_factor(n, trial_primes):
    """Return None precisely at a prime, on the range covered by the table."""
    assert n >= 2
    bound = isqrt(n)
    for p in trial_primes:
        if p > bound:
            break
        if n % p == 0:
            return p
    return None


def check_prime_sums(p, b, y, excess, primesum):
    targets = ((p, y + excess), (b, triangle(b) - y))
    for algorithm in ("-d", "-l"):
        for cutoff, target in targets:
            value = subprocess.check_output(
                [str(primesum.resolve()), str(cutoff), algorithm, "-t1"], text=True
            )
            assert int(value.strip()) == target


def verify(cuts, primesum):
    limit = max(row["UpperPrime"] for row in cuts) + 1000
    trial_primes = prime_table(isqrt(limit))
    counts = Counter()
    for row in cuts:
        b, t, y = row["Endpoint"], row["Index"], int(row["Sum"])
        p, excess = row["UpperPrime"], row["Above"]
        assert triangle(t) == y and row["Below"] + excess == p and 0 <= excess < p
        assert b == 1 or least_prime_factor(b, trial_primes) is not None
        assert least_prime_factor(p, trial_primes) is None
        if primesum is not None:
            check_prime_sums(p, b, y, excess, primesum)

        if b == 1:
            assert WITNESSES[b] is None and (y, p) == (1, 2)
            assert y < p  # Retaining the terminal prime makes the value at least p.
            counts["impossible"] += 1
            continue

        successors = [p]
        for candidate in range(p + 2, limit + 1, 2):
            if least_prime_factor(candidate, trial_primes) is None:
                successors.append(candidate)
                if len(successors) == 4:
                    break
        assert len(successors) == 4
        excesses = [excess]
        for prime in successors[1:]:
            excesses.append(excesses[-1] + prime)

        q, deleted = WITNESSES[b]
        m = len(deleted)
        j = successors.index(q)
        assert m == len(set(deleted))
        assert all(b < prime < q and least_prime_factor(prime, trial_primes) is None for prime in deleted)
        assert sum(deleted) == excesses[j]
        assert (j < m and (j + excess) % 2 == m % 2) or (m == j == excess == 0)

        if m > 0:
            assert excess > 0  # A zero-omission representation cannot occur.
        if m > 1 and b < excess < p:
            assert least_prime_factor(excess, trial_primes) is not None  # The only one-omission candidate.
        if m > 2:
            assert excesses[excess % 2] <= 2 * b  # The only parity-compatible two-omission cut.
        if m > 3:
            assert all(total <= 3 * b for total in excesses[:3] if total % 2)
        counts[m] += 1

    assert counts == Counter({"impossible": 1, 0: 1, 2: 13, 3: 5, 4: 1})
    print("Verified 21 cuts: 0 omissions (1), 1 (0), 2 (13), 3 (5), 4 (1), impossible (1)")
    if primesum is not None:
        print("Both exact prime sums at every cut were recomputed in both modes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the verifier with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    data = json.loads((root / "cobertura_36t.json").read_text(encoding="utf-8"))
    cuts = data["all_triangular_nonprime_pairs"]
    assert set(WITNESSES) == {row["Endpoint"] for row in cuts}
    verify(cuts, args.primesum)
