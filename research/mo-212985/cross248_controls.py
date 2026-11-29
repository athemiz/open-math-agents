"""Reproduce local square screens on recorded overlaps and genuine canonical cuts."""

import argparse
import json
from math import gcd, isqrt
from pathlib import Path


def triangle(n):
    return n * (n + 1) // 2


def factors(n):
    p = 2
    while p * p <= n:
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        if exponent:
            yield p, exponent
        p += 1 if p == 2 else 2
    if n > 1:
        yield n, 1


def square_mod_prime_power(value, p, exponent):
    residue = value % p**exponent
    if residue == 0:
        return True
    while residue % p == 0:
        if residue % (p * p):
            return False
        residue //= p * p
        exponent -= 2
    if p == 2:
        return residue % (1 << min(exponent, 3)) == 1
    return pow(residue, (p - 1) // 2, p) == 1


def failing_moduli(b, s):
    powers = dict(factors(b)) | dict(factors(b + 1))
    powers[2] += 1
    return [p**e for p, e in sorted(powers.items()) if not square_mod_prime_power(4 * s + 1, p, e)]


def prefixes(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = bytes(2)
    for prime in range(2, isqrt(limit) + 1):
        if flags[prime]:
            flags[prime * prime::prime] = bytes((limit - prime * prime) // prime + 1)
    prime_sums, nonprime_sums = [0], [0]
    for n in range(1, limit + 1):
        prime_sums.append(prime_sums[-1] + (n if flags[n] else 0))
        nonprime_sums.append(triangle(n) - prime_sums[-1])
    return prime_sums, nonprime_sums


def check(crossings):
    prime_sums, nonprime_sums = prefixes(10_000)
    expected = {
        7: (9, 11, 0), 17: (21, 31, 8), 23: (27, 43, 7),
        107: (121, 241, 62), 949: (1030, 2609, 704),
        1645: (1775, 4651, 931), 2076: (2232, 5939, 947),
    }
    forbidden_moduli = {23: (3, 1), 949: (5, -1), 1645: (25, 1), 2076: (9, -1)}
    explicit_roots = {7: 15, 17: 93, 107: 3627}
    rows = []
    for t, (expected_b, expected_p, expected_e) in expected.items():
        value = triangle(t)
        b = next(n for n, v in enumerate(nonprime_sums) if v >= value)
        p = next(n for n, v in enumerate(prime_sums) if v >= value)
        lower, upper = nonprime_sums[b], prime_sums[p]
        e = lower + upper - 2 * value
        assert (b, p, e) == (expected_b, expected_p, expected_e)
        assert p > b and nonprime_sums[b - 1] < triangle(t - 1) and upper < triangle(t + 1)
        s = upper - prime_sums[b]
        r = s - p
        modulus = 2 * b * (b + 1)
        control = {"t": t, "B": b, "p": p, "T(t)": value, "P(B)": prime_sums[b],
                   "C(B)": lower, "P(p)": upper, "S": s, "R": r,
                   "sum_of_excesses": e, "failing_moduli_for_4S_plus_1": failing_moduli(b, s)}
        if t in forbidden_moduli:
            n, sign = forbidden_moduli[t]
            assert gcd(modulus, 4 * r) % n == (p - sign) % n == 0
            assert any(not square_mod_prime_power(4 * p + 1, q, a) for q, a in factors(n))
            control["forbidden_shift_modulus"] = n
            control["p_mod_forbidden_shift_modulus"] = p % n
        if t in explicit_roots:
            x = explicit_roots[t]
            assert (x * x - 4 * s - 1) % modulus == 0
            assert not control["failing_moduli_for_4S_plus_1"]
            control["root_mod_2B_times_B_plus_1"] = x
        rows.append(control)

    recalc = []
    for row in crossings:
        b, p, y, u, s = (int(row[name]) for name in ("B", "p", "Y", "U", "S"))
        assert triangle(b) - u == y and y - u == s
        bad = failing_moduli(b, s)
        if b == 414:
            assert prime_sums[b] == u and prime_sums[p] == nonprime_sums[b] == y
            assert prime_sums[p] - prime_sums[p-1] == p and nonprime_sums[b] - nonprime_sums[b-1] == b
            assert (28475**2 - (4 * s + 1)) % (2 * b * (b + 1)) == 0
            assert not bad and isqrt(8 * y + 1)**2 != 8 * y + 1
        recalc.append({"B": b, "p": p, "Y": y, "S": s, "failing_moduli_for_4S_plus_1": bad})
    assert [row["Y"] for row in recalc if not row["failing_moduli_for_4S_plus_1"]] == [5, 28, 71208]
    return {"genuine_canonical_cuts": rows, "recorded_overlaps": recalc}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the verifier with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    data = check(json.loads(args.record.read_bytes())["rows"])
    args.out.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print("Checked seven fixed canonical cuts and modular square conditions on thirteen recorded overlaps.")
