#!/usr/bin/env python3
"""Check the parity and factor identities on catalog and arithmetic controls."""

import argparse
from math import isqrt
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def triangular(t):
    return t * (t + 1) // 2


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def small_primes(stop):
    flags = bytearray(b"\x01") * (stop + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(stop) + 1):
        if flags[p]:
            flags[p * p::p] = bytes((stop - p * p) // p + 1)
    return [p for p in range(2, stop + 1) if flags[p]]


def prime_test(basis, n):
    if n < 2:
        return False
    assert basis[-1] > isqrt(n)
    for p in basis:
        if p * p > n:
            return True
        if n % p == 0:
            return False
    raise ValueError("test basis too short")


def check_catalog(basis, upper, lower):
    odd_prime_only = []
    lower_valuation_controls = []
    for row in upper:
        t, p, mass = row["a"], row["p"], int(row["y"])
        m = t + t % 2
        odd = 2 * t + 1 - m
        a = v2(m)
        assert mass == triangular(t) and v2(mass) == a - 1
        if m != 2**a:
            continue
        assert odd != 9, "exceptional arithmetic shape is not a prime prefix"
        if not prime_test(basis, odd):
            continue
        complement = triangular(p) - mass
        odd_prime_only.append({
            "p": p, "t": t, "Y": mass, "q": odd, "a": a, "V": complement,
            "v2_V": v2(complement), "q_divides_V": complement % odd == 0,
        })
    for row in lower:
        b, t, mass = row["B"], row["t"], int(row["P_B"])
        assert mass == triangular(b) - triangular(t)
        a = v2(t + t % 2)
        d = (b + b % 2) - (t + t % 2)
        if 0 < d < 2**a:
            assert v2(d) - 1 == v2(mass)
            lower_valuation_controls.append({"B": b, "t": t, "a": a, "d": d, "v2_U": v2(mass)})
    return {
        "upper_rows": len(upper), "isolated_odd_prime_of_Y": odd_prime_only,
        "lower_rows": len(lower), "lower_valuation_controls": lower_valuation_controls,
    }


def check_shared_models(basis):
    tested = 0
    examples = {}
    for a in range(4, 32):
        for epsilon in (-1, 1):
            q = 2**a - epsilon
            if not prime_test(basis, q):
                continue
            t = 2**a - int(epsilon == 1)
            for k in range(4, isqrt(9 * a) + 1, 2):
                p = k * q - 1
                if k + 1 >= q or not prime_test(basis, p):
                    continue
                tested += 1
                difference = triangular(p) - triangular(t)
                f, g = sorted((p - t, p + t + 1), key=lambda n: n % 2)
                assert f == 2**a * (k - epsilon) - epsilon * k
                assert g == q * (k + epsilon) and f * g == 2 * difference
                assert difference % q == 0 and difference % (q * q) != 0
                assert v2(difference) == v2(k) - 1
                examples[str(epsilon)] = {
                    "a": a, "k": k, "q": q, "p": p, "t": t, "even": f, "odd": g,
                    "V_model": difference, "v2_V_model": v2(difference),
                }
    assert set(examples) == {"-1", "1"}
    return {"arithmetic_controls": tested, "one_example_per_sign": examples}


def check_high_models(basis):
    tested = 0
    examples = {}
    for a in range(4, 25):
        for m in (1, 3, 5):
            for shortfall in (0, 1, 2):
                r = a - shortfall
                j = m * 2**shortfall
                for k in range(2 * j, 3 * j + 4):
                    p = 2**r * k - 1
                    if not prime_test(basis, p):
                        continue
                    for epsilon in (-1, 1):
                        t = 2**a * m - int(epsilon == 1)
                        difference = triangular(p) - triangular(t)
                        f, g = sorted((p - t, p + t + 1), key=lambda n: n % 2)
                        assert f == 2**r * (k - epsilon * j)
                        assert g == 2**r * (k + epsilon * j) - 1
                        assert f * g == 2 * difference
                        assert v2(difference) == r - 1 + v2(k - epsilon * j)
                        tested += 1
                        examples[str(epsilon)] = {
                            "a": a, "m": m, "r": r, "k": k, "p": p, "t": t,
                            "even": f, "odd": g, "V_model": difference, "v2_V_model": v2(difference),
                        }
    assert set(examples) == {"-1", "1"}
    return {"arithmetic_controls": tested, "one_example_per_sign": examples}


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    upper = json.loads((ROOT / "listed_prime_power_partners.json").read_text(encoding="utf-8"))["upper"]
    lower_path = HERE.parent / "niveis-do-deficit" / "catalogo" / "catalog.json"
    lower = json.loads(lower_path.read_text(encoding="utf-8"))["rows"]
    # This covers the odd partners in the genuine upper catalog and all model primes.
    basis = small_primes(2_000_000)
    record = {
        "genuine_catalog": check_catalog(basis, upper, lower),
        "shared_q_models": check_shared_models(basis),
        "high_dyadic_models": check_high_models(basis),
    }
    if args.check:
        assert record == json.loads(args.check.read_text(encoding="utf-8"))
    encoded = json.dumps(record, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded, encoding="utf-8")
    print(encoded)


if __name__ == "__main__":
    main()
