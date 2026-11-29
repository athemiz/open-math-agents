"""Exhaust the finite divisor cases obtained from the actual prime tail."""

import argparse
import json
from bisect import bisect_left
from fractions import Fraction
from itertools import accumulate
from math import ceil, isqrt
from pathlib import Path


def sieve(n):
    flags = bytearray(b"\x01") * (n + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p * p::p] = bytes((n - p * p) // p + 1)
    return [p for p, flag in enumerate(flags) if flag]


def q_bound(lag):
    bertrand = 2**(lag + 3) - 4
    nagura = max(25, ceil(5 + 24 * (Fraction(6, 5)**lag - 1)))
    return min(bertrand, nagura)


def triangular_index(n):
    root = isqrt(8 * n + 1)
    return (root - 1) // 2 if root * root == 8 * n + 1 else None


def check(max_lag):
    cap = q_bound(max_lag)
    stop = max(3907, cap + max(200, 16 * max_lag))
    while True:
        primes = sieve(stop)
        if len(primes) >= bisect_left(primes, cap) + max_lag:
            break
        stop *= 2
    prefix = list(accumulate(primes))
    controls = []
    two_tail = []
    by_lag = []
    hits = []
    for lag in range(2, max_lag + 1):
        limit = q_bound(lag)
        tested = bisect_left(primes, limit)
        by_lag.append({"lag": lag, "q_excluded_at_or_above": limit, "cases_tested": tested})
        for i in range(tested):
            q, p = primes[i], primes[i + lag]
            total = prefix[i + lag]
            divides = total % q == 0
            index = triangular_index(total)
            if lag == 2:
                two_tail.append({"q": q, "r": primes[i + 1], "p": p, "P_p": total, "divides": divides})
            if divides and index is not None:
                hits.append({"lag": lag, "q": q, "p": p, "Y": total, "t": index})
    for endpoint in (47, 3907):
        i = bisect_left(primes, endpoint)
        p, r, q = primes[i], primes[i - 1], primes[i - 2]
        total = prefix[i]
        if p != endpoint or total % q or triangular_index(total) is not None:
            raise RuntimeError("genuine nontriangular divisibility control failed")
        controls.append({"q": q, "r": r, "p": p, "Y": total, "Y_over_q": total // q})
    q_index, p_index = bisect_left(primes, 47), bisect_left(primes, 1327)
    earlier_divisor = {
        "q": primes[q_index], "p": primes[p_index], "lag": p_index - q_index,
        "Y": prefix[p_index], "t": triangular_index(prefix[p_index]),
    }
    if earlier_divisor != {"q": 47, "p": 1327, "lag": 202, "Y": 133386, "t": 516}:
        raise RuntimeError(f"genuine earlier triangular-divisor control failed: {earlier_divisor}")
    if earlier_divisor["Y"] % earlier_divisor["q"]:
        raise RuntimeError("earlier triangular-divisor control lost divisibility")
    expected = [{"lag": 2, "q": 2, "p": 5, "Y": 10, "t": 4}]
    if max_lag >= 4:
        expected.append({"lag": 4, "q": 2, "p": 11, "Y": 28, "t": 7})
    if max_lag <= 60 and hits != expected:
        raise RuntimeError(f"unexpected finite classification: {hits}")
    return {"max_lag": max_lag, "sieve_bound": stop, "lag_cases": by_lag,
            "lag_two_cases": two_tail, "triangular_divisibility_hits": hits,
            "genuine_nontriangular_controls": controls,
            "genuine_earlier_triangular_divisor_control": earlier_divisor}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-lag", type=int, default=40)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.max_lag < 2:
        parser.error("maximum lag must be at least two")
    report = check(args.max_lag)
    args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"lags 2–{args.max_lag}: {report['triangular_divisibility_hits']}")
