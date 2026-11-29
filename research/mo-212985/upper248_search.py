"""Find uniform rank certificates from known prime sums and a fixed residue wheel."""

import argparse
from hashlib import sha256
import json
from math import isqrt, prod
from pathlib import Path
from time import perf_counter


FACTORS = (2, 3, 5, 7, 11, 13, 17, 19)
MODULUS = prod(FACTORS)
TOTIENT = prod(p - 1 for p in FACTORS)


def slopes(numerator, denominator):
    p_prev, p, q_prev, q = 0, 1, 1, 0
    while denominator:
        step, remainder = divmod(numerator, denominator)
        numerator, denominator = denominator, remainder
        if step <= 500:
            choices = range(1, step + 1)
        else:
            choices = sorted({*range(1, 51), step // 2, step - 2, step - 1, step})
        for k in choices:
            candidate_den = k * q + q_prev
            if candidate_den:
                yield k * p + p_prev, candidate_den
        p_prev, p, q_prev, q = p, step * p + p_prev, q, step * q + q_prev


def possible(A, Y, num, den, cycles, modulus=MODULUS, totient=TOTIENT):
    t0 = (isqrt(8 * Y + 1) - 1) // 2
    L = 2 * t0 + 1
    delta = Y - t0 * (t0 + 1) // 2
    K = cycles * totient
    W = cycles * modulus
    height = (2 * delta + 2 * K * (A + W) + L - 1) // L
    slope_error = 2 * den * A - num * L
    base = 2 * den * delta
    bin = base // L
    lower = base + min(0, K * slope_error) - den * height * height
    upper = base + max(0, K * slope_error) + 2 * den * W * K
    left_margin = lower - bin * L
    right_margin = (bin + 1) * L - upper
    return {"A": A, "Y": Y, "t0": t0, "L": L, "delta": delta, "modulus": modulus,
            "totient": totient, "cycles": cycles, "rank_limit": K, "width": W,
            "inclusive_last_cut": A + W - 1, "num": num, "den": den, "height": height,
            "bin": bin, "slope_error": slope_error, "lower": lower, "upper": upper,
            "left_margin": left_margin, "right_margin": right_margin,
            "passes": min(left_margin, right_margin) > 0}


def solve(A, Y, modulus, totient):
    t0 = (isqrt(8 * Y + 1) - 1) // 2
    best = None
    for num, den in slopes(2 * A, 2 * t0 + 1):
        if den > 10**12:
            break
        lo, hi = 0, 10**10 // modulus
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if possible(A, Y, num, den, mid, modulus, totient)["passes"]:
                lo = mid
            else:
                hi = mid
        if lo and (best is None or lo > best["cycles"]):
            best = possible(A, Y, num, den, lo, modulus, totient)
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("anchors", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    start = perf_counter()
    anchor_bytes = args.anchors.read_bytes()
    cases = []
    for line in anchor_bytes.decode("utf-8").splitlines():
        if not line.strip():
            continue
        n, value = map(int, line.split())
        if n < 15:
            continue
        odd = solve(10**n, value, 2, 1)
        trials = [solve(10**n, value, prod(FACTORS[:k]), prod(p - 1 for p in FACTORS[:k]))
                  for k in range(2, len(FACTORS) + 1)]
        wheel = max((result for result in [odd, *trials] if result is not None), key=lambda r: r["width"])
        cases.append({"decimal_exponent": n, "wheel": wheel, "odd": odd})
    payload = {"anchor_sha256": sha256(anchor_bytes).hexdigest(), "wheel_factors": FACTORS,
               "cases": cases, "seconds": perf_counter() - start}
    args.destination.write_bytes((json.dumps(payload, indent=2) + "\n").encode("utf-8"))
    for case in cases:
        print(case["decimal_exponent"], case["wheel"]["width"], case["odd"]["width"])


if __name__ == "__main__":
    main()
