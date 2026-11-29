"""Enclose each k=1 ray using exact rational versions of Axler and Büthe."""

from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import pairwise
import json
from math import factorial, isqrt
from pathlib import Path


SCALE = 1 << 80
LOG_TERMS = 32
LI_TERMS = 12
PREVIOUS_CUT = 36_200_000_000_000
RAYS = (32, 33, 34, 35)


def unit_log_bounds(num, den):
    assert den <= num <= 2 * den
    delta, total = num - den, num + den
    a, b = 2 * SCALE * delta, total
    lower = 0
    for k in range(LOG_TERMS):
        lower += a // ((2 * k + 1) * b)
        a *= delta * delta
        b *= total * total
    # The scaled tail is less than one at the worst argument delta/total=1/3.
    assert 9 * SCALE < 4 * (2 * LOG_TERMS + 1) * 3 ** (2 * LOG_TERMS + 1)
    return lower, lower + LOG_TERMS + 1


LOG2 = unit_log_bounds(2, 1)


def log_bounds(x):
    k = x.bit_length() - 1
    scaled = unit_log_bounds(x, 1 << k)
    return tuple(Fraction(u + k * v, SCALE) for u, v in zip(scaled, LOG2, strict=True))


def axler(w, last):
    return 1 / w + 1 / (2 * w**2) + 1 / (2 * w**3) + last / w**4


def li_series(w):
    return sum(Fraction(factorial(j), 2**j) / w**(j + 1) for j in range(LI_TERMS))


def li_bounds(x):
    w_lo, w_hi = log_bounds(x)
    assert w_lo > 2 * (LI_TERMS - 1)
    rest = Fraction(2 * factorial(LI_TERMS), 2**LI_TERMS) / w_lo**(LI_TERMS + 1)
    return li_series(w_hi) - 4 / (x * w_lo), li_series(w_lo) + rest + Fraction(4, x)


def correction(x):
    return Fraction(1, x) + Fraction(1, 4 * x * x)


def approximate_root(m):
    with localcontext() as context:
        context.prec = 45
        target = Decimal(4 * m - 1) / Decimal(4 * m**2)
        left, right = Decimal(m), Decimal(m + 2)
        for _ in range(120):
            w = (left + right) / 2
            value = sum(Decimal(factorial(j)) / (Decimal(2**j) * w**(j + 1)) for j in range(LI_TERMS))
            if value > target:
                left = w
            else:
                right = w
        return int(((left + right) / 2).exp())


def last_positive(lo, hi, margin):
    assert margin(lo) > 0 and margin(hi) <= 0
    while hi - lo > 1:
        middle = (hi + lo) // 2
        if margin(middle) > 0:
            lo = middle
        else:
            hi = middle
    return lo


def first_positive(lo, hi, margin):
    assert margin(lo) <= 0 and margin(hi) > 0
    while hi - lo > 1:
        middle = (hi + lo) // 2
        if margin(middle) > 0:
            hi = middle
        else:
            lo = middle
    return hi


def quantized_lower(margin):
    # Store a short decimal lower bound rather than thousands of rational digits.
    exact = margin * 10**24
    return exact.numerator // exact.denominator


def locate(m):
    v = Fraction(4 * m - 1, 4 * m * m)
    estimate = approximate_root(m)
    coarse_lo, coarse_hi = 99 * estimate // 100, 101 * estimate // 100
    assert 905_238_547 < PREVIOUS_CUT < coarse_lo < estimate < coarse_hi <= 10**19
    w_low, w_high = log_bounds(coarse_lo)
    coarse_positive = axler(w_high, Fraction(3, 10)) - v - correction(PREVIOUS_CUT)
    coarse_negative = v - axler(log_bounds(coarse_hi)[0], Fraction(53, 40))
    assert coarse_positive > 0 and coarse_negative > 0

    # The lower Li bound gives F(x)>1/log x throughout the coarse interval,
    # since x>8*log x there. This proves that F decreases.
    assert coarse_lo > 8 * log_bounds(coarse_hi)[1]
    # The decreasing Büthe error bound is rounded upwards at coarse_lo.
    error = Fraction(39, 10) / (w_low * isqrt(coarse_lo)) + Fraction(20_000_000, coarse_lo**2)

    def lower_margin(x):
        return li_bounds(x)[0] - error - v - correction(coarse_lo)

    def upper_margin(x):
        return v - li_bounds(x)[1] - error

    lo = last_positive(coarse_lo, estimate, lower_margin)
    hi = first_positive(estimate, coarse_hi, upper_margin)
    # The actual endpoint inequalities alone justify exclusion. Floating point
    # root-finding and finding the sharpest admissible endpoint are immaterial.
    positive, negative = lower_margin(lo), upper_margin(hi)
    assert coarse_lo < lo < hi < coarse_hi and positive > 0 and negative > 0

    return {"m": m, "coarse": [coarse_lo, coarse_hi], "tight": [lo, hi],
            "span": hi - lo, "model_constant": str(v),
            "coarse_margins_scaled_1e24": [quantized_lower(coarse_positive), quantized_lower(coarse_negative)],
            "tight_margins_scaled_1e24": [quantized_lower(positive), quantized_lower(negative)]}


def verify_previous(directory, choices):
    def read(filename):
        return json.loads((directory / filename).read_text(encoding="utf8"))

    old = read("cobertura_36t.json")
    segments = old["continuous_segments"]
    assert segments[0]["start_exclusive"] == 0 and segments[-1]["end_inclusive"] == 36_000_000_000_000
    assert all(left["end_inclusive"] == right["start_exclusive"] for left, right in pairwise(segments))
    extension = read("coverage_to_36200b.json")
    assert extension["continuous_lower_cut"] == PREVIOUS_CUT
    assert extension["anchors"][0]["cut"] == segments[-1]["end_inclusive"]
    assert extension["anchors"][-1]["cut"] == PREVIOUS_CUT
    assert len(extension["intervals"]) == len(extension["anchors"]) - 1
    for (left, right), interval in zip(pairwise(extension["anchors"]), extension["intervals"], strict=True):
        assert interval["positions"] == right["cut"] - left["cut"] == interval["primes"] + interval["nonprimes"]
        assert not interval["triangular_hits"]
    rows = old["all_triangular_nonprime_pairs"]
    assert len(rows) == extension["lower_pairs"] == 21
    for row in rows:
        b, t = row["Endpoint"], row["Index"]
        assert t * (t + 1) // 2 == int(row["Sum"])
        assert all(m * (2 * b - 2 * t - 1) != b for m in choices)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--research-root", type=Path, required=True)
    parser.add_argument("--rays", nargs="+", type=int, choices=RAYS, default=RAYS)
    args = parser.parse_args()
    verify_previous(args.research_root, args.rays)
    print(json.dumps([locate(m) for m in args.rays], indent=2))
