"""Check the finite range and constants for triangular-prefix scaling."""

from argparse import ArgumentParser
from fractions import Fraction
import json
from math import factorial, isqrt
from pathlib import Path


LIMIT = 24_280
HERE = Path(__file__).resolve().parent


def data_file(name):
    sibling = HERE / name
    if sibling.is_file():
        return sibling
    return HERE.parent / "outputs" / name


def triangular_prefixes(limit):
    prime_sum = nonprime_sum = 0
    count = 0
    upper, lower = [], []
    for n in range(1, limit + 1):
        if n > 1 and all(n % d != 0 for d in range(2, isqrt(n) + 1)):
            prime_sum += n
            count += 1
            total, hits, cutoff = prime_sum, upper, "p"
        else:
            nonprime_sum += n
            total, hits, cutoff = nonprime_sum, lower, "B"
        discriminant = 8 * total + 1
        root = isqrt(discriminant)
        if root * root == discriminant:
            hits.append({cutoff: n, "t": (root - 1) // 2, "sum": total,
                         "ratio": str(Fraction(root, 2 * n + 1))})
    assert prime_sum + nonprime_sum == limit * (limit + 1) // 2
    return upper, lower, count, prime_sum, nonprime_sum


def e_bounds():
    # Bound e by truncating its factorial series and bounding the rest
    # from 1/6! by a geometric series with ratio 1/7.
    lower = sum(Fraction(1, factorial(j)) for j in range(5))
    upper = lower + Fraction(1, factorial(5)) + Fraction(7, 6 * factorial(6))
    return lower, upper


def check_constants():
    lower, upper = e_bounds()
    assert Fraction(27, 10) < lower < upper < Fraction(68, 25) < 3
    assert Fraction(27, 10) ** 6 > 347
    assert Fraction(68, 25) ** 10 < LIMIT + 1
    assert Fraction(9 * 49, 4 * 347) < Fraction(2, 5)
    assert Fraction(1, 10) + Fraction(3, 500) + Fraction(1, 4 * (LIMIT + 1) ** 2) < Fraction(1, 9)


def minimum_ratio_gap(cut, log_lower, log_upper, denominator, anchors, coverage):
    lower_e, upper_e = e_bounds()
    assert upper_e ** log_lower.numerator < cut ** log_lower.denominator
    assert cut < lower_e ** log_upper
    step = Fraction(2, denominator + 1)
    w = log_lower + step
    main_margin = step * log_lower ** 4 * (
        1 / w ** 2 + 1 / w ** 3 + Fraction(3, 2) / w ** 4
    ) - Fraction(41, 40)
    correction = Fraction(9 * log_upper ** 4, 4 * cut)
    assert main_margin > correction

    w = log_lower
    upper_envelope = (
        1 / w + Fraction(1, 2) / w ** 2 + Fraction(1, 2) / w ** 3
        + Fraction(53, 40) / w ** 4 + Fraction(1, 4 * cut ** 2)
    )
    assert all(0 < p < cut and t * (t + 1) == 2 * total for p, t, total in anchors)
    ratios = [Fraction(2 * t + 1, 2 * p + 1) for p, t, _ in anchors]
    assert all(a > b for a, b in zip(ratios, ratios[1:]))
    assert min(ratios) ** 2 > upper_envelope
    return {
        "cutoff": cut,
        "log_lower": str(log_lower),
        "log_upper": log_upper,
        "largest_odd_denominator_excluded": denominator,
        "analytic_margin_before_centering": str(main_margin),
        "centering_error_upper_bound": str(correction),
        "centered_ratio_square_upper_bound_beyond_cutoff": str(upper_envelope),
        "range_coverage": coverage,
        "anchors_below_cutoff": [
            {"p": p, "t": t, "sum": total, "ratio": str(ratio)}
            for (p, t, total), ratio in zip(anchors, ratios)
        ],
    }


def check_rational_bounds():
    scanned = json.loads(data_file("exhaust-1e18.json").read_bytes())
    cut = 6_000_000_000
    assert scanned["limit"] == 10 ** 18
    assert scanned["first_prime_sum_above"] > scanned["limit"]
    assert scanned["prime_at_first_over"] > cut
    seven = [(row["PrimeEndpoint"], row["TriangleIndex"], row["Value"])
             for row in scanned["candidates"]]
    assert len(seven) == 7
    published = json.loads(data_file("listed_prime_power_partners.json").read_bytes())
    ten = [(row["p"], row["a"], int(row["y"])) for row in published["upper"]]
    assert len(ten) == 10 and ten[:7] == seven
    return [
        minimum_ratio_gap(cut, Fraction(45, 2), 23, 1033, seven,
                          "existing continuous project scan by value through 10^18"),
        minimum_ratio_gap(2 * 10 ** 13, Fraction(153, 5), 31, 1865, ten,
                          "external completeness assertion in OEIS A066527"),
    ]


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--rational", action="store_true", help="check the additional rational bounds")
    args = cli.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_constants()
    hits, lower, count, prime_sum, nonprime_sum = triangular_prefixes(LIMIT)
    assert [(row["p"], row["t"]) for row in hits] == [
        (5, 4), (11, 7), (1327, 516), (8539, 2904),
    ]
    ratios = [Fraction(row["ratio"]) for row in hits]
    assert all(a > b for a, b in zip(ratios, ratios[1:]))
    assert all(ratio > Fraction(1, 3) for ratio in ratios)
    assert [(row["B"], row["t"]) for row in lower] == [
        (1, 1), (9, 7), (34, 29), (160, 143), (989, 911), (1575, 1457), (2923, 2721),
    ]
    lower_ratios = [Fraction(row["ratio"]) for row in lower]
    assert lower_ratios[0] == 1 and all(ratio < 1 for ratio in lower_ratios[1:])
    assert all(a < b for a, b in zip(lower_ratios[1:], lower_ratios[2:]))
    for row, ratio in zip(lower, lower_ratios):
        q0 = 1 - ratio ** 2
        row["Q0"] = str(q0)
        if 1 < row["B"] < 347:
            assert q0 > Fraction(1, 9)
    record = {
        "method": "trial division for each integer and exact integer square roots",
        "inclusive_limit": LIMIT,
        "prime_count": count,
        "prime_sum": prime_sum,
        "nonprime_sum": nonprime_sum,
        "rational_constants_checked": True,
        "hits": hits,
        "nonprime_hits": lower,
    }
    if args.rational:
        record["rational_scaling"] = check_rational_bounds()
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
