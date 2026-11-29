"""Enumerate primitive pairs (d,s) first and enclose the upper logarithm independently."""

from argparse import ArgumentParser
from collections import Counter
from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import factorial, gcd, isqrt
from pathlib import Path
import json


GRID = 10**17
LOWER_CUTOFF = 47_175_000_000_000
UPPER_CUTOFF = 265_393_791_432_226
LOG_RATIO_SLACK = F(1, 10**13)
AXLER_LO, AXLER_HI = F(49, 100), F(521, 1000)
COEFFICIENTS = [F(factorial(k), 2**k) for k in range(13)]
GRID_COEFFICIENTS = [factorial(k)*2**(11-k)*GRID**k for k in range(12)]


@lru_cache(maxsize=16384)
def ln_grid(n):
    with localcontext() as ctx:
        ctx.prec = 75
        midpoint = Decimal(n).ln()
        low = F(midpoint.next_minus()) * GRID
        high = F(midpoint.next_plus()) * GRID
    return low.__floor__(), high.__ceil__()


def negative_exponential_upper(w):
    with localcontext() as ctx:
        ctx.prec = 60
        ctx.rounding = ROUND_FLOOR
        value = Decimal(w.numerator) / Decimal(w.denominator)
        return F((-value).exp().next_plus())


def approximation(w):
    total = COEFFICIENTS[11]
    for coefficient in reversed(COEFFICIENTS[:11]):
        total = coefficient + total/w
    return total/w


def bounds(w):
    """Uniform absolute error from direct signed partial summation."""
    assert w > 31
    inverse = negative_exponential_upper(w)
    theta = max(F(39, 10) * negative_exponential_upper(w/2), F(8, 10**8)) / w
    principal = theta + 4*2**40 * inverse**2
    if w >= 80:
        refined = F(5, 10**11) / w + 4*2**174 * inverse**2
        principal = min(principal, refined)
    return principal + 2*COEFFICIENTS[12] / w**13 + 3*inverse


def inverse_enclosure(target, low, high, error):
    """Enclose w for which approximation(w) +- error contains target."""
    if approximation(low) + error < target or approximation(high) - error > target:
        return None
    start = (low*GRID).__floor__()
    end = (high*GRID).__ceil__()
    lower_threshold = target + error
    upper_threshold = target - error

    def compare_at_grid(m, threshold):
        # Multiply F(m/GRID) by 2^11*m^12, then compare directly.
        numerator = GRID_COEFFICIENTS[0]
        for coefficient in GRID_COEFFICIENTS[1:]:
            numerator = numerator*m + coefficient
        return numerator*GRID*threshold.denominator - 2**11*m**12*threshold.numerator

    def lower_border():
        a, b = start, end
        while b-a > 1:
            m = (a+b)//2
            if compare_at_grid(m, lower_threshold) > 0:
                a = m
            else:
                b = m
        return max(low, F(a, GRID))

    def upper_border():
        a, b = start, end
        while b-a > 1:
            m = (a+b)//2
            if compare_at_grid(m, upper_threshold) < 0:
                b = m
            else:
                a = m
        return min(high, F(b, GRID))

    low, high = lower_border(), upper_border()
    assert low <= high
    return low, high


def run(limit, references):
    assert 1 <= limit <= 50_000_000
    assert F(isqrt(8*limit + 8*limit//31)) < F(27,10)**10
    min_w_grid = ln_grid(LOWER_CUTOFF)[0]
    min_v_grid = ln_grid(UPPER_CUTOFF)[0]
    min_w = F(min_w_grid, GRID)
    min_v = F(min_v_grid, GRID)
    assert min_v - AXLER_HI > 32
    counters = Counter()
    survivors = []
    smallest_margin = None
    coarse_digest = sha256()
    confirmed = {reference: "before_refined_test" for reference in references}
    slack_grid = ((AXLER_HI-AXLER_LO)*GRID).__ceil__()
    for d in range(1, isqrt(8*limit//31)+1, 2):
        d2 = d*d
        last = isqrt(8*limit+d2)
        start = (isqrt(32*d2)+1) | 1
        for s in range(start, last+1, 2):
            counters["ds"] += 1
            s2 = s*s
            # R_p - 11 < R_b < R_p, inverted with integer square roots.
            c_low = max(d+2, isqrt(d2*s2//(s2-d2))+1) | 1
            c_numerator = d2*(s2-11*d2)
            c_denominator = s2-12*d2
            c_high = min(d+2*((d-1)//116), isqrt((c_numerator-1)//c_denominator))
            if c_low > c_high:
                continue
            if (1000*s2+521*d2)*GRID < 1000*d2*min_v_grid:
                continue
            logs_lo, logs_hi = ln_grid(s)
            for c in range(c_low, c_high+1, 2):
                h = (c-d)//2
                if gcd(gcd(d,h),s) != 1:
                    continue
                c2 = c*c
                counters["dcs_wide"] += 1
                if (1000*c2+521*(c2-d2))*GRID < 1000*(c2-d2)*min_w_grid:
                    continue
                logc_lo, logc_hi = ln_grid(c)
                qlo, qhi = logs_lo-logc_hi, logs_hi-logc_lo
                diff_num = s2*(c2-d2) - c2*d2
                diff_den = d2*(c2-d2)
                if diff_num*GRID < (qlo-slack_grid)*diff_den:
                    continue
                if diff_num*GRID > (qhi+slack_grid+10_000)*diff_den:
                    continue
                counters["axler_coarse"] += 1
                item = (d, h, s)
                coarse_digest.update(f"{d},{h},{s}\n".encode())

                lower_ratio = F(c2, c2-d2)
                upper_ratio = F(s2, d2)
                upper_low = max(min_v, upper_ratio + AXLER_LO)
                upper_high = upper_ratio + AXLER_HI
                upper_error = bounds(upper_low)
                upper_range = inverse_enclosure(1/upper_ratio, upper_low, upper_high, upper_error)
                if upper_range is None:
                    counters["upper_excluded"] += 1
                    if item in confirmed:
                        confirmed[item] = "upper_excluded"
                    continue

                lower_low = max(min_w, lower_ratio + AXLER_LO,
                                upper_range[0]-F(qhi, GRID)-LOG_RATIO_SLACK)
                lower_high = min(lower_ratio + AXLER_HI, upper_range[1]-F(qlo, GRID))
                if lower_low > lower_high:
                    counters["disjoint_logs"] += 1
                    if item in confirmed:
                        confirmed[item] = "disjoint_logs"
                    continue
                lower_error = bounds(lower_low)
                target = 1/lower_ratio
                margin = max(target-approximation(lower_low)-lower_error,
                             approximation(lower_high)-lower_error-target)
                if margin > 0:
                    counters["lower_excluded"] += 1
                    if item in confirmed:
                        confirmed[item] = "lower_excluded"
                    if smallest_margin is None or margin < smallest_margin[0]:
                        smallest_margin = (margin, d, h, s)
                else:
                    if item in confirmed:
                        confirmed[item] = "survivor"
                    survivors.append({"d":d,"h":h,"s":s,"mass":(s2-d2)//8})
    return {
        "limit": limit,
        "counts": counters,
        "survivors": survivors,
        "smallest_normalized_margin": (
            [float(smallest_margin[0]), *smallest_margin[1:]] if smallest_margin else None
        ),
        "coarse_rows_sha256": coarse_digest.hexdigest(),
        "reference_rows": [
            {"d":d, "h":h, "s":s, "status":status}
            for (d,h,s), status in sorted(confirmed.items())
        ],
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10_000_000)
    parser.add_argument("--reference", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    references = []
    if args.reference:
        archive = json.loads(args.reference.read_bytes())
        references = [(r["d"],r["h"],r["s"]) for r in archive["survivors"]]
    report = run(args.limit, references)
    raw = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.write_text(raw, encoding="utf-8", newline="\n")
    print(json.dumps(report, indent=2))
