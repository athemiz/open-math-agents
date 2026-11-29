"""Certify finite lower bounds for |d log2(a) - n| through prime base 2^23."""

import argparse
from collections import Counter
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
import hashlib
import json
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
DEFAULT_CAPS = (520, 550, 600, 700, 800, 900, 1600, 3500, 7 * 10**16)
ADAPTIVE_HEIGHTS = (93, 85, 80, 75, 70, 67, 65, 64, 63, 62, 61, 60, 58, 56, 54, 50)
GRID_DIGITS = 60
SCALE = 10**GRID_DIGITS
SCALE_SQUARED = SCALE * SCALE
CTX = Context(prec=80)
BELOW = Context(prec=80, rounding=ROUND_FLOOR)
ABOVE = Context(prec=80, rounding=ROUND_CEILING)
LOG_TWO = CTX.ln(Decimal(2))
LOG_TWO_LO = CTX.next_minus(LOG_TWO)
LOG_TWO_HI = CTX.next_plus(LOG_TWO)


def primes(limit):
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p:limit+1:p] = b"\0" * ((limit - p*p)//p + 1)
    return (p for p in range(3, limit + 1, 2) if flags[p])


def lower_log_grid(a):
    correct_rounding = CTX.ln(Decimal(a))
    low = BELOW.divide(CTX.next_minus(correct_rounding), LOG_TWO_HI)
    high = ABOVE.divide(CTX.next_plus(correct_rounding), LOG_TWO_LO)
    index = int(low.scaleb(GRID_DIGITS, context=BELOW))
    assert high.scaleb(GRID_DIGITS, context=ABOVE) < index + 2
    return index


def lower_margins(index, caps):
    p0, q0, p1, q1 = 0, 1, 1, 0
    num, den = index, SCALE
    cap_index = 0
    while den:
        digit, rest = divmod(num, den)
        p2 = digit * p1 + p0
        q2 = digit * q1 + q0
        if q2 > caps[cap_index]:
            # The unimodular pair (p1,q1),(p2,q2) gives a uniform lower
            # bound for every positive denominator below q2.
            gap = abs(q1 * index - p1 * SCALE)
            while q2 > caps[cap_index]:
                cap = caps[cap_index]
                lower = gap - 2*cap
                assert lower > 0 and 0 < q1 <= cap
                yield cap_index, lower, p1, q1, p2, q2
                cap_index += 1
                if cap_index == len(caps):
                    return
        p0, q0, p1, q1 = p1, q1, p2, q2
        num, den = den, rest
    raise AssertionError("The terminal rational denominator falls below a cap")


def denominator_cap(index, height):
    return (11*height*SCALE_SQUARED-1)//(index*index)


def cutoff_from_margin(weighted, upper):
    lower = 18
    while lower < upper:
        midpoint = (lower + upper)//2
        if (35*midpoint*SCALE_SQUARED)**2 < weighted**2 * 2**midpoint:
            upper = midpoint
        else:
            lower = midpoint + 1
    return lower


def height_upper_from_grid(index, assumed_upper, known_margins):
    """Improve the strict upper bound M < assumed_upper for one base."""
    upper = assumed_upper
    while upper > 18:
        cap = denominator_cap(index, upper)
        if cap == 0:
            return 18
        if cap not in known_margins:
            known_margins[cap] = next(lower_margins(index, (cap,)))[1]
        cutoff = cutoff_from_margin(known_margins[cap] * index, upper)
        if cutoff == upper:
            return upper
        upper = cutoff
    return upper


def height_upper_for_prime(a, assumed_upper=93):
    """Return a strict upper bound for M = log2(J), given the named base a."""
    return height_upper_from_grid(lower_log_grid(a), assumed_upper, {})


def check(limit, caps):
    smallest = [None] * len(caps)
    weighted_smallest = {height: None for height in ADAPTIVE_HEIGHTS}
    checked = 0
    height_upper_counts = Counter()
    heights_above_24 = []
    digest = hashlib.sha256()
    for a in primes(limit):
        index = lower_log_grid(a)
        checked += 1
        digest.update(index.to_bytes(26, "little"))
        individual = {
            height: denominator_cap(index, height)
            for height in ADAPTIVE_HEIGHTS
        }
        all_caps = sorted(set(caps) | {cap for cap in individual.values() if cap})
        bounds = {}
        for i, lower, p, q, next_p, next_q in lower_margins(index, all_caps):
            bounds[all_caps[i]] = (lower, a, index, p, q, next_p, next_q)
        for i, cap in enumerate(caps):
            if smallest[i] is None or bounds[cap][0] < smallest[i][0]:
                smallest[i] = bounds[cap]
        for height, local_cap in individual.items():
            if not local_cap:
                continue
            weighted = bounds[local_cap][0] * index
            best = weighted_smallest[height]
            if best is None or weighted < best[0]:
                weighted_smallest[height] = weighted, local_cap, bounds[local_cap]
        height = height_upper_from_grid(
            index, 93, {cap: values[0] for cap, values in bounds.items()}
        )
        height_upper_counts[height] += 1
        if height > 24:
            heights_above_24.append([a, height])
    results = []
    for cap, values in zip(caps, smallest):
        lower, a, index, p, q, next_p, next_q = values
        assert abs(next_p*q - p*next_q) == 1 and q <= cap < next_q
        assert (q*index - p*SCALE) * (next_q*index - next_p*SCALE) <= 0
        results.append({
            "denominator_cap": cap, "lower_numerator_with_grid_denominator": str(lower),
            "minimizing_prime": a, "minimizing_prime_grid_index": str(index),
            "convergent": [p, q], "next_convergent": [next_p, next_q],
        })
    adaptive = []
    for height, values in weighted_smallest.items():
        weighted, cap, (lower, a, index, p, q, next_p, next_q) = values
        assert abs(next_p*q - p*next_q) == 1 and q <= cap < next_q
        assert (q*index - p*SCALE) * (next_q*index - next_p*SCALE) <= 0
        cutoff = next(
            m for m in range(18, 500)
            if (35*m*SCALE*SCALE)**2 < weighted**2 * 2**m
        )
        adaptive.append({
            "assumed_upper_M": height, "derived_upper_M": cutoff,
            "minimum_weighted_margin_numerator_over_grid_squared": str(weighted),
            "minimizing_prime": a, "minimizing_prime_grid_index": str(index),
            "local_denominator_cap": cap, "convergent": [p, q],
        })
    result = {
        "prime_base_limit": limit, "grid_denominator": str(SCALE),
        "odd_primes_checked": checked, "sha256_grid_indices_in_prime_order": digest.hexdigest(),
        "results": results,
        "adaptive_results": adaptive,
        "per_base_upper_height_histogram": dict(sorted(height_upper_counts.items())),
        "bases_with_ceilings_above": {
            cutoff: sum(count for height, count in height_upper_counts.items() if height > cutoff)
            for cutoff in (24, 30, 40)
        },
    }
    return result, heights_above_24


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-limit", type=int, default=2**23)
    parser.add_argument("--out", type=Path, default=HERE/"small_base.json")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    assert 3 <= args.base_limit <= 2**23
    result, heights = check(args.base_limit, DEFAULT_CAPS)
    heights_path = args.out.with_name("heights-above-24.json")
    if args.write:
        args.out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
        lines = ",\n".join(f"  [{prime}, {height}]" for prime, height in heights)
        heights_path.write_text(f"[\n{lines}\n]\n", encoding="utf-8")
    else:
        assert json.loads(json.dumps(result)) == json.loads(args.out.read_text(encoding="utf-8"))
        assert heights == json.loads(heights_path.read_text(encoding="utf-8"))
    print(f"Primes checked: {result['odd_primes_checked']}")
    print(f"Per-base ceiling counts above 24, 30, 40: {result['bases_with_ceilings_above']}")
    print(f"Largest per-base ceiling: {max(result['per_base_upper_height_histogram'])}")


if __name__ == "__main__":
    main()
