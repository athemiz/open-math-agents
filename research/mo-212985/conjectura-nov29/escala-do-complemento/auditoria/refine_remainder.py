"""Check the remaining center triples using two separately inverted envelopes."""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import json

from reverse_centers import (
    AXLER_HI, AXLER_LO, COEFFICIENTS, GRID, LOG_RATIO_SLACK,
    LOWER_CUTOFF, UPPER_CUTOFF, bounds, inverse_enclosure, ln_grid,
    negative_exponential_upper,
)


def bounded_error(low, high):
    """Use the actual log interval in signed and relative source bounds."""
    error = bounds(low)
    inverse = negative_exponential_upper(low)
    omitted = 4*2**40*inverse**2 + 2*COEFFICIENTS[12]/low**13 + 3*inverse
    if high <= 43:
        error = min(error, omitted + F(39, 10)*negative_exponential_upper(low/2)/low)
    if high <= 59:
        # Johnston Corollary 3.3, using the weight x in partial summation.
        error = min(error, omitted + F(5, 36)*low*negative_exponential_upper(low/2))
    for start, epsilon in (
        (45, F(112, 10**10)), (50, F(114, 10**11)),
        (60, F(124, 10**13)), (70, F(28, 10**13)),
    ):
        if low >= start:
            # Before e^start, bound error by 2e-8 e^start.
            cap = F(2,10**8) * negative_exponential_upper(low-start)
            error = min(error, omitted + 4*max(cap, epsilon)/low)
    return error


def evaluate(row):
    d, h, s = row["d"], row["h"], row["s"]
    c = d+2*h
    R_b = F(c*c, c*c-d*d)
    R_p = F(s*s, d*d)
    bounds_by_center = []
    for R, cutoff in [(R_b, LOWER_CUTOFF), (R_p, UPPER_CUTOFF)]:
        low = max(F(ln_grid(cutoff)[0], GRID), R+AXLER_LO)
        high = R+AXLER_HI
        enclosure = inverse_enclosure(1/R, low, high, bounded_error(low, high))
        if enclosure is None:
            return dict(row, status="no_mass")
        bounds_by_center.append(enclosure)
    (wlow, whigh), (vlow, vhigh) = bounds_by_center
    slo, shi = ln_grid(s)
    clo, chi = ln_grid(c)
    delta_low, delta_high = F(slo-chi, GRID), F(shi-clo, GRID)+LOG_RATIO_SLACK
    margin = max(wlow+delta_low-vhigh, vlow-whigh-delta_high)
    if margin > 0:
        return dict(row, status="disjoint_logs", logarithmic_margin=float(margin))
    return dict(row, status="survivor",
                log_B_interval=[float(wlow), float(whigh)],
                log_p_interval=[float(vlow), float(vhigh)])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    rows = json.loads(args.report.read_bytes())["survivors"]
    result = [evaluate(row) for row in rows]
    raw = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.write_text(raw, encoding="utf-8", newline="\n")
    print(raw, end="")
