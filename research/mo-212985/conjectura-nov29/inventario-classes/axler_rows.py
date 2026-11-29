"""Compare each remaining exact triangular difference with explicit bounds on P(B)."""

import argparse
import json
import re
from decimal import Decimal, localcontext
from fractions import Fraction
from math import ceil, floor, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
SCALE = 10**30


def triangular(n):
    return n*(n+1)//2


def log_series_bounds(numerator, denominator):
    """Integer outward bounds on 2*SCALE*atanh(numerator/denominator)."""
    assert 0 <= 3*numerator <= denominator
    v_low = SCALE*numerator//denominator
    v_high = -(-SCALE*numerator//denominator)
    lo = hi = 0
    lower_power, upper_power = v_low, v_high
    for j in range(36):
        lo += 2*lower_power//(2*j+1)
        hi += -(-2*upper_power//(2*j+1))
        lower_power = lower_power*v_low*v_low//SCALE**2
        upper_power = -(-upper_power*v_high*v_high//SCALE**2)
    # For v <= 1/3 the tail is at most 2*v^73/(1-v²) <= 3*v^73.
    return lo, hi + 3*upper_power


def log_bounds(b):
    e = b.bit_length()-1
    power = 2**e
    low, high = log_series_bounds(b-power, b+power)
    lo2, hi2 = log_series_bounds(1, 3)
    result = Fraction(low+e*lo2, SCALE), Fraction(high+e*hi2, SCALE)
    # A separately rounded logarithm must lie inside the series enclosure.
    with localcontext() as ctx:
        ctx.prec = 65
        log_b = Decimal(b).ln()
        assert result[0] <= Fraction(log_b.next_minus()) < Fraction(log_b.next_plus()) <= result[1]
    return result


def bounds_on_sum(b):
    assert b >= 905_238_547
    lo, hi = log_bounds(b)

    def estimate(w, fourth):
        v = 1/w
        return b*b*v*(Fraction(1, 2)+v*(Fraction(1, 4)+v*(Fraction(1, 4)+v*fourth)))

    # Axler, Theorems 1.1–1.2. Strict rational bounds are rounded inward
    # to the weakest equivalent inequalities for an integer prime mass.
    return floor(estimate(hi, Fraction(3, 20)))+1, ceil(estimate(lo, Fraction(53, 80)))-1


def evaluate(data):
    results = []
    for item in data["residual"]:
        b, t = item["B"], item["t"]
        assert b > data["last_covered_cutoff"] and 0 < t < b
        for total, d in ((triangular(b), item["D_B"]), (triangular(t), item["D_t"])):
            assert d*isqrt(total//d)**2 == total
        required = triangular(b)-triangular(t)
        low, high = bounds_on_sum(b)
        assert low <= high
        if required < low:
            side = "required_below"
            margin = low-required
        elif required > high:
            side = "required_above"
            margin = required-high
        else:
            raise ArithmeticError(f"Explicit bounds still contain the required mass at B={b}")
        results.append(dict(D_B=item["D_B"], D_t=item["D_t"], n=item["n"], m=item["m"],
                            B=b, t=t, required=required, P_min=low, P_max=high,
                            side=side, margin=margin))
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()
    data = json.loads((HERE/"residual_97.json").read_bytes())
    results = evaluate(data)
    want = [(r["B"], r["t"], (r["B"]**10).bit_length()-1) for r in results]
    lean = (HERE/"AxlerRows.lean").read_text(encoding="utf-8")
    literal = lean.split("def rows : List Row :=", 1)[1].split("private def den", 1)[0]
    assert [tuple(map(int, match)) for match in re.findall(r"⟨(\d+), (\d+), (\d+)⟩", literal)] == want
    path = HERE/"axler_bounds.json"
    if args.build:
        path.write_text(json.dumps(results, indent=2)+"\n", encoding="utf-8", newline="\n")
    else:
        assert json.loads(path.read_bytes()) == results
    print("Excluded", len(results), "exact pairs.")
    print("Smallest margin:", min(row["margin"] for row in results))
    print("Largest cutoff in decimal digits:", max(len(str(row["B"])) for row in results))
