"""Screen pairs of squarefree parts at genuine triangular nonprime prefixes."""

from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from itertools import permutations
from json import dumps
from math import isqrt
from pathlib import Path
from sys import path

path.insert(0, str(Path(__file__).resolve().parents[1] / "familias-globais-novas"))
from check_5_7 import ceil_div, convergents, logarithm_bounds, logarithm_of_unit


def squarefree_parts(limit):
    return [
        d
        for d in range(1, limit + 1)
        if d != 2 and all(d % (j * j) for j in range(2, isqrt(d) + 1))
    ]


def pell_unit(radicand):
    """Return x,y for the minimal x>1 with x²-radicand*y²=1."""
    root = isqrt(radicand)
    assert root**2 != radicand
    offset, denominator, coefficient = 0, 1, root
    old_x, old_y, x, y = 1, 0, root, 1
    while x**2 - radicand * y**2 != 1:
        offset = denominator * coefficient - offset
        denominator = (radicand - offset**2) // denominator
        coefficient = (root + offset) // denominator
        old_x, old_y, x, y = x, y, coefficient * x + old_x, coefficient * y + old_y
    return x, y


def pell_index(unit, radicand, exponent):
    x, y = 1, 0
    power_x, power_y = unit
    while exponent:
        if exponent % 2:
            x, y = x * power_x + radicand * y * power_y, x * power_y + y * power_x
        exponent //= 2
        if exponent:
            power_x, power_y = power_x**2 + radicand * power_y**2, 2 * power_x * power_y
    return (x - 1) // 2


def integer_log_bounds(value, scale, terms, log_two):
    exponent = value.bit_length() - 1
    power_two = 2**exponent
    numerator, denominator = value - power_two, value + power_two
    u_low = scale * numerator // denominator
    u_high = ceil_div(scale * numerator, denominator)
    low, high = logarithm_bounds(u_low, u_high, scale, terms)
    return low + exponent * log_two[0], high + exponent * log_two[1]


def check_pair(cutoff, target, exponent_cap, log_cutoff_floor, scale):
    db, unit_b, big_a_low, big_a_high = cutoff
    dt, unit_t, a_low, a_high = target
    left = Fraction(big_a_low, a_high)
    right = Fraction(big_a_high, a_low)
    coefficients = []
    count_lower = 0
    count_wide = 0
    residual = []
    scale_squared = scale**2
    gap_numerator = 6 * scale**3
    for index, p, q, coefficient in convergents(left, right, exponent_cap):
        coefficients.append(coefficient)
        if q > exponent_cap:
            break
        if index % 2:
            continue
        count_lower += 1
        delta_low = q * big_a_low - p * a_high
        delta_high = q * big_a_high - p * a_low
        assert 0 < delta_low <= delta_high
        k_low = big_a_low * q * delta_low
        k_high = big_a_high * q * delta_high
        first_g = max(
            ceil_div(log_cutoff_floor, q * big_a_high),
            isqrt(2 * scale_squared // (5 * k_high)) + 1,
        )
        last_g = min(
            exponent_cap // q,
            isqrt((3 * scale_squared - 1) // (5 * k_low)),
        )
        count_wide += max(0, 1 + last_g - first_g)
        for g in range(first_g, last_g + 1):
            n, m = g * q, g * p
            x_low, x_high = n * big_a_low, n * big_a_high
            low_gap = scale_squared - 2 * g**2 * k_high
            high_gap = 2 * g**2 * k_low - scale_squared
            if x_low * max(low_gap, high_gap) >= gap_numerator:
                continue
            assert x_low // scale == x_high // scale
            entry = {
                "D_B": db,
                "D_t": dt,
                "n": n,
                "m": m,
                "q": q,
                "g": g,
                "convergent_index": index,
                "floor_log_unit_power": x_low // scale,
            }
            if x_high <= 1024 * scale:
                entry["B"] = pell_index(unit_b, 8 * db, n)
                entry["t"] = pell_index(unit_t, 8 * dt, m)
                assert entry["t"] < entry["B"]
            residual.append(entry)
    assert q > exponent_cap
    checksum = sha256(",".join(map(str, coefficients)).encode("ascii")).hexdigest()
    return len(coefficients), count_lower, count_wide, checksum, residual


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--squarefree-bound", type=int, default=97)
    parser.add_argument("--digits", type=int, default=101)
    parser.add_argument("--cutoff", type=int, default=36_000_000_000_000)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    assert args.squarefree_bound >= 3 and args.digits >= 1

    precision = 2 * args.digits + 100
    scale = 10**precision
    terms = ceil_div(11 * precision, 10)
    log_two = logarithm_bounds(scale // 3, ceil_div(scale, 3), scale, terms)
    assert 200 * log_two[1] < 139 * scale
    log_cutoff_floor, _ = integer_log_bounds(4 * args.cutoff, scale, terms, log_two)
    assert log_cutoff_floor >= 32 * scale
    unit_rows = []
    for d in squarefree_parts(args.squarefree_bound):
        x, y = pell_unit(8 * d)
        power_of_two = (2 * x - 1).bit_length() - 1
        low, high = logarithm_of_unit(x, x**2 - 1, power_of_two, scale, terms, log_two)
        assert 3 * scale < 2 * low < 2 * high
        unit_rows.append((d, (x, y), low, high))

    records = []
    residual = []
    exponent_cap = 10**args.digits
    for cutoff, target in permutations(unit_rows, 2):
        coeffs, lower, wide, digest, hits = check_pair(
            cutoff, target, exponent_cap, log_cutoff_floor, scale
        )
        records.append([cutoff[0], target[0], coeffs, lower, wide, digest])
        residual.extend(hits)
    residual = [hit for hit in residual if "B" not in hit or hit["B"] > args.cutoff]
    residual.sort(key=lambda entry: (entry["floor_log_unit_power"], entry.get("B", 0)))
    summary = {
        "squarefree_bound": args.squarefree_bound,
        "last_covered_cutoff": args.cutoff,
        "maximum_pell_exponent_n": exponent_cap,
        "log_precision": precision,
        "units": [[d, *unit] for d, unit, *_ in unit_rows],
        "ordered_pairs": len(records),
        "continued_fraction_coefficients": sum(record[2] for record in records),
        "lower_convergents": sum(record[3] for record in records),
        "candidates_from_wide_inequality": sum(record[4] for record in records),
        "residual": residual,
        "pair_record_fields": ["D_B", "D_t", "coefficients", "lower_convergents", "wide_candidates", "sha256"],
        "pair_records": records,
    }
    args.out.write_text(dumps(summary, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"{len(records)} ordered pairs, {summary['lower_convergents']} lower convergents, "
          f"{summary['candidates_from_wide_inequality']} wide candidates, {len(residual)} residual")
    if residual:
        print("Range of floor(nA) of the residual candidates:",
              residual[0]["floor_log_unit_power"], "through", residual[-1]["floor_log_unit_power"])


if __name__ == "__main__":
    main()
