"""Exact moment checks for the formerly unresolved decimal-anchor ranks."""

import argparse
import json
import subprocess
from fractions import Fraction
from functools import lru_cache
from math import isqrt
from pathlib import Path

from pivot_sieve244_decimal_horizons import Tube, log_lower, pair_moment_bound, triangle
from pivot_sieve244_tube import ceil_div


HERE = Path(__file__).resolve().parent
CORE_RECORD_FIELDS = (
    "base", "target_rank", "prime_limit", "prime_count_at_limit",
    "last_certified_composite_offset", "surviving_offsets", "surviving_offset_sum",
    "certified_composite_offset_sum", "upper_omission_pair_moment",
)


def load_pair(prefix):
    with (HERE / (prefix + "_w210.json")).open(encoding="ascii") as stream:
        left = json.load(stream)
    with (HERE / (prefix + "_w30.json")).open(encoding="ascii") as stream:
        right = json.load(stream)
    assert left["wheel_modulus"] == 210 and right["wheel_modulus"] == 30
    assert {field: left[field] for field in CORE_RECORD_FIELDS} == {
        field: right[field] for field in CORE_RECORD_FIELDS
    }
    r, d = left["target_rank"], left["last_certified_composite_offset"]
    assert d - r == left["surviving_offsets"]
    assert triangle(d) - left["surviving_offset_sum"] == left["certified_composite_offset_sum"]
    assert left["certified_composite_offset_sum"] - triangle(r) == left["upper_omission_pair_moment"]
    return left


@lru_cache(maxsize=None)
def bt_partition_bound(radius, pieces=64):
    edges = sorted({radius * i // pieces for i in range(pieces + 1)})
    bound = Fraction(0)
    for start, stop in zip(edges, edges[1:]):
        log_minus_two = log_lower(start + 1) - 2
        factor = 2 / log_minus_two if log_minus_two > 2 else Fraction(1)
        bound += factor * (triangle(stop) - triangle(start))
    return min(bound, pair_moment_bound(radius, "brun_titchmarsh")) if radius else bound


def lower_moment_from_witness(record, radius, tail):
    """Upper bound using certified initial composites and an arbitrary tail cap."""
    step = radius - record["target_rank"]
    assert step >= 0
    cap = tail(step) if step else 0
    return record["upper_omission_pair_moment"] + step * record["surviving_offsets"] + cap


class RefinedTube(Tube):
    def __init__(self, base, prime_sum, record):
        super().__init__(base, prime_sum)
        self.record = record

    def moment_bound(self, radius, mode):
        assert mode in ("analytic", "elementary")
        wheel = lambda r: pair_moment_bound(r, "elementary_wheel")
        finite = lower_moment_from_witness(self.record, radius, wheel)
        if mode == "elementary":
            return min(wheel(radius), finite)
        return min(finite, bt_partition_bound(radius),
                   lower_moment_from_witness(self.record, radius, bt_partition_bound))

    def asymmetric_thresholds(self, first, last, mode):
        min_shift = Fraction(first, 2) - Fraction(last**2, 2) * max(0, self.slope_square_upper - 1)
        max_shift = (Fraction(last, 2) + self.moment_bound(last, mode)
                     + Fraction(last**2, 2) * max(0, 1 - self.slope_square_lower)
                     - Fraction(first**2, 2) * max(0, self.slope_square_lower - 1))
        scale_factor = Fraction(2 * self.scale**2, self.root_floor)
        downward = max(0, -min_shift) * scale_factor
        upward = max(0, max_shift) * scale_factor + last + 1
        return (ceil_div(downward.numerator, downward.denominator),
                ceil_div(upward.numerator, upward.denominator))


def requirement(tube, base, prime_sum, radius):
    model = tube.intercept + tube.slope * radius
    t = (model + tube.scale // 2) // tube.scale
    # The conservative two-sided tube can meet no other integer.
    assert abs(model - t * tube.scale) + tube.threshold(radius, "even_nonprimes") < tube.scale
    required = triangle(t) - (triangle(base) - prime_sum) - radius * base - triangle(radius)
    return t, required


def integer_floor(value):
    return value.numerator // value.denominator


def small_control(executable):
    limit = 113
    small_primes = [p for p in range(2, limit + 1) if
                    all(p % d for d in range(2, isqrt(p) + 1))]
    for base in (1_000_001, 10**26 + 107):
        rank = 30_000
        candidates = [d for d in range(1, 2 * rank + 1)
                      if all((base + d) % p for p in small_primes)]
        survivors = 0
        for d in range(1, 2 * rank + 1):
            if survivors < len(candidates) and candidates[survivors] == d:
                survivors += 1
            if d - survivors == rank:
                break
        candidates = candidates[:survivors]
        expected = (d, len(candidates), sum(candidates),
                    triangle(d) - sum(candidates) - triangle(rank))
        for wheel in (30, 210):
            answer = subprocess.check_output([
                str(executable), "-base", str(base), "-target", str(rank),
                "-limit", str(limit), "-wheel", str(wheel), "-wheel-blocks", "64",
            ])
            record = json.loads(answer)
            assert tuple(record[field] for field in (
                "last_certified_composite_offset", "surviving_offsets", "surviving_offset_sum",
                "upper_omission_pair_moment")) == expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--executable", type=Path, help="run independent direct sieve controls")
    args = parser.parse_args()
    if args.executable:
        small_control(args.executable.resolve())
    with (HERE / "pivot_sieve244_decimal_horizons.json").open(encoding="utf-8") as stream:
        source = json.load(stream)
    records = {25: load_pair("remote248_25_partial"), 26: load_pair("remote248_26_partial_963")}
    small_26 = load_pair("remote248_26_partial")
    results = []
    for row in source["rows"][-2:]:
        exponent = row["exponent"]
        base, prime_sum = row["base"], row["published_prime_sum"]
        record = records[exponent]
        assert int(record["base"]) == base
        r = row["refined_brun_titchmarsh"]["unresolved_candidate_rank"]
        tube = RefinedTube(base, prime_sum, record)
        t, exact = requirement(tube, base, prime_sum, r)
        analytic = integer_floor(tube.moment_bound(r, "analytic"))
        elementary = integer_floor(tube.moment_bound(r, "elementary"))
        assert analytic < exact and elementary < exact
        extra = {}
        if exponent == 25:
            bound = integer_floor(bt_partition_bound(r, 32))
            assert bound == 99_089_465_018_233_791 and bound < exact
            extra["bt_32_subintervals_no_composite_sieve"] = bound
        else:
            bound = integer_floor(lower_moment_from_witness(small_26, r, bt_partition_bound))
            assert bound == 33_051_058_361_828_066 and bound < exact
            extra["bt_tail_bound_using_950m_sieve"] = bound
        old = row["refined_brun_titchmarsh"]["certified_empty_ranks"]
        old_elementary = row["refined_elementary_wheel"]["certified_empty_ranks"]
        analytic_horizon = tube.refined_horizon("analytic", old)
        elementary_horizon = tube.refined_horizon("elementary", old_elementary)
        max_horizon = max(analytic_horizon["certified_empty_ranks"],
                          elementary_horizon["certified_empty_ranks"])
        assert max_horizon >= r
        result = {
            "exponent": exponent, "base": base, "prior_certified_ranks": old,
            "prior_elementary_certified_ranks": old_elementary,
            "published_prime_sum": prime_sum,
            "formerly_unresolved_rank": r, "only_possible_triangular_index": t,
            "required_omission_moment": exact, "certified_upper_moment_analytic": analytic,
            "certified_upper_moment_elementary": elementary,
            "analytic_horizon": analytic_horizon, "elementary_horizon": elementary_horizon,
            "physical_interval_inclusive": [base, base + max_horizon],
            "additional_bound": extra,
        }
        results.append(result)
        print(exponent, "required", exact, "analytic bound", analytic, "elementary bound", elementary,
              "horizons", analytic_horizon["certified_empty_ranks"], elementary_horizon["certified_empty_ranks"])
    (HERE / "remote248_results.json").write_text(
        json.dumps({"source": "pivot_sieve244_decimal_horizons.json",
                    "direct_sieve_controls_ran": bool(args.executable), "rows": results}, indent=2) + "\n",
        encoding="utf-8",
    )


if __name__ == "__main__":
    main()
