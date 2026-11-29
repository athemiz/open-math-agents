"""Compare published decimal anchors and certify finite lower-rank horizons."""

import json
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
from random import Random

from pivot_sieve244_tube import ceil_div, residues_below, triangle


README_SOURCE = "https://github.com/kimwalisch/primesum#benchmark"
README_BLOB_SHA = "e8b12408cd9e6f7d2bfc683ce85364d28fed4fb5"
OEIS_ENTRY = "https://oeis.org/A046731"
OEIS_TABLE_MIRROR = "https://sequencedb.net/s/A046731"
OEIS_LFS_SOURCE = "https://github.com/oeis/oeisdata/blob/main/files/A046/b046731.txt"
OEIS_BFILE_SHA256 = "b592a22dbd89ee205681d5eaca3c5cdf9646d5352bb250b62923f7d199ee4527"
OEIS_EARLY_ROWS = """
0 0
1 17
2 1060
3 76127
4 5736396
5 454396537
6 37550402023
7 3203324994356
8 279209790387276
9 24739512092254535
10 2220822432581729238
11 201467077743744681014
12 18435588552550705911377
13 1699246443377779418889494
14 157589260710736940541561021
"""
# Transcribed from the README benchmark and A046731 world-record sum columns.
README_ROWS = """
15 14,692,398,516,908,006,398,225,702,366
16 1,376,110,854,313,351,899,159,632,866,552
17 129,408,626,276,669,278,966,252,031,311,350
18 12,212,914,292,949,226,570,880,576,733,896,687
19 1,156,251,260,549,368,082,781,614,413,945,980,126
20 109,778,913,483,063,648,128,485,839,045,703,833,541
21 10449550362130704786220283253063405651965
22 996973504763259668279213971353794878368213
23 95320530117168404458544684912403185555509650
24 9131187511156941634384410084928380134453142199
25 876268031750623105684911815303505535704119354853
26 84227651431208862537105979544170116745778105437780
"""
# Independently transcribed from indexed rows of the Sequence Machine mirror.
MIRROR_ROWS = """
15 14692398516908006398225702366
16 1376110854313351899159632866552
17 129408626276669278966252031311350
18 12212914292949226570880576733896687
19 1156251260549368082781614413945980126
20 109778913483063648128485839045703833541
21 10449550362130704786220283253063405651965
22 996973504763259668279213971353794878368213
23 95320530117168404458544684912403185555509650
24 9131187511156941634384410084928380134453142199
25 876268031750623105684911815303505535704119354853
26 84227651431208862537105979544170116745778105437780
"""


def tabulated_values(rows):
    return {int(n): int(total.replace(",", "")) for n, total in
            (line.split() for line in rows.strip().splitlines())}


def log_series_lower(z):
    """Ten positive terms of 2*atanh(z), for 0 <= z <= 1/3."""
    squared = z * z
    power = z
    result = Fraction()
    for j in range(10):
        result += power / (2 * j + 1)
        power *= squared
    return 2 * result


LOG_TWO_LOWER = log_series_lower(Fraction(1, 3))
WHEEL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
                41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89)


def log_lower(value):
    exponent = value.bit_length() - 1
    power = 1 << exponent
    return exponent * LOG_TWO_LOWER + log_series_lower(
        Fraction(value - power, value + power)
    )


def prime_bound(radius, mode):
    if mode == "even_nonprimes":
        return radius
    if mode == "brun_titchmarsh":
        bound = 4 * radius / log_lower(2 * radius)
        return min(radius, bound.numerator // bound.denominator)
    raise ValueError(f"unknown moment bound {mode}")


@lru_cache(maxsize=None)
def pair_moment_bound(radius, mode):
    """Bound the sum of omission counts before each of the first R lower terms."""
    trivial = triangle(radius)
    if mode == "even_nonprimes":
        return trivial
    if mode == "elementary_wheel":
        upper = Fraction(trivial)
        density = Fraction(1)
        for count, prime in enumerate(WHEEL_PRIMES, 1):
            density *= Fraction(prime - 1, prime)
            upper = min(upper, (density * trivial + (1 << count) * radius) / (1 - density))
        return upper
    candidates = [Fraction(trivial), Fraction(radius * prime_bound(radius, mode))]
    edges = sorted({0, radius // 16, radius // 8, radius // 4,
                    radius // 2, 3 * radius // 4, radius})
    partition_bound = Fraction()
    for left, right in zip(edges, edges[1:]):
        factor = Fraction(1)
        log_bound = log_lower(left + 1) - 2
        if log_bound > 2:
            factor = 2 / log_bound
        partition_bound += factor * (triangle(right) - triangle(left))
    return min(*candidates, partition_bound)


def least_residue(count, modulus, step, start):
    """Independent least affine residue, using first points after wraps."""
    step %= modulus
    start %= modulus
    smallest = modulus
    while True:
        if step > modulus // 2:
            start = (start + step * (count - 1)) % modulus
            step = modulus - step
        smallest = min(smallest, start)
        if smallest == 0 or step == 0:
            return smallest
        wraps = (start + step * (count - 1)) // modulus
        if wraps == 0:
            return smallest
        count, modulus, step, start = wraps, step, (-modulus) % step, (start - modulus) % step


class Tube:
    """Fixed rational enclosures and a monotone uniform error for each radius."""

    def __init__(self, base, prime_sum):
        self.discriminant = 8 * (triangle(base) - prime_sum) + 1
        self.scale = base**4
        self.root_floor = isqrt(self.discriminant * self.scale**2)
        self.intercept = (self.root_floor - self.scale) // 2
        self.slope = isqrt((2 * base * self.scale) ** 2 // self.discriminant)
        lo = Fraction(self.slope, self.scale)
        hi = Fraction(self.slope + 1, self.scale)
        self.slope_square_lower = lo**2
        self.slope_square_upper = hi**2
        self.slope_square_error = max(abs(lo**2 - 1), abs(hi**2 - 1))

    def threshold(self, radius, mode):
        error = (Fraction(radius, 2) + radius**2 * self.slope_square_error / 2
                 + radius * prime_bound(radius, mode))
        in_units = error * (2 * self.scale**2) / self.root_floor + radius + 1
        return ceil_div(in_units.numerator, in_units.denominator)

    def count(self, end, threshold):
        if 2 * threshold + 1 >= self.scale:
            return end
        start = self.intercept + self.slope
        low = residues_below(end, self.scale, self.slope, start, threshold + 1)
        high_start = residues_below(end, self.scale, self.slope, start, self.scale - threshold)
        return low + end - high_start

    def min_distance(self, radius):
        start = self.intercept + self.slope
        return min(least_residue(radius, self.scale, self.slope, start),
                   least_residue(radius, self.scale, -self.slope, -start))

    def empty(self, radius, mode):
        if radius == 0:
            return True
        threshold = self.threshold(radius, mode)
        empty_by_count = self.count(radius, threshold) == 0
        empty_by_distance = self.min_distance(radius) > threshold
        assert empty_by_count == empty_by_distance
        return empty_by_count

    def bracket(self, mode):
        left, right = 0, 1
        while self.empty(right, mode):
            left, right = right, right * 2
        while left + 1 < right:
            middle = (left + right) // 2
            if self.empty(middle, mode):
                left = middle
            else:
                right = middle
        assert self.empty(left, mode) and not self.empty(right, mode)
        threshold = self.threshold(right, mode)
        first_lo, first_hi = 1, right
        while first_lo < first_hi:
            middle = (first_lo + first_hi) // 2
            if self.count(middle, threshold):
                first_hi = middle
            else:
                first_lo = middle + 1
        return {
            "empty_ranks": left,
            "first_nonempty_tube_radius": right,
            "first_candidate_rank_at_nonempty_radius": first_lo,
            "candidate_count_at_nonempty_radius": self.count(right, threshold),
            "minimum_residue_distance_at_empty_radius": self.min_distance(left) if left else None,
            "threshold_at_empty_radius": self.threshold(left, mode) if left else None,
        }

    def asymmetric_thresholds(self, first, last, mode):
        min_shift = (Fraction(first, 2)
                     - Fraction(last**2, 2) * max(0, self.slope_square_upper - 1))
        max_shift = (Fraction(last, 2) + pair_moment_bound(last, mode)
                     + Fraction(last**2, 2) * max(0, 1 - self.slope_square_lower)
                     - Fraction(first**2, 2) * max(0, self.slope_square_lower - 1))
        scale_factor = Fraction(2 * self.scale**2, self.root_floor)
        downward = max(0, -min_shift) * scale_factor
        upward = max(0, max_shift) * scale_factor + last + 1
        return (ceil_div(downward.numerator, downward.denominator),
                ceil_div(upward.numerator, upward.denominator))

    def refined_empty(self, first, last, mode):
        down, up = self.asymmetric_thresholds(first, last, mode)
        start = self.intercept + self.slope * first
        count = last - first + 1
        if down + up + 1 >= self.scale:
            return False
        low = residues_below(count, self.scale, self.slope, start, down + 1)
        high_start = residues_below(count, self.scale, self.slope, start, self.scale - up)
        empty_by_count = low + count - high_start == 0
        empty_by_distance = (least_residue(count, self.scale, self.slope, start) > down
                             and least_residue(count, self.scale, -self.slope, -start) > up)
        assert empty_by_count == empty_by_distance
        return empty_by_count

    def refined_horizon(self, mode, certified_start):
        """Extend the safe prefix by recursive rank ranges and signed error bounds."""
        probes = 0
        intervals = []

        def first_possible(first, last):
            nonlocal probes
            probes += 1
            if self.refined_empty(first, last, mode):
                intervals.append([first, last])
                return None
            if first == last:
                return first
            middle = (first + last) // 2
            left = first_possible(first, middle)
            return left if left is not None else first_possible(middle + 1, last)

        left, right = certified_start + 1, max(1, 2 * certified_start)
        while True:
            candidate = first_possible(left, right)
            if candidate is not None:
                covered = certified_start
                for first, last in intervals:
                    assert first == covered + 1
                    covered = last
                assert covered == candidate - 1
                return {"certified_empty_ranks": candidate - 1,
                        "unresolved_candidate_rank": candidate, "interval_probes": probes,
                        "initial_uniform_prefix": certified_start,
                        "additional_empty_rank_intervals": intervals}
            left, right = right + 1, right * 2


def check_independent_residue_algorithm():
    random = Random(460731)
    for _ in range(4000):
        n = random.randrange(1, 100)
        modulus = random.randrange(1, 1000)
        step = random.randrange(-2000, 2000)
        start = random.randrange(-2000, 2000)
        assert least_residue(n, modulus, step, start) == min(
            (step * j + start) % modulus for j in range(n)
        )


def main():
    check_independent_residue_algorithm()
    published = tabulated_values(README_ROWS)
    assert published == tabulated_values(MIRROR_ROWS)
    assert sorted(published) == list(range(15, 27))
    bfile = (OEIS_EARLY_ROWS.strip() + "\n" + MIRROR_ROWS.strip() + "\n\n\n").encode("ascii")
    assert len(bfile) == 774 and sha256(bfile).hexdigest() == OEIS_BFILE_SHA256
    Path(__file__).with_name("pivot_sieve244_decimal_oeis_bfile.txt").write_bytes(bfile)
    for prime in WHEEL_PRIMES:
        assert all(prime % divisor for divisor in range(2, isqrt(prime) + 1))
    rows = []
    for exponent, prime_sum in sorted(published.items()):
        base = 10**exponent
        tube = Tube(base, prime_sum)
        assert isqrt(tube.discriminant)**2 != tube.discriminant
        sharp = tube.bracket("brun_titchmarsh")
        elementary = tube.bracket("even_nonprimes")
        assert sharp["empty_ranks"] >= elementary["empty_ranks"]
        sharp_refined = tube.refined_horizon("brun_titchmarsh", sharp["empty_ranks"])
        elementary_refined = tube.refined_horizon("even_nonprimes", elementary["empty_ranks"])
        wheel_refined = tube.refined_horizon("elementary_wheel", elementary["empty_ranks"])
        radius = max(sharp_refined["certified_empty_ranks"], wheel_refined["certified_empty_ranks"])
        target = triangle(base) - prime_sum
        rows.append({
            "exponent": exponent,
            "base": base,
            "published_prime_sum": prime_sum,
            "base_discriminant_nonsquare": True,
            "brun_titchmarsh": sharp,
            "elementary_even_nonprimes": elementary,
            "refined_brun_titchmarsh": sharp_refined,
            "refined_elementary_even_nonprimes": elementary_refined,
            "refined_elementary_wheel": wheel_refined,
            "physical_interval_inclusive": [base, base + radius],
            "common_value_interval_inclusive": [target, target + radius * base + triangle(radius)],
        })
        print(exponent, sharp["empty_ranks"], elementary["empty_ranks"],
              sharp_refined["certified_empty_ranks"], elementary_refined["certified_empty_ranks"],
              wheel_refined["certified_empty_ranks"])

    path = Path(__file__).with_name("pivot_sieve244_decimal_horizons.json")
    path.write_text(json.dumps({
        "source_readme": README_SOURCE,
        "source_readme_blob_sha": README_BLOB_SHA,
        "source_readme_world_records": "https://github.com/kimwalisch/primesum#a046731-world-records",
        "sequence_entry": OEIS_ENTRY,
        "second_table": OEIS_TABLE_MIRROR,
        "official_bfile_pointer": OEIS_LFS_SOURCE,
        "official_bfile_size": len(bfile),
        "official_bfile_sha256": sha256(bfile).hexdigest(),
        "source_limitation": "README matches the reconstructed b-file whose hash matches the official pointer. The anchor sums were not recomputed locally.",
        "rows": rows,
    }, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
