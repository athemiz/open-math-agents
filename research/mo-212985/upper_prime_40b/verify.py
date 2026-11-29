"""Cross-check the records accompanying the 40-billion-index continuation."""

from hashlib import sha256
from json import dumps, loads
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
INPUTS = (
    "previous_boundary.json", "segmented.json", "ceiling.json",
    "endpoint_counts.json", "endpoint_sums_dr_separate.json",
    "segmented_triangle.go", "ceiling_triangle.go", "verify.py",
)


def read(name):
    return loads((HERE / name).read_bytes())


def triangular(n):
    return n * (n + 1) // 2


def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % divisor for divisor in range(3, isqrt(n) + 1, 2))


def bracket(prefix, index, slack):
    low, high = triangular(index - 1), triangular(index)
    assert low < prefix <= high and high - prefix == slack
    return {"lower": str(low), "upper": str(high),
            "above_lower": str(prefix - low), "below_upper": str(high - prefix)}


def verify():
    previous = read("previous_boundary.json")
    previous_ceiling = previous["triangular_ceiling_scan"]
    segmented = read("segmented.json")
    ceiling = read("ceiling.json")
    counts = read("endpoint_counts.json")
    sums = read("endpoint_sums_dr_separate.json")
    crosscheck_available = (HERE / "endpoint_sums.json").is_file()
    extra_sums = read("endpoint_sums.json") if crosscheck_available else {}

    left = segmented["start_exclusive"]
    right = segmented["end_inclusive"]
    assert left == previous_ceiling["verified_end_inclusive"] == ceiling["anchor_index"]
    assert previous_ceiling["complete"] and ceiling["complete"]
    assert left + 1 == ceiling["start_inclusive"]
    assert right == ceiling["target_end_inclusive"] == ceiling["verified_end_inclusive"]
    assert right - left == 40_000_000_000

    p_left = int(segmented["sum_at_start"])
    p_right = int(segmented["sum_at_end"])
    pi_left, pi_right = ceiling["anchor_prime_count"], ceiling["prime_count_at_end"]
    assert p_left == int(ceiling["anchor_prime_sum"]) == int(previous["max_common_value_checked"])
    assert p_left == int(previous_ceiling["prime_sum_at_end"])
    assert p_left == int(previous["independent_final_sum_lmo"])
    assert p_right == int(ceiling["prime_sum_at_end"]) and p_left < p_right
    assert pi_left == previous_ceiling["prime_count_at_end"]
    assert pi_right - pi_left == segmented["primes_examined"] == ceiling["primes_in_interval"]

    for endpoint, count, total in ((left, pi_left, p_left), (right, pi_right, p_right)):
        for method in ("--gourdon", "--deleglise-rivat"):
            assert int(counts[str(endpoint)][method]) == count
        assert int(sums[str(endpoint)]) == total
        if crosscheck_available:
            for method in ("--lmo", "--deleglise_rivat"):
                assert int(extra_sums[str(endpoint)][method]) == total

    first = ceiling["first_prime_in_interval"]
    last = ceiling["last_prime_in_interval"]
    assert left < first <= last <= right and prime(first) and prime(last)
    assert all(not prime(n) for n in range(left + 1, first))
    assert all(not prime(n) for n in range(last + 1, right + 1))
    assert int(ceiling["first_prime_sum_in_interval"]) == p_left + first

    first_ceiling = ceiling["anchor_triangular_ceiling"]
    final_ceiling = ceiling["triangular_ceiling_at_end"]
    assert first_ceiling == previous_ceiling["triangular_ceiling_at_end"]
    assert ceiling["anchor_triangular_slack"] == previous_ceiling["triangular_slack_at_end"]
    initial_bracket = bracket(p_left, first_ceiling, ceiling["anchor_triangular_slack"])
    final_bracket = bracket(p_right, final_ceiling, ceiling["triangular_slack_at_end"])
    five = ceiling["triangular_advances_of_five"]
    six = ceiling["triangular_advances_of_six"]
    assert ceiling["other_triangular_advances"] == 0 and five + six == pi_right - pi_left
    assert first - final_ceiling + 1 > 4 * final_ceiling + 10
    assert last <= 6 * first_ceiling + 21
    assert 5 * five + 6 * six == final_ceiling - first_ceiling

    lower_hits = sorted((h["Prime"], h["Index"], int(h["Sum"]))
                        for h in segmented["triangular_prime_sums"])
    upper_hits = sorted((h["prime"], h["triangular_index"], int(h["Y"]))
                        for h in ceiling["triangular_hits"])
    assert lower_hits == upper_hits
    for p, t, y in lower_hits:
        assert first <= p <= last and prime(p)
        assert p_left < y <= p_right and triangular(t) == y
    assert not lower_hits, "new triangular prime sums require separate nonprime-prefix checks"

    files = INPUTS + (("endpoint_sums.json",) if crosscheck_available else ())
    return {
        "start_exclusive": left, "end_inclusive": right,
        "start_prime_count": pi_left, "end_prime_count": pi_right,
        "primes_examined": pi_right - pi_left,
        "start_prime_sum": str(p_left), "end_prime_sum": str(p_right),
        "final_sum_independently_checked_by_lmo": crosscheck_available,
        "first_prime_examined": first, "last_prime_examined": last,
        "start_triangle_bracket": initial_bracket, "end_triangle_bracket": final_bracket,
        "triangular_prime_sums_in_extension": [],
        "sha256": {name: sha256((HERE / name).read_bytes()).hexdigest() for name in files},
    }


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    print(dumps(verify(), indent=2))
