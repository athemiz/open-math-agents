"""Check the continuous prime-prefix extension and the inclusive value bound."""

import argparse
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / "fronteira-328"

# Run the preceding auditor under a different import name from this script.
prior_spec = spec_from_file_location("audit_269016", PRIOR / "auditar_fronteira.py")
prior_auditor = module_from_spec(prior_spec)
prior_spec.loader.exec_module(prior_auditor)

from compare import check_certificate  # noqa: E402
from verify import ceiling, save, triangle  # noqa: E402


def audit():
    prior_certificate = PRIOR / "continuation-269016.json"
    earlier = prior_auditor.audit(prior_certificate, PRIOR / "segmented-269016.json")
    load = prior_auditor.load
    assert earlier == load(PRIOR / "limite-269016.json")

    scan = load(HERE / "continuation-269032.json")
    direct = load(HERE / "segmented-269032.json")
    final = check_certificate(scan, load(prior_certificate))
    start, stop = scan["interval"]
    assert (start, stop) == (269_016_000_000_000, 269_032_000_000_000)
    assert (start, stop) == (direct["start_exclusive"], direct["end_inclusive"])
    assert earlier["end_inclusive"] == start
    assert scan["certified_segments"][0]["filtered"]["first"] == earlier["prime_successor"]
    assert scan["start_sum"] == int(direct["sum_at_start"])
    assert scan["end_sum"] == int(direct["sum_at_end"])
    assert scan["prime_prefixes"] == direct["primes_examined"]
    assert scan["hits"] == direct["triangular_prime_sums"] == []

    successor = prior_auditor.first_prime_after(stop)
    successor_sum = scan["end_sum"] + successor
    first_possible_t = ceiling(successor_sum)
    first_possible_value = triangle(first_possible_t)
    assert triangle(first_possible_t - 1) < successor_sum <= first_possible_value
    inclusive = first_possible_value - 1
    assert earlier["inclusive_value_bound"] < scan["end_sum"] < inclusive

    return {
        "start_exclusive": start,
        "end_inclusive": stop,
        "prime_prefixes_examined": scan["prime_prefixes"],
        "triangular_prime_prefixes": len(scan["hits"]),
        "first_prime": earlier["prime_successor"],
        "last_prime": final["last"],
        "end_prime_sum": scan["end_sum"],
        "end_prime_rank": scan["end_rank"],
        "prime_successor": successor,
        "next_prime_sum": successor_sum,
        "first_triangular_index_at_or_above_next_prime_sum": first_possible_t,
        "first_triangular_value_at_or_above_next_prime_sum": first_possible_value,
        "prior_inclusive_value_bound": earlier["inclusive_value_bound"],
        "inclusive_value_bound": inclusive,
        "increase_in_inclusive_value_bound": inclusive - earlier["inclusive_value_bound"],
    }


def main():
    if not __debug__:
        raise RuntimeError("Run the auditor without disabling assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    options = parser.parse_args()
    report = audit()
    print(json.dumps(report, indent=2))
    if options.output:
        save(options.output, report)


if __name__ == "__main__":
    main()
