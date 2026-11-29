"""Compare the two enumerations and verify the earlier triangular lower hits."""

from hashlib import sha256
import json
from math import gcd
from pathlib import Path

from check_prime_power import DEFAULT_START, find_survivors
from independent_prime_power import MAX_EXPONENT, scan


def main():
    root = Path(__file__).resolve().parents[2]
    inventory = json.loads((root / "cobertura_36t.json").read_bytes())["all_triangular_nonprime_pairs"]
    continuous = json.loads((root / "coverage_to_36200b.json").read_bytes())
    assert continuous["continuous_lower_cut"] == DEFAULT_START
    assert continuous["lower_pairs"] == len(inventory) == 21
    base_bound, coarse, final = find_survivors(MAX_EXPONENT, DEFAULT_START)
    second_coarse, second_final = scan()
    assert coarse == second_coarse and len(set(coarse)) == len(coarse) == 101
    assert final == second_final == []
    cuts = []
    for row in inventory:
        b, t = row["Endpoint"], row["Index"]
        h, j = b-t, b+t+1
        assert t*(t+1)//2 == int(row["Sum"])
        common = gcd(h, j)
        if b == 1:
            assert h == 0
        elif b == 9:
            assert h*j == 2*17
        else:
            assert h >= 3 and 2*common < h
        cuts.append(dict(cutoff=b, index=t, lower_difference=h, gcd=common))
    encoded = json.dumps(coarse, separators=(",", ":")).encode()
    result = dict(minimum_exclusive_cut=DEFAULT_START, maximum_exponent=MAX_EXPONENT,
                  prime_base_bound=base_bound, coarse_candidates=len(coarse),
                  coarse_tuples_sha256=sha256(encoded).hexdigest(),
                  final_candidates=final, earlier_cutoffs=cuts)
    output = Path(__file__).with_name("power_checks.json")
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
    print(f"Both searches and the earlier {len(cuts)} cutoffs agree.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the verifier with assertions enabled.")
    main()
