"""Test the 24th positive square triangular value at the actual nonprime crossing."""

from argparse import ArgumentParser
import json
from pathlib import Path
from subprocess import check_output

from check_pell_values import triangular_targets


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", required=True)
    parser.add_argument("--primesieve", required=True)
    parser.add_argument("--bracket", required=True, help="binary built from pell-bracket.go")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--threads", type=int, default=2)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # An even starting guess from smooth partial summation, subsequently checked by exact sums.
    anchor = 597877151606238152
    sequence = list(triangular_targets(1, 10**38))
    target, _, root, t = sequence[23]
    assert target == 174307395661785261331787346182798400
    anchor_file = args.output.with_suffix(".anchor")
    mass = int(check_output([args.primesum, str(anchor), "--deleglise_rivat", f"-t{args.threads}"]))
    anchor_file.write_text(str(mass) + "\n", encoding="ascii")
    print(f"Exact anchor at {anchor}", flush=True)
    record = json.loads(check_output([args.bracket, "-anchor", str(anchor), "-index", str(t),
                                      "-anchor-output", str(anchor_file), "-primesieve", args.primesieve]))
    cut = int(record["cutoff"])
    assert int(record["target"]) == target and int(record["anchor_prime_sum"]) == mass
    assert int(record["nonprime_sum_before"]) < target <= int(record["nonprime_sum_at"])
    # A second full prefix sum at the final cutoff, with a different combinatorial partition.
    second = int(check_output([args.primesum, str(cut), "--deleglise_rivat", "-a8", f"-t{args.threads}"]))
    assert int(record["prime_sum_at"]) == second
    assert cut*(cut + 1)//2 - second == int(record["nonprime_sum_at"])
    assert int(record["nonprime_sum_at"]) - int(record["nonprime_sum_before"]) == cut
    record.update(pell_index=24, square_root=str(root), next_value=str(sequence[24][0]),
                  second_weighted_sum_method="Deleglise–Rivat at final cutoff, alpha=8", second_weighted_sum=str(second))
    args.output.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(f"Cutoff {cut}, distances {record['lower_gap']} and {record['upper_gap']}", flush=True)


if __name__ == "__main__":
    main()
