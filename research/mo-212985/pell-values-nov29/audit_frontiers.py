"""Join the 67 exact Pell brackets, five intermediate anchors, and the two new endpoint tests."""

from argparse import ArgumentParser
import json
from math import isqrt
from pathlib import Path
import re
from subprocess import check_output

from audit_pell_values import pell_audit


def read(path):
    return json.loads(path.read_bytes())


def confirm_prior(rows, primesum, threads):
    for row in rows:
        b, t = row["anchor"], row["t"]
        mass = int(row["prime_sum"])
        value = t*(t+1)//2
        residual = value - (b*(b+1)//2 - mass)
        steps = 2*(abs(residual)//b) + 4
        assert b >= 4 and b % 2 == 0 and 4*(steps+1) < b
        assert residual % b > steps*(steps+1)
        if primesum:
            recalculated = int(check_output([primesum, str(b), "--deleglise_rivat", f"-t{threads}"]))
            assert recalculated == mass
        print(f"D={row['d']} index={row['n']} modular exclusion passed", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--seven", type=Path, help="exact bracket for index 13 in D=7")
    parser.add_argument("--primesum", help="recalculate the five intervening weighted sums")
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--prior-only", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    prior = read(args.data / "previous_anchors.json")
    confirm_prior(prior, args.primesum, args.threads)
    if args.prior_only:
        return
    base = read(args.data / "records.json")["rows"]
    lean_table = (args.data / "PellCandidateTable.lean").read_text(encoding="utf-8")
    names = {"square": 1, "three": 3, "five": 5, "six": 6, "seven": 7}
    tables = re.findall(r"\| \.(\w+) => \[([\d, ]+)\]", lean_table)
    assert {name for name, _ in tables} == set(names) and len(tables) == len(names)
    for name, entries in tables:
        assert [int(v) for v in entries.split(",")] == [r["value"] for r in base if r["squarefree_part"] == names[name]]
    lower = read(args.data / "audit-nonprime.json")
    upper = read(args.data / "audit-prime.json")
    assert lower["hits"] == [1, 28] and upper["hits"] == [28]
    for side, audit in (("nonprime", lower), ("prime", upper)):
        assert [r["value"] for r in base if r[side]["at"] == r["value"]] == audit["hits"]
    last_seven = args.seven or args.data.parent / "perfect-61-nov29" / "pell13-bracket.json"
    for d, new_end, n in ((1, read(args.data / "square24.json"), 24), (7, read(last_seven), 13)):
        target = int(new_end["target"])
        cut = int(new_end["cutoff"])
        mass = int(new_end["prime_sum_at"])
        actual = cut*(cut+1)//2 - mass
        factor = 2 if d == 1 else 3
        assert cut > factor and cut % factor == 0
        for field in ("count", "sum"):
            suffix = f"prime_{field}_anchor_to_cutoff"
            assert int(new_end["primesieve_" + suffix]) == int(new_end["independent_" + suffix])
        local = int(new_end["independent_prime_sum_anchor_to_cutoff"])
        assert int(new_end["anchor"]) > cut and int(new_end["anchor_prime_sum"]) - mass == local
        if d == 1:
            second = int(new_end["second_weighted_sum"])
        else:
            second = int(last_seven.with_name("pell13-cutoff-a18.stdout.txt").read_text().splitlines()[0])
        assert second == mass
        assert actual-cut < target < actual
        assert int(new_end["nonprime_sum_before"]) == actual-cut and int(new_end["nonprime_sum_at"]) == actual
        assert isqrt(target//d)**2 * d == target
        next_target = int(new_end["next_value"])
        table, next_by_part = pell_audit(next_target-1)
        expected = [value for value, part, y, t in table if part == d]
        old = [row["value"] for row in base if row["squarefree_part"] == d]
        middle = [row["t"]*(row["t"]+1)//2 for row in prior if row["d"] == d]
        assert next_by_part[d] == next_target and expected == old + middle + [target] and len(expected) == n
        print(f"D={d}, all {n} positive triangular values below {next_target} covered", flush=True)


if __name__ == "__main__":
    main()
