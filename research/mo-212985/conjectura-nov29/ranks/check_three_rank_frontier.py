"""Verify strict rational bounds for three rank directions at the exact frontier."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
from subprocess import check_output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primecount", type=Path, required=True)
    parser.add_argument("--frontier", type=Path, default=
                        Path(__file__).resolve().parents[1] / "contraexemplo/upper_from_previous_result.json")
    args = parser.parse_args()
    data = json.loads(args.frontier.read_bytes())
    b, p = data["cut"], data["first_upper"]
    y = int(data["nonprime_value"])
    previous, following = int(data["preceding_sum"]), int(data["first_sum_above"])
    if not (previous < y < following and following - previous == p):
        raise ValueError("The stated prime jump does not straddle the common test mass")
    i0 = j = 0
    for method in ("--gourdon", "--deleglise-rivat"):
        count = lambda n: int(check_output([str(args.primecount.resolve()), str(n), method, "-t1"]))
        rank, nonprime_rank = count(p), b-count(b)
        if i0 and (i0, j) != (rank, nonprime_rank):
            raise ArithmeticError("Independent rank evaluations disagree")
        i0, j = rank, nonprime_rank
    i = i0-1 + Fraction(y-previous, p)
    square = 8*y + 1
    for lam, lo, hi in ((1, Fraction(5718460, 10**6), Fraction(5718461, 10**6)),
                        (2, Fraction(189652, 10**6), Fraction(189653, 10**6))):
        if not ((lam*j+lo*i)**2 < square < (lam*j+hi*i)**2):
            raise ArithmeticError("The squared rational inequalities failed")
        print(f"{lo} < (sqrt(8Y+1) - {lam}j)/i < {hi}")
    print(f"i={i}, j={j}, Y={y}")


if __name__ == "__main__":
    main()
