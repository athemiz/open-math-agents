"""Check the new formal lower endpoint against three independent prime sums."""

import argparse
import json
import subprocess
from pathlib import Path

from legendre235_check import prime_by_trial, prime_count_and_sum


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("primesum", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    exe = str(args.primesum.resolve(strict=True))
    b, t, p = 87388600, 84894510, 372208231
    rows = {}
    for n in (b, p-1, p):
        weighted = prime_count_and_sum(n)
        other = {}
        for method in ("--deleglise_rivat", "--lmo"):
            stdout = subprocess.check_output([exe, str(n), method, "--threads=1"], text=True)
            other[method[2:]] = int(stdout.splitlines()[0])
        assert all(s == weighted["prime_sum"] for s in other.values())
        rows[n] = {**weighted, **other}
    y = t*(t+1)//2
    lower, upper = rows[p-1]["prime_sum"], rows[p]["prime_sum"]
    assert b*(b+1)//2-rows[b]["prime_sum"] == y == 3603538956517305
    assert lower < y < upper and upper-lower == p and prime_by_trial(p)
    report = {"B": b, "t": t, "p": p, "Y": y, "below": y-lower, "above": upper-y, "rows": rows}
    args.output.write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    print(f"{lower} < {y} < {upper}")


if __name__ == "__main__":
    main()
