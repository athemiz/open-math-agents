"""Independently enumerate actual lower terms in the first remote decimal window."""
from argparse import ArgumentParser
from math import isqrt
import json
from pathlib import Path
from subprocess import check_output


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("record", type=Path)
    cli.add_argument("primesum", type=Path)
    cli.add_argument("primesieve", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    row, = [r for r in json.loads(args.record.read_bytes())["rows"] if r["exponent"] == 15]
    start, end = row["physical_interval_inclusive"]
    anchor = int(check_output([str(args.primesum), str(start), "--lmo", "-t3"]))
    assert anchor == row["published_prime_sum"]
    primes = list(map(int, check_output([str(args.primesieve), str(start+1), str(end), "-p1", "-q"]).split()))
    assert primes == sorted(set(primes)) and all(start < p <= end for p in primes)
    terminal = int(check_output([str(args.primesum), str(end), "--deleglise_rivat", "-t3"]))
    assert anchor + sum(primes) == terminal
    prime_set = set(primes)
    y = start*(start+1)//2-anchor
    count = 0
    assert isqrt(8*y+1)**2 != 8*y+1
    for b in range(start+1,end+1):
        if b not in prime_set:
            y += b
            count += 1
            assert isqrt(8*y+1)**2 != 8*y+1
    assert y == end*(end+1)//2-terminal and count == end-start-len(primes)
    result = dict(inclusive_lower_cut_range=[start,end], recomputed_initial_prime_sum=str(anchor),
                  end_prime_sum=str(terminal), end_nonprime_sum=str(y), primes_after_start=len(primes),
                  nonprimes_after_start=count, triangular_nonprime_hits=[])
    args.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print(result)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
