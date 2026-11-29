"""Join two lower-prefix searches to the preceding inclusive coverage record."""

from argparse import ArgumentParser
import json
from pathlib import Path
from subprocess import check_output


def triangular(n):
    return n * (n + 1) // 2


def read(path):
    return json.loads(path.read_bytes())


def run(exe, n, method):
    return int(check_output([str(exe), str(n), "-t1", method], text=True).strip())


def verify(args):
    blocks = read(args.data / "blocks_to_36100b.json")
    gaps = read(args.data / "gaps_to_36100b.json")
    for key in ("start_exclusive", "end_inclusive", "primes_in_interval", "nonprime_sum_at_end", "hits"):
        assert blocks[key] == gaps[key], key
    assert not blocks["hits"] and gaps["radius"] == 0
    start, end = blocks["start_exclusive"], blocks["end_inclusive"]
    assert (start, end) == (36_013_486_637_056, 36_100_000_000_000)
    anchors = read(args.previous / "prefix_anchor_table.json")["lower"]
    old = int(read(args.previous / "prefix_envelope_results.json")["end_inclusive"])
    anchor, = [row for row in anchors if row[0] == start]
    assert triangular(start) - anchor[2] <= old
    rows = []
    for n in (start, end):
        count = run(args.primecount, n, "--gourdon")
        assert count == run(args.primecount, n, "--deleglise-rivat")
        total = run(args.primesum, n, "--deleglise_rivat")
        assert total == run(args.primesum, n, "--lmo")
        rows.append({"cut": n, "count": count, "prime_sum": str(total),
                     "nonprime_sum": str(triangular(n) - total)})
    assert (rows[0]["count"], int(rows[0]["prime_sum"])) == tuple(anchor[1:])
    count_delta = rows[1]["count"] - rows[0]["count"]
    assert count_delta == blocks["primes_in_interval"]
    assert rows[1]["nonprime_sum"] == str(blocks["nonprime_sum_at_end"])
    new = int(rows[1]["nonprime_sum"])
    assert old < new
    result = {"old_inclusive_bound": str(old), "new_inclusive_bound": str(new),
              "coverage_added": str(new - old), "anchors": rows, "new_cutoffs_scanned": end-start,
              "prime_cutoffs_scanned": count_delta, "nonprime_cutoffs_scanned": end-start-count_delta,
              "triangular_nonprime_hits_in_extension": blocks["hits"]}
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable endpoint checks.")
    cli = ArgumentParser(description=__doc__)
    base = Path(__file__).resolve().parent
    cli.add_argument("--data", type=Path, default=base)
    cli.add_argument("--previous", type=Path, default=base)
    cli.add_argument("--primesum", default="primesum")
    cli.add_argument("--primecount", default="primecount")
    cli.add_argument("--output", type=Path, default=base / "coverage_to_36100b.json")
    verify(cli.parse_args())
