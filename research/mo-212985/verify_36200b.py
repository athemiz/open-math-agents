"""Check every splice in the lower-pair coverage from 36.0 to 36.2 trillion."""

from argparse import ArgumentParser
import json
from pathlib import Path
from verify_36100b import read, run, triangular


def verify(data, previous, pc, ps):
    old = read(previous / "cobertura_36t.json")
    middle = read(previous / "coverage_to_36100b.json")
    cuts = [36_000_000_000_000, 36_013_486_637_056, 36_100_000_000_000, 36_200_000_000_000]
    assert old["end_inclusive"] == cuts[0]
    assert len(old["all_triangular_nonprime_pairs"]) == 21
    assert [int(r["Sum"]) for r in old["all_triple_hits"]] == [28]
    anchors = []
    for b in cuts:
        count = run(pc, b, "--gourdon")
        assert count == run(pc, b, "--deleglise-rivat")
        total = run(ps, b, "--deleglise_rivat")
        assert total == run(ps, b, "--lmo")
        anchors.append(dict(cut=b, count=count, prime_sum=str(total), nonprime_sum=str(triangular(b)-total)))
    assert (anchors[0]["count"], anchors[0]["prime_sum"], anchors[0]["nonprime_sum"]) == (
        old["prime_count_at_end"], old["prime_sum_at_end"], old["nonprime_sum_at_end"])
    assert anchors[1:3] == middle["anchors"]
    parts = []
    for i, (stem, folder) in enumerate([("lower_bridge244", data), ("to_36100b", previous), ("to_36200b", data)]):
        blocks = read(folder / f"blocks_{stem}.json")
        gaps = read(folder / f"gaps_{stem}.json")
        left, right = anchors[i:i+2]
        size = right["cut"] - left["cut"]
        count = right["count"] - left["count"]
        for record in (blocks, gaps):
            assert record["start_exclusive"] == left["cut"] and record["end_inclusive"] == right["cut"]
            assert record["nonprime_sum_at_end"] == right["nonprime_sum"]
            assert record["primes_in_interval"] == count and record["hits"] == []
        assert blocks["width"] == 2048 and gaps["radius"] == 0
        parts.append(dict(positions=size, nonprimes=size-count, primes=count, triangular_hits=[]))
    return dict(anchors=anchors, intervals=parts, continuous_lower_cut=cuts[-1],
                new_inclusive_bound=anchors[-1]["nonprime_sum"], lower_pairs=21, common_values=[28])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--data", type=Path, default=Path("."))
    cli.add_argument("--previous", type=Path, default=Path("."))
    cli.add_argument("--primecount", default="primecount")
    cli.add_argument("--primesum", default="primesum")
    cli.add_argument("--output", type=Path, default=Path("coverage_to_36200b.json"))
    args = cli.parse_args()
    result = verify(args.data, args.previous, args.primecount, args.primesum)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
    print(result)
