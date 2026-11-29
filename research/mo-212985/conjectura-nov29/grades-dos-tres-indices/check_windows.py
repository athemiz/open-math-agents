"""Scan all lower endpoints in the remaining rational-approximation windows."""

import argparse
import ctypes as ct
import json
import sys
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from pathlib import Path

from grid_directions import ETA, HERE, LOG_B, LOG_P, endpoints, logarithm

WORK = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / "escala-do-complemento" / "real"))
sys.path.insert(0, str(HERE.parent / "contraexemplo"))
from check_real_rays import exponential_bounds, prime_sum
from verify_rank_blocks import (
    Hit, State, U64, exhaustive_reference, load_libraries, scan, scan_gaps,
    state_for_value, tri,
)


def window(row, epsilon):
    a, b, s = (row[key] for key in ("a", "b", "s"))
    drift = (b-a)*epsilon/(1-2*epsilon)
    al, ah = a-drift, a+drift
    bl, bh = b-drift, b+drift
    wl, wh = endpoints(1-(ah/bl)**2, 1-(al/bh)**2, LOG_B)
    vl, vh = endpoints((al/s)**2, (ah/s)**2, LOG_P)
    low = max(wl, vl-logarithm(s/bl)[1]-ETA)
    high = min(wh, vh-logarithm(s/bh)[0])
    assert low <= high
    # The scanners take a left-open interval, so take one extra integer at left.
    return (exponential_bounds(low)[0].__floor__()-1,
            exponential_bounds(high)[1].__ceil__())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("grid", type=Path)
    parser.add_argument("--rank-lib", type=Path, default=HERE.parent / "contraexemplo/rank_blocks.dll")
    parser.add_argument("--gap-lib", type=Path, default=HERE.parent / "raios-32-34/gap_scan.dll")
    parser.add_argument("--dll-dir", type=Path, default=WORK / "msys-crivo/ucrt64/bin")
    parser.add_argument("--primesum", type=Path, default=WORK / "primesum-1.8/primesum.exe")
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--bounds-only", action="store_true")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O.")
    report = json.loads(args.grid.read_bytes())
    windows = [(r, *window(r, F(report["epsilon"]))) for r in report["survivors"]]
    if args.bounds_only:
        for r, lo, hi in windows:
            print(r,lo,hi,hi-lo)
        return
    rank, gaps = load_libraries([args.dll_dir], args.rank_lib, args.gap_lib)
    rank.scan_rank_buffer.argtypes = [U64, U64, U64, ct.POINTER(State), Hit, ct.POINTER(U64)]
    def both(lo, hi, value):
        initial = state_for_value(value)
        first = scan(rank.scan_rank_buffer, "buffer", lo, hi, 16384, initial)
        second = scan_gaps(gaps.scan_near, lo, hi, initial)
        assert first["end_anchor"] == second["end_anchor"]
        assert first["primes"] == second["primes"]
        assert second["hits"] == [[b, t, 0] for b, t in first["hits"]]
        t, difference = first["end_anchor"]
        return first["hits"], first["primes"], tri(t) - difference

    hits, final, count = exhaustive_reference(200_000)
    test_hits, test_count, value = both(8, 200_000, 1+4+6+8)
    assert test_hits == [row for row in hits if row[0] > 8]
    assert count-4 == test_count and final == state_for_value(value)
    assert [9,7] in test_hits
    def verify(item):
        row, lo, hi = item
        assert 0 < lo < hi < 8_000_000_000_000_000
        left, right = (prime_sum(args.primesum.resolve(), cut, "--deleglise_rivat") for cut in (lo, hi))
        hits, primes, value = both(lo, hi, tri(lo)-left)
        assert value == tri(hi)-right
        assert not hits, (row, hits)
        print(row["s"], hi-lo, primes, len(hits), flush=True)
        return dict(**row, left_exclusive=lo, right_inclusive=hi, primes=primes,
                    left_prime_sum=str(left), right_prime_sum=str(right), lower_hits=hits)

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        rows = list(pool.map(verify, windows))
    output = dict(limit=report["limit"], epsilon=report["epsilon"], windows=rows,
                  positions=sum(r["right_inclusive"]-r["left_exclusive"] for r in rows))
    if args.out:
        args.out.write_text(json.dumps(output,indent=2)+"\n",encoding="utf8")
    if args.check:
        assert output == json.loads(args.check.read_bytes())
    print("Checked", output["positions"], "positions.")


if __name__ == "__main__":
    main()
