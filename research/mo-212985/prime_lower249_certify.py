"""Prove a lower bound for the omitted-prime moment after the anchor 10**25."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import time


ANCHOR = 10**25
RANK = 1_739_706_142
REQUIRED = 1_713_768_728_126_676


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def checked_block(gp, interval, method=0):
    start, end = interval
    script = f"""default(nbthreads,1);
setrand(1);
anchor={ANCHOR}; rank={RANK}; start={start}; end={end};
offsets=List(); checked=0; score=0; total=0; elapsed=getwalltime();
forprime(p=anchor+start+1,anchor+end,checked++;if(isprime(p,{method}),d=p-anchor;listput(offsets,d);total+=d;score+=rank-d));
print(Vec(offsets));
print([start,end,checked,#offsets,total,score,getwalltime()-elapsed]);
quit();
"""
    job = subprocess.run([str(gp), "-q", "-f", "-s", "64M"], input=script, text=True,
                         capture_output=True, check=True)
    if job.stderr.strip():
        raise RuntimeError(job.stderr)
    lines = job.stdout.strip().splitlines()
    if len(lines) != 2:
        raise RuntimeError(f"expected two GP result lines, got {len(lines)}")
    offsets, result = map(json.loads, lines)
    lo, hi, passed_forprime, count, total, moment, duration = result
    if (lo, hi) != interval or not len(offsets) == count <= passed_forprime:
        raise RuntimeError(f"corrupt result from block {interval}")
    if any(not start < d <= end for d in offsets) or any(x >= y for x, y in zip(offsets, offsets[1:])):
        raise RuntimeError(f"unordered, repeated or out-of-range prime offset at {interval}")
    if sum(offsets) != total or moment != RANK * count - total:
        raise RuntimeError(f"incorrect moment from block {interval}")
    return {"start_exclusive": start, "end_inclusive": end, "forprime_candidates": passed_forprime,
            "proven_primes": count, "offset_sum": total, "moment": moment, "gp_ms": duration}, offsets


def search(gp, span, width, workers, prefix):
    start_time = time.perf_counter()
    intervals = [(start, min(start + width, span)) for start in range(0, span, width)]
    blocks, offsets = [], []
    moment = 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for batch_start in range(0, len(intervals), workers):
            batch = intervals[batch_start:batch_start + workers]
            for block, partial_offsets in pool.map(lambda interval: checked_block(gp, interval), batch):
                blocks.append(block)
                offsets.extend(partial_offsets)
                moment += block["moment"]
                print(f"through {block['end_inclusive']:,}: {len(offsets):,} proven primes, "
                      f"moment {moment:,}; block GP time {block['gp_ms']/1000:.3f}s", flush=True)
            if moment > REQUIRED:
                break

    offsets_file = prefix.with_suffix(".txt.gz")
    with offsets_file.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as output:
            output.write("".join(f"{d}\n" for d in offsets).encode("ascii"))
    result = {"anchor": ANCHOR, "rank": RANK, "required_moment": REQUIRED, "span_ceiling": span,
              "block_width": width, "workers": workers, "primality": "PARI/GP isprime(x,0)",
              "gp_binary_sha256": digest(gp), "proven_primes": len(offsets), "offset_sum": sum(offsets),
              "moment": moment, "strictly_exceeds_target": moment > REQUIRED,
              "offsets_file": offsets_file.name, "offsets_sha256": digest(offsets_file),
              "elapsed_s": round(time.perf_counter() - start_time, 3), "blocks": blocks}
    prefix.with_suffix(".json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", required=True, type=Path)
    parser.add_argument("--span", default=64_000_000, type=int)
    parser.add_argument("--width", default=4_000_000, type=int)
    parser.add_argument("--workers", default=2, choices=(1, 2), type=int)
    parser.add_argument("--out", required=True, type=Path, help="shared stem of the JSON and gzip outputs")
    args = parser.parse_args()
    if not 1 <= args.span < RANK or not 1 <= args.width:
        parser.error("require 0 < span < rank and width > 0")
    result = search(args.gp.resolve(), args.span, args.width, args.workers, args.out)
    print(f"moment {result['moment']} from {result['proven_primes']} proven primes")


if __name__ == "__main__":
    main()
