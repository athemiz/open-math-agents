"""Audit the decimal-anchor lower moment without relying on prime enumeration."""

import argparse
from bisect import bisect_right
import gzip
import hashlib
import json
from math import isqrt
from pathlib import Path
import subprocess
import time


ANCHOR = 10**25
PRIME_SUM_AT_ANCHOR = 876268031750623105684911815303505535704119354853
RANK = 1_739_706_142
REQUIRED = 1_713_768_728_126_676


def triangle(n):
    return n * (n + 1) // 2


def candidate():
    lower = triangle(ANCHOR) - PRIME_SUM_AT_ANCHOR + RANK * ANCHOR + triangle(RANK)
    upper = lower + triangle(RANK)
    t = (isqrt(8 * lower + 1) - 1) // 2
    t += triangle(t) < lower
    if not triangle(t - 1) < lower <= triangle(t) <= upper < triangle(t + 1):
        raise RuntimeError("the elementary interval does not identify a unique possible triangle")
    if triangle(t) - lower != REQUIRED:
        raise RuntimeError("the required moment disagrees with the recorded anchor")
    return t, lower, upper


def replay_primality(gp, offsets):
    start = time.perf_counter()
    for i in range(0, len(offsets), 4000):
        block = offsets[i:i + 4000]
        script = f"""default(nbthreads,1);
setrand(1);
anchor={ANCHOR}; offsets={json.dumps(block)};
for(i=1,#offsets,if(!isprime(anchor+offsets[i],1),error("failed deterministic replay")));
print(#offsets);
quit();
"""
        run = subprocess.run([str(gp), "-q", "-f", "-s", "64M"], input=script, text=True,
                             capture_output=True, check=True)
        if run.stderr.strip() or run.stdout.strip() != str(len(block)):
            raise RuntimeError(f"independent Pocklington replay failed: {run.stderr}{run.stdout}")
    return round(time.perf_counter() - start, 3)


def verify(certificate, gp, sample):
    t, lower, upper = candidate()
    report = json.loads(certificate.read_bytes())
    if (report["anchor"], report["rank"], report["required_moment"]) != (ANCHOR, RANK, REQUIRED):
        raise RuntimeError("wrong certificate coordinates")
    compressed = certificate.with_name(report["offsets_file"])
    raw = compressed.read_bytes()
    if hashlib.sha256(raw).hexdigest() != report["offsets_sha256"]:
        raise RuntimeError("offset file SHA-256 mismatch")
    offset_text = gzip.decompress(raw)
    offsets = [int(line) for line in offset_text.splitlines()]
    if not offsets or not 0 < offsets[0] <= offsets[-1] < RANK:
        raise RuntimeError("invalid offset interval")
    if any(d >= next_d for d, next_d in zip(offsets, offsets[1:])):
        raise RuntimeError("repeated or unordered offsets")

    start = pos = 0
    for block in report["blocks"]:
        stop = block["end_inclusive"]
        if start != block["start_exclusive"] or not start < stop < RANK:
            raise RuntimeError("invalid block bounds")
        end = bisect_right(offsets, stop, lo=pos)
        count, offset_sum = end - pos, sum(offsets[pos:end])
        if (count, offset_sum, RANK * count - offset_sum) != (
                block["proven_primes"], block["offset_sum"], block["moment"]):
            raise RuntimeError("block totals do not agree with the certified offsets")
        start, pos = stop, end
    total = sum(offsets)
    moment = RANK * len(offsets) - total
    if (pos, len(offsets), total, moment) != (
            len(offsets), report["proven_primes"], report["offset_sum"], report["moment"]):
        raise RuntimeError("aggregate totals do not agree with the certified offsets")
    if moment <= REQUIRED or report["strictly_exceeds_target"] is not True:
        raise RuntimeError("the proven moment does not exclude the candidate")

    simple_prefix = 0
    strong_prefix = 0
    first_simple = first_strong = None
    for i, d in enumerate(offsets, 1):
        simple_prefix += RANK - d
        strong_prefix += RANK - d + i
        if first_simple is None and simple_prefix > REQUIRED:
            first_simple = {"proven_primes": i, "last_offset": d, "moment": simple_prefix}
        if first_strong is None and strong_prefix > REQUIRED:
            first_strong = {"proven_primes": i, "last_offset": d, "moment": strong_prefix}

    if sample is None or sample >= len(offsets):
        selected = offsets
    elif sample == 1:
        selected = [offsets[-1]]
    else:
        selected = [offsets[i * (len(offsets) - 1) // (sample - 1)] for i in range(sample)]
    replay_s = replay_primality(gp.resolve(), selected)
    return {"triangular_index": t, "moment_zero_value": lower, "even_only_upper_value": upper,
            "uncompressed_offsets_sha256": hashlib.sha256(offset_text).hexdigest(),
            "strict_margin": moment - REQUIRED, "stronger_moment": strong_prefix,
            "first_crossing_simple": first_simple, "first_crossing_strong": first_strong,
            "independent_primality_replay": {"method": "PARI/GP isprime(x,1)",
                                            "count": len(selected), "elapsed_s": replay_s}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--gp", required=True, type=Path)
    parser.add_argument("--sample", type=int, help="evenly spaced direct rechecks; omit to replay all")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.sample is not None and args.sample < 1:
        parser.error("sample size must be positive")
    result = verify(args.certificate, args.gp, args.sample)
    output = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.write_text(output, encoding="utf-8")
    print(output, end="")
