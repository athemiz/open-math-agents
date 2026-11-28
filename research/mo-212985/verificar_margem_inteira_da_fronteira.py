"""Direct small-range check and independent prime-sum checks for the minimizers."""

import argparse
from bisect import bisect_left, bisect_right
from hashlib import sha256
import json
from math import isqrt
import os
from pathlib import Path
from subprocess import check_output, run


HERE = Path(__file__).resolve().parent
STEM = "margem_inteira_da_fronteira"
METRICS = {
    "triangular_minimum": lambda w: w["T"]["distance"],
    "nonprime_minimum": lambda w: w["C"]["distance"],
    "joint_minimum": lambda w: w["max_distance"],
}


def prime_flags(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for d in range(2, isqrt(limit) + 1):
        if flags[d]:
            first = d * d
            flags[first::d] = bytes((limit - first) // d + 1)
    return flags


def triangle(n):
    return n * (n + 1) // 2


def make_bracket(y, top, before, after):
    assert before < y <= after
    return {
        "previous_index": top - 1,
        "upper_index": top,
        "previous_value": str(before),
        "upper_value": str(after),
        "Y_minus_previous": y - before,
        "upper_minus_Y": after - y,
        "distance": min(y - before, after - y),
    }


def witness(p, y, lower_prime_sum, t, b, c_prev, c_next):
    t_bracket = make_bracket(y, t, triangle(t - 1), triangle(t))
    c_bracket = make_bracket(y, b, c_prev, c_next)
    return {"p": p, "Y": str(y), "P_B": str(lower_prime_sum), "T": t_bracket,
            "C": c_bracket, "max_distance": max(t_bracket["distance"], c_bracket["distance"])}


def minimum(records, metric):
    top = min(map(metric, records))
    return {"distance": top, "witnesses": [r for r in records if metric(r) == top]}


def write_json(path, content):
    path.write_text(json.dumps(content, indent=2) + "\n", encoding="utf-8")


def small_case(start, end, upper_batch, lower_batch, scanner, dll):
    limit = 2 * (end + 1)
    flags = prime_flags(limit)
    prime_prefix, nonprime_prefix, counts = [0], [0], [0]
    for n in range(1, limit + 1):
        prime_prefix.append(prime_prefix[-1] + n * flags[n])
        nonprime_prefix.append(nonprime_prefix[-1] + n * (1 - flags[n]))
        counts.append(counts[-1] + flags[n])
    records = []
    for p in range(start, end + 1):
        if flags[p]:
            y = prime_prefix[p]
            t = (isqrt(8 * y - 1) + 1) // 2
            b = bisect_left(nonprime_prefix, y)
            records.append(witness(p, y, prime_prefix[b], t, b, nonprime_prefix[b-1], nonprime_prefix[b]))
    first, last = records[0], records[-1]
    lower = bisect_right(nonprime_prefix, int(first["Y"]) - 1) - 1
    assert nonprime_prefix[lower] >= prime_prefix[start - 1]
    last_b = last["C"]["upper_index"]
    env = os.environ.copy()
    env["PATH"] = str(dll.parent) + os.pathsep + env["PATH"]
    options = {
        "dll": dll, "start": start, "end": end, "prime-sum": prime_prefix[start - 1],
        "expected-prime-sum": prime_prefix[end], "expected-prime-count": len(records),
        "lower-anchor": lower, "lower-prime-sum": prime_prefix[lower], "lower-prime-count": counts[lower],
        "expected-last-B": last_b, "expected-last-B-sum": prime_prefix[last_b],
        "expected-last-B-count": counts[last_b], "batch": upper_batch, "lower-batch": lower_batch,
    }
    args = [str(scanner)] + [str(x) for key, value in options.items() for x in ("-" + key, value)]
    observed = json.loads(check_output(args, env=env))
    assert observed["complete"] and observed["verified_end_inclusive"] == end
    assert observed["prime_count"] == len(records)
    assert observed["first_prime"] == first["p"] and observed["last_prime"] == last["p"]
    assert observed["first_B"] == first["C"]["upper_index"] and observed["last_B"] == last_b
    assert observed["P_at_verified_end"] == str(prime_prefix[end])
    assert observed["C_last_B_minus_last_Y"] == last["C"]["upper_minus_Y"]
    assert observed["pi_last_B"] == counts[last_b]
    for field, metric in METRICS.items():
        assert observed[field] == minimum(records, metric), (start, end, field)
    return observed


def verify_small(artifacts, scanner, dll):
    runs = [small_case(*args, scanner, dll) for args in (
        (2, 25, 7, 5), (11, 11, 1, 1), (2, 5000, 103, 71),
        (1999, 2203, 13, 17), (40000, 41600, 503, 151),
    )]
    assert [(w["p"], w["Y"]) for w in runs[0]["joint_minimum"]["witnesses"]] == [(11, "28")]
    assert all(len(runs[0][m]["witnesses"]) == 2 for m in ("triangular_minimum", "nonprime_minimum"))
    write_json(artifacts / f"{STEM}_teste.json", runs)
    print("Direct reference matched all minima and all ties in five small ranges", flush=True)


def prime_sum(primesum, n, algorithm):
    return int(check_output([str(primesum), str(n), "--threads=1", algorithm], text=True).strip())


def verify_frontier(artifacts, source, comparison, primesum):
    raw = (artifacts / f"{STEM}.json").read_bytes()
    comparison_raw = comparison.read_bytes()
    report = json.loads(raw)
    published = json.loads(comparison_raw)
    assert report["complete"] and published["complete"]
    assert (report["start_inclusive"], report["end_inclusive"], report["prime_count"]) == (
        201648873037097, 201678873037097, 910815110)
    match_keys = {
        "end_inclusive": "target_end_inclusive", "prime_count": "upper_primes_in_interval",
        "first_prime": "first_upper_prime", "last_prime": "last_upper_prime",
        "C_last_B_minus_last_Y": "C_last_B_minus_Y",
    }
    for key in ("start_inclusive", "verified_end_inclusive", "P_start_minus_one", "P_at_verified_end",
                "lower_anchor", "P_lower_anchor", "pi_lower_anchor", "first_B", "P_first_B", "last_B",
                "P_last_B", "pi_last_B"):
        match_keys[key] = key
    assert all(report[k] == published[v] for k, v in match_keys.items())
    targets = {}
    for key, metric in METRICS.items():
        records = report[key]["witnesses"]
        assert records and len({w["p"] for w in records}) == len(records)
        for w in records:
            assert report[key]["distance"] == metric(w)
            assert w == targets.setdefault(w["p"], w)
    flags = prime_flags(isqrt(max(targets)))
    primes = [n for n, flag in enumerate(flags) if flag]
    algorithms = ("--deleglise_rivat", "--lmo")
    version_output = run([str(primesum), "--version"], text=True, capture_output=True, check=False)
    version = next((line.split(",", 1)[0].removeprefix("primesum ")
                    for line in version_output.stdout.splitlines() if line.startswith("primesum ")), None)
    result = {
        "scan_sha256": sha256(raw).hexdigest(),
        "go_source_sha256": sha256(source.read_bytes()).hexdigest(),
        "published_anchor_sha256": sha256(comparison_raw).hexdigest(),
        "matches_published_anchors": True,
        "primesum_version": version,
        "primesum_algorithms": list(algorithms),
        "primesum_threads": 1,
        "complete": False,
        "witnesses": [],
    }
    target = artifacts / f"{STEM}_verificado.json"
    for p, old in sorted(targets.items()):
        b = old["C"]["upper_index"]
        assert report["start_inclusive"] <= p <= report["end_inclusive"]
        assert all(p % q for q in primes if q * q <= p)
        assert any(b % q == 0 for q in primes if q * q <= b)
        sums_at_p = {algo: prime_sum(primesum, p, algo) for algo in algorithms}
        sums_at_b = {algo: prime_sum(primesum, b, algo) for algo in algorithms}
        p_before_b = prime_sum(primesum, b - 1, algorithms[0])
        y = int(old["Y"])
        u = int(old["P_B"])
        assert set(sums_at_p.values()) == {y} and set(sums_at_b.values()) == {u} == {p_before_b}
        t = (isqrt(8 * y - 1) + 1) // 2
        point = witness(p, y, u, t, b, triangle(b - 1) - p_before_b, triangle(b) - u)
        assert point == old
        point["P_at_p_by_algorithm"] = {k: str(v) for k, v in sums_at_p.items()}
        point["P_at_B_by_algorithm"] = {k: str(v) for k, v in sums_at_b.items()}
        point["P_at_B_minus_one_by_DR"] = str(p_before_b)
        result["witnesses"].append(point)
        write_json(target, result)
        print(f"Independent sums and brackets matched for p={p}, B={b}", flush=True)
    result["complete"] = True
    write_json(target, result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("small", "frontier"))
    parser.add_argument("--artifacts-dir", type=Path, default=HERE, help="directory for scan and verification JSON files")
    parser.add_argument("--scanner", type=Path, default=HERE / f"{STEM}.exe", help="compiled Go scanner for the small tests")
    parser.add_argument("--go-source", type=Path, default=HERE / f"{STEM}.go", help="Go source associated with the scan")
    parser.add_argument("--comparison", type=Path, help="JSON report with the known range and anchors")
    parser.add_argument("--dll", type=Path,
                        default=os.environ.get("FRONTIER_PRIMESIEVE_DLL", HERE / "msys-crivo/ucrt64/bin/libprimesieve.dll"),
                        help="libprimesieve DLL for the Go scanner")
    parser.add_argument("--primesum", type=Path,
                        default=os.environ.get("FRONTIER_PRIMESUM", HERE / "primesum-1.8/primesum.exe"),
                        help="primesum executable")
    args = parser.parse_args()
    if args.mode == "small":
        verify_small(args.artifacts_dir, args.scanner.resolve(), Path(args.dll).resolve())
    else:
        comparison = args.comparison or HERE / "repeticoes_da_fronteira_E.json"
        if args.comparison is None and not comparison.exists():
            comparison = HERE.parent / "outputs" / comparison.name
        verify_frontier(args.artifacts_dir, args.go_source, comparison, Path(args.primesum).resolve())
