"""Check the two possible endpoint roles of each corrected Luca–Najman index."""

import argparse
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
TABLE_HASH = "035f2e7342d11bb86d4b7dacad611e7adb5601f8e5352a1e525e0646ad0f4380"
SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
                43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
LMO_AUDIT = {
    100921211593344, 101077435200000, 103157697630624, 108586412475200,
    119089041053696, 129738112529025, 165095373336399, 166309789791375,
    172185072737535, 186816021760214,
}


def tri(n):
    return n * (n + 1) // 2


def load_table(path):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == TABLE_HASH
    odd = list(map(int, raw.split()))
    assert len(odd) == 13374 and odd == sorted(set(odd), reverse=True)
    result = []
    for x in reversed(odd):
        n = (x - 1) // 2
        assert x == 2*n + 1 and n >= 1
        product = n * (n + 1)
        for q in SMALL_PRIMES:
            while product % q == 0:
                product //= q
        assert product == 1
        result.append(n)
    return result


def read_json(path):
    return json.loads(path.read_bytes())


def table_cases(path, catalog, frontier):
    indices = load_table(path)
    smooth = set(indices)
    prior = read_json(catalog)
    limit = read_json(frontier)
    end = limit["interval"][1]
    mass = int(limit["final_nonprime_sum"])
    small = []
    for row in prior["all_triangular_nonprime_pairs"]:
        t, b = row["Index"], row["Endpoint"]
        if t in smooth or b in smooth:
            small.append(dict(t=t, b=b, y=tri(t), target_smooth=t in smooth,
                              cutoff_smooth=b in smooth, upper_hit=(row["Above"] == 0)))
    return ([n for n in indices if n > end],
            [n for n in indices if tri(n) > mass], small)


def composite_certificate(b, witness):
    return 1 < witness < b and b % witness == 0


def direct(executable, x, algorithm, threads, alpha=None):
    options = [str(executable), str(x), algorithm, "-t" + str(threads)]
    if alpha is not None:
        options.append("-a" + str(alpha))
    return int(subprocess.check_output(options, text=True))


def check_small(rows):
    # Rebuild every surviving lower value and both sides of its upper crossing.
    bound = 8 * max(r["t"] + r["b"] + 1 for r in rows)
    prime = bytearray([1])*(bound+1)
    prime[:2] = bytes(2)
    for q in range(2, isqrt(bound)+1):
        if prime[q]:
            prime[q*q::q] = bytes((bound-q*q)//q+1)
    lower_values = {r["b"]: None for r in rows}
    upper_values = set()
    lower = upper = 0
    for k in range(1, bound+1):
        if prime[k]:
            upper += k
            upper_values.add(upper)
        else:
            lower += k
            if k in lower_values:
                lower_values[k] = lower
    assert upper >= max(r["y"] for r in rows)
    for r in rows:
        assert tri(r["t"]) == r["y"] == lower_values[r["b"]]
        assert (r["y"] in upper_values) == r["upper_hit"]


def audit(args):
    b_cases, t_cases, small = table_cases(args.table, args.catalog, args.frontier)
    cert = read_json(args.certificate)
    assert sorted(cert["within_frontier"], key=lambda row: row["b"]) == small
    check_small(small)
    assert [r["b"] for r in cert["smooth_cutoffs"]] == b_cases
    assert [r["t"] for r in cert["smooth_targets"]] == t_cases
    for role, rows in (("cutoff", cert["smooth_cutoffs"]), ("target", cert["smooth_targets"])):
        for row in rows:
            b, prime_sum = row["b"], int(row["prime_sum"])
            assert composite_certificate(b, row["compositeness_witness"])
            if args.primesum and args.minimum <= b <= args.maximum:
                algorithm, alpha = args.algorithm, args.alpha
                if algorithm == "audit":
                    algorithm = "lmo" if b in LMO_AUDIT else "dr"
                    alpha = (23 if b > 2*10**17 else 7) if algorithm == "dr" else None
                mode = {"dr": "--deleglise_rivat", "lmo": "--lmo"}[algorithm]
                actual = direct(args.primesum, b, mode, args.threads, alpha)
                assert actual == prime_sum, (b, actual, prime_sum)
            lower = tri(b) - prime_sum
            if role == "cutoff":
                t = row["floor_index"]
                assert tri(t) < lower < tri(t+1)
            else:
                y = tri(row["t"])
                assert lower-b < y < lower
    print("Table verified. Smooth cutoffs beyond the frontier:", len(b_cases),
          "smooth targets beyond it:", len(t_cases), "lower hits within it:", len(small))
    print("Three-way hits:", [r["y"] for r in small if r["upper_hit"]])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This verifier requires Python assertions.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--table", required=True, type=Path)
    ap.add_argument("--catalog", type=Path, default=HERE.parents[1]/"cobertura_36t.json")
    ap.add_argument("--frontier", type=Path, default=HERE.parent/"fronte-47"/"certificate.json")
    ap.add_argument("--certificate", type=Path, default=HERE/"certificate.json")
    ap.add_argument("--primesum", type=Path)
    ap.add_argument("--algorithm", choices=["dr", "lmo", "audit"], default="dr")
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--alpha", type=float)
    ap.add_argument("--minimum", type=int, default=0)
    ap.add_argument("--maximum", type=int, default=2**64)
    args = ap.parse_args()
    audit(args)
