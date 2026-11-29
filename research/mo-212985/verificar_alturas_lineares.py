"""Compute and verify minimum-height homogeneous linear relations."""

import argparse
import hashlib
import json
import subprocess
from itertools import product
from math import gcd, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
DEFAULT_CERTIFICATE = HERE / "alturas_lineares_dos_prefixos.json"
ALGORITHMS = ("--deleglise-rivat", "--gourdon")


def extended_gcd(a, b):
    r, s = a, b
    u, v = 1, 0
    x, y = 0, 1
    while s:
        q, new_s = divmod(r, s)
        r, s = s, new_s
        u, x = x, u - q * x
        v, y = y, v - q * y
    return r, u, v


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def cross(u, v):
    a, b, c = u
    d, e, f = v
    return b * f - c * e, c * d - a * f, a * e - b * d


def height(v):
    return max(map(abs, v))


def kernel_basis(n, t, j):
    g, a, b = extended_gcd(n, t)
    common = gcd(g, j)
    return (t // g, -n // g, 0), (-a * (j // common), -b * (j // common), g // common)


def gauss_reduce(u, v):
    while True:
        a, c = dot(u, u), dot(v, v)
        if a > c:
            u, v = v, u
            a = c
        b = dot(u, v)
        if 2 * abs(b) <= a:
            return u, v
        q = (2 * abs(b) + a) // (2 * a)
        if b < 0:
            q = -q
        v = tuple(y - q * x for x, y in zip(u, v))


def orientation(v):
    first = next(a for a in v if a)
    return v if first > 0 else tuple(-a for a in v)


def certify_relation(n, t, j):
    if not (n > 0 and t > 0 and 0 <= j <= n):
        raise ValueError(f"invalid input triple {(n, t, j)}")
    normal = n, t, j
    content = gcd(gcd(n, t), j)
    u, v = gauss_reduce(*kernel_basis(n, t, j))
    primitive = tuple(x // content for x in normal)
    if cross(u, v) not in (primitive, tuple(-x for x in primitive)):
        raise ArithmeticError("basis has incorrect cross product")
    a, b, c = dot(u, u), dot(u, v), dot(v, v)
    if a > c or 2 * abs(b) > a or a <= 0:
        raise ArithmeticError("basis is not Gauss reduced")
    delta = a * c - b * b
    height_test = min(height(u), height(v))
    radius_squared = 3 * height_test**2
    y_max = isqrt(a * radius_squared // delta)

    points = []
    for y in range(-y_max, y_max + 1):
        m = isqrt(a * radius_squared - delta * y * y)
        x_min = -((m + b * y) // a)
        x_max = (m - b * y) // a
        for x in range(x_min, x_max + 1):
            w = tuple(x * q + y * r for q, r in zip(u, v))
            if dot(w, w) > radius_squared or dot(w, normal):
                raise ArithmeticError("invalid point produced by sphere enumeration")
            if x or y:
                points.append(w)

    best = min(map(height, points))
    if best > height_test:
        raise ArithmeticError("missing height-test relation")
    minimizers = sorted({orientation(w) for w in points if height(w) == best})
    return {
        "height": best,
        "minimizers_up_to_sign": [list(w) for w in minimizers],
        "coordinate_gcd": content,
        "reduced_basis": [list(u), list(v)],
        "gram": [a, b, c],
        "height_test": height_test,
        "radius_squared": radius_squared,
        "y_limit": y_max,
        "sphere_nonzero_count": len(points),
    }


def verify_coefficient_box(row):
    u, v = row["reduced_basis"]
    sphere = []
    for x, y in product(range(-2, 3), repeat=2):
        if x or y:
            w = tuple(x * q + y * r for q, r in zip(u, v))
            if dot(w, w) <= row["radius_squared"]:
                sphere.append(w)
    best = min(map(height, sphere))
    relations = sorted({orientation(w) for w in sphere if height(w) == best})
    if (len(sphere) != row["sphere_nonzero_count"] or best != row["height"]
            or [list(w) for w in relations] != row["minimizers_up_to_sign"]):
        raise ArithmeticError(f"coefficient-box check disagrees at {row['n']}")


def parse_inputs(nonprime_path, prime_path):
    raw_nonprime, raw_prime = nonprime_path.read_bytes(), prime_path.read_bytes()
    nonprime_rows = json.loads(raw_nonprime)["all_triangular_nonprime_pairs"]
    prime_rows = json.loads(raw_prime)["known_anchors"]
    source = {
        "nonprime": {
            "file": nonprime_path.name,
            "sha256": hashlib.sha256(raw_nonprime).hexdigest(),
        },
        "prime": {
            "file": prime_path.name,
            "sha256": hashlib.sha256(raw_prime).hexdigest(),
        },
    }
    cases = {
        "nonprime": [(r["Endpoint"], r["Index"]) for r in nonprime_rows],
        "prime": [(r["terminal_prime"], r["triangular_index"]) for r in prime_rows],
    }
    for row in nonprime_rows:
        t = row["Index"]
        if int(row["Sum"]) != t * (t + 1) // 2:
            raise ValueError("inconsistent nonprime entry")
    return source, cases


def primecount(executable, n, algorithm):
    command = [str(executable), str(n), algorithm, "--threads=1"]
    return int(subprocess.check_output(command, text=True).strip())


def generate(args):
    source, cases = parse_inputs(args.nonprime, args.prime)
    executable = args.primecount.resolve()
    version = subprocess.check_output([str(executable), "--version"], text=True).splitlines()[0]
    rows = {}
    for kind in ("nonprime", "prime"):
        rows[kind] = []
        for n, t in cases[kind]:
            counts = [primecount(executable, n, algorithm) for algorithm in ALGORITHMS]
            if counts[0] != counts[1]:
                raise ArithmeticError(f"primecount algorithms disagree at {n}: {counts}")
            pi = counts[0]
            j = n - pi if kind == "nonprime" else pi
            rows[kind].append({
                "n": n,
                "t": t,
                "j": j,
                "value": t * (t + 1) // 2,
                "prime_counts": counts,
                **certify_relation(n, t, j),
            })
    result = {
        "sources": source,
        "primecount_version": version,
        "primecount_algorithms": ALGORITHMS,
        "rows": rows,
    }
    args.certificate.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    verify(args)


def verify(args):
    result = json.loads(args.certificate.read_bytes())
    if {kind: len(rows) for kind, rows in result["rows"].items()} != {"nonprime": 21, "prime": 10}:
        raise ValueError("expected 21 nonprime prefixes and 10 prime prefixes")
    if tuple(result["primecount_algorithms"]) != ALGORITHMS:
        raise ValueError("incorrect algorithm metadata")
    if args.nonprime is not None and args.prime is not None:
        source, cases = parse_inputs(args.nonprime, args.prime)
        if source != result["sources"]:
            raise ValueError("source digests do not agree with the certificate")
    else:
        cases = None

    for kind, rows in result["rows"].items():
        if cases is not None and [(r["n"], r["t"]) for r in rows] != cases[kind]:
            raise ValueError(f"{kind} triples do not agree with the input file")
        for row in rows:
            n, t, j = row["n"], row["t"], row["j"]
            pi = n - j if kind == "nonprime" else j
            if row["prime_counts"] != [pi, pi] or row["value"] != t * (t + 1) // 2:
                raise ValueError(f"inconsistent count or triangular value at {kind} {n}")
            if args.action == "verify" and args.primecount is not None:
                fresh = [primecount(args.primecount.resolve(), n, algorithm) for algorithm in ALGORITHMS]
                if fresh != row["prime_counts"]:
                    raise ValueError(f"primecount recomputation disagrees at {kind} {n}")
            checked = certify_relation(n, t, j)
            if any(row[key] != value for key, value in checked.items()):
                raise ValueError(f"lattice certificate disagrees at {kind} {n}")
            verify_coefficient_box(row)
        examples_28 = [(r["n"], r["t"], r["j"], r["height"]) for r in rows if r["value"] == 28]
        print(f"{kind}: {len(rows)} minima verified; (n,t,j,H) for 28: {examples_28}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("generate", "verify"))
    parser.add_argument("--certificate", type=Path, default=DEFAULT_CERTIFICATE)
    parser.add_argument("--nonprime", type=Path)
    parser.add_argument("--prime", type=Path)
    parser.add_argument("--primecount", type=Path)
    args = parser.parse_args()
    if args.action == "generate":
        if args.primecount is None:
            parser.error("generate requires --primecount")
        args.nonprime = args.nonprime or HERE.parent / "outputs" / "cobertura_36t.json"
        args.prime = args.prime or HERE / "two_index_windows.json"
        generate(args)
    else:
        if (args.nonprime is None) != (args.prime is None):
            parser.error("pass both --nonprime and --prime to check the source files")
        verify(args)


if __name__ == "__main__":
    main()
