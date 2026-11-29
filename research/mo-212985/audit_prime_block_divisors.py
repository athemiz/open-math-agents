"""Factor the interval sum and midpoint deficit at the recorded exact overlaps."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from json import dumps, loads
from math import gcd, isqrt, prod
from pathlib import Path
from random import Random


HERE = Path(__file__).resolve().parent
TRIAL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def candidate_prime(n):
    for p in TRIAL:
        if n % p == 0:
            return n == p
    d = n - 1
    k = (d & -d).bit_length() - 1
    for p in TRIAL:
        x = pow(p, d >> k, n)
        if x in (1, n - 1):
            continue
        for _ in range(k - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def divisor(n):
    for p in TRIAL:
        if n % p == 0:
            return p
    random = Random(n)
    while True:
        x = y = random.randrange(1, n)
        c = random.randrange(1, n)
        g = 1
        while g == 1:
            x = (x*x + c) % n
            y = (y*y + c) % n
            y = (y*y + c) % n
            g = gcd(x-y, n)
        if g != n:
            return g


@cache
def factors(n):
    if n == 1:
        return ()
    if candidate_prime(n):
        return (n,)
    part = divisor(n)
    return tuple(sorted(factors(part) + factors(n // part)))


@cache
def certify_prime(n):
    if n < 1000:
        if n < 2 or any(n % j == 0 for j in range(2, isqrt(n)+1)):
            raise ValueError(("composite", n))
        return None
    fs = factors(n-1)
    if prod(fs) != n-1:
        raise ValueError(("factorization", n-1))
    for q in set(fs):
        certify_prime(q)
    for base in range(2, min(1000, n)):
        if pow(base, n-1, n) == 1 and all(
            gcd(pow(base, (n-1)//q, n)-1, n) == 1 for q in set(fs)
        ):
            return {"witness": base, "factors_of_predecessor": list(fs)}
    raise ValueError(("no primality certificate", n))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=HERE/"media_do_intervalo_primo.json")
    parser.add_argument("--output", type=Path, default=HERE/"prime_block_divisors.json")
    args = parser.parse_args()
    rows = []
    used = set()
    totals = Counter()
    for row in loads(args.input.read_bytes())["known_exact_pairs"]:
        if row.get("K", 0) <= 0:
            continue
        b, p = row["B"], row["p"]
        item = {"B": b, "p": p, "r": row["r"], "Y": row["Y"]}
        for key in ("S", "K"):
            n = row[key]
            fs = factors(n)
            if prod(fs) != n:
                raise ValueError(("factorization", n))
            used.update(fs)
            item[key] = n
            item["factors_"+key] = list(fs)
            item["in_block_"+key] = [q for q in fs if b < q <= p]
        totals["S" * bool(item["in_block_S"]) + "K" * bool(item["in_block_K"]) or "neither"] += 1
        rows.append(item)
    certificates = {}
    pending = set(used)
    while pending:
        n = pending.pop()
        if n in certificates:
            continue
        proof = certify_prime(n)
        certificates[n] = proof
        if proof:
            pending.update(proof["factors_of_predecessor"])
    record = {"nondegenerate_exact_overlaps": len(rows), "totals": dict(sorted(totals.items())),
              "rows": rows, "primality_certificates": dict(sorted(certificates.items()))}
    args.output.write_text(dumps(record, indent=2)+"\n", encoding="utf8")
    print(dict(totals), len(certificates), "primes checked by trial division or Lucas certificates")


if __name__ == "__main__":
    main()
