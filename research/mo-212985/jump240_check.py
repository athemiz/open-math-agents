"""Check both adjacent upper jumps at genuine prime/nonprime prefix equalities."""

import argparse
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
import json
import subprocess


def tri(n):
    return n * (n + 1) // 2


def sieve(n):
    flags = bytearray(b"\x01") * (n + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((n - p*p) // p + 1)
    return flags


def overlaps_through(cap, flags):
    p = 1
    prime_sum = 0
    nonprime_sum = 0
    output = []
    for b in range(1, cap + 1):
        if flags[b]:
            continue
        nonprime_sum += b
        while prime_sum < nonprime_sum:
            p += 1
            while p < len(flags) and not flags[p]:
                p += 1
            if p >= len(flags):
                raise ValueError("prime sieve too short for the merge")
            prime_sum += p
        if prime_sum == nonprime_sum:
            output.append({"p": p, "B": b, "Y": prime_sum})
    return output


def adjacent(center, target, direction, is_prime):
    selected = []
    total = 0
    n = center if direction < 0 else center + 1
    while total < target and n > 0:
        if not is_prime(n):
            selected.append(n)
            total += n
        n += direction
    if direction < 0:
        other = n
        while is_prime(other):
            other -= 1
        interval = range(other + 1, center + 1)
        distance = sum(center - j for j in selected)
        offset = distance - tri(len(selected) - 1)
        sign = lambda x, y: x < y
        expected = len(selected)*center - tri(len(selected) - 1) - offset
    else:
        other = n - 1
        interval = range(center + 1, other + 1)
        distance = sum(j - center for j in selected)
        offset = distance - tri(len(selected))
        sign = lambda x, y: x > y
        expected = len(selected)*center + tri(len(selected)) + offset
    omitted = [j for j in interval if is_prime(j)]
    if offset != sum(sum(sign(x, q) for x in selected) for q in omitted) or total != expected:
        raise RuntimeError("rank-defect identity failed")
    k = len(selected)
    if direction < 0 and not 0 <= offset <= (k-1)*len(omitted):
        raise RuntimeError("backward bound failed")
    if direction > 0 and not len(omitted) <= offset <= k*len(omitted):
        raise RuntimeError("forward bound failed")
    if total == target and k < target and gcd(k, 2*offset) != gcd(k, 2):
        raise RuntimeError("coprimality condition failed")
    return {"target": target, "first_cut": other, "block_sum": total,
            "matched": total == target, "nonprimes": selected, "omitted": omitted,
            "k": k, "r": len(omitted), "defect": offset}


def analyze(row, is_prime):
    p = row["p"]
    b = row["B"]
    if not is_prime(p) or is_prime(b):
        raise RuntimeError(f"invalid centers {p}, {b}")
    q = p + 1
    while not is_prime(q):
        q += 1
    smaller = adjacent(b, p, -1, is_prime)
    larger = adjacent(b, q, 1, is_prime)
    out = {"p": p, "next_prime": q, "B": b, "Y": row["Y"],
           "previous": smaller, "following": larger}
    for shift, block in ((-1, smaller), (1, larger)):
        k, r, e = (block[name] for name in ("k", "r", "defect"))
        if not block["matched"] or k < 3:
            continue
        if e % k == 0:
            raise RuntimeError("defect is zero modulo the nonprime rank")
        if (k+r) % 2 == 0 and all(prime % 2 for prime in block["omitted"]) and (k-r) % 4 != 2:
            raise RuntimeError("even-width parity failed")
        if r == 1:
            if shift < 0:
                center = (p + tri(k-1) + k-1) // k
                prime = b-k+e
            else:
                center = (q - tri(k)) // k
                prime = b+k+1-e
            if center != b or block["omitted"] != [prime]:
                raise RuntimeError("one-omission reconstruction failed")
    if smaller["matched"] and larger["matched"] and smaller["k"] == larger["k"]:
        k = smaller["k"]
        if q-p != k*k + smaller["defect"] + larger["defect"]:
            raise RuntimeError("equal-rank gap identity failed")
        if smaller["r"] == larger["r"] == 1 and k >= 3:
            a, c = smaller["omitted"][0], larger["omitted"][0]
            if (k % 4 != 3 or q-p+c-a != (k+1)**2 or not 4 <= c-a <= 2*k-2
                    or any(is_prime(x) for x in range(a+1, c))):
                raise RuntimeError("one-omission two-sided gap identity failed")
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("anchors", type=Path)
    parser.add_argument("--cut", type=int, default=300000)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--primesum", type=Path, help="Recompute the two absolute sums in every listed anchor.")
    args = parser.parse_args()
    anchors = json.loads(args.anchors.read_text(encoding="utf-8"))["rows"]
    top = max(5*args.cut, isqrt(max(row["p"] for row in anchors)) + 1024)
    flags = sieve(top)
    trial = [n for n in range(2, isqrt(max(row["p"] for row in anchors)) + 1025) if flags[n]]

    @lru_cache(maxsize=None)
    def is_prime(n):
        if n <= 1:
            return False
        if n <= top:
            return bool(flags[n])
        if isqrt(n) >= trial[-1]:
            raise ValueError("trial sieve too short to certify primality")
        for prime in trial:
            if prime*prime > n:
                return True
            if n % prime == 0:
                return False
        raise RuntimeError("trial division did not reach the square root")

    if args.primesum:
        executable = str(args.primesum.resolve(strict=True))

        def prime_sum(n):
            result = subprocess.run([executable, str(n), "--deleglise_rivat", "--threads=1"],
                                    text=True, capture_output=True, check=True)
            return int(result.stdout.splitlines()[0])

        for row in anchors:
            if not prime_sum(row["p"]) == row["Y"] == tri(row["B"]) - prime_sum(row["B"]):
                raise RuntimeError(f"independent prime sums did not recover {row}")

    small = [analyze(row, is_prime) for row in overlaps_through(args.cut, flags)]
    listed = [analyze(row, is_prime) for row in anchors]
    shapes = []
    for p, b, q, k in ((31991, 10665, 32003, 3), (826211, 118034, 826271, 7)):
        upper = sum(n for n in range(2, p+1) if flags[n])
        lower = sum(n for n in range(1, b+1) if not flags[n])
        row = analyze({"p": p, "B": b, "Y": upper}, is_prime)
        if lower == upper or row["next_prime"] != q:
            raise RuntimeError("real local-pattern control has wrong central values")
        if any(not row[side]["matched"] or row[side]["k"] != k or row[side]["r"] != 1
               for side in ("previous", "following")):
            raise RuntimeError("both local jump patterns must hold in the control")
        row["C_B"] = lower
        row["C_B_minus_P_p"] = lower - upper
        shapes.append(row)
    report = {"lower_exhaustive_cut": args.cut, "small_overlaps": small, "listed_overlaps": listed,
              "listed_anchor_sums_recomputed_by_DR": args.primesum is not None,
              "real_local_patterns_at_unequal_central_prefixes": shapes}
    args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    for group, rows in (("small", small), ("listed", listed)):
        earlier = [row["p"] for row in rows if row["previous"]["matched"]]
        later = [row["p"] for row in rows if row["following"]["matched"]]
        print(f"{group}: {len(rows)} overlaps, previous matches={earlier}, following matches={later}")


if __name__ == "__main__":
    main()
