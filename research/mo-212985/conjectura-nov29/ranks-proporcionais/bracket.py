"""Search a bounded local strip, then certify the adjacent ray endpoints."""

import argparse
import json
from pathlib import Path

from anchor import prime, tool


def cutoff_after(p, direction, required_prime):
    p += direction
    while prime(p) != required_prime:
        p += direction
    return p


def row(a, b, g, p, B, P, C):
    return {
        "g": g,
        "i": b * g,
        "j": a * g,
        "p": p,
        "B": B,
        "P": P,
        "PB": B * (B + 1) // 2 - C,
        "C": C,
        "P_minus_C": P - C,
    }


def local(anchor, limit):
    a, b = anchor["a"], anchor["b"]
    g, p, B, P, C = (anchor[x] for x in ("g", "p", "B", "P", "C"))
    current = row(a, b, g, p, B, P, C)
    if current["P_minus_C"] == 0:
        return [current]
    direction = -1 if current["P_minus_C"] > 0 else 1
    for _ in range(limit):
        previous = current
        g += direction
        if direction == 1:
            for _ in range(b):
                p = cutoff_after(p, direction, True)
                P += p
            for _ in range(a):
                B = cutoff_after(B, direction, False)
                C += B
        else:
            for _ in range(b):
                P -= p
                p = cutoff_after(p, direction, True)
            for _ in range(a):
                C -= B
                B = cutoff_after(B, direction, False)
        current = row(a, b, g, p, B, P, C)
        if current["P_minus_C"] == 0:
            return [current]
        if current["P_minus_C"] * previous["P_minus_C"] < 0:
            return sorted((previous, current), key=lambda item: item["g"])
    raise ValueError(f"crossing not reached in {limit} rank steps")


def certify(a, b, rows, primecount, primesum, method):
    for point in rows:
        g, p, B = (point[x] for x in ("g", "p", "B"))
        assert prime(p) and not prime(B)
        assert tool(primecount, p, "-d") == b * g == point["i"]
        assert B - tool(primecount, B, "-d") == a * g == point["j"]
        assert point == row(a, b, g, p, B, point["P"], point["C"])

    left = rows[0]
    assert tool(primesum, left["p"], method) == left["P"]
    assert tool(primesum, left["B"], method) == left["PB"]
    if len(rows) == 1:
        assert left["P"] == left["C"]
        return
    right = rows[1]
    assert right["g"] == left["g"] + 1
    assert left["P_minus_C"] < 0 < right["P_minus_C"]
    expected_primes = [n for n in range(left["p"] + 1, right["p"] + 1) if prime(n)]
    expected_nonprimes = [n for n in range(left["B"] + 1, right["B"] + 1) if not prime(n)]
    assert len(expected_primes) == b and len(expected_nonprimes) == a
    assert sum(expected_primes) == right["P"] - left["P"]
    assert sum(expected_nonprimes) == right["C"] - left["C"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchor", type=Path, required=True)
    parser.add_argument("--max-steps", type=int, default=2000)
    parser.add_argument("--primecount", type=Path, required=True)
    parser.add_argument("--primesum", type=Path, required=True)
    parser.add_argument("--lmo", action="store_true")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    assert __debug__
    info = json.loads(args.anchor.read_text())
    a, b = info["a"], info["b"]
    rows = local(info, args.max_steps)
    method = "-l" if args.lmo else "-d"
    certify(a, b, rows, args.primecount, args.primesum, method)
    payload = json.dumps({"a": a, "b": b, "anchor_g": info["g"],
                          "recomputed_sum_method": method, "rows": rows}, indent=2)
    args.out.write_text(payload + "\n")
    print(payload)


if __name__ == "__main__":
    main()
