"""Check one actual prime summand against all the triangular targets of a prime jump."""

from collections import Counter
import json
from math import isqrt
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]


def floor_triangular_index(n):
    return (isqrt(8*n + 1) - 1) // 2


def prime(n):
    """Reject composites quickly, then certify primality by trial division."""
    bases = (2, 3, 5, 7, 11, 13, 17)
    if n < 2 or any(n % q == 0 for q in bases):
        return n in bases
    d, twos = n - 1, 0
    while d % 2 == 0:
        twos += 1
        d //= 2
    for a in bases:
        value = pow(a, d, n)
        if value in (1, n - 1):
            continue
        for _ in range(twos - 1):
            value = value**2 % n
            if value == n - 1:
                break
        else:
            return False
    return all(n % q for q in range(19, isqrt(n) + 1, 2))


def symbol(a, p):
    x = pow(a % p, (p - 1) // 2, p)
    return x if x in (0, 1) else -1


def witnesses(p, B, S, U):
    assert prime(p) and S <= B*(B+1)//2-U < S+B
    W = S-p
    candidates = list(range(floor_triangular_index(W)+1, floor_triangular_index(S)+1))
    rows = [(2*t+1, 8*W+1, 1 if t*(t+1)//2==S else -1) for t in candidates]
    rows.append((2*B+1, 8*(W+U)+1, 1 if B*(B+1)//2-U==S else -1))
    assert all((x*x-c) % p==0 if sign==1 else (x*x-c) % p != 0 for x,c,sign in rows)
    def match(r):
        return all(symbol(r*r + 2*x*r + c, p)==sign for x,c,sign in rows)
    def find(start, stop):
        return next((r for r in range(start, min(stop, start+200000)+1) if match(r) and prime(r)), None)
    lower = find(2, B)
    upper = find(B+1, min(2*B,p-1))
    if B>=100:
        assert lower is not None and upper is not None
    if p in (967, 983, 1327):
        counts = Counter(tuple(symbol(r*r+2*x*r+c,p) for x,c,_ in rows) for r in range(B+1,2*B+1) if prime(r))
        signature = tuple(row[-1] for row in rows)
        print(f"  full interval {p=} requested={signature}: {counts[signature]}/{sum(counts.values())}")
    return len(candidates), lower, upper


def main():
    cases = {}
    for row in json.loads((ROOT/"auditoria_normas_a154587.json").read_bytes())["rows"]:
        cases[row["p"]] = row["B"], row["Y"], row["U"]
    for row in json.loads((ROOT/"upper-level-audit"/"results.json").read_bytes())["rows"]:
        p, B = row["p"], row["canonical_lower_cutoff"]
        S = int(row["jump"][1])
        data = B, S, B*(B+1)//2-S-row["lower_excess_at_endpoint"]
        if p in cases:
            assert cases[p] == data
        cases[p] = data
    for p,(B,S,U) in sorted(cases.items()):
        tests, below, above = witnesses(p,B,S,U)
        print(f"{p=} {B=} targets={tests}, witnesses below/above B: {below}/{above}")


if __name__ == "__main__":
    main()
