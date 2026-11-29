"""List all earlier triangular numbers in the lower prime mass residue class."""

from argparse import ArgumentParser
import json
from math import gcd, isqrt, prod
from pathlib import Path


HERE = Path(__file__).resolve().parent


def tri(x):
    return x*(x+1)//2


def sieve(n):
    mark = bytearray([1])*(n+1)
    mark[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if mark[p]:
            start = p*p
            mark[start:n+1:p] = bytes(1+(n-start)//p)
    return [p for p in range(2, n+1) if mark[p]]


def factor(n, primes):
    powers = {}
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            powers[p] = e
    if n > 1:
        powers[n] = 1
    return powers


def solve(b, t, primes):
    h, J = b-t, b+t+1
    assert h >= 1 and 2*tri(b)-2*tri(t) == h*J
    g = gcd(h, J)
    u, v = h//g, J//g
    X, M = v-u, u*v
    assert gcd(X, M) == 1
    fu, fv = factor(u, primes), factor(v, primes)
    assert not fu.keys() & fv.keys()
    factors = {**fu, **fv}
    assert prod(p**e for p, e in factors.items()) == M
    divisors = [1]
    for p, e in factors.items():
        divisors += [d*p**e for d in divisors]
    roots = []
    for a in divisors:
        c = M//a
        if a >= X or c >= X:
            continue
        # D=a*z is the smaller of the two positive addends, E=X-D is divisible by c.
        z = X*pow(a, -1, c) % c if c > 1 else 0
        if not z:
            z = c
        D, E = a*z, X-a*z
        if D >= E:
            continue
        assert D > 0 and E % c == 0 and D*E % M == 0
        assert gcd(D, M) == a
        r = (g*(E-D)-1)//2
        U = h*J//2
        assert 0 <= r < t and (tri(t)-tri(r)) % U == 0
        roots.append(r)
    roots.sort()
    assert len(roots) == len(set(roots))
    power = len(fv) == 1
    double_odd_power = fv.get(2) == 1 and len(fv) == 2
    if power:
        assert not roots
    if double_odd_power:
        assert roots == ([(g-1)//2] if u == 1 and X > 1 else [])
    return dict(b=b, t=t, g=g, u=u, v=v, u_factors=fu, v_factors=fv,
                earlier_triangular_indices=roots, unitary_splits=len(divisors),
                v_prime_power=power, v_twice_odd_prime_power=double_odd_power)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--catalog", type=Path, default=HERE.parents[1]/"cobertura_36t.json")
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    catalog = json.loads(args.catalog.read_text(encoding="utf8"))["all_triangular_nonprime_pairs"]
    cases = [(row["Endpoint"], row["Index"]) for row in catalog if row["Endpoint"] > row["Index"]]
    primes = sieve(isqrt(max(300, *(b+t+1 for b, t in cases))))
    tests = split_tests = four_class_tests = 0
    for b in range(2, 151):
        for t in range(1, b):
            row = solve(b, t, primes)
            U = tri(b)-tri(t)
            direct = [r for r in range(t) if (tri(t)-tri(r)) % U == 0]
            assert direct == row["earlier_triangular_indices"]
            h, J = b-t, b+t+1
            if h > 4 and J > 3*h and row["g"] == 1 and U > 2*b+1:
                f = {**row["u_factors"], **row["v_factors"]}
                f[2] -= 1
                f = {p: e for p, e in f.items() if e}
                if 2 not in f and len(f) == 2 and all(e == 1 for e in f.values()):
                    hits = [r for r in range(U) if (tri(t)-tri(r)) % U == 0]
                    assert hits == [t, b, U-1-b, U-1-t]
                    assert (tri(hits[2])-tri(t))//U == (U+1)//2-b
                    four_class_tests += 1
            tests += 1
            split_tests += row["unitary_splits"]
    rows = [solve(b, t, primes) for b, t in cases]
    assert all(tri(row["t"]) > tri(row["b"])-tri(row["t"]) for row in rows)
    report = dict(direct_comparisons=tests, synthetic_unitary_splits=split_tests,
                  full_period_four_class_checks=four_class_tests,
                  catalog_cases=len(rows), earlier_in_catalog=sum(bool(r["earlier_triangular_indices"]) for r in rows),
                  catalog_unitary_splits=sum(r["unitary_splits"] for r in rows), rows=rows)
    result = json.dumps(report, indent=2)+"\n"
    if args.out:
        args.out.write_text(result, encoding="utf8")
        print({k: v for k, v in report.items() if k != "rows"})
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
