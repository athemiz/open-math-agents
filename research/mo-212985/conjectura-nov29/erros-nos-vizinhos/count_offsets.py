"""Count all positive overshoots unseen by both immediate zero-residue tests."""
import argparse
from math import gcd, isqrt, lcm
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def factors(n):
    result = set()
    q = 2
    while q*q <= n:
        if n % q == 0:
            result.add(q)
            while n % q == 0:
                n //= q
        q = 3 if q == 2 else q+2
    if n > 1:
        result.add(n)
    return result


def prime(n):
    if n < 3 or n % 2 == 0:
        return n == 2
    return all(n % k for k in range(3, isqrt(n)+1, 2))


def next_prime(p):
    q = p+2
    while not prime(q):
        q += 2
    return q


def congruence_controls():
    # Each pair gives a signed prime-sum increment and its allowed modulus.
    # The intervals here cover one full joint period, including higher powers.
    patterns = [
        [(-3, 24), (5, 36)], [(-12, 16), (4, 45), (15, 18)],
        [(-8, 32), (16, 32), (9, 27)], [(-17, 25), (19, 25), (6, 14)],
    ]
    tested = 0
    for pairs in patterns:
        for n in range(1, 22):
            period = lcm(n, *(m for _,m in pairs))
            live = {e % n for e in range(period)
                    if all(d % gcd(e+d, m) == 0 for d,m in pairs)}
            for a in range(n):
                forced = any(d % gcd(a+d, gcd(m,n)) for d,m in pairs)
                assert bool(forced) == (a not in live)
                tested += 1
    return tested


def survivor_count(p, next_p, moduli):
    forbidden = [sorted({p % d, -next_p % d}) for d in moduli]
    # Only positive artificial errors strictly smaller than the crossing prime.
    high = p-1
    def count(r, period, idx):
        first = r if r else period
        if first > high:
            return 0
        size = 1 + (high-first)//period
        if idx == len(moduli):
            return size
        if size <= 32:
            return sum(all(e % m not in bad for m,bad in
                           zip(moduli[idx:], forbidden[idx:]))
                       for e in range(first, high+1, period))
        m = moduli[idx]
        answer = count(r, period, idx+1)
        inv = pow(period, -1, m)
        for bad in forbidden[idx]:
            step = (bad-r)*inv % m
            answer -= count(r+step*period, period*m, idx+1)
        return answer
    return count(0, 1, 0)


def build(catalog):
    answer = []
    for row in json.loads(catalog.read_bytes())["all_triangular_nonprime_pairs"]:
        t, b, p = row["Index"], row["Endpoint"], row["UpperPrime"]
        if t == 1:
            continue
        q = next_prime(p)
        target = t*(t+1)//2
        outer = b*(b+1)//2
        combined = target*outer
        moduli = {ell for n in (t,t+1,b,b+1) for ell in factors(n)
                  if combined % ell == 0}
        assert prime(p) and gcd(combined, p*q) == 1
        count = survivor_count(p, q, sorted(moduli))
        lower_mass = outer-target
        all_primes = moduli | factors(2*t+1) | factors(2*b+1)
        for ell in factors(b-t) | factors(b+t+1):
            if lower_mass % ell == 0:
                all_primes.add(ell)
        all_product = combined * lower_mass * (2*t+1)*(2*b+1)
        assert {2,3,5}.issubset(all_primes)
        all_count = survivor_count(p, q, sorted(all_primes))
        if p < 200_000:
            brute = sum(gcd((p-e)*(q+e),combined)==1 for e in range(1,p))
            assert count == brute
            assert all_count == sum(gcd((p-e)*(q+e), all_product)==1 for e in range(1,p))
        assert 0 < all_count <= count <= p-1
        actual = int(row["Above"])
        assert 0 <= actual < p
        assert (gcd((p-actual)*(q+actual), combined) == 1) == (actual == 0)
        assert not actual or gcd((p-actual)*(q+actual), all_product) > 1
        answer.append(dict(t=t,b=b,p=p,next_prime=q,distinct_factors=sorted(moduli),
                           genuine_excess=actual,unseen_positive_excesses=count,
                           five_family_factors=sorted(all_primes),
                           unseen_with_five_families=all_count,
                           unseen_with_five_families_and_actual_parity=
                               all_count if actual % 2 == 0 else 0))
    return answer


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this verifier with its assertions enabled.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--catalog", type=Path, default=HERE.parents[1]/"cobertura_36t.json")
    ap.add_argument("--output", type=Path, default=HERE/"counts.json")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    print("Fixed-congruence classes checked:",congruence_controls())
    rows = build(args.catalog)
    if args.write:
        args.output.write_text(json.dumps(rows,indent=2)+"\n",encoding="utf-8")
    else:
        assert rows == json.loads(args.output.read_bytes())
    print("Checked",len(rows),"fixed endpoint configurations. Largest row:",rows[-1])
