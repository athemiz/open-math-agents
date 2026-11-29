"""Check the normalized two-form filter on genuine triangular and prime-prefix cuts."""

from bisect import bisect_left
from fractions import Fraction
from itertools import accumulate
import json
from math import isqrt


def primes(u):
    mask = bytearray([1]) * (u+1)
    mask[:2] = bytes(2)
    for p in range(2, isqrt(u)+1):
        if mask[p]:
            mask[p*p::p] = bytes((u-p*p)//p+1)
    return [p for p in range(2, u+1) if mask[p]]


def check(x, h, qlo):
    ps = primes(20*x)
    support = set(ps)
    non = [i for i in range(1, 20*x+1) if i not in support]
    prime_sums = list(accumulate(ps))
    other_sums = list(accumulate(non))
    qs = [q for q in primes(2*qlo) if q >= qlo]
    j = len(qs)
    assert j >= 2 and qlo**3 > 2*h
    full = Fraction()
    count = hit = plus = minus = 0
    row = None
    for t in range(x, 2*x):
        tri = t*(t+1)//2
        ec = other_sums[bisect_left(other_sums, tri)] - tri
        ep = prime_sums[bisect_left(prime_sums, tri)] - tri
        if ec + ep > h:
            continue
        count += 1
        hit += (ec==ep==0)
        a, b = ec+ep, ec+2*ep
        def kernel(q, n):
            return Fraction(q*int(n%q==0)-1, q-1)
        weight = (sum(kernel(q, a) for q in qs) / j) * (sum(kernel(q, b) for q in qs) / j)
        assert weight == sum(kernel(q, a)*kernel(r, b) for q in qs for r in qs)/(j*j)
        if a:
            assert sum(a%q==0 for q in qs) <= 2
            assert sum(b%q==0 for q in qs) <= 2
            assert -Fraction(2, j*(qlo-1)) <= weight <= max(Fraction(4, j*j), Fraction(1,(qlo-1)**2))
            plus += weight > 0
            minus += weight < 0
            if row is None and weight < 0:
                row = dict(t=t, ec=ec, ep=ep, weight=str(weight))
        else:
            assert weight == 1
        full += weight
    return dict(start=x, stop=2*x-1, H=h, Q=qlo, primes=qs, pivots=count, exact=hit,
                positive_false=plus, negative_false=minus, signed_total=str(full), example=row)


if __name__ == '__main__':
    results = [check(4,15,5), check(128,70,11), check(2048,630,23), check(8192,1500,31)]
    print(json.dumps(results, indent=2))
