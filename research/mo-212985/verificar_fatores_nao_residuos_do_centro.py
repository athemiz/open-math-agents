"""Exact checks of the factor/character condition at prime-prefix hits."""

from math import gcd, isqrt


def factor(n):
    assert n > 0
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            out.append((p, e))
        p += 1 if p == 2 else 2
    if n > 1:
        out.append((n, 1))
    return out


def witnesses(value, modulus):
    return tuple(r for r, e in factor(value)
                 if r != modulus and e % 2 and pow(r, (modulus-1)//2, modulus) == modulus-1)


def sieve(limit):
    flags = bytearray(b"\1") * (limit+1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return flags


def check(p, roots, values):
    center = 2*p+1
    forbidden = 1
    rows = []
    for ell, f in factor(center):
        if ell % 4 != 3:
            continue
        row = tuple(witnesses(value, ell) for value in values)
        for root, value, options in zip(roots, values, row):
            assert root*root == center*center-4*value
            if not options:
                assert root % ell**f == 0
            if ell % 8 == 7:
                assert 2 not in options
        if not any(row):
            forbidden *= ell**f
        rows.append((ell, f, row))
    assert all(root % forbidden == 0 for root in roots)
    if len(roots) == 2:
        assert (roots[1]-roots[0])//2 % forbidden == 0
        assert gcd(roots[0], roots[1]) % forbidden == 0
    return forbidden, rows


if __name__ == "__main__":
    total = 0
    seen = []
    for p, is_prime in enumerate(sieve(1_207_429)):
        if not is_prime:
            continue
        total += p
        root = isqrt(8*total+1)
        if root*root != 8*total+1:
            continue
        if p == 11:
            b = 9
            prime_sum_at_b = sum(q for q, flag in enumerate(sieve(b)) if flag)
            assert b*(b+1)//2-prime_sum_at_b == total and prime_sum_at_b == 17
            roots = (root, 2*b+1)
            values = (p*(p+1)-2*total, p*(p+1)-2*(total+prime_sum_at_b))
        else:
            roots = (root,)
            values = (p*(p+1)-2*total,)
        result = check(p, roots, values)
        if p == 5:
            assert result == (1, [(11, 1, ((2,),))])
        if p == 11:
            assert result == (1, [(23, 1, ((19,), (7,)))])
        print(p, total, roots, values, result)
        seen.append(p)
    assert seen == [5, 11, 1327, 8539, 1207429]
