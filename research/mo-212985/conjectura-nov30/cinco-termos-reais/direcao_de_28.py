"""Exhaust all primitive directions on the positive branch of the twist seen at 28."""

import argparse
from itertools import product
from math import gcd, isqrt, prod


def symbol(a, p):
    v = pow(a % p, (p-1)//2, p)
    return -1 if v == p-1 else v


def assignments():
    primes = (23, 71, 89)
    requirements = (((1, 3), (2, 10)), ((0, 3), (2, -7)), ((0, 10), (1, 7)))
    result = []
    for indices in product(range(3), repeat=3):
        for common in (1, 7):
            factors = [1, common, common]
            for i, p in zip(indices, primes):
                factors[i] *= p
            if any(d % 8 != 1 for d in factors):
                continue
            if all(symbol(factors[k], p) == symbol(c, p)
                   for i, p in zip(indices, primes) for k, c in requirements[i]):
                result.append(tuple(factors))
    return result


def factors_at(a, b):
    return 2*a*a-b*b, 2*b*b-a*a, 9*b*b-8*a*a


def local_sets():
    factors = (89, 497, 161)
    base = {7: (2, 1), 23: (9, 8), 71: (2, 1), 89: (1, 2)}
    groups = []
    for p, (k, h) in base.items():
        groups.append((p, [r for r in range(p) if (k*r*r-h) % p == 0]))
    for p in (53, 61, 41, 37, 31):
        def allowed(a, b):
            return all(symbol(n*d, p) >= 0 for n, d in zip(factors_at(a, b), factors))
        assert not allowed(0, 1)
        groups.append((p, [r for r in range(p) if allowed(1, r)]))
    return groups


def congruences(groups):
    classes, mod = [0], 1
    for p, residues in groups:
        inv = pow(mod, -1, p)
        classes = [c+mod*((r-c)*inv % p) for c in classes for r in residues]
        mod *= p
    return classes, mod


def basis(c, mod, divisor):
    a, b, h, k = divisor, c*divisor % mod, 0, mod
    while True:
        norm = a*a+b*b
        if h*h+k*k < norm:
            a, b, h, k = h, k, a, b
            continue
        dot = a*h+b*k
        if 2*abs(dot) <= norm:
            if a*k-b*h < 0:
                h, k = -h, -k
            assert a*k-b*h == divisor*mod
            return a, b, h, k
        multiple = (2*dot+norm)//(2*norm)
        h -= multiple*a
        k -= multiple*b


def possibilities(c, mod, height, divisor=1):
    a, b, h, k = basis(c, mod, divisor)
    determinant = divisor*mod
    # j = det((a,b), point)/mod. Extrema on 0 <= x <= y <= height
    # occur at (0,0), (0,height), (height,height).
    extreme = (0, a*height, (a-b)*height)
    for j in range(-(-min(extreme)//determinant), max(extreme)//determinant+1):
        if not j:
            # The reduced basis vector is the only possible positive primitive multiple.
            for x, y in ((a, b), (-a, -b)):
                if 0 < x < y <= height:
                    yield x, y
            continue
        lower, upper = None, None
        for step, offset in ((a, j*h), (b, j*k), (b-a, j*(k-h))):
            # Exactly 1 <= step*i + offset <= height.
            if not step:
                if not 1 <= offset <= height:
                    break
                continue
            lo, hi = 1-offset, height-offset
            if step < 0:
                step, lo, hi = -step, -hi, -lo
            left, right = -(-lo//step), hi//step
            lower = left if lower is None else max(lower, left)
            upper = right if upper is None else min(upper, right)
            if lower > upper:
                break
        else:
            for i in range(lower, upper+1):
                yield i*a+j*h, i*b+j*k


def genuine(a, b):
    if a % 2 == 0 or b % 2 == 0 or gcd(a, b) != 1 or b*b >= 2*a*a:
        return False
    for value, factor in zip(factors_at(a, b), (89, 497, 161)):
        v, remainder = divmod(value, factor)
        if remainder or isqrt(v)**2 != v:
            return False
    return True


def check_small():
    # Compare the lattice loop (including vertical or horizontal basis vectors)
    # against direct enumeration for every residue with a small modulus.
    for mod in (5, 29, 77):
        for c in range(mod):
            expected = {(x, y) for x in range(1, 42) for y in range(x+1, 42)
                        if (y-c*x) % mod == 0 and gcd(x, y) == 1}
            for divisor in (1, 3, 15):
                actual = {z for z in possibilities(c, mod, 41, divisor) if gcd(*z) == 1}
                assert actual == {z for z in expected if z[0] % divisor == 0}, (mod, c)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--height", type=int, default=1_000_000_000)
    args = parser.parse_args()
    check_small()
    assert assignments() == [(89, 497, 161)]
    for p in (3, 5):
        assert not any(all(symbol(n*d, p) >= 0 for n, d in zip(factors_at(1, r), (89, 497, 161)))
                       for r in range(p))
    groups = local_sets()
    classes, mod = congruences(groups)
    assert len(set(classes)) == prod(len(r) for _, r in groups) == len(classes)
    hits = sorted((a, b) for c in classes for a, b in possibilities(c, mod, args.height, 15)
                  if genuine(a, b))
    print(f"height={args.height} modulus={mod} lattices={len(classes)} directions={hits}")
    if args.height == 1_000_000_000:
        assert hits == [(15, 19)]


if __name__ == "__main__":
    main()
