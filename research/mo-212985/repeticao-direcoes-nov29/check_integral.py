from fractions import Fraction
from math import gcd, isqrt


def triangle(t):
    return t * (t + 1) // 2


def is_prime(n):
    return n >= 2 and all(n % divisor for divisor in range(2, isqrt(n) + 1))


def prime_prefix(limit):
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = b"\0" * ((limit - p*p) // p + 1)
    sums = [0]
    for n in range(1, limit + 1):
        sums.append(sums[-1] + n * flags[n])
    return sums


def interval(left, right, prefix):
    primes = [p for p in range(left + 1, right + 1) if is_prime(p)]
    assert sum(primes) == prefix[right] - prefix[left]
    return primes


def check_upper(prefix):
    p1, p2 = 3463, 3499
    y, z = 1, 3
    g1, g2 = 2309, 2333
    t1, t2 = [(y * g - 1) // 2 for g in (g1, g2)]
    assert [2*p1 + 1, 2*p2 + 1] == [z*g1, z*g2]
    assert is_prime(p1) and is_prime(p2) and gcd(y, z) == 1
    primes = interval(p1, p2, prefix)
    assert primes == [3467, 3469, 3491, 3499]
    m, d = (g1 + g2) // 2, (g2 - g1) // 2
    count, mass = len(primes), sum(primes)
    assert 2*mass == y*y*m*d == count*z*m
    assert mass == triangle(t2) - triangle(t1)
    assert count % 2 == (d // 2) % 2
    assert p2-p1 == 4*z*z
    excess1, excess2 = prefix[p1] - triangle(t1), prefix[p2] - triangle(t2)
    assert excess1 == excess2 and excess1 >= p2
    print(f"Upper actual interval {p1, p2}: {count} primes, sum {mass}, common excess {excess1}")


def check_lower(prefix):
    b1, b2 = 52352, 54201
    x, v = 41, 43
    g1, g2 = 2435, 2521
    t1, t2 = [(x * g - 1) // 2 for g in (g1, g2)]
    assert [2*b1 + 1, 2*b2 + 1] == [v*g1, v*g2]
    assert not is_prime(b1) and not is_prime(b2) and gcd(x, v) == 1
    primes = interval(b1, b2, prefix)
    m, d = (g1 + g2) // 2, (g2 - g1) // 2
    e = v*v-x*x
    count, mass = len(primes), sum(primes)
    assert (count, mass) == (168, 8950536)
    assert 2*mass == e*m*d == count*v*m
    assert mass == triangle(b2) - triangle(t2) - triangle(b1) + triangle(t1)
    assert count % 2 == 0
    assert b2-b1 == v*v
    excess1 = prefix[b1] - (triangle(b1) - triangle(t1))
    excess2 = prefix[b2] - (triangle(b2) - triangle(t2))
    assert excess1 == excess2 != 0
    print(f"Lower actual interval {b1, b2}: {count} primes, sum {mass}, common mass offset {excess1}")


def check_midpoint(prefix):
    p1, p2 = 5, 29
    primes = interval(p1, p2, prefix)
    midpoint = Fraction(sum(primes), len(primes))
    assert midpoint == Fraction(p1 + p2, 2) == 17
    assert gcd(2*p1 + 1, 2*p2 + 1) == 1
    print(f"Actual physical midpoint control {p1, p2}: mean {midpoint}, no upper direction with z>y")


def check_first_crossings(prefix):
    t1, t2 = 4386, 4422
    p1, p2 = 13159, 13267
    assert Fraction(2*p1 + 1, 2*t1 + 1) == Fraction(2*p2 + 1, 2*t2 + 1) == 3
    assert is_prime(p1) and is_prime(p2)
    for p, t in ((p1, t1), (p2, t2)):
        excess = prefix[p] - triangle(t)
        assert excess == 11855 and 0 <= excess < p
    primes = interval(p1, p2, prefix)
    assert len(primes) == 12
    assert 2*sum(primes) == len(primes)*(p1 + p2 + 1)
    for b, t, excess in ((4689, t1, 1670), (4727, t2, 3193)):
        assert not is_prime(b)
        assert triangle(b) - prefix[b] - triangle(t) == excess
        assert 0 < excess < b
    print(f"Two genuine first upper crossings {p1, p2}: same direction 3 and same excess 11855")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the checker with assertions enabled.")
    prime_sums = prime_prefix(54201)
    check_upper(prime_sums)
    check_lower(prime_sums)
    check_midpoint(prime_sums)
    check_first_crossings(prime_sums)
