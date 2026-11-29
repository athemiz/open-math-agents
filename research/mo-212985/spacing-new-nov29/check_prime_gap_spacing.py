from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, prod


def triangle(n):
    return n * (n + 1) // 2


def triangle_index(total):
    if total < 0:
        return None
    root = isqrt(8 * total + 1)
    return (root - 1) // 2 if root * root == 8 * total + 1 else None


def bareiss(matrix):
    work = [list(row) for row in matrix]
    sign = 1
    previous = 1
    for col in range(len(work) - 1):
        if work[col][col] == 0:
            pivot_row = next(index for index in range(col + 1, len(work)) if work[index][col])
            work[col], work[pivot_row] = work[pivot_row], work[col]
            sign = -sign
        pivot = work[col][col]
        for row in range(col + 1, len(work)):
            for index in range(col + 1, len(work)):
                numerator = pivot * work[row][index] - work[row][col] * work[col][index]
                entry, remainder = divmod(numerator, previous)
                assert remainder == 0
                work[row][index] = entry
            work[row][col] = 0
        previous = pivot
    return sign * work[-1][-1]


def check_determinant(n, divisors):
    m = len(divisors)
    v = m // 2
    rows = [
        [(n // x) ** k for k in range(v, 0, -1)]
        + [x ** k for k in range(m - v)]
        for x in divisors
    ]
    vandermonde = prod(b - a for a, b in combinations(divisors, 2))
    formula = Fraction(n ** (v * (v + 1) // 2) * vandermonde, prod(divisors) ** v)
    assert formula == bareiss(rows) and formula >= 1
    if m == 3:
        assert bareiss(rows) % 2 == 0
    span = divisors[-1] - divisors[0]
    assert span ** (m * (m - 1) // 2) * n ** (v * (v + 1) // 2) >= prod(divisors) ** v
    return formula


def check_hyperbola_controls():
    basis = (2, 3, 5, 7, 11, 13)
    exponents = (1, 6, 4, 3, 2, 2)
    n = prod(p ** exponent for p, exponent in zip(basis, exponents))
    divisors = sorted(
        prod(p ** exponent for p, exponent in zip(basis, selected))
        for selected in product(*(range(e + 1) for e in exponents))
    )
    divisors = [x for x in divisors if x * x > n]
    for m in (2, 3, 4, 5, 11, 21, 41):
        first = min(
            range(len(divisors) - m + 1),
            key=lambda index: Fraction(divisors[index + m - 1] - divisors[index], divisors[index]),
        )
        local = divisors[first:first + m]
        points = [((x + n // x - 1) // 2, (x - n // x - 1) // 2) for x in local]
        assert all(triangle(b) - triangle(t) == n // 2 for b, t in points)
        assert all(b2 > b1 and t2 > t1 for (b1, t1), (b2, t2) in zip(points, points[1:]))
        assert 2 * (points[-1][0] - points[0][0]) == (local[-1] - local[0]) * (
            1 - Fraction(n, local[0] * local[-1])
        )
        determinant = check_determinant(n, local)
        print(f"Synthetic {m}-point hyperbola check, determinant bits {determinant.numerator.bit_length()}")


def prime_sieve(limit):
    sieve = bytearray(b"\1") * (limit + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            start = p * p
            sieve[start::p] = b"\0" * ((limit - start) // p + 1)
    return sieve


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check_genuine_data(sieve, limit):
    certified = []
    mass = 0
    current_prime = 0
    current_hits = []
    for b, prime in enumerate(sieve):
        if prime:
            if current_hits:
                assert trial_prime(current_prime) and trial_prime(b)
                assert all(not trial_prime(cutoff) for cutoff in range(current_prime + 1, b))
                certified.extend((cutoff, t, current_prime, b, mass) for cutoff, t in current_hits)
                if len(current_hits) >= 2:
                    check_determinant(2 * mass, [cutoff + t + 1 for cutoff, t in current_hits])
                current_hits.clear()
            current_prime = b
            mass += b
        elif 4 <= b <= limit:
            total = triangle(b) - mass
            t = triangle_index(total)
            if t is not None:
                assert triangle(t) == total
                current_hits.append((b, t))
    assert not current_hits
    assert len(certified) == 11
    assert len({entry[2] for entry in certified}) == 11
    assert any(row[:2] == (9, 7) for row in certified)
    print(f"Genuine lower prefix check through {limit}: {len(certified)} hits in distinct prime gaps")
    print("Genuine lower cutoffs:", [row[0] for row in certified])


def check_one_prime_controls(sieve):
    small_primes = [n for n, flag in enumerate(sieve[:1501]) if flag]
    examples = {}
    fixtures = 0
    for prev, q, successor in zip(small_primes, small_primes[1:], small_primes[2:]):
        for b in range(max(prev + 1, 4), q):
            for b_next in range(q + 1, successor):
                span = b_next - b
                for t in range(b - 1):
                    model_mass = triangle(b) - triangle(t)
                    t_next = triangle_index(triangle(b_next) - model_mass - q)
                    if t_next is None:
                        continue
                    a = t_next - t
                    h = b - t
                    k = a - span
                    common = gcd(a, span)
                    assert 1 <= k < h
                    assert span * (h - k) == q + k * t + triangle(k)
                    assert span * (h - 1) >= q + t + 1 >= b + t + 2
                    assert common in (1, 2)
                    assert common != 2 or (span // 2 - a // 2) % 2
                    fixtures += 1
                    examples.setdefault(common, (b, t, q, b_next, t_next))
    assert examples.keys() == {1, 2}
    print(f"Synthetic one-crossed-prime controls: {fixtures} cases, gcd 1 and 2 witnesses {examples}")


def check_exponents():
    def alpha(m):
        v = m // 2
        return Fraction(2 * v * (m - v - 1), m * (m - 1))

    assert alpha(3) == alpha(4) == Fraction(1, 3)
    assert alpha(5) == Fraction(2, 5)
    assert alpha(11) == Fraction(5, 11)
    assert Fraction(123, 100) - 2 * alpha(3) == Fraction(169, 300)
    assert Fraction(123, 100) - 2 * alpha(5) == Fraction(43, 100)
    assert Fraction(63, 100) - alpha(11) == Fraction(193, 1100)
    assert Fraction(123, 100) - 2 * (Fraction(321, 1000) - Fraction(38, 1000)) == Fraction(664, 1000)
    for m in range(3, 100, 2):
        assert alpha(m) == Fraction(1, 2) - Fraction(1, 2 * m)
        assert alpha(m) == alpha(m + 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the checker with assertions enabled.")
    check_exponents()
    check_hyperbola_controls()
    genuine_limit = 6_034_392
    sieve = prime_sieve(genuine_limit + 100)
    check_genuine_data(sieve, genuine_limit)
    check_one_prime_controls(sieve)
