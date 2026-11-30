"""Check the unique quadratic cover and bounds from a 2-isogeny descent."""

from fractions import Fraction
from itertools import product


ONE = (1, 0)
ZERO = (0, 0)
ROOT = (0, 1)
UNIT = (1, 1)
DELTA = (665, 511)
PRIME_71 = (11, -5)
PRIME_23 = (5, -1)
PRIMES = {
    "sqrt2": ROOT,
    "3": (3, 0),
    "7+": (3, 1),
    "7-": (3, -1),
    "23+": (5, 1),
    "23-": PRIME_23,
    "71-": PRIME_71,
    "89+": (19, 15),
    "89-": (19, -15),
    "5": (5, 0),
}


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def scale(n, x):
    return n * x[0], n * x[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a * c + 2 * b * d, a * d + b * c


def square(x):
    return mul(x, x)


def norm(x):
    return x[0] ** 2 - 2 * x[1] ** 2


def conjugate(x):
    return x[0], -x[1]


def divide(x, y):
    a, b = mul(x, conjugate(y))
    return Fraction(a, norm(y)), Fraction(b, norm(y))


def exact_divide(x, y):
    a, b = mul(x, conjugate(y))
    n = norm(y)
    assert a % n == b % n == 0
    return a // n, b // n


def multiply(values):
    out = ONE
    for value in values:
        out = mul(out, value)
    return out


def real_sign(x):
    a, b = x
    if a * b >= 0:
        return (a + b > 0) - (a + b < 0)
    return ((a > 0) - (a < 0)) * ((norm(x) > 0) - (norm(x) < 0))


def evaluate(x, s, p):
    return (x[0] + x[1] * s) % p


def cover(third_sign):
    assert norm((19, 15)) == -89
    assert (15, 19) == multiply((UNIT, PRIMES["7+"], PRIME_71))
    assert (19, 10) == multiply((square(UNIT), PRIMES["7-"], PRIME_23))
    assert DELTA == mul((15, 19), (19, 10))
    s71 = 11 * pow(5, -1, 71) % 71
    assert s71 * s71 % 71 == 2
    at_complement = evaluate(DELTA, -s71, 71)
    expected = -14 * s71 * pow(3, -1, 71) % 71
    assert expected != 0
    assert pow(at_complement * pow(expected, -1, 71) % 71, 35, 71) == 1
    assert pow(23, 35, 71) == 70

    a = [-30, 38, -15]
    b = [38, -60, 19]
    first = [(x, y) for x, y in zip(a, b)]
    second = [(3*y, third_sign*2*x) for x, y in zip(a, b)]
    delta = mul((15, 19), (19, 10*third_sign))
    f = [ZERO] * 5
    for i, p in enumerate(first):
        for j, q in enumerate(second):
            f[i+j] = add(f[i+j], mul(p, q))
    for t in (Fraction(30, 19), Fraction(19, 15)):
        c = 2 - t*t
        assert sum(a[i]*t**i for i in range(3)) ** 2 == (15*c)**2
        assert sum(b[i]*t**i for i in range(3)) ** 2 == (19*c)**2
        value = ZERO
        for coeff in reversed(f):
            value = add(scale(t, value), coeff)
        assert value == scale(3*c*c, delta)

    r, s, t, u, v = f
    I = add(add(scale(12, mul(v, r)), scale(-3, mul(u, s))), square(t))
    J = ZERO
    for coeff, factors in (
        (72, (v, t, r)), (9, (u, t, s)), (-27, (v, s, s)),
        (-27, (u, u, r)), (-2, (t, t, t)),
    ):
        J = add(J, scale(coeff, multiply(factors)))
    if third_sign == 1:
        expected = (3865448, -10738087808, Fraction(14526784, 15), 26352, 1645056, 96, 8, 1)
    else:
        expected = (6907112, -12813516544, Fraction(82881856, 36015), 47088, 1963008, 192, 16, 49)
    i, j, j_invariant, short_a, short_b, root, base_a, base_b = expected
    assert I == (i, 0) and J == (0, j)
    cube = multiply((I, I, I))
    disc = add(scale(4, cube), scale(-1, square(J)))
    assert disc != ZERO and divide(scale(6912, cube), disc) == (j_invariant, 0)
    # The rational twist by sqrt(2) and then division by the rational twist 89
    # give the short model with the stated rational 2-torsion root.
    assert -27 * I[0] * 2 == -short_a * 89**2
    assert -27 * J[1] * 4 == short_b * 89**3
    assert root**3 - short_a*root + short_b == 0
    assert 3*root == base_a*36 and 3*root**2 - short_a == base_b*36**2
    # Use a square-equivalent integral representative of 89*sqrt(2)*3*delta.
    if third_sign == 1:
        mu = multiply(((89*3*7, 0), ROOT, UNIT, PRIME_71, PRIME_23))
        rescaling = UNIT
        multiplier = 21
    else:
        mu = multiply(((89*3, 0), ROOT, UNIT, PRIME_71, PRIMES["23+"]))
        rescaling = exact_divide(PRIMES["7+"], UNIT)
        multiplier = 3
    assert mul(mu, square(rescaling)) == multiply(((89*3, 0), ROOT, delta))
    assert norm(mu) == 89**2 * multiplier**2 * 3266
    return mu, base_a, base_b


def split_test(prime, generator, mu, a_coefficient, b_coefficient):
    root = -generator[0] * pow(generator[1], -1, prime) % prime
    residue = {n*n % prime for n in range(1, prime)}
    delta = evaluate(exact_divide(mu, generator), root, prime)
    assert delta != 0
    a_local = a_coefficient * delta % prime
    b_local = b_coefficient * delta**2 % prime
    assert b_local != 0
    roots = [z for z in range(1, prime) if (z*z+a_local*z+b_local) % prime == 0]

    def survives(d, supported):
        d_unit = exact_divide(d, generator) if supported else d
        unit = evaluate(d_unit, root, prime)
        assert unit != 0
        inverse = pow(unit, -1, prime)
        if supported:
            return any(z * inverse % prime in residue for z in roots)
        return unit in residue or b_local * inverse % prime in residue

    return survives


def small_prime_test(prime, power, a):
    if prime == 2:
        mod_a = 2 ** ((power + 1) // 2)
        mod_b = 2 ** (power // 2)
        nonunit = lambda t: t[0] % 2 == 0
    else:
        mod_a = mod_b = prime**power
        nonunit = lambda t: t[0] % prime == t[1] % prime == 0

    def reduce(t):
        return t[0] % mod_a, t[1] % mod_b

    elements = list(product(range(mod_a), range(mod_b)))
    squares = {reduce(square(t)) for t in elements}
    charts = [{reduce(square(t)) for t in elements},
              {reduce(square(t)) for t in elements if nonunit(t)}]
    values = [[(reduce(mul(a, t)), reduce(square(t))) for t in chart] for chart in charts]

    def survives(d, c):
        for chart, (first, last) in zip(values, ((d, c), (c, d))):
            for middle, fourth in chart:
                if reduce(add(add(mul(first, fourth), middle), last)) in squares:
                    return True
        return False

    return survives


def split_mod_test(prime, power, generator, a):
    root = -generator[0] * pow(generator[1], -1, prime) % prime
    modulus = prime
    for _ in range(1, power):
        correction = -(root**2-2) // modulus * pow(2*root, -1, prime) % prime
        root += correction * modulus
        modulus *= prime
    assert (root**2-2) % modulus == 0
    a_value = evaluate(a, root, modulus)
    squares = {i*i % modulus for i in range(modulus)}
    charts = [squares, {i*i % modulus for i in range(0, modulus, prime)}]
    values = [[(a_value*i % modulus, i*i % modulus) for i in chart] for chart in charts]

    def survives(d, c):
        dt, ct = evaluate(d, root, modulus), evaluate(c, root, modulus)
        return any((first*fourth + middle + last) % modulus in squares
                   for chart, (first, last) in zip(values, ((dt, ct), (ct, dt)))
                   for middle, fourth in chart)

    return survives


def local_upper(mu, a_coefficient, b_coefficient, support, seven_in_mu):
    a = scale(a_coefficient, mu)
    b = scale(b_coefficient, square(mu))
    candidates = []
    for flags in product((False, True), repeat=2+len(support)):
        generators = [name for flag, name in zip(flags[2:], support) if flag]
        d = multiply(PRIMES[name] for name in generators)
        d = scale(-1 if flags[0] else 1, mul(UNIT, d) if flags[1] else d)
        c = exact_divide(b, d)
        if any(real_sign(x) < 0 and real_sign(y) < 0
               for x, y in ((d, a), (conjugate(d), conjugate(a)))):
            continue
        candidates.append((flags, generators, d, c))
    split = [name for name in support if name not in ("sqrt2", "3", "5")]
    for name in split:
        if not seven_in_mu and name in ("7+", "7-"):
            continue
        generator = PRIMES[name]
        test = split_test(abs(norm(generator)), generator, mu, a_coefficient, b_coefficient)
        candidates = [row for row in candidates if test(row[2], name in row[1])]
    print(f"after split odd primes and real places: {len(candidates)}")
    if not seven_in_mu:
        for name in ("7+", "7-"):
            test = split_mod_test(7, 3, PRIMES[name], a)
            candidates = [r for r in candidates if test(r[2], r[3])]
        print(f"after local tests at 7: {len(candidates)}")
    for prime, power in ((2, 15), (3, 4), (5, 3)):
        test = small_prime_test(prime, power, a)
        candidates = [r for r in candidates if test(r[2], r[3])]
        print(f"after local test at {prime}: {len(candidates)}")
    return candidates


def run(third_sign):
    mu, base_a, base_b = cover(third_sign)
    print(f"third sign={third_sign}, mu={mu}, coefficients={(base_a, base_b)}")
    seven = ("7+", "7-")
    if third_sign == 1:
        support = ("sqrt2", "3", "23-", "71-", "89+", "89-", *seven)
        first = second = support
    else:
        support = ("sqrt2", "3", "23+", "71-", "89+", "89-")
        first, second = (*support, *seven), support
    results = [local_upper(mu, base_a, base_b, first, third_sign == 1),
               local_upper(mu, -2*base_a, base_a**2-4*base_b,
                           (*second, "5"), third_sign == 1)]
    for side, candidates in enumerate(results, 1):
        print(f"side {side}: {len(candidates)} remaining square classes")
        if len(candidates) <= 8:
            for flags, generators, _, _ in candidates:
                print(int(flags[0]), int(flags[1]), " ".join(generators))
    size = len(results[0]) * len(results[1])
    print(f"rank upper bound: {size.bit_length()-3}")


if __name__ == "__main__":
    for sign in (1, -1):
        run(sign)
