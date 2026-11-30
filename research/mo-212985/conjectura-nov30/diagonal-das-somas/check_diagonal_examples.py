from fractions import Fraction
from math import factorial, isqrt


def primes_through(limit):
    primes = []
    for number in range(2, limit + 1):
        if all(number % divisor for divisor in primes if divisor <= isqrt(number)):
            primes.append(number)
    return primes


def squarefree_part(number):
    result = 1
    for divisor in primes_through(isqrt(number)):
        odd_exponent = False
        while number % divisor == 0:
            number //= divisor
            odd_exponent = not odd_exponent
        if odd_exponent:
            result *= divisor
    return result * number


def triangular(index):
    return index * (index + 1) // 2


def near_diagonal(p, cutoff, triangular_index):
    primes = primes_through(1361)
    rank = primes.index(p)
    neighbors = primes[rank - 1 : rank + 2]
    prefix = sum(prime for prime in primes if prime <= p)
    lower_prime_sum = sum(prime for prime in primes if prime <= cutoff)
    lower_complement = triangular(cutoff) - lower_prime_sum
    previous_complement = triangular(cutoff - 1) - sum(
        prime for prime in primes if prime < cutoff
    )
    upper_radicand = 8 * prefix + 1
    lower_radicand = upper_radicand + 8 * lower_prime_sum

    assert cutoff not in primes
    assert prefix == triangular(triangular_index)
    assert previous_complement == lower_complement - cutoff < prefix <= lower_complement
    assert upper_radicand == (2 * triangular_index + 1) ** 2
    assert (2 * cutoff + 1) ** 2 - lower_radicand == 8 * (lower_complement - prefix)

    offsets = (-p, 0, neighbors[-1])
    classes = [
        (squarefree_part(upper_radicand + 8 * offset),
         squarefree_part(lower_radicand + 8 * offset))
        for offset in offsets
    ]
    return prefix, lower_prime_sum, lower_complement, neighbors, classes


def check_bounds():
    threshold = Fraction("31.4")
    assert 31**23 > (5000 * factorial(16))**2
    assert Fraction("1.02") * threshold / (4 * (threshold - 1)) < Fraction(".27")
    assert 4 * threshold / (Fraction("1.02") * (threshold + 1)) > 3
    assert Fraction(".95") + Fraction(".7875") / threshold + Fraction(".33125") / threshold**2 < 1
    assert factorial(9) / threshold**6 < Fraction(".001")
    assert (2 - Fraction("1.001") / threshold) * Fraction("1.04") > Fraction("2.023")
    assert Fraction("1.041") / threshold**2 < Fraction(".02")
    assert Fraction("1.08") * Fraction(".562") < Fraction(".61") < Fraction(2, 3)
    error = Fraction("2.082")
    assert error / (1 - error / threshold**3) < Fraction("2.1")
    assert Fraction("2.1") * Fraction("1.08")**2 < Fraction("2.45")
    assert Fraction("4.9") + Fraction("1.1") * Fraction(".003") / threshold < 5
    assert 5 / threshold < Fraction(".4")


def check_reflected_bounds():
    threshold = Fraction("31.4")
    assert 8**31 > 3**31 * 5000 * 32**6
    assert Fraction(".95") + Fraction(".7875") / 30 + Fraction(".33125") / 30**2 < 1
    assert Fraction(factorial(9), 30**6) < Fraction(".001")
    assert threshold - Fraction("1.52") > Fraction(".95") * threshold
    lower_coefficient = 2 - Fraction("1.001") / (Fraction(".95") * threshold)
    lower_error = Fraction("2.02") / (Fraction(".95") * (1 - 1 / threshold)**2)
    assert lower_error + Fraction(".003") < Fraction("1.2") * lower_coefficient
    exponent = Fraction("2.24")
    assert exponent / (1 - exponent / threshold**3) < Fraction("2.25")
    assert 2 * Fraction("2.25") * Fraction("1.05") == Fraction("4.725")
    assert Fraction(16, 25)**2 < Fraction(".42") < 2 / Fraction("4.725")


def check_small_reflection():
    primes = primes_through(13)
    prime_sums = {
        prime: sum(smaller for smaller in primes if smaller <= prime)
        for prime in primes
    }
    total = triangular(9)
    assert total - prime_sums[11] == prime_sums[7] == 17
    assert total - prime_sums[7] == prime_sums[11] == 28
    assert prime_sums[2] < total - prime_sums[13] == 4 < prime_sums[3]


assert near_diagonal(11, 9, 7) == (
    28, 17, 28, [7, 11, 13], [(137, 273), (1, 1), (329, 465)]
)
assert near_diagonal(1327, 564, 516) == (
    133386, 25800, 133530, [1321, 1327, 1361],
    [(1056473, 1262873), (1, 1273489), (1077977, 1284377)]
)

check_bounds()
check_reflected_bounds()
check_small_reflection()
print("Conferidos os exemplos genuínos e as margens racionais na fronteira analítica.")
