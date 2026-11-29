"""Verify the example of the sliding 84-prime interval by trial division."""

from itertools import accumulate
from math import isqrt


def triangular(n):
    return n * (n + 1) // 2


def main():
    primes = [0] + [p for p in range(2, 992) if all(p % d for d in range(2, isqrt(p) + 1))]
    prefix = list(accumulate(primes))
    m = 84
    expected = [
        (409, 419, 971, 14697, 72179),
        (419, 421, 977, 15116, 73156),
        (421, 431, 983, 15537, 74139),
        (431, 433, 991, 15968, 75130),
    ]
    values = []
    eligible = []
    for i in range(80, 84):
        lower_prime, upper_prime, last_prime = primes[i], primes[i + 1], primes[i + m]
        low, high = prefix[i], prefix[i + m]
        row = (lower_prime, upper_prime, last_prime, low, high)
        if row != expected[i - 80]:
            raise ArithmeticError(f"prime data disagree at ordinal {i}")
        values.append(high - low)
        if triangular(lower_prime + 1) <= low + high <= triangular(upper_prime - 1):
            eligible.append(i)
        print(i, *row, low + high, triangular(lower_prime) - low - high)

    if eligible != [80, 82]:
        raise ArithmeticError("incorrect set of eligible lower gaps")
    if [b - a for a, b in zip(values, values[1:])] != [558, 562, 560]:
        raise ArithmeticError("incorrect sliding increments")
    if not triangular(416) < prefix[80] + prefix[164] < triangular(417):
        raise ArithmeticError("first relaxed root is outside (416,417)")
    if triangular(423) != prefix[82] + prefix[166]:
        raise ArithmeticError("second root is not 423")
    value = prefix[166]
    discriminant = 8 * value + 1
    if isqrt(discriminant) ** 2 == discriminant:
        raise ArithmeticError("the exact overlap is triangular")
    print("Two eligible lower gaps, one exact lower overlap in this comparison, sliding increments 558,562,560.")


if __name__ == "__main__":
    main()
