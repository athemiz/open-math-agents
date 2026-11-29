"""Compare genuine centered primality patterns and the two canonical excesses."""

from math import isqrt


def sieve(limit):
    bits = bytearray([1]) * (limit + 1)
    bits[:2] = bytes(2)
    for q in range(2, isqrt(limit) + 1):
        if bits[q]:
            bits[q*q::q] = bytes((limit - q*q) // q + 1)
    return bits


def triangle(a):
    return a * (a + 1) // 2


def offsets(bits, center, radius):
    return tuple(h for h in range(-radius, radius+1) if bits[center+h])


def main():
    radius = 3
    limit = 3_000_000
    bits = sieve(limit + radius)
    target = tuple(offsets(bits, center, radius) for center in (11, 9, 7))
    assert target == ((0, 2), (-2, 2), (-2, 0))
    lower = lower_sum = upper_sum = 0
    witness = None
    for p in range(2, limit + 1):
        if not bits[p]:
            continue
        upper_sum += p
        while lower_sum < upper_sum:
            lower += 1
            if not bits[lower]:
                lower_sum += lower
        a = (isqrt(1+8*upper_sum)-1)//2
        if triangle(a) < upper_sum:
            a += 1
        if p <= 11 or offsets(bits, p, radius) != target[0]:
            continue
        if offsets(bits, lower, radius) != target[1] or offsets(bits, a, radius) != target[2]:
            continue
        excess_c = lower_sum - upper_sum
        excess_t = triangle(a) - upper_sum
        if min(excess_c, excess_t) <= 0:
            continue
        if excess_c % 3 == excess_t % 3 == 0:
            witness = (p, lower, a, upper_sum, lower_sum, triangle(a), excess_c, excess_t)
            break
    assert witness == (1038251, 296751, 284233, 40394296246, 40394322343,
                       40394341261, 26097, 45015)
    assert lower_sum - lower < upper_sum and triangle(a-1) < upper_sum
    assert 3 < a-4
    print('Prime offsets at p, B, A:', target)
    print('First later positive-excess match modulo 3:', witness)


if __name__ == '__main__':
    main()
