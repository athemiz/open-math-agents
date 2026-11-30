from fractions import Fraction


def terminal_seeds():
    universal = []
    exceptional = []
    for h in range(1, 6):
        for r in range(h + 1, 67 // h + 1, 2):
            numerator = h * h + r * r - 293
            denominator = h * r - 34
            if denominator == 0:
                if numerator == 0:
                    universal.append((h, r))
                continue
            n, remainder = divmod(numerator, denominator)
            if remainder == 0 and n >= 122 and n % 4 == 2:
                exceptional.append((n, h, r))
    return universal, sorted(exceptional)


def enclose_exp(argument, terms=60):
    assert 0 < argument < terms + 2
    term = Fraction(1)
    total = term
    for index in range(1, terms + 1):
        term *= argument / index
        total += term
    tail = term * argument / (terms + 1) / (1 - argument / (terms + 2))
    return total, total + tail


def scaled_exp(argument, scale):
    lower, upper = enclose_exp(argument)
    return (scale * lower).__floor__(), (scale * upper).__ceil__()


SCALE = 10**40
EXP_ONE_LOWER, EXP_ONE_UPPER = scaled_exp(Fraction(1), SCALE)
EXP_EDGE_LOWER, _ = scaled_exp(Fraction(1499, 1000), SCALE)
_, EXP_EDGE_UPPER = scaled_exp(Fraction(152, 100), SCALE)


def integer_height_bounds(n):
    quotient = (n - 2) // 4
    below = EXP_ONE_LOWER**quotient * EXP_EDGE_LOWER
    above = EXP_ONE_UPPER**quotient * EXP_EDGE_UPPER
    denominator = SCALE ** (quotient + 1)
    return below // denominator, -(-above // denominator)


def refined_height_bounds(n, cutoff, h, j):
    quotient = (n - 2) // 4
    reciprocal = Fraction(cutoff * (cutoff + 1), h * j)
    assert reciprocal == quotient + 1 + Fraction(56 - 34 * quotient, h * j)
    coarse_lower = quotient + Fraction(1499, 1000)
    coarse_upper = quotient + Fraction(152, 100)
    error = Fraction(101, 100) / coarse_lower**2
    low = reciprocal + Fraction(1, 2) + Fraction(1, 4) / coarse_upper - error - quotient
    high = reciprocal + Fraction(1, 2) + Fraction(1, 4) / coarse_lower + error - quotient
    lower_factor, _ = scaled_exp(low, SCALE)
    _, upper_factor = scaled_exp(high, SCALE)
    denominator = SCALE ** (quotient + 1)
    below = EXP_ONE_LOWER**quotient * lower_factor
    above = EXP_ONE_UPPER**quotient * upper_factor
    return below // denominator, -(-above // denominator)


def bracket_ray(n, h, root, low, high):
    distance = 0
    x, y = h, root
    previous = 0
    while True:
        assert 0 < x < y
        assert (x + y) % 2 == 1
        assert x * x + y * y - 293 == n * (x * y - 34)
        cutoff = (x + y - 1) // 2
        if cutoff >= high:
            return distance, previous, cutoff
        assert cutoff <= low, (n, h, root, cutoff, low, high)
        previous = cutoff
        x, y = y, n * y - x
        distance += 1


def small_indices():
    found = []
    for n in range(122, 2048, 4):
        low, high = integer_height_bounds(n)
        for direction, first_index, root in ((1, 0, 17), (-1, 1, 2 * n - 17)):
            x, y = 2, root
            for index in range(first_index, 61):
                cutoff = (x + y - 1) // 2
                if cutoff >= high:
                    break
                if low < cutoff:
                    tight_low, tight_high = refined_height_bounds(n, cutoff, x, y)
                    assert cutoff <= tight_low or cutoff >= tight_high
                    found.append((n, direction * index))
                x, y = y, n * y - x
    return found


def main():
    universal, exceptional = terminal_seeds()
    assert universal == [(2, 17)]
    assert exceptional == [(134, 1, 52), (138, 1, 50), (218, 1, 40), (502, 1, 36)]
    for n, h, r in exceptional:
        low, high = integer_height_bounds(n)
        for root in (r, n * h - r):
            distance, previous, cutoff = bracket_ray(n, h, root, low, high)
            assert previous <= low < high <= cutoff
            print(n, h, root, distance, previous, cutoff)
    candidates = small_indices()
    assert candidates == [(274, 12), (502, 20), (1162, 41), (1218, -43), (1462, 50)]
    print("The refined interval rejects all five small indices:", candidates)


if __name__ == "__main__":
    main()
