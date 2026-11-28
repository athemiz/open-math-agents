"""Verify genuine prime prefixes and their proportional and ordinal descents."""

from argparse import ArgumentParser
from subprocess import check_output

PREFIXES = [
    (7, 11, 9, 0),
    (516, 1327, 564, 144),
    (2904, 8539, 3115, 1618),
    (328777, 1207429, 343101, 90320),
    (171790983, 767241479, 176637805, 88415183),
    (1095997277, 5122568573, 1123993716, 201043052),
    (9075459423, 44467195021, 9284694604, 3823534080),
    (693657303293, 3698556899839, 706985480161, 446322466586),
    (1643184242208, 8895645933511, 1673744414056, 121371164572),
]

EXPECTED_ORDINAL = {
    44_467_195_021: (1_894_541_497, 395_577_890, 570_936_425_936_318, 11_319_215_901_914_077),
    3_698_556_899_839: (
        132_563_927_578, 25_339_821_592, 1_703_165_351_021_303_069, 41_001_755_717_162_720_178
    ),
    8_895_645_933_511: (
        309_101_198_255, 58_158_385_329, 8_472_407_070_030_382_189, 211_128_079_978_603_216_415
    ),
}


def triangle(m):
    return m * (m + 1) // 2


def run_integer(executable, x, *flags):
    return int(check_output([str(executable), str(x), *flags], text=True).strip())


def prime_factors(n):
    divisor = 2
    while divisor * divisor <= n:
        exponent = 0
        while n % divisor == 0:
            n //= divisor
            exponent += 1
        if exponent:
            yield divisor, exponent
        divisor += 1 if divisor == 2 else 2
    if n > 1:
        yield n, 1


def square_mod_prime_power(value, prime, exponent):
    residue = value % (prime**exponent)
    if residue == 0:
        return True
    valuation = 0
    while residue % prime == 0:
        valuation += 1
        residue //= prime
    if valuation % 2:
        return False
    if prime == 2:
        return residue % (2 ** min(3, exponent - valuation)) == 1
    return pow(residue, (prime - 1) // 2, prime) == 1


def is_square_mod(value, modulus):
    return all(
        square_mod_prime_power(value, prime, exponent)
        for prime, exponent in prime_factors(modulus)
    )


def scaled_margins(t, p, b, multiplier, divisor, primesum):
    upper_limit = p * multiplier // divisor
    lower_limit = b * multiplier // divisor
    triangular_floor, remainder = divmod(t * multiplier, divisor)
    triangular_ceil = triangular_floor + (remainder != 0)
    upper_sum = run_integer(primesum, upper_limit, "-d", "-t1")
    lower_sum = run_integer(primesum, lower_limit, "-d", "-t1")
    lower_complement = triangle(lower_limit) - lower_sum
    return (
        upper_limit,
        triangular_floor,
        triangular_ceil,
        lower_limit,
        triangle(triangular_floor) - lower_complement,
        upper_sum - triangle(triangular_ceil),
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", default="primesum")
    parser.add_argument("--primecount", default="primecount")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run the verifier with assertions enabled.")
    for t, p, b, excess in PREFIXES:
        upper_count = run_integer(args.primecount, p, "-t1")
        lower_count = run_integer(args.primecount, b, "-t1")
        value, lower_sum = triangle(t), triangle(b) - triangle(t) - excess
        assert run_integer(args.primesum, p, "-d", "-t1") == value
        assert run_integer(args.primesum, b, "-d", "-t1") == lower_sum
        assert p in [f for f, _ in prime_factors(p)] and 0 <= excess < b
        assert all(b != f for f, _ in prime_factors(b))
        lower_discriminant = 8 * (value + lower_sum) + 1
        moduli = (p, upper_count, lower_count, 2 * t + 1)
        tests = [is_square_mod(lower_discriminant, modulus) for modulus in moduli]
        print(p, t, b, upper_count, lower_count, excess, tests)
        if p == 1327:
            assert upper_count * lower_count * (2*t + 1) == 23_088_583
            assert (14_302_281**2 - lower_discriminant) % 23_088_583 == 0
        if p == 8_895_645_933_511:
            assert (3_301_444_976_401**2 - lower_discriminant) % p == 0
            assert (2*b + 1)**2 % p != lower_discriminant % p
        if p in EXPECTED_ORDINAL:
            upper_count_is_prime = list(prime_factors(upper_count)) == [(upper_count, 1)]
            if p == 44_467_195_021:
                assert upper_count_is_prime
            for multiplier, divisor in ((1, 2), (upper_count, p)):
                result = scaled_margins(t, p, b, multiplier, divisor, args.primesum)
                assert result[-2] > 0 and result[-1] > 0
                if multiplier == upper_count:
                    assert (result[0], *result[-3:]) == EXPECTED_ORDINAL[p]
                print("  scale", multiplier, divisor, "ordinal prime", upper_count_is_prime, result)


if __name__ == "__main__":
    main()
