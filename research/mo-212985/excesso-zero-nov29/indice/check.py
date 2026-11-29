"""Check exact prime-sum inputs and finite instances of AjusteDoSalto.md."""

from collections import Counter
from math import gcd, isqrt
from pathlib import Path
from subprocess import check_output
from sys import argv


def is_prime(number):
    if number < 2 or number % 2 == 0:
        return number == 2
    return all(number % factor for factor in range(3, isqrt(number) + 1, 2))


def choose(p, percentages, condition):
    lower, upper = percentages
    first_odd = (lower * p // 100 + 1) | 1
    return next(
        number
        for number in range(first_odd, (upper * p + 99) // 100, 2)
        if condition(number)
    )


def changes(p, shift, modulus, fresh_prime, pre):
    bands = ((23, 24), (76, 79)) if pre else ((124, 128), (265, 270))
    edits = {}
    if shift % 2:
        sign = 1 if shift > 0 else -1
        isolated = choose(
            p,
            (44, 46) if pre else (120, 123),
            lambda number: number % fresh_prime not in (0, abs(shift) % fresh_prime)
            and gcd(number, modulus) == 1
            and (is_prime(number) if sign < 0 else number % 11 == 0),
        )
        edits[isolated] = sign
        shift -= sign * isolated
    prime = choose(
        p,
        bands[shift < 0],
        lambda number: number not in edits
        and number + shift not in edits
        and number % fresh_prime == -shift % fresh_prime
        and gcd(number + shift, modulus) == 1
        and (shift % modulus != 0 or number % modulus == 1)
        and is_prime(number),
    )
    edits[prime] = -1
    edits[prime + shift] = 1
    return edits


def check_instance(p, lower_cut, original, target, modulus):
    shift = target - original
    fresh_prime = next(factor for factor in (7, 13, 17) if shift % factor)
    below = changes(p, shift, modulus, fresh_prime, pre=True)
    above = changes(p, -shift, modulus, fresh_prime, pre=False)
    assert all(lower_cut < number and p < 6 * number < 5 * p for number in below)
    assert all(7 * p < 6 * number < 18 * p for number in above)
    for number, sign in (below | above).items():
        assert number % 2 and gcd(number, modulus) == 1
        assert is_prime(number) == (sign == -1)
    assert sum(number * sign for number, sign in below.items()) == shift
    assert sum(number * sign for number, sign in (below | above).items()) == 0
    assert sum(below.values()) == (1 if shift > 0 else -1) * (shift % 2)
    assert sum((below | above).values()) == 0
    if shift % modulus == 0:
        count_by_class = Counter()
        for number, sign in below.items():
            count_by_class[number % modulus] += sign
        assert all(count == 0 for count in count_by_class.values())
        assert all(number % modulus == 1 for number in below | above)
    print(f"p={p}, M={modulus}, E={original}, e={target}")
    print(f"  below: {sorted(below.items())}")
    print(f"  above: {sorted(above.items())}")


def prime_sum(binary, cut):
    return int(check_output([binary, str(cut), "--deleglise_rivat", "--threads=1"]))


def main():
    binary = Path(argv[1]).resolve()
    for lower_cut, index, p, original, modulus, targets in (
        (663430730, 646460121, 2983842709, 989163265, 30, (0, 2983842708)),
        (
            19124668901030,
            18804014192964,
            106016100865679,
            38766980862476,
            150988,
            (0, 150988),
        ),
    ):
        assert is_prime(p) and not is_prime(lower_cut)
        volume = index * (index + 1) // 2
        assert lower_cut * (lower_cut + 1) // 2 - prime_sum(binary, lower_cut) == volume
        assert prime_sum(binary, p) - volume == original
        for target in targets:
            assert 0 <= target < p
            check_instance(p, lower_cut, original, target, modulus)


if __name__ == "__main__":
    main()
