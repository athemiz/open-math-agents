"""Certify the norm-generator orbits at the genuine upper crossings 28 and 133386."""

from fractions import Fraction
from math import isqrt


MODULUS = 79


def prime(n):
    return n >= 2 and all(n % divisor for divisor in range(2, isqrt(n) + 1))


def multiply(first, second, d):
    a, b = first
    c, e = second
    return a * c + d * b * e, a * e + b * c


def norm(element, d):
    a, b = element
    return a * a - d * b * b


def divide(first, second, d):
    a, b = multiply(first, (second[0], -second[1]), d)
    divisor = norm(second, d)
    return a / divisor, b / divisor


def quotient_path(d, h, denominator):
    """Return multipliers relating each visited lattice to the initial lattice."""
    root_floor = isqrt(d)
    assert root_floor * root_floor < d
    multiplier = (Fraction(1), Fraction(0))
    states = {}
    while (h, denominator) not in states:
        states[h, denominator] = multiplier
        shift = (h + root_floor + (denominator < 0)) // denominator
        difference = (Fraction(h - shift * denominator, denominator),
                      Fraction(1, denominator))
        multiplier = multiply(multiplier, difference, d)
        h = shift * denominator - h
        denominator, remainder = divmod(d - h * h, denominator)
        assert remainder == 0 and denominator
    return states, set(list(states)[list(states).index((h, denominator)):])


def fundamental_units(d):
    """Find the least positive norm-one unit, and the norm-minus-one unit if present."""
    assert d > 64
    root_floor = isqrt(d)
    h, denominator = 0, 1
    numerator_before, numerator = 0, 1
    divisor_before, divisor = 1, 0
    units = {}
    while True:
        shift = (h + root_floor) // denominator
        numerator_before, numerator = numerator, shift * numerator + numerator_before
        divisor_before, divisor = divisor, shift * divisor + divisor_before
        if 1 in units and divisor > units[1][1]:
            return units
        pell = numerator * numerator - d * divisor * divisor
        if abs(pell) == 1:
            candidate = (2 * numerator, 2 * divisor)
            sign = pell
        elif abs(pell) == 4 and numerator % 2 == divisor % 2 == 1:
            candidate = (numerator, divisor)
            sign = pell // 4
        else:
            candidate = None
        if candidate is not None and (sign not in units or candidate[1] < units[sign][1]):
            assert candidate[0]**2 - d * candidate[1]**2 == 4 * sign
            units[sign] = candidate
        h = shift * denominator - h
        denominator, remainder = divmod(d - h * h, denominator)
        assert remainder == 0 and denominator > 0


def generators(d, step, signed_norm):
    """One generator of the prescribed norm for each suitable ideal of norm 2*step."""
    assert d % 8 == 1 and prime(step)
    assert abs(signed_norm) == 2 * step and d % step
    units = fundamental_units(d)
    base_path, base_cycle = quotient_path(d, 1, 2)
    generators_by_root = {}
    for b in range(4 * step):
        if (b * b - d) % (8 * step):
            continue
        path, cycle = quotient_path(d, b, 4 * step)
        common = cycle & base_cycle
        if not common:
            continue
        anchor = min(common)
        scale = tuple(2 * step * entry for entry in path[anchor])
        generator = divide(scale, base_path[anchor], d)
        if norm(generator, d) != signed_norm:
            if -1 not in units:
                continue
            negative_unit = tuple(Fraction(entry, 2) for entry in units[-1])
            generator = multiply(generator, negative_unit, d)
        assert norm(generator, d) == signed_norm
        x, y = (int(2 * entry) for entry in generator)
        assert (Fraction(x, 2), Fraction(y, 2)) == generator and x % 2 == y % 2
        generators_by_root[b] = x, y
    return units[1], generators_by_root


def basis_residue(trace_coefficient, modulus):
    x, y = trace_coefficient
    return (x - y) // 2 % modulus, y % modulus


def residue_product(first, second, d, modulus):
    a, b = first
    c, e = second
    return (a * c + ((d - 1) // 4) * b * e) % modulus, (a * e + b * c + b * e) % modulus


def residues(d, step, signed_norm, modulus):
    unit, global_generators = generators(d, step, signed_norm)
    unit_reduction = basis_residue(unit, modulus)
    start = (1, 0)
    item = start
    powers = []
    while not powers or item != start:
        powers.append(item)
        item = residue_product(item, unit_reduction, d, modulus)
    gen_reductions = {b: basis_residue(generator, modulus)
                      for b, generator in global_generators.items()}
    possible = set()
    coefficient_one = set()
    for label, generator in gen_reductions.items():
        for item in powers:
            a, b = residue_product(generator, item, d, modulus)
            for sign in (1, -1):
                value = sign * a % modulus, sign * b % modulus
                possible.add(value)
                if value[1] == 1:
                    coefficient_one.add((label, sign))
    return len(powers), unit_reduction, gen_reductions, possible, coefficient_one


def traces_for_coefficient_one(orbit, modulus):
    return {(2 * a + b) % modulus for a, b in orbit if b == 1}


def check_genuine_witness():
    B, t, p, q = 564, 516, 1327, 1361
    primes = [n for n in range(2, q + 1) if prime(n)]
    assert primes[-2:] == [p, q]
    Y = sum(primes[:-1])
    U = sum(n for n in primes if n <= B)
    C_previous = (B - 1) * B // 2 - sum(n for n in primes if n < B)
    assert Y == t * (t + 1) // 2 == 133386
    assert U == 25800 and C_previous < Y < B * (B + 1) // 2 - U == 133530
    predecessor = 8 * (Y - p + U) + 1
    d = 8 * (Y + q + U) + 1
    first_successor = 8 * (Y + q) + 1
    assert first_successor == 1077977 and prime(first_successor)
    assert (2 * t + 1)**2 - first_successor == -8 * q
    assert d == 97 * 13241 and prime(97) and prime(13241)
    assert predecessor == 1262873 == 19 * 66467 and prime(66467)
    assert pow(predecessor, (p - 1) // 2, p) == p - 1
    assert prime(MODULUS)
    assert (d - 8 * q) % MODULUS == (predecessor + 8 * p) % MODULUS == 9

    order, unit, orbit_inputs, orbit, _ = residues(d, q, -2 * q, MODULUS)
    assert order == 16 and unit == (78, 27)
    assert orbit_inputs == {879: (47, 35), 1843: (45, 70), 3601: (43, 70), 4565: (47, 39)}
    coefficients = sorted({b for _, b in orbit})
    assert coefficients == [2, 8, 9, 21, 33, 35, 37, 39, 40, 42, 44, 46, 58, 70, 71, 77]
    assert len(orbit) == 32 and 1 not in coefficients
    print("B=564: same local traces 3 and -3; no global successor norm with coefficient 1 mod 79")

    order, unit, _, orbit, qualifiers = residues(d, q, -2 * q, 13)
    assert order == 1 and unit == (1, 0)
    assert traces_for_coefficient_one(orbit, 13) == {3, 10}
    assert qualifiers == {(879, -1), (4565, -1)}
    order, _, _, orbit, qualifiers = residues(d, q, -2 * q, 31)
    assert order == 15 and traces_for_coefficient_one(orbit, 31) == {3, 28}
    assert qualifiers == {(label, 1) for label in orbit_inputs}
    modulus = 13 * 31
    trace_square = (d - 8 * q) % modulus
    assert trace_square == (predecessor + 8 * p) % modulus == 9
    assert [z for z in range(modulus) if z * z % modulus == trace_square] == [3, 127, 276, 400]
    order, _, _, orbit, qualifiers = residues(d, q, -2 * q, modulus)
    assert order == 15 and not qualifiers and len(orbit) == 120
    print("B=564: coefficient 1 occurs globally modulo 13 and modulo 31, but not modulo 403")

def check_known_overlap():
    for d, step, target, expected in (
        (137, 11, 22, 15), (273, 11, 22, 19), (329, 13, -26, 15), (465, 13, -26, 19),
    ):
        assert expected**2 - d == 4 * target
        for modulus in (MODULUS, 403):
            order, _, _, orbit, _ = residues(d, step, target, modulus)
            traces = traces_for_coefficient_one(orbit, modulus)
            local_traces = {z for z in range(modulus) if (z*z - expected**2) % modulus == 0}
            assert traces == local_traces
            print("Known 28:", d, "modulus", modulus, "order", order, "traces", sorted(traces))


if __name__ == "__main__":
    check_genuine_witness()
    check_known_overlap()
