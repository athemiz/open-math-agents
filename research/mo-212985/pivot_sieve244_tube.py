"""Exact sparse candidates from one lower prime-sum checkpoint."""

from fractions import Fraction
from math import isqrt


def triangle(n):
    return n * (n + 1) // 2


def ceil_div(n, d):
    return -(-n // d)


def floor_sum(n, modulus, step, start):
    """Sum floor((step*r + start)/modulus) for 0 <= r < n."""
    total = 0
    while True:
        step_whole, step = divmod(step, modulus)
        start_whole, start = divmod(start, modulus)
        total += n * (n - 1) // 2 * step_whole + n * start_whole
        top = step * n + start
        if top < modulus:
            return total
        n, start = divmod(top, modulus)
        modulus, step = step, modulus


def residues_below(n, modulus, step, start, limit):
    return n + floor_sum(n, modulus, step, start) - floor_sum(
        n, modulus, step, start + modulus - limit
    )


def candidate_ranks(base, prime_sum, radius, first_rank=1):
    """Yield the candidate nonprime ranks in `[first_rank, radius]`."""
    if (base < 4 or not 0 <= first_rank <= radius or radius < 1
            or not 0 <= prime_sum < triangle(base)):
        raise ValueError("require a nonprime checkpoint >= 4 and positive radius")
    discriminant = 8 * (triangle(base) - prime_sum) + 1
    scale = base**4
    scaled_root = isqrt(discriminant * scale * scale)
    intercept = (scaled_root - scale) // 2
    slope = isqrt((2 * base * scale) ** 2 // discriminant)
    slope_lower = Fraction(slope, scale)
    slope_upper = Fraction(slope + 1, scale)
    slope_square_error = max(abs(slope_lower**2 - 1), abs(slope_upper**2 - 1))
    log2_floor = (2 * radius).bit_length() - 1
    prime_bound = min(radius, ceil_div(8 * radius, log2_floor))

    mass_error = (Fraction(radius, 2) + radius**2 * slope_square_error / 2
                  + radius * prime_bound)
    phase_error = mass_error / Fraction(scaled_root, 2 * scale)
    scaled_error = phase_error * scale + radius + 1
    residue_radius = ceil_div(scaled_error.numerator, scaled_error.denominator)
    if 2 * residue_radius + 1 >= scale:
        yield from range(first_rank, radius + 1)
        return

    def count(n):
        low = residues_below(n, scale, slope, intercept, residue_radius + 1)
        far = residues_below(n, scale, slope, intercept, scale - residue_radius)
        return low + n - far

    before = count(first_rank)
    through = count(radius + 1)
    if before == through:
        return

    drift = slope - scale
    if drift > 0:
        first_level = ceil_div(intercept + drift * first_rank - residue_radius, scale)
        last_level = (intercept + drift * radius + residue_radius) // scale
        if last_level - first_level + 1 <= (through - before) * radius.bit_length() * scale.bit_length():
            for level in range(first_level, last_level + 1):
                target = level * scale - intercept
                lower = max(first_rank, ceil_div(target - residue_radius, drift))
                upper = min(radius, (target + residue_radius) // drift)
                yield from range(lower, upper + 1)
            return

    for rank_number in range(before + 1, through + 1):
        left, right = first_rank, radius
        while left < right:
            middle = (left + right) // 2
            if count(middle + 1) >= rank_number:
                right = middle
            else:
                left = middle + 1
        yield left


def first_at_least(lower, upper, target, value):
    """Invert a nondecreasing integer function on a bracket."""
    while lower < upper:
        middle = (lower + upper) // 2
        if value(middle) >= target:
            upper = middle
        else:
            lower = middle + 1
    return lower


def search(base, stop, prime_sum, prime_count):
    """Yield exact triples (t, B, p) for the nonprime cut in (base, stop]."""
    if stop <= base:
        raise ValueError("require stop > base")
    start_sum = prime_sum(base)
    base_rank = base - prime_count(base)
    if base_rank == base - 1 - prime_count(base - 1):
        raise ValueError("base must be nonprime")
    last_rank = stop - prime_count(stop) - base_rank
    if not last_rank:
        return

    def lower_count(index):
        return index - prime_count(index)

    for relative in candidate_ranks(base, start_sum, last_rank):
        lower = first_at_least(base + 1, stop, base_rank + relative, lower_count)
        target = triangle(lower) - prime_sum(lower)
        root = isqrt(8 * target + 1)
        if root * root != 8 * target + 1:
            continue
        upper_limit = 2 * lower
        while prime_sum(upper_limit) < target:
            upper_limit *= 2
        prime = first_at_least(2, upper_limit, target, prime_sum)
        if prime_sum(prime) == target:
            yield (root - 1) // 2, lower, prime
