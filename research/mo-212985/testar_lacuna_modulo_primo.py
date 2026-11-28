"""Check the interval for h against the terminal-prime residues."""

from argparse import ArgumentParser
from math import isqrt


def triangle(n):
    return n * (n + 1) // 2


def square_root_prime(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    odd_part = p - 1
    e = 0
    while odd_part % 2 == 0:
        odd_part //= 2
        e += 1
    z = next(z for z in range(2, p) if pow(z, (p - 1) // 2, p) == p - 1)
    c = pow(z, odd_part, p)
    t = pow(n, odd_part, p)
    x = pow(n, (odd_part + 1) // 2, p)
    while t != 1:
        i = 1
        s = t * t % p
        while s != 1:
            s = s * s % p
            i += 1
        r = pow(c, 1 << (e - i - 1), p)
        x = x * r % p
        c = r * r % p
        t = t * c % p
        e = i
    return x


def scan(cap):
    flags = bytearray(b"\x01") * (cap + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(cap) + 1):
        if flags[p]:
            flags[p * p :: p] = b"\0" * ((cap - p * p) // p + 1)
    both_square = passes = divisor_hits = parity_hits = lift_hits = true_hits = 0
    divisor_examples = []
    examples = {5, 11, 73, 967, 1327, 8539, 832747, 1207429}
    y, b, u = 2, 0, 0
    for p in range(3, cap + 1):
        if not flags[p]:
            continue
        y += p
        while triangle(b) - u < y:
            b += 1
            u += b * flags[b]
        t = (isqrt(8 * y + 1) - 1) // 2
        t += triangle(t) < y
        excesses = (triangle(t) - y, triangle(b) - u - y)
        lo = (2 * u + 2 * b) // (2 * b + 1)
        hi = 2 * u // (b + 1)
        root1 = square_root_prime(8 * y + 1, p)
        root2 = square_root_prime(8 * (y + u) + 1, p)
        h_set = set()
        matching = []
        if root1 is not None and root2 is not None:
            both_square += 1
            inv2 = (p + 1) // 2
            h_set = {
                (sign1 * root1 + sign2 * root2) * inv2 % p
                for sign1 in (-1, 1)
                for sign2 in (-1, 1)
            }
            matching = sorted(
                h for r in h_set if (h := lo + (r - lo) % p) <= hi
            )
        assert hi - lo < p
        assert hi < p
        divisors = [h for h in matching if 2 * u % h == 0]
        discriminant_errors = {
            h: (2 * u // h - h) ** 2 - (8 * y + 1) for h in divisors
        }
        assert all(error % p == 0 for error in discriminant_errors.values())
        parity_divisors = [h for h in divisors if (2 * u // h - h) % 2 == 1]
        if 3 * b + 1 < p:
            assert len(divisors) <= 1
        if 4 * b + 2 < p:
            reconstructed = []
            if root1 is not None and root1 != 0:
                r = min(root1, p - root1)
                radical = r * r + 8 * u
                q = isqrt(radical)
                recovered_h = (q - r) // 2
                if q * q == radical and (q - r) % 2 == 0 and lo <= recovered_h <= hi:
                    reconstructed.append(recovered_h)
            assert reconstructed == divisors
        lifted = [h for h, error in discriminant_errors.items() if error % (p * p) == 0]
        if 2 * b + 1 < p:
            assert bool(lifted) == (excesses == (0, 0))
        if p >= 5 and b < p:
            assert any(error % p**3 == 0 for error in discriminant_errors.values()) == (
                excesses == (0, 0)
            )
        if excesses == (0, 0):
            true_hits += 1
            assert b - t in lifted
        if matching:
            passes += 1
        if divisors:
            divisor_hits += 1
        if parity_divisors:
            parity_hits += 1
        if lifted:
            lift_hits += 1
        info = (
            p, y, b, t, u, excesses, (lo, hi), sorted(h_set), matching,
            discriminant_errors, parity_divisors, lifted,
        )
        if divisors and len(divisor_examples) < 2:
            divisor_examples.append(info)
        if p in examples:
            print(info)
    print(f"{cap=} {both_square=} {passes=} {divisor_hits=} {parity_hits=} {lift_hits=} {true_hits=}")
    print(f"{divisor_examples=}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cap", type=int, default=8_388_608)
    scan(parser.parse_args().cap)
