"""Check congruence witnesses on the existing 21 triangular/nonprime pairs."""

from json import loads
from math import isqrt
from pathlib import Path


def triangle(n):
    return n * (n + 1) // 2


def odd_prime_powers(n):
    while n % 2 == 0:
        n //= 2
    q = 3
    while q * q <= n:
        exponent = 0
        while n % q == 0:
            n //= q
            exponent += 1
        if exponent:
            yield q, exponent
        q += 2
    if n != 1:
        yield n, 1


def is_square_mod_power(n, q, exponent):
    valuation = 0
    while valuation < exponent and n % q == 0:
        n //= q
        valuation += 1
    return valuation == exponent or (
        valuation % 2 == 0 and pow(n % q, (q - 1) // 2, q) == 1
    )


def exact_small_prefixes(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = b"\x00\x00"
    for q in range(2, isqrt(limit) + 1):
        if prime[q]:
            prime[q * q :: q] = b"\0" * ((limit - q * q) // q + 1)
    prefix = [0]
    for n in range(1, limit + 1):
        prefix.append(prefix[-1] + n * prime[n])
    return prefix


def main():
    root = Path(__file__).resolve().parent
    data = loads((root / "cobertura_36t.json").read_text(encoding="utf-8"))
    rows = data["all_triangular_nonprime_pairs"]
    small_prefix = exact_small_prefixes(4091)
    print("t B p divisor exponent delta_mod_q bilateral")
    tested = 0
    for row in rows:
        t, b, p, above, below = (
            row[key] for key in ("Index", "Endpoint", "UpperPrime", "Above", "Below")
        )
        s = triangle(t)
        assert s == int(row["Sum"]) and above + below == p and below > 0
        u = triangle(b) - s
        block = s + above - u
        if p < len(small_prefix):
            assert small_prefix[p] == s + above
            assert small_prefix[p - 1] == s - below
            assert small_prefix[b] == small_prefix[b - 1] == u
        delta = 1 - 8 * block
        delta_before = delta + 8 * p
        factors = [(side, q, e) for side in (t, t + 1) for q, e in odd_prime_powers(side)]
        prime_witnesses = [
            (side, q, e) for side, q, e in factors
            if pow(delta % q, (q - 1) // 2, q) == q - 1
        ]
        if s == 28:
            assert not prime_witnesses and delta % 7 == 4
        if s <= 28:
            continue
        assert prime_witnesses, (t, b, p)
        side, q, e = min(prime_witnesses, key=lambda item: item[1])
        both = pow(delta_before % q, (q - 1) // 2, q) == q - 1
        print(t, b, p, f"{q}|{side}", e, delta % q, both)
        tested += 1
        if p == 4091:
            assert delta % 3 == 0 and delta % 9 == 3
            assert not is_square_mod_power(delta, 3, 6)
        if p == 2467:
            assert q == 19 and delta % 19 == 13 and delta_before % 19 == 8
    assert tested == 19


if __name__ == "__main__":
    main()
