"""Replay local obstructions for the first two genuine weights in both orientations."""

from math import gcd, isqrt, prod

from mixed_forms import inputs


def is_prime(n):
    if n == 2:
        return True
    if n < 2 or n % 2 == 0:
        return False
    return all(n % k for k in range(3, isqrt(n) + 1, 2))


def successor(p):
    q = p + 2
    while not is_prime(q):
        q += 2
    return q


def legendre(a, p):
    result = pow(a % p, (p - 1) // 2, p)
    assert result in (0, 1, p - 1)
    return result if result < 2 else -1


def anisotropic_obstruction(N, Q, p, ell):
    assert is_prime(ell)
    assert N % ell == 0 and N % (ell * ell) != 0
    assert legendre(-Q * p, ell) == -1


def certify_large_factor(n):
    # Pocklington with a factored divisor of n-1 larger than sqrt(n).
    factors = (13, 21191, 318337)
    assert all(is_prime(prime) for prime in factors)
    divisor = prod(factors)
    assert (n - 1) % divisor == 0 and divisor > isqrt(n)
    assert pow(2, n - 1, n) == 1
    assert all(gcd(pow(2, (n - 1) // prime, n) - 1, n) == 1 for prime in factors)


def witness_first_D(B, A, D, p, q, r):
    N = q * D + p * A
    if B == 160:
        assert (p, q, r, N) == (347, 349, 353, 65890808)
        factors = (911, 9041)
        assert all(is_prime(ell) for ell in factors)
        assert N == 8 * prod(factors)
        residues = (71, 276)
        possible_a = (71, 276, 418)
        expected_b2 = (184817, 113272, 14156)
        assert (q + r) % 3 == 0 and A % 3 == 2
    else:
        assert (B, p, q, r) == (419791181, 1865955979, 1865955997, 1865956003)
        factors = (2294077, 69816142226680055051)
        assert is_prime(factors[0])
        certify_large_factor(factors[1])
        assert N == 16 * prod(factors)
        residues = (451148080, 1414807899)
        possible_a = (451148080,)
        expected_b2 = (1169819188325145808,)
        anisotropic_obstruction((q + r) * D + p * A, q + r, p, 43887377)

    assert all(legendre(-p * q, ell) == 1 for ell in factors)
    assert legendre(D, p) == legendre(A, q) == 1
    assert (N - q) * pow(p, -1, 8) % 8 == 1
    assert residues[0] + residues[1] == p
    assert all(a * a % p == D % p for a in residues)
    bound = isqrt(N // q)
    candidates = sorted(a for residue in residues for a in range(residue, bound + 1, p))
    assert tuple(candidates) == possible_a
    for a, expected in zip(candidates, expected_b2):
        b2, remainder = divmod(N - q * a * a, p)
        assert remainder == 0 and b2 == expected and isqrt(b2)**2 != b2


def main():
    passed_coefficient_primes = {"A": [], "D": []}
    obstructing_primes = {
        ("A", 663430730): 386270309,
        ("A", 19124668901030): 135937,
        ("D", 472830): 7529,
    }
    locally_soluble_first = {"A": [], "D": []}
    for row, neighbor in inputs():
        B, t, p = (int(row[key]) for key in ("B", "t", "p"))
        U, W, upper_sum = (int(row[key]) for key in ("P_B", "preceding_prime_sum", "P_p"))
        q = int(neighbor["q"])
        assert is_prime(p) and successor(p) == q
        assert upper_sum == W + p and int(neighbor["prime_mass"]) == upper_sum + q
        r = successor(q)
        A, D = 8 * upper_sum + 1, 8 * (upper_sum + U) + 1
        for side, first, second in (("A", A, D), ("D", D, A)):
            if min(legendre(first, p), legendre(second, q)) < 0:
                continue
            passed_coefficient_primes[side].append(B)
            if B == 9:
                x, y = 2 * t + 1, 2 * B + 1
                assert (x * x, y * y) == (A, D) and gcd(x, y) == 1
            elif (side, B) in obstructing_primes:
                anisotropic_obstruction(q * first + p * second, q, p,
                                        obstructing_primes[side, B])
                continue
            else:
                assert side == "D" and B in (160, 419791181)
                witness_first_D(B, A, D, p, q, r)
            locally_soluble_first[side].append(B)

    assert passed_coefficient_primes == {
        "A": [9, 663430730, 19124668901030],
        "D": [9, 160, 472830, 419791181],
    }
    assert locally_soluble_first == {"A": [9], "D": [9, 160, 419791181]}
    print("Pass at p and q:", passed_coefficient_primes)
    print("Pass locally at Q=q:", locally_soluble_first)
    print("Pass simultaneously at Q=q and Q=q+r: B=9 only in both orientations")


if __name__ == "__main__":
    main()
