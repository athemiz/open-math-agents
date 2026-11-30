"""Verify the terminal-prime congruences, quartic factors, and actual prefix sums."""

from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
from subprocess import check_output
import sys


# A base of full order and all distinct prime factors of q-1.
CERTIFICATES = {
    357198967: (5, (2, 3, 47, 83, 5087)),
    16830302186484053: (2, (2, 7, 184463, 3258551693)),
    3258551693: (2, (2, 11, 2437, 30389)),
    252510345706937: (3, (2, 31563793213367)),
    31563793213367: (5, (2, 61, 311, 6709, 123997)),
    2340846554597: (2, (2, 11, 463, 4177, 27509)),
    3414374521: (11, (2, 3, 5, 17, 1673713)),
    903620614410081737657: (3, (2, 112952576801260217207)),
    112952576801260217207: (5, (2, 127, 444695184256929989)),
    444695184256929989: (2, (2, 251, 118399, 3740939453)),
    3740939453: (2, (2, 18097, 51679)),
    5237442681108134512404773625253: (5, (2, 3, 11, 431381, 91978079862119608961381)),
    91978079862119608961381: (2, (2, 5, 23, 239, 677, 1235776515431401)),
    1235776515431401: (21, (2, 3, 5, 113, 24359, 249419)),
}


@cache
def certify_prime(q):
    if q < 100_000_000:
        assert q >= 2 and all(q % v for v in range(2, isqrt(q)+1))
        return
    base, divisors = CERTIFICATES[q]
    left = q-1
    assert pow(base, q-1, q) == 1
    for ell in divisors:
        certify_prime(ell)
        assert left % ell == 0
        assert pow(base, (q-1)//ell, q) != 1
        while left % ell == 0:
            left //= ell
    assert left == 1


def gaussian_power(z, exponent, p):
    a, b = 1, 0
    x, y = z
    while exponent:
        if exponent % 2:
            a, b = (a*x-b*y) % p, (a*y+b*x) % p
        x, y = (x*x-y*y) % p, 2*x*y % p
        exponent //= 2
    return a, b


def character(z, p):
    a, b = z
    inverse = pow(a*a+b*b, -1, p)
    tau = ((a*a-b*b)*inverse % p, 2*a*b*inverse % p)
    order = p - (1 if p % 4 == 1 else -1)
    return gaussian_power(tau, order//4, p)


def check_prefix(executable, B, p, Y):
    certify_prime(p)
    for method in ("--deleglise_rivat", "--lmo"):
        def primesum(n):
            return int(check_output([executable, str(n), method, "--threads=1"]))
        assert primesum(B) == B*(B+1)//2 - Y
        assert primesum(p) == Y


def check_signs(R, p, Y, factors_a, factors_d):
    X = 8*Y+1
    assert p % 16 in (7, 9) and p % 2 and 0 < R < p
    assert 5*X < 4*(p*p+R*(p-R))
    for value, factors in ((R*R+X, factors_a), ((p-R)**2+X, factors_d)):
        assert prod(real*real+imag*imag for real,imag in factors) == value
        for real, imag in factors:
            q = real*real+imag*imag
            certify_prime(q)
            assert character((real,imag),p) == ((p-1,0) if q == 2 else (1,0))
    assert ((R*R+X) % 2) != (((p-R)**2+X) % 2)


def check_quartic(p, Y, primes):
    X = 8*Y+1
    N = p**4+4*X*X
    assert gcd(X,p) == 1 and prod(primes) == N
    divisors = {1}
    for q in primes:
        certify_prime(q)
        divisors.update([q*d for d in divisors])
    assert not any(p*p <= 2*d and d <= p*p and (d-2*X) % p == 0 for d in divisors)
    if 4*X < p*p:
        assert max(primes) > 3*p*p


def main():
    executable = str(Path(sys.argv[1]).resolve()) if len(sys.argv) > 1 else "primesum"
    for B,p,Y in ((9,11,28),(423,983,74139),(14793444,59735051,102581905748236),
                  (83961758,357198967,3325997869054417)):
        check_prefix(executable,B,p,Y)
    check_signs(423,983,74139,[(1,1),(6,1),(97,32)],[(827,472)])
    p, R, Y = 357198967, 83979887, 3325997869054417
    X = 8*Y+1
    certify_prime(R)
    assert 83961758 < R < p and (294655957**2-X) % p == 0 and X % p
    check_signs(R,p,Y,[(1,1),(119732858,49943417)],[(20,1),(15532696,3353461)])
    assert R*R+X == 69789441**2+169676275**2
    assert (p-R)**2+X == 51536524**2+314007381**2
    check_quartic(p,Y,[41,89,5237442681108134512404773625253])
    check_quartic(59735051,102581905748236,[5,3414374521,903620614410081737657])
    check_quartic(983,74139,[2340846554597])
    assert 15**2 == 8*28+1
    print("Four genuine diagonals verified; both angular sign mismatches and all three "
          "quartic factorizations certified.")


if __name__ == "__main__":
    main()
