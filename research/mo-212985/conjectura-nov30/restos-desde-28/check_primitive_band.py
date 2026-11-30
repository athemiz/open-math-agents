"""Check the primitive Vieta band against genuine prefix sums and square tests."""

from math import gcd, isqrt


def is_square(value):
    return value >= 0 and isqrt(value) ** 2 == value


def primitive_test(X, H, d, k):
    """Return None outside the proved band, or the exact square verdict inside."""
    assert X % 8 == 1 and H % 2 == d % 2 == 1 and H**2 > d**2 * X
    assert k >= 2
    V = (H**2 - d**2 * X) // 8
    G = gcd(d**2 * X, V)
    n = k + 2
    e = (d**2 * X - 2 * k * V) // G
    if not 13 - 6*n < e < 13 + 6*n:
        return None
    delta = n*n + 4*(e - 1)
    if not is_square(G) or not is_square(delta):
        return False
    goal = H // isqrt(G)
    assert goal * isqrt(G) == H
    j = abs(isqrt(delta) - n) // 2
    if e == 1:
        seeds = [(0, 1)]
    elif e < 0:
        seeds = [(1, j), (1, n-j)]
    else:
        seeds = [(1, n+j), (j, n*j+1)]
    for a, b in seeds:
        while a + b <= goal:
            if a > 0 and a + b == goal:
                return True
            a, b = b, n*b-a
    return False


def prime_sums(limit):
    primes = bytearray([1]) * (limit + 1)
    primes[:2] = bytes(2)
    for q in range(2, isqrt(limit) + 1):
        if primes[q]:
            primes[q*q::q] = bytes((limit-q*q)//q + 1)
    sums = [0]
    for value in range(1, limit + 1):
        sums.append(sums[-1] + (value if primes[value] else 0))
    return sums


def check():
    sums = prime_sums(2500)
    for B, p, Y, lower_k, upper_k, expected in (
        (4, 3, 5, 4, 21, False), (9, 11, 28, 7, 3, True)
    ):
        assert B*(B+1)//2 - sums[B] == sums[p] == Y
        assert primitive_test(8*Y+1, 2*B+1, 1, lower_k) is expected
        assert primitive_test(8*Y+1, 2*p+1, 1, upper_k) is expected

    B, k = 178, 17
    U = sums[B]
    Y = B*(B+1)//2 - U
    X = 8*Y + 1
    assert (U, Y, gcd(X, U), 4*Y-k*U) == (3087, 12844, 441, -1103)
    assert primitive_test(X, 2*B+1, 1, k) is False

    # Cover both actual endpoint choices and multiple odd dilations.
    verdicts = set()
    count = 0
    for W in range(3, len(sums)):
        for Y in (sums[W], W*(W+1)//2 - sums[W]):
            X, H = 8*Y+1, 2*W+1
            for d in range(1, 1+isqrt((H**2-1)//X), 2):
                V = (H**2 - d*d*X)//8
                nearest = (d*d*X + V)//(2*V)
                for k in range(max(2, nearest-2), nearest+3):
                    result = primitive_test(X, H, d, k)
                    if result is not None:
                        assert result == is_square(X)
                        count += 1
                        verdicts.add(result)
    assert verdicts == {False, True}

    # Test both rays of all seed types with a nontrivial square scaling.
    recovered = 0
    for n in range(4, 85):
        for j in range(0, 10):
            for seed in ((0,1), (1,j), (1,n-j), (1,n+j), (j,n*j+1)):
                a, b = seed
                if not 0 <= a <= b or b < 1:
                    continue
                for _ in range(6):
                    a, b = b, n*b-a
                    if (a+b) % 2 == 0 or gcd(a,b) != 1:
                        continue
                    H = 21*(a+b)
                    X = (7*(b-a))**2
                    result = primitive_test(X, H, 3, n-2)
                    if result is not None:
                        assert result
                        recovered += 1
    assert recovered > 1000
    print(f"Checked {count} in-band prime-prefix controls and {recovered} scaled orbit points.")


if __name__ == "__main__":
    check()
