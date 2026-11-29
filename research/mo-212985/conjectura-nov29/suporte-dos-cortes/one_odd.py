"""Check all h=1 shapes below the uniform two-prime logarithm bound."""

from collections import Counter


def primes_of(n):
    primes = set()
    d = 2
    while d*d <= n:
        if n % d == 0:
            primes.add(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        primes.add(n)
    return primes


def run():
    counts = Counter()
    survivors = set()
    def visit(J, L, W):
        D, E = sorted((L, W))
        if D <= 2*J or 2*E >= 3*D or E*E >= J**3:
            return
        if len((primes_of(J)|primes_of(L)|primes_of(W)) - {2}) > 1:
            return
        counts["geometry_and_support"] += 1
        source = 16*D*E
        # log J < bit_length(J) * log 2 < 7 * bit_length(J) / 10.
        if source <= J**3 or 10*(source-J**3) > 21*J.bit_length()*J**2:
            return
        survivors.add((J,D,E))

    for J in range(118, 2**16, 2):
        odd = primes_of(J) - {2}
        if len(odd) > 1:
            continue
        counts["lower_factors"] += 1
        if not odd:
            # If the other even factor is a power of two, the odd factor is fixed.
            W = 2
            while W*W < J**3:
                if W > 2*J:
                    for L in (W-J+1, W+J-1):
                        visit(J, L, W)
                W *= 2
            # Otherwise the common odd prime in L and W divides their difference.
            odd = primes_of(J-1)
        for q in odd:
            L = q
            while L*L < J**3:
                if L > 2*J:
                    for W in (L-J+1, L+J-1):
                        visit(J,L,W)
                L *= q
    return dict(counts), sorted(survivors)


if __name__ == "__main__":
    counts, survivors = run()
    print(counts, survivors)
    assert not survivors
