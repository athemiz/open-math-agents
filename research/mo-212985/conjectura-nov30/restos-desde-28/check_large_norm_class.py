"""Integer controls for the norm obstruction with trace 43."""

from math import gcd, isqrt


def norm(a, b):
    return a*a + 43*a*b + b*b


def prime_flags(limit):
    flags = bytearray([1]) * (limit+1)
    flags[:2] = bytes(2)
    for q in range(2, isqrt(limit)+1):
        if flags[q]:
            flags[q*q::q] = bytes((limit-q*q)//q+1)
    return flags


def represented_positive(limit):
    # Positive norms become sums with like signs under the Vieta descent.
    values = set()
    for a in range(isqrt(limit//45)+1):
        for b in range(a, isqrt(limit)+1):
            value = norm(a, b)
            if value > limit:
                break
            if gcd(a, b) == 1:
                values.add(value)
    return values


def check():
    B, p = 142511, 482593
    flags = prime_flags(p)
    U = sum(v for v in range(2, B+1) if flags[v])
    Y = sum(v for v in range(2, p+1) if flags[v])
    X = 8*Y+1
    assert not flags[B] and flags[p] and B*(B+1)//2 == Y+U
    assert (U, Y, gcd(X, U)) == (894566082, 9260197734, 1)
    E = X-82*U
    assert E == 727163149 and 4*Y-41*U == 363581574
    assert all(E % q for q in range(2, isqrt(E)+1) if flags[q])
    assert isqrt(X)**2 != X
    assert norm(8615, 53053) == 31*E
    assert norm(3, 7) == 31**2
    assert norm(46,-1) == 139 and norm(48,-1) == 241
    assert all(flags[q] for q in (31,139,241))
    r, s = 13969, 53053
    assert (31*r-8*s, s) == (8615,53053)
    assert 31*r*r+27*r*s-9*s*s == E
    assert all((root*root-E) % q == 0 for q, root in ((3,1),(5,2),(41,8)))
    assert (29879893**2-1845) % E == 0
    assert all((root*root-43*root+1) % 31 == 0 for root in (4,8))
    assert (3+7*4) % 31 == 0 and (3+7*8) % 31 != 0
    assert (8615+53053*8) % 31 == 0 and (8615+53053*4) % 31 != 0

    bound = 40000
    norms = represented_positive(31*bound)
    assert 31 not in norms and 31**2 in norms
    counts = [0, 0]
    for ell in range(3, bound+1, 2):
        if not flags[ell] or 31*1845 % ell == 0:
            continue
        local = all(pow(ell, (q-1)//2, q) == 1 for q in (3,5,41))
        principal = ell in norms
        involution = 31*ell in norms
        assert not (principal and involution)
        assert local == (principal or involution)
        counts[0] += principal
        counts[1] += involution

    for a in range(5):
        for d in range(3):
            for f in range(3):
                value = 31**a * 139**d * 241**f
                if value <= 31*bound:
                    assert (value in norms) == (a % 2 == 0)
    print(f"Real diagonal verified; primes up to {bound}: {counts[0]} principal and "
          f"{counts[1]} locally represented in the nonprincipal class.")


if __name__ == "__main__":
    check()
