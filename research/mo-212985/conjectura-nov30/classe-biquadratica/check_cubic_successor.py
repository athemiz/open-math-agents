"""A small cubic certificate for the simultaneous successor obstruction."""

from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def tri(n):
    return n*(n+1)//2


def f(z):
    return z**3 - 1157*z - 9244


def mult(left, right):
    terms = [0]*5
    for i,a in enumerate(left):
        for j,b in enumerate(right):
            terms[i+j] += a*b
    for i in (4,3):
        terms[i-2] += 1157*terms[i]
        terms[i-3] += 9244*terms[i]
    return terms[:3]


def main():
    t,B,p,q = 2904,3115,8539,8543
    primes = [s for s in range(2,q+1) if prime(s)]
    assert primes[-2:] == [p,q]
    U = sum(s for s in primes if s <= B)
    central, future = sum(primes[:-1]), sum(primes)
    assert tri(t) == central == 4218060 and U == 633492
    assert tri(B-1)-U < central < tri(B)-U and not prime(B)
    first, D = 8*future+1, 8*(future+U)+1
    assert (2*t+1)**2 - first == -8*q
    assert D == 38880761 and prime(D) and D % 8 == 1
    assert pow(D, (q-1)//2, q) == 1
    assert pow(-2*q, (D-1)//2, D) == 1
    # A root-free cubic over F_q is irreducible.
    assert all(f(z) % q for z in range(q))
    assert -4*(-1157)**3-27*(-9244)**2 == 100*D
    numerator = [-768,-13,1]
    square = mult(numerator,numerator)
    cube = mult(numerator,square)
    for i in range(3):
        assert cube[i] - 10*square[i] - 281200*numerator[i] + 38740000*(i==0) == 0
    assert f(0) % 2 == 0 and (-1157) % 2 == 1
    for z in (1,3):
        assert f(z) % 8 == 0 and (3*z*z-1157) % 4 == 2
    earlier = [s for s in primes if s <= 1361]
    assert earlier[-2:] == [1327,1361]
    earlier_Y = sum(earlier[:-1])
    earlier_U = sum(s for s in earlier if s <= 564)
    assert earlier_Y == tri(516) == 133386
    assert not prime(564) and tri(563)-earlier_U < earlier_Y < tri(564)-earlier_U
    assert (2*516+1)**2 - (8*sum(earlier)+1) == -8*1361
    earlier_D = 8*(sum(earlier)+earlier_U)+1
    assert earlier_D == 1284377
    x0,y0 = 20173486306595082390694345,17800602325345736609887
    assert x0 % 2 == y0 % 2 == 1 and x0*x0-earlier_D*y0*y0 == -8*1361
    print(f"P({p})={central}; C({B})={tri(B)-U}; successor={q}; D={D}")
    print("Local signs, integral basis discriminant, two-adic roots and irreducibility verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
