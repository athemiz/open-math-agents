"""Exhaust the finite parameter range with outward rational height bounds."""

from fractions import Fraction
from math import ceil, gcd


def exp_bounds(x, terms=50):
    term = total = Fraction(1)
    for i in range(1, terms + 1):
        term *= x / i
        total += term
    next_term = term*x/(terms+1)
    return total, total + next_term/(1-x/(terms+2))


def base_heights(limit):
    scale = 2**180
    start = exp_bounds(Fraction(3, 2))
    step = exp_bounds(Fraction(1))
    lo, hi = int(scale*start[0]), ceil(scale*start[1])
    e_lo, e_hi = int(scale*step[0]), ceil(scale*step[1])
    for k in range(limit+1):
        yield k, Fraction(lo, scale), Fraction(hi, scale)
        lo = lo*e_lo//scale
        hi = (hi*e_hi+scale-1)//scale


def orbit_points(a, b, n, lo, hi):
    while a+b <= 2*hi+1:
        if 2*lo+1 <= a+b:
            yield (a+b-1)//2
        a, b = b, n*b-a


def verify_transition(fixed_radius, last_k):
    accepted = []
    tested = 0
    for k, base_lo, base_hi in base_heights(last_k):
        if k < 30:
            continue
        x = Fraction(2*k+3, 2)
        lo = base_lo*(1+1/(4*x)-2/x**2)
        hi = base_hi*(1+1/(4*x)+2/x**2)
        n = 4*k+2
        radius = max(k, fixed_radius)
        max_product = 2*(34*n-293+8*radius)//(n-2)
        assert 293-34*n+8*radius < 0
        for a in range(1, max_product+1):
            if a*(a+1) > max_product:
                break
            for b in range(a+1, max_product//a+1):
                if (a-b) % 2 == 0 or 2*b > n*a:
                    continue
                error = (34-a*b)*k//2 + ((b-a)**2-225)//8
                if abs(error) > radius:
                    continue
                tested += 1
                for seed in ((a, b), (a, n*a-b)):
                    for B in orbit_points(*seed, n, lo, hi):
                        accepted.append((k, error, a, b, B))
    print("Admissible seed-parameter pairs in the finite range:", tested)
    print("Cutoffs in the analytic window:", accepted)
    return tested, accepted


def verify_three_branches():
    for k in (607, 1024):
        n = 4*k+2
        for a, b, s in ((2, 17, 0), (1, 34, 108), (1, 36, 125-k)):
            t0, B0 = (b-a-1)//2, (b+a-1)//2
            X = {0: a, 1: b}
            F = {0: 0, 1: 1}
            for terms in (X, F):
                for i in range(1, 80):
                    terms[i+1] = n*terms[i]-terms[i-1]
                for i in range(0, -80, -1):
                    terms[i-1] = n*terms[i]-terms[i+1]
            for i in (-78, -77, 77, 78):
                h, J = sorted((X[i], X[i+1]))
                t, B = (J-h-1)//2, (J+h-1)//2
                U, Y = h*J//2, t*(t+1)//2
                V = U-a*b//2
                cofactor = b*X[i+1]-a*X[i]
                assert B*(B+1)//2-Y == U
                assert (Y-28)-k*(U-17) == s
                assert Y-t0*(t0+1)//2 == k*V
                assert B*(B+1)//2-B0*(B0+1)//2 == (k+1)*V
                assert F[i]*cofactor == 2*V
                assert (b*b-a*a) % gcd(F[i], cofactor) == 0
                assert abs(cofactor)//2 > 37*(h+36)
    print("Verified both directions of the recurrence and both mass factorizations.")


if __name__ == "__main__":
    assert verify_transition(0, 599) == (1844, [])
    assert verify_transition(481, 606) == (7217, [])
    verify_three_branches()
