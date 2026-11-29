"""Exact controls for angular separation and synthetic Axler multiplicity."""

from decimal import Decimal, ROUND_HALF_EVEN, localcontext
from fractions import Fraction
from itertools import combinations
import json
from math import gcd, isqrt, prod
from pathlib import Path

from auditoria_normas_a154587 import axler_polynomial, axler_window
from auditoria_normas_diadicas import log_integer


HERE = Path(__file__).resolve().parent
COSHC = Fraction(24, 47)


def norm(a):
    x, z = a
    return x*x-2*z*z


def mul(a, b):
    x, z = a
    y, v = b
    return x*y+2*z*v, x*v+z*y


def conj(a):
    return a[0], -a[1]


def euclidean_gcd(a, b):
    while b != (0, 0):
        d = norm(b)
        q = tuple(round(Fraction(x, d)) for x in mul(a, conj(b)))
        u, z = mul(b, q)
        r = a[0]-u, a[1]-z
        assert abs(norm(r)) < abs(d)
        a, b = b, r
    return a


def residual(a, b):
    n = norm(a)
    assert n == norm(b) and n%2 == 1 and n > 0
    d = abs(norm(euclidean_gcd(a, b)))
    x, z = mul(a, conj(b))
    assert n % d == x % d == z % d == 0
    m, real, determinant = n//d, x//d, z//d
    assert real*real-2*determinant*determinant == m*m
    assert norm((a[0]-b[0], a[1]-b[1])) == -2*d*(real-m)
    return m, real, determinant


def pair_check(a, b):
    minus = residual(a, b)
    plus = residual(a, conj(b))
    g, h = gcd(*a), gcd(*b)
    common = gcd(g, h)
    assert minus[0]*plus[0]*common**2 == norm(a)
    assert gcd(minus[0], plus[0])*common**2 == g*h
    return minus, plus


def explicit_bounds():
    f = Fraction
    w = f(20)
    assert axler_polynomial(w, f(53, 40)) < f(1, 19)
    assert w*axler_polynomial(w, f(53, 40)) < f(103, 100)
    assert 2*f(18, 19)**2 > f(4, 3)**2
    assert f(3, 4)*f(41, 40)*f(19, 17) < f(7, 8)
    assert f(103, 100)*f(19, 37)*f(19, 17) < f(3, 5)
    assert f(99, 70)**2 > 2 and f(297, 350)/20 < f(1, 23)
    assert f(297, 350)/(1-f(1, 23)**2) < f(6, 7)
    assert 2/(COSHC*f(7,8)**2) > 5 and 2/(COSHC*f(12,7)**2) > f(5, 4)


def genuine_cut_control(limit):
    def prime(b):
        return b > 1 and all(b % q for q in range(2, isqrt(b)+1))

    prefix, previous, run, longest = 0, None, 1, 1
    for b in range(1, limit+1):
        if prime(b):
            prefix += b
            continue
        if b < 4:
            continue
        value = b*(b+1)//2-2*prefix
        if previous is not None:
            old_b, old_value = previous
            assert b-old_b in (1,2)
            assert value-old_value == (b if b-old_b == 1 else 1)
            assert 2*(value-old_value) >= b-old_b
            run = run+1 if value == old_value+1 else 1
            longest = max(longest,run)
            if run == 3:
                assert prime(b-1) and prime(b-3)
        previous = b,value
    assert longest == 3
    return dict(end=limit, maximum_consecutive_image_values=longest)


def synthetic(n, k):
    coeffs = [3**j*n**5 for j in range(k)]
    factor_norm = prod(c*c-8 for c in coeffs)
    unscaled = [(n, 2)]
    for c in coeffs:
        unscaled = [mul(a, (c,z)) for a in unscaled for z in (2,-2)]
    assert len(set(unscaled)) == 2**k
    residue = n*prod(coeffs) % 4
    with localcontext() as ctx:
        ctx.prec = 320
        q0 = Decimal(4*n+12)/Decimal((n+4)**2)
        lo, hi = Decimal(1), Decimal(n)
        for _ in range(700):
            mid = (lo+hi)/2
            f_mid = 1/mid+1/(2*mid**2)+1/(2*mid**3)+(Decimal(13)/16)/mid**4
            if f_mid > q0:
                lo = mid
            else:
                hi = mid
        g_star = (2*((lo+hi)/2).exp()+1)/(Decimal(n+4)*Decimal(factor_norm).sqrt())
        g = residue+4*int(((g_star-residue)/4).to_integral_value(rounding=ROUND_HALF_EVEN))
    norm_n = (n*n-8)*factor_norm*g*g
    assert g > 0 and g%2 == 1 and norm_n%8 == 1
    s = (norm_n-1)//8
    witnessed = []
    for u0, z0 in unscaled:
        u, z = g*u0, g*z0
        assert norm((u,z)) == norm_n and u%2 == 1 and z%2 == 0
        b, t = (u+2*z-1)//2,(u+z-1)//2
        assert b%2 == 0 and 0 < t < b and b > 905_238_547
        assert t*(t+1)-b*(b+1)//2 == s
        u_required = (b*(b+1)-t*(t+1))//2
        assert axler_window(b,u_required) == "within_axler_window"
        _, w_hi = log_integer(b, 16)
        w_ceiling = -(-w_hi.numerator//w_hi.denominator)
        coordinate_gcd = gcd(u,z)
        assert norm_n // coordinate_gcd**2 > 11*w_ceiling**2
        witnessed.append(dict(B=b,t=t,u=u,z=z,coordinate_gcd=coordinate_gcd,w_ceiling=w_ceiling))
    witnessed.sort(key=lambda r:r["B"])
    assert len({r["B"] for r in witnessed}) == 2**k
    minimum_minus, minimum_plus = norm_n, norm_n
    for row, other in combinations(witnessed,2):
        minus, plus = pair_check((row["u"],row["z"]),(other["u"],other["z"]))
        m,a,_ = minus
        w = row["w_ceiling"]
        assert a-m >= 2 and m > 5*w**8
        assert Fraction(a-m,m)*w**8 < COSHC*Fraction(7,8)**2
        m2,a2,_ = plus
        assert a2-m2 >= 2 and m2 > Fraction(5,4)*w**2
        assert Fraction(a2-m2,m2)*w**2 < COSHC*Fraction(12,7)**2
        minimum_minus,minimum_plus = min(minimum_minus,m), min(minimum_plus,m2)
    return dict(n=n,k=k,S=s,N=norm_n,g=g,certified_count=len(witnessed),
                min_m_minus=minimum_minus,min_m_plus=minimum_plus,representations=witnessed)


if __name__ == "__main__":
    explicit_bounds()
    pi, eta = (5,2), (7,2)
    a,b = pair_check(mul(pi,eta),mul(conj(pi),eta))
    assert (a[0],b[0]) == (17,41)
    a,b = pair_check(mul(pi,pi),(17,0))
    assert (a[0],b[0]) == (17,17)
    controls = [synthetic(1001,4),synthetic(3001,6)]
    result = dict(synthetic=controls, primitive_residual_control=[17,41], mixed_gcd_residual_control=[17,17],
                  genuine_cut_control=genuine_cut_control(1500))
    (HERE/"multiplicidade_angular_da_norma_controles.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print([(r["n"],r["k"],r["certified_count"]) for r in controls])
