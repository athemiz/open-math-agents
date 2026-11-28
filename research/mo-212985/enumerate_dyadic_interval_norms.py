"""Enumerate dyadic prime-interval targets using Z[sqrt(2)] and exact bounds."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import json
from math import prod
from pathlib import Path


def multiply(left, right):
    a,b = left
    c,d = right
    return a*c + 2*b*d, a*d+b*c


def norm(pair):
    a,b = pair
    return a*a-2*b*b


def reduce_unit(pair):
    u,z = pair
    if u < 0:
        u,z = -u,-z
    while 2*z > u:
        u,z = 3*u-4*z, 3*z-2*u
    while 2*z < -u:
        u,z = 3*u+4*z, 3*z+2*u
    return u,z


def prime_generator(prime, root):
    a,b = (prime,0),(root,1)
    while b != (0,0):
        den = norm(b)
        s,t = multiply(a,(b[0],-b[1]))
        # Nearest integer in each coordinate, with either tie allowed.
        quot = ((2*s + den)//(2*den),(2*t + den)//(2*den))
        q0,q1 = multiply(quot,b)
        rem = (a[0]-q0,a[1]-q1)
        assert abs(norm(rem)) < abs(den)
        a,b = b,rem
    if norm(a) < 0:
        a = multiply(a,(1,1))
    assert norm(a) == prime
    return reduce_unit(a)


def split_options(prime, exponent, v):
    # (v^2+1)^2 = 2v^2 modulo every prime divisor of v^4+1.
    root = ((v*v+1)*pow(v,-1,prime)) % prime
    assert root*root % prime == 2
    generator = prime_generator(prime,root)
    powers = [(1,0)]
    for _ in range(exponent):
        powers.append(reduce_unit(multiply(powers[-1],generator)))
    return [reduce_unit(multiply(powers[i],(powers[exponent-i][0], -powers[exponent-i][1])))
            for i in range(exponent+1)]


def positive_norm_representatives(factors,v):
    choices = [split_options(p,e,v) for p,e in Counter(factors).items()]
    def visit(index, value):
        if index == len(choices):
            yield value
            return
        for option in choices[index]:
            yield from visit(index+1,reduce_unit(multiply(value,option)))
    return visit(0,(1,0))


def small_log_bounds(numerator, denominator, terms=12):
    x = Fraction(numerator-denominator,numerator+denominator)
    assert 0 <= x <= Fraction(1,3)
    xx = x*x
    power = x
    total = Fraction(0)
    for i in range(terms):
        total += 2*power/(2*i+1)
        power *= xx
    return total, total + 2*power/((2*terms+1)*(1-xx))


LOG2_LOW,LOG2_HIGH = small_log_bounds(2,1)
assert Fraction(69314718,10**8) < LOG2_LOW < LOG2_HIGH < Fraction(69314719,10**8)


def permits_prime_sum(b,t):
    # z_B=T(B)/P(B) must lie strictly between log B-.52 and log B-.50.
    target_twice = b*(b+1)-t*(t+1)
    if target_twice <= 0:
        return False
    height = b*(b+1)
    h = b.bit_length()-1
    if 10**8 * height <= (h * 69314718-52000000)*target_twice:
        return False
    if 10**8 * height >= ((h+1) * 69314719-50000000)*target_twice:
        return False
    lo,hi = small_log_bounds(b,1<<h)
    lmin,lmax = h*LOG2_LOW+lo, h*LOG2_HIGH+hi
    # Axler's two bounds for 2P(B)/B^2 are decreasing in log B.
    def boundary(w,c):
        inv = 1/w
        return inv + inv**2/2 + inv**3/2 + c*inv**4
    actual = Fraction(target_twice,b*b)
    return boundary(lmax,Fraction(3,10)) < actual < boundary(lmin,Fraction(53,40))


def classify(factors,e):
    number = (1 << (e+3))+1
    assert (e+3)%4 == 0 and prod(factors) == number
    v = 1 << ((e+3)//4)
    count = close = 0
    survivors = []
    for u,z in positive_norm_representatives(factors,v):
        count += 1
        if z <= 0 or 3*z >= u or z%2:
            continue
        close += 1
        b,t = (u+2*z-1)//2, (u+z-1)//2
        if b <= 36*10**12:
            continue
        if permits_prime_sum(b,t):
            survivors.append([b,t])
    assert count == prod(e+1 for e in Counter(factors).values())
    return dict(exponent=e, classes=count, positive_small_coordinates=close, candidates=survivors)


def direct_controls():
    for e in (1,5,9,13):
        target = (1<<(e+3))+1
        rest = target
        factors = []
        q = 2
        while q*q <= rest:
            while rest%q == 0:
                factors.append(q)
                rest //= q
            q += 1
        if rest>1:
            factors.append(rest)
        from math import isqrt
        direct = set()
        for z in range(-isqrt(target)-1,isqrt(target)+2):
            u = isqrt(target+2*z*z)
            if u*u-2*z*z == target and -u < 2*z < u:
                direct.add((u,z))
        actual = list(positive_norm_representatives(factors,1<<((e+3)//4)))
        assert len(set(actual)) == len(actual) and set(actual) == direct


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("factors", type=Path)
    parser.add_argument("--first",type=int,default=89)
    parser.add_argument("--last",type=int,required=True)
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    assert args.first % 4 == args.last % 4 == 1 and args.first <= args.last
    source = json.loads(args.factors.read_bytes())
    table = source.get("table2+_data",source)
    direct_controls()
    records = []
    for e in range(args.first,args.last+1,4):
        records.append(classify(table[str(e+3)],e))
    args.output.write_text(json.dumps(records,indent=2)+"\n",encoding="utf8")
    print(len(records),"exponents,",sum(r["classes"] for r in records),"classes,",
          sum(len(r["candidates"]) for r in records),"candidates.")
    for r in records:
        if r["candidates"]:
            print(r)


if __name__ == "__main__":
    main()
