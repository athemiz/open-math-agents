"""Test the split-prime Mordell–Weil sieve and the Chabauty derivative."""

from fractions import Fraction
from math import comb, lcm

from conferir_descida import ZERO, add, divide, mul, scale, square


T0 = Fraction(30, 19)
Q = Fraction(-178, 361)
T1 = Fraction(19, 15)


def sub(x, y):
    return add(x, scale(-1, y))


def models():
    a = [-30, 38, -15]
    b = [38, -60, 19]
    quartic = [ZERO] * 5
    for i, first in enumerate(zip(a, b)):
        for j, (x, y) in enumerate(zip(a, b)):
            quartic[i+j] = add(quartic[i+j], mul(first, (3*y, -2*x)))
    shifted = []
    for j in range(5):
        total = ZERO
        for i in range(j, 5):
            total = add(total, scale(comb(i, j)*T0**(i-j), quartic[i]))
        shifted.append(divide(total, (-285, 633)))
    q2, d, c, b, a = shifted
    assert q2 == (Q**2, 0)
    w = c, sub(mul(d, b), scale(4*Q**2, a)), add(
        add(scale(Q**2, square(b)), mul(a, square(d))), scale(-4*Q**2, mul(a, c)))
    return shifted, w


def exact_points(f):
    _, d, c, b, a = f
    exact = [None]
    x = sub(scale(Fraction(1, 4*Q**2), square(d)), c)
    y = scale(Fraction(-1, 2*Q), add(mul(d, x), scale(2*Q**2, b)))
    exact.append((x, y))
    u = T1-T0
    for z in (Fraction(89, 225), Fraction(-89, 225)):
        x = scale(u**-2, add((2*Q*(z+Q), 0), scale(u, d)))
        y = scale(Fraction(1, 2*Q),
                  sub(sub(scale(u, sub(square(x), scale(4*Q**2, a))), mul(d, x)),
                      scale(2*Q**2, b)))
        exact.append((x, y))
    assert exact[2][1] == ZERO and exact[3][1] != ZERO
    return exact


def exact_sum(p, q, w):
    if p is None:
        return q
    if q is None:
        return p
    x, y = p
    u, v = q
    c, b, _ = w
    if x != u:
        slope = divide(sub(v, y), sub(u, x))
    elif y != v or y == ZERO:
        return None
    else:
        slope = divide(add(add(scale(3, square(x)), scale(2, mul(c, x))), b), scale(2, y))
    z = sub(sub(sub(square(slope), c), x), u)
    return z, sub(mul(slope, sub(x, z)), y)


def scalar(n, p, add_group):
    r = None
    while n:
        if n % 2:
            r = add_group(r, p)
        n //= 2
        if n:
            p = add_group(p, p)
    return r


def reduce_value(x, p, rt, power=1):
    a, b = (Fraction(t) for t in x)
    denominator = lcm(a.denominator, b.denominator)
    shift = 0
    while denominator % p == 0:
        denominator //= p
        shift += 1
    modulus = p
    for _ in range(1, power+shift):
        rt += (-(rt*rt-2)//modulus * pow(2*rt, -1, p) % p)*modulus
        modulus *= p
    assert (rt*rt-2) % modulus == 0
    d = p**shift
    n = (int(a*d*denominator) + int(b*d*denominator)*rt) % modulus
    assert n % d == 0
    return n//d * pow(denominator, -1, p**power) % p**power


def local_group(p, rt, f, w):
    t0 = reduce_value((T0, 0), p, rt)
    q = reduce_value((Q, 0), p, rt)
    fs = [reduce_value(value, p, rt) for value in f]
    _, d, c, b, a = fs
    ws = [reduce_value(value, p, rt) for value in w]
    x2, x1, x0 = ws
    assert a != 0 and q != 0
    i = 12*a*q*q-3*b*d+c*c
    j = 72*a*c*q*q+9*b*c*d-27*a*d*d-27*b*b*q*q-2*c**3
    assert (4*i**3-j*j) % p != 0
    sa = (x1-x2*x2*pow(3, -1, p)) % p
    sb = (x0-x2*x1*pow(3, -1, p)+2*x2**3*pow(27, -1, p)) % p
    assert (4*sa**3+27*sb**2) % p != 0
    roots = [[] for _ in range(p)]
    for z in range(p):
        roots[z*z % p].append(z)
    points = {}
    for t in [*range(p), None]:
        u = (t-t0) % p if t is not None else None
        if t is None:
            values = roots[a]
        else:
            values = roots[sum(value*u**j for j, value in enumerate(fs)) % p]
        for z in values:
            if t is None:
                point = 2*q*z % p, (q*b+d*z) % p
            elif u == 0:
                if z == q:
                    point = None
                else:
                    x = (d*d*pow(4*q*q, -1, p)-c) % p
                    point = x, (-(d*x+2*q*q*b)*pow(2*q, -1, p)) % p
            else:
                x = (2*q*(z+q)+d*u)*pow(u*u, -1, p) % p
                point = x, (((x*x-4*q*q*a)*u-d*x-2*q*q*b)*pow(2*q, -1, p)) % p
            assert point not in points
            points[point] = (t, z)
    # Compare the quartic map with direct enumeration of W(F_p).
    assert set(points) == {None, *((x, y) for x in range(p)
                                   for y in roots[(x**3+x2*x*x+x1*x+x0) % p])}

    def group_add(P, R):
        if P is None:
            return R
        if R is None:
            return P
        x, y = P
        u, v = R
        if x != u:
            s = (v-y)*pow((u-x) % p, -1, p) % p
        elif y != v or y == 0:
            return None
        else:
            s = (3*x*x+2*x2*x+x1)*pow(2*y % p, -1, p) % p
        w = (s*s-x2-x-u) % p
        return w, (s*(x-w)-y) % p

    return points, group_add


def reductions_possible(groups, targets):
    additions = [group[1] for group in groups]
    inf = (None, None)
    torsion = targets[2]
    point = targets[3]
    possible = set()
    for g1 in groups[0][0]:
        for g2 in groups[1][0]:
            step = (g1, g2)
            current = inf
            orbit = set()
            while True:
                orbit.add(current)
                orbit.add(tuple(a(u, v) for a, u, v in zip(additions, current, torsion)))
                current = tuple(a(u, v) for a, u, v in zip(additions, current, step))
                if current == inf:
                    break
            if point in orbit:
                possible.update(orbit)
    return possible


def local_test(p, f, w, exact):
    roots = [i for i in range(p) if i*i % p == 2]
    groups = [local_group(p, rt, f, w) for rt in roots]
    orders = [len(group[0]) for group in groups]
    n = lcm(*orders)
    assert n % p != 0
    targets = [tuple(tuple(reduce_value(v, p, rt) for v in pt) if pt is not None
                     else None for rt in roots) for pt in exact]
    admissible = reductions_possible(groups, targets)
    pairs = [r for r in admissible if groups[0][0][r[0]][0] == groups[1][0][r[1]][0]]
    assert len(set(targets)) == 4 and set(pairs) == set(targets)
    x, y = scalar(n, exact[3], lambda a, b: exact_sum(a, b, w))
    parameter = divide(scale(-1, x), y)
    formal = []
    for root in roots:
        resid = reduce_value(parameter, p, root, 2)
        assert resid % p == 0
        formal.append(resid//p)
    records = []
    for pair in targets:
        t, z1 = groups[0][0][pair[0]]
        _, z2 = groups[1][0][pair[1]]
        derivative = (z1*formal[0]-z2*formal[1]) % p
        assert t is not None and derivative != 0
        records.append((t, z1, z2, derivative))
    assert orders == [24, 24] and formal == [8, 9] and len(admissible) == 12
    print(f"p={p}, orders={orders}, formal_parameters_divided_by_p={formal}")
    print(f"reduction_union_size={len(admissible)}")
    for name, record in zip(("O", "other t0", "T", "P"), records):
        print(name, "(t, z+, z-, derivative) =", record)


def main():
    f, w = models()
    exact = exact_points(f)
    assert len(local_group(31, 8, f, w)[0]) == 28
    for x, y in exact[1:]:
        c, b, a = w
        assert square(y) == add(add(add(mul(x, square(x)), mul(c, square(x))), mul(b, x)), a)
    local_test(17, f, w, exact)


if __name__ == "__main__":
    main()
